// Copyright (c) 2026 Rajat Kumar Mondal. SPDX-License-Identifier: AGPL-3.0-or-later
//! Answering a parsed SPARQL query on a Store, and writing the answer as SPARQL JSON, XML, CSV or TSV results.
//!
//! A row holds one value per variable: a term (its role and ID in that role), a number made by COUNT, a term the
//! query made itself, or nothing.
//! Groups are evaluated element by element; triple patterns next to each other form one basic graph pattern, matched
//! by index nested loops; OPTIONAL and UNION evaluate their groups for the rows so far; FILTERs apply at the end of
//! their group. Some whole-query shapes are answered directly from the registries and table 3 (fast routes), with the
//! same answer as the general way.

use std::cell::{Cell, RefCell};
use std::cmp::Ordering;
use std::collections::{HashMap, HashSet, VecDeque};
use std::ops::Range;
use std::sync::atomic::{AtomicBool, AtomicI64, AtomicUsize, Ordering as AtomicOrdering};
use std::sync::{Arc, Condvar, Mutex, MutexGuard, OnceLock};
use std::thread;
use std::time::{Duration, Instant};

use crate::expr::{self, ebv, eval, order, Ev};
use crate::registry::{DT_BLANK, DT_IRI, OBJECT, PREDICATE, SUBJECT};
use crate::sparql::{Element, Expr, Group, Op, PTerm, Plan, Query, Select};
use crate::store::{Quick, Store};
use crate::term::{Term, XSD};

mod general;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Val {
    None,
    T(u8, u64),
    I(i64),
    /// a term the query made itself (BIND, VALUES, an aggregate) that is not in the store: its place in the
    /// query's own list of terms. Only the general evaluator makes these.
    X(u32),
}

pub enum Answer {
    Ask(bool),
    Rows { vars: Vec<String>, rows: Vec<Vec<Val>> },
    /// Rows held as one run of values, `width` to a row. A large answer is then one piece of memory, which goes back
    /// to the operating system when it is freed; millions of small rows do not.
    Flat { vars: Vec<String>, width: usize, rows: usize, values: Vec<Val> },
    /// As Flat, from the general evaluator: `extra` holds the terms its X cells stand for.
    Full { vars: Vec<String>, width: usize, rows: usize, values: Vec<Val>, extra: Vec<Term> },
    /// The triples a CONSTRUCT or DESCRIBE query gives.
    Graph(Vec<[Term; 3]>),
}

/// The form an answer of rows (SELECT) or a yes or no (ASK) is written in: the four result formats of SPARQL 1.1.
#[derive(Clone, Copy, PartialEq, Debug, Default)]
pub enum Format {
    #[default]
    Json,
    Xml,
    Csv,
    Tsv,
}

impl Format {
    pub fn named(name: &str) -> Option<Format> {
        Some(match name.to_ascii_lowercase().as_str() {
            "json" | "application/sparql-results+json" | "application/json" => Format::Json,
            "xml" | "application/sparql-results+xml" | "application/xml" | "text/xml" => Format::Xml,
            "csv" | "text/csv" => Format::Csv,
            "tsv" | "text/tab-separated-values" => Format::Tsv,
            _ => return None,
        })
    }

    /// The format an Accept header asks for first; JSON when it names none of the four.
    pub fn accepted(header: &str) -> Format {
        header.split(',').filter_map(|part| Format::named(part.split(';').next().unwrap_or("").trim())).next().unwrap_or_default()
    }
}

impl Answer {
    /// The media type of the answer as `write_answer` writes it. The triples of CONSTRUCT and DESCRIBE are
    /// N-Triples whatever format is asked for.
    pub fn media_type(&self, format: Format) -> &'static str {
        match (self, format) {
            (Answer::Graph(_), _) => "application/n-triples",
            (_, Format::Json) => "application/sparql-results+json",
            (_, Format::Xml) => "application/sparql-results+xml",
            (_, Format::Csv) => "text/csv; charset=utf-8",
            (_, Format::Tsv) => "text/tab-separated-values; charset=utf-8",
        }
    }
}

const POS_ROLE: [usize; 3] = [SUBJECT, PREDICATE, OBJECT];

/// Rows of `width` values each, held as one run of values. A row is not a piece of memory of its own: adding one
/// allocates nothing, and the whole set is given back at once.
#[derive(Clone)]
pub struct Rows {
    width: usize,
    n: usize,
    vals: Vec<Val>,
}

impl Rows {
    fn new(width: usize) -> Rows {
        Rows { width, n: 0, vals: Vec::new() }
    }

    /// One row with nothing bound: where a query starts.
    fn unit(width: usize) -> Rows {
        Rows { width, n: 1, vals: vec![Val::None; width] }
    }

    fn len(&self) -> usize {
        self.n
    }

    fn is_empty(&self) -> bool {
        self.n == 0
    }

    fn row(&self, i: usize) -> &[Val] {
        &self.vals[i * self.width..(i + 1) * self.width]
    }

    fn iter(&self) -> impl Iterator<Item = &[Val]> + '_ {
        (0..self.n).map(move |i| self.row(i))
    }

    fn rows_mut(&mut self) -> impl Iterator<Item = &mut [Val]> + '_ {
        self.vals.chunks_exact_mut(self.width.max(1))
    }

    fn push(&mut self, r: &[Val]) {
        self.vals.extend_from_slice(r);
        self.n += 1;
    }

    fn extend(&mut self, other: &Rows) {
        self.vals.extend_from_slice(&other.vals);
        self.n += other.n;
    }

    /// Keeps the rows `keep` says yes to, in their order.
    fn retain(&mut self, mut keep: impl FnMut(&[Val]) -> bool) {
        let (w, mut to) = (self.width, 0);
        for i in 0..self.n {
            if keep(&self.vals[i * w..(i + 1) * w]) {
                if to != i {
                    self.vals.copy_within(i * w..(i + 1) * w, to * w);
                }
                to += 1;
            }
        }
        self.n = to;
        self.vals.truncate(to * w);
    }
}

// ---------------------------------------------------------------- stopping a query

/// When a query must stop: after some seconds, when it holds more than some bytes of rows at once, or when `cancel`
/// is set (the server sets it when the client has closed the connection). None: no such limit.
#[derive(Default, Clone)]
pub struct Limits {
    pub seconds: Option<f64>,
    pub bytes: Option<u64>,
    pub cancel: Option<Arc<AtomicBool>>,
}

thread_local! {
    // The limits of the query a thread works for live in that thread: no loop needs them handed in. A query starts
    // on one thread; the helper threads it takes (see "several cores") get a copy of the limits.
    static STOP: Cell<bool> = const { Cell::new(false) };
    static TICKS: Cell<u32> = const { Cell::new(0) };
    static LIMITS: RefCell<(Option<Instant>, Limits)> = RefCell::new((None, Limits::default()));
    static WHY: RefCell<String> = const { RefCell::new(String::new()) };
    // the threads working for the same query as this one, while there are several
    static TEAM: RefCell<Option<Team>> = const { RefCell::new(None) };
    // true on a helper thread, and on a query's own thread while it has helpers: such a thread takes no helpers
    static HELPER: Cell<bool> = const { Cell::new(false) };
}

fn stop(why: String) {
    // the first reason is the one the whole query reports
    TEAM.with(|t| {
        if let Some(t) = t.borrow().as_ref() {
            if !t.stop.swap(true, AtomicOrdering::Relaxed) {
                *t.why.lock().unwrap() = why.clone();
            }
        }
    });
    STOP.set(true);
    WHY.with(|w| *w.borrow_mut() = why);
}

/// Called in every loop that can run long: true when the query must stop. The clock and the cancel flag are looked
/// at once in 4,096 calls.
#[inline]
fn halted() -> bool {
    if STOP.get() {
        return true;
    }
    let t = TICKS.get().wrapping_add(1);
    TICKS.set(t);
    if t & 0xfff != 0 {
        return false;
    }
    check_now()
}

/// Looks at the clock, the cancel flag and the other threads of the query: true when the query must stop.
fn check_now() -> bool {
    if STOP.get() {
        return true;
    }
    LIMITS.with(|l| {
        let l = l.borrow();
        if l.0.is_some_and(|d| Instant::now() >= d) {
            stop(format!("query stopped: over the time limit of {} s", l.1.seconds.unwrap_or(0.0)));
        } else if l.1.cancel.as_ref().is_some_and(|c| c.load(AtomicOrdering::Relaxed)) {
            stop("query stopped: the client closed the connection".to_string());
        }
    });
    if !STOP.get() && TEAM.with(|t| t.borrow().as_ref().is_some_and(|t| t.stop.load(AtomicOrdering::Relaxed))) {
        STOP.set(true); // another thread of this query stopped it; the reason is with the team
    }
    STOP.get()
}

/// Called where rows pile up, with how many rows of how many values are held there: true when that is over the
/// memory limit (the query is then stopped). A row costs 16 bytes a value and 24 for itself.
fn holding(rows: usize, width: usize) -> bool {
    holding_bytes(rows as u64 * (width as u64 * 16 + 24))
}

fn holding_bytes(bytes: u64) -> bool {
    if STOP.get() {
        return true;
    }
    LIMITS.with(|l| {
        if let Some(max) = l.borrow().1.bytes {
            if bytes > max {
                stop(format!("query stopped: it holds more than the memory limit of {} MB (max_memory_mb sets another limit; 0: none)", max >> 20));
            }
        }
    });
    STOP.get()
}

#[cfg(unix)]
unsafe extern "C" {
    fn sysconf(name: i32) -> i64;
}

/// The memory of the machine in bytes, when the system tells it.
fn machine_memory() -> Option<u64> {
    // the numbers the systems give these two questions (page size, pages of memory)
    #[cfg(target_os = "macos")]
    const ASK: (i32, i32) = (29, 200);
    #[cfg(target_os = "linux")]
    const ASK: (i32, i32) = (30, 85);
    #[cfg(any(target_os = "macos", target_os = "linux"))]
    {
        let (page, pages) = unsafe { (sysconf(ASK.0), sysconf(ASK.1)) };
        if page > 0 && pages > 0 {
            return Some(page as u64 * pages as u64);
        }
    }
    None
}

/// The memory limit of a query that was given none, in bytes; None: no limit. It is a quarter of the machine's
/// memory (4 GB when the machine's memory is not known), or what the environment variable TRIGRAPH_MAX_MEMORY_MB
/// says (0: no limit). A quarter, because what is counted is the rows a query holds at one place, or its answer
/// text: the process can hold about twice that (rows and text together), and other queries run beside it.
pub fn default_memory() -> Option<u64> {
    static DEFAULT: OnceLock<Option<u64>> = OnceLock::new();
    *DEFAULT.get_or_init(|| {
        match std::env::var("TRIGRAPH_MAX_MEMORY_MB").ok().and_then(|v| v.trim().parse::<u64>().ok()) {
            Some(0) => None,
            Some(mb) => Some(mb << 20),
            None => Some(machine_memory().map(|m| (m / 4).max(256 << 20)).unwrap_or(4 << 30)),
        }
    })
}

/// The memory limit for a query in bytes, from what the caller gave in megabytes: nothing given is the default
/// limit, 0 is no limit.
pub fn memory_limit(mb: Option<u64>) -> Option<u64> {
    match mb {
        None => default_memory(),
        Some(0) => None,
        Some(mb) => Some(mb << 20),
    }
}

/// Runs a query under limits. Err with the reason when a limit stopped it.
pub fn run_limited(st: &Store, plan: &Plan, limits: &Limits) -> Result<Answer, String> {
    begin(limits);
    let r = match plan {
        Plan::Fast(q) => run(st, q),
        Plan::Full(ast) => general::run(st, ast),
    };
    LAST_WORK.store(TICKS.get() as usize, AtomicOrdering::Relaxed);
    match stopped() {
        Some(why) => Err(why),
        None => r,
    }
}

/// The WHERE of an update under limits, put through its templates: see `general::modify`. Err with the reason when
/// a limit stopped it. The number of statements given to `gone`.
#[allow(clippy::too_many_arguments)]
pub fn modify_limited(st: &Store, limits: &Limits, vars: &[String], base: &str, mark: &str, with: Option<&str>, using: &[String],
                      using_named: &[String], pattern: &crate::syntax::Node, delete: &[crate::syntax::Quads], insert: &[crate::syntax::Quads],
                      gone: &mut dyn FnMut([u64; 4]), added: &mut dyn FnMut(Option<&Term>, &Term, &Term, &Term) -> Result<(), String>)
                      -> Result<u64, String> {
    begin(limits);
    let r = general::modify(st, vars, base, mark, with, using, using_named, pattern, delete, insert, gone, added);
    match stopped() {
        Some(why) => Err(why),
        None => r,
    }
}

/// Sets the limits for the query this thread runs next. They stay until the next call, so writing the answer
/// (write_json) is under them too.
pub fn begin(limits: &Limits) {
    STOP.set(false);
    TICKS.set(0);
    WHY.with(|w| w.borrow_mut().clear());
    TEAM.with(|t| *t.borrow_mut() = None);
    HELPER.set(false);
    let deadline = limits.seconds.map(|s| Instant::now() + std::time::Duration::from_secs_f64(s.max(0.0)));
    LIMITS.with(|l| *l.borrow_mut() = (deadline, limits.clone()));
}

/// The reason the query of this thread was stopped, if it was.
pub fn stopped() -> Option<String> {
    STOP.get().then(|| WHY.with(|w| w.borrow().clone()))
}

// ---------------------------------------------------------------- several cores
//
// A query starts on one thread. Where it has much work of one kind (many rows to take through the same steps), it
// takes helper threads for that work and gives them back after. The answer is the same as on one thread, row for
// row and in the same order: the work is cut into numbered pieces and the results are put together by number.

/// How many threads one query may use, set by set_threads. 0: not set.
static THREADS: AtomicUsize = AtomicUsize::new(0);
/// Helper threads that queries have taken and not yet given back, over the whole process.
static BUSY: AtomicUsize = AtomicUsize::new(0);

/// Sets how many threads one query may use. 1: a query stays on its own thread. 0: as many as the environment
/// variable TRIGRAPH_THREADS says, else as many as the machine has cores.
pub fn set_threads(n: usize) {
    THREADS.store(n, AtomicOrdering::Relaxed);
}

/// How many threads one query may use (at least 1).
pub fn threads() -> usize {
    static DEFAULT: OnceLock<usize> = OnceLock::new();
    match THREADS.load(AtomicOrdering::Relaxed) {
        0 => *DEFAULT.get_or_init(|| {
            std::env::var("TRIGRAPH_THREADS").ok().and_then(|v| v.trim().parse::<usize>().ok()).filter(|n| *n > 0)
                .unwrap_or_else(|| thread::available_parallelism().map(|n| n.get()).unwrap_or(1))
        }),
        n => n,
    }
}

/// Helper threads lent to one query, given back when this is dropped. All queries of the process share the
/// threads: what one has taken, another running at the same time does not get.
struct Lease(usize);

impl Lease {
    fn take() -> Lease {
        if HELPER.get() {
            return Lease(0);
        }
        let free = (threads() - 1).saturating_sub(BUSY.load(AtomicOrdering::Relaxed));
        BUSY.fetch_add(free, AtomicOrdering::Relaxed);
        Lease(free)
    }
}

impl Drop for Lease {
    fn drop(&mut self) {
        BUSY.fetch_sub(self.0, AtomicOrdering::Relaxed);
    }
}

/// What the threads of one query share: its limits, and one stop flag with the reason.
#[derive(Clone)]
struct Team {
    deadline: Option<Instant>,
    limits: Limits,
    stop: Arc<AtomicBool>,
    why: Arc<Mutex<String>>,
}

impl Team {
    /// Called on the query's own thread before its helpers start. From now on this thread hears when a helper
    /// stops the query, and takes no further helpers.
    fn start() -> Team {
        let (deadline, limits) = LIMITS.with(|l| l.borrow().clone());
        let team = Team { deadline, limits, stop: Arc::new(AtomicBool::new(false)), why: Arc::default() };
        TEAM.with(|t| *t.borrow_mut() = Some(team.clone()));
        HELPER.set(true);
        team
    }

    /// Called first on a helper thread: the query's limits are this thread's limits now.
    fn enter(&self) {
        STOP.set(false);
        TICKS.set(0);
        WHY.with(|w| w.borrow_mut().clear());
        LIMITS.with(|l| *l.borrow_mut() = (self.deadline, self.limits.clone()));
        TEAM.with(|t| *t.borrow_mut() = Some(self.clone()));
        HELPER.set(true);
    }

    /// Called on the query's own thread when the helpers are done: a stop by any of them is the query's stop.
    fn end(self) {
        TEAM.with(|t| *t.borrow_mut() = None);
        HELPER.set(false);
        if self.stop.load(AtomicOrdering::Relaxed) {
            STOP.set(true);
            let why = self.why.lock().unwrap().clone();
            WHY.with(|w| *w.borrow_mut() = why);
        }
    }
}

/// Runs `work` on pieces of 0..n and gives the results in the order of the pieces. With at least `least` items and
/// helper threads free, the pieces run on several cores; otherwise there is one piece, run here. When the query
/// is stopped on the way, pieces are missing (the answer is thrown away then).
fn in_parts<T: Send>(n: usize, least: usize, work: &(dyn Fn(Range<usize>) -> T + Sync)) -> Vec<T> {
    let lease = if n >= least.max(2) { Lease::take() } else { Lease(0) };
    if lease.0 == 0 {
        return vec![work(0..n)];
    }
    // several pieces for each thread, so that one heavy piece does not leave the other threads without work
    let piece = (n / ((lease.0 + 1) * 8)).max(least.min(64)).max(1);
    let count = n.div_ceil(piece);
    let team = Team::start();
    let next = AtomicUsize::new(0);
    let slots: Vec<Mutex<Option<T>>> = (0..count).map(|_| Mutex::new(None)).collect();
    let run = || loop {
        let i = next.fetch_add(1, AtomicOrdering::Relaxed);
        if i >= count || STOP.get() {
            break;
        }
        let r = work(i * piece..((i + 1) * piece).min(n));
        *slots[i].lock().unwrap() = Some(r);
    };
    thread::scope(|s| {
        for _ in 0..lease.0.min(count - 1) {
            s.spawn(|| {
                team.enter();
                run();
            });
        }
        run();
    });
    team.end();
    slots.into_iter().filter_map(|m| m.into_inner().unwrap()).collect()
}

/// Values in one block of Chunks.
const CHUNK: usize = 1 << 14;

/// Rows gathered by one thread while other threads do the same. They are kept in blocks of one size that never
/// grow. A Vec that grows is moved by the system's allocator each time, and on some systems (macOS 15) moving large
/// blocks on many threads at once makes the threads wait on each other in the kernel: two queries were 10 to 17
/// times slower on 12 cores than on one. Blocks that were emptied are used again.
struct Chunks {
    width: usize,
    n: usize,
    /// values in a full block: a whole number of rows
    per: usize,
    blocks: Vec<Vec<Val>>,
    spare: Vec<Vec<Val>>,
}

impl Chunks {
    fn new(width: usize) -> Chunks {
        Chunks::fresh(width, Vec::new())
    }

    #[inline]
    fn push(&mut self, r: &[Val]) {
        self.n += 1;
        if self.width == 0 {
            return;
        }
        match self.blocks.last_mut() {
            Some(b) if b.len() < self.per => b.extend_from_slice(r),
            _ => {
                let mut b = self.spare.pop().unwrap_or_else(|| Vec::with_capacity(self.per));
                b.extend_from_slice(r);
                self.blocks.push(b);
            }
        }
    }

    fn extend(&mut self, other: &Rows) {
        for r in other.iter() {
            self.push(r);
        }
    }

    fn len(&self) -> usize {
        self.n
    }
}

/// Where the rows of a join step are put: one block that grows (Rows) on a thread working alone, blocks of one
/// size (Chunks) on a thread among several.
trait Pile {
    /// `spare`: emptied blocks to use again.
    fn fresh(width: usize, spare: Vec<Vec<Val>>) -> Self;
    fn add(&mut self, r: &[Val]);
    fn count(&self) -> usize;
    /// Every row in order, until `f` returns false.
    fn each(&self, f: &mut dyn FnMut(&[Val]) -> bool);
    /// Ends the pile; its blocks, emptied, to use again.
    fn recycle(self) -> Vec<Vec<Val>>;
}

impl Pile for Rows {
    fn fresh(width: usize, _spare: Vec<Vec<Val>>) -> Rows {
        Rows::new(width)
    }

    #[inline]
    fn add(&mut self, r: &[Val]) {
        self.push(r);
    }

    fn count(&self) -> usize {
        self.n
    }

    fn each(&self, f: &mut dyn FnMut(&[Val]) -> bool) {
        for r in self.iter() {
            if !f(r) {
                return;
            }
        }
    }

    fn recycle(self) -> Vec<Vec<Val>> {
        Vec::new()
    }
}

impl Pile for Chunks {
    fn fresh(width: usize, spare: Vec<Vec<Val>>) -> Chunks {
        let per = if width == 0 { 0 } else { (CHUNK / width).max(1) * width };
        Chunks { width, n: 0, per, blocks: Vec::new(), spare }
    }

    #[inline]
    fn add(&mut self, r: &[Val]) {
        self.push(r);
    }

    fn count(&self) -> usize {
        self.n
    }

    fn each(&self, f: &mut dyn FnMut(&[Val]) -> bool) {
        if self.width == 0 {
            for _ in 0..self.n {
                if !f(&[]) {
                    return;
                }
            }
            return;
        }
        for b in &self.blocks {
            for r in b.chunks_exact(self.width) {
                if !f(r) {
                    return;
                }
            }
        }
    }

    fn recycle(mut self) -> Vec<Vec<Val>> {
        for b in &mut self.blocks {
            b.clear();
        }
        self.spare.append(&mut self.blocks);
        self.spare
    }
}

/// The rows of the parts, one after the other, in one block of exactly their size. Each block of a part is freed
/// as soon as it is copied. This runs on one thread.
fn gather(parts: Vec<Chunks>, width: usize) -> Rows {
    let mut out = Rows::new(width);
    out.vals.reserve_exact(parts.iter().map(|p| p.n * width).sum());
    for p in parts {
        out.n += p.n;
        for b in p.blocks {
            out.vals.extend_from_slice(&b);
        }
    }
    out
}

/// Counts the rows that all threads working at one place hold there, for the memory limit.
struct Held<'a> {
    all: &'a AtomicUsize,
    mine: usize,
    told: usize,
}

impl<'a> Held<'a> {
    fn new(all: &'a AtomicUsize) -> Held<'a> {
        Held { all, mine: 0, told: 0 }
    }

    /// Called for each row added: every 4,096 rows the count of all threads is held against the memory limit.
    #[inline]
    fn more(&mut self, width: usize) {
        self.mine += 1;
        if self.mine & 0xfff == 0 {
            self.told += 0x1000;
            holding(self.all.fetch_add(0x1000, AtomicOrdering::Relaxed) + 0x1000, width);
        }
    }
}

/// Matches a walk follows on its own thread before it asks for helpers: a query with less work than this never
/// starts a thread.
const ALONE: u64 = 1 << 17;
/// Rows a step must have given in that time for the work to be shared out below that step.
const SEEDS_SEEN: u64 = 32;
/// Rows a join step must have for the steps left to be shared out over several cores.
const SPREAD: usize = 8192;

/// The environment variable TRIGRAPH_SHARE_AFTER, for tests: work is shared out after this many matches (or rows)
/// in place of ALONE and SPREAD, so that small data goes the shared way too.
fn share_after() -> Option<u64> {
    static SET: OnceLock<Option<u64>> = OnceLock::new();
    *SET.get_or_init(|| std::env::var("TRIGRAPH_SHARE_AFTER").ok().and_then(|v| v.trim().parse().ok()))
}

fn alone() -> u64 {
    share_after().unwrap_or(ALONE).max(1)
}

fn spread() -> usize {
    share_after().map(|n| n as usize).unwrap_or(SPREAD).max(2)
}
/// The work (matches) one block of rows should be for a helper.
const BLOCK_WORK: u64 = 1 << 14;
/// Values a helper gathers before it hands them on.
const PIECE: usize = 1 << 16;

/// The meeting place of a walk shared out over several threads. The thread of the query follows the first steps
/// and puts the rows it gets there into numbered blocks. Helpers take the blocks, follow each row through the
/// steps left, and hand in the complete rows. One more thread gives the complete rows to the sink, block after
/// block in the order of the numbers, so the sink sees the rows in the order one thread alone would give them.
///
/// Memory stays bounded: a helper whose block is not the one the sink reads now waits once it has gathered PIECE
/// values, and no block is made more than `window` numbers ahead of the one the sink reads.
struct Pipe {
    m: Mutex<PipeState>,
    cv: Condvar,
    width: usize,
    /// Set when the complete rows are only counted: the helpers then count their rows here and hand in none, so
    /// there is no order to keep and no thread for the sink.
    tally: Option<Tally<'static>>,
    counted: AtomicI64,
}

/// Rows that are only counted: those where this variable is bound (None: every row).
#[derive(Clone, Copy)]
pub struct Tally<'a> {
    arg: Option<usize>,
    /// the rows the helpers counted are added here; the sink counts the rows it is given itself
    into: Option<&'a AtomicI64>,
}

#[derive(Default)]
struct PipeState {
    /// blocks no helper has taken yet: (number, rows)
    todo: VecDeque<(usize, Vec<Val>)>,
    /// blocks made so far; block 0 is the query thread's own (the walk it was in when the helpers started)
    made: usize,
    /// no more blocks will be made
    closed: bool,
    /// the block whose rows the sink gets now
    head: usize,
    /// rows of the head block, ready for the sink
    pieces: VecDeque<Vec<Val>>,
    /// the head block has handed in all its rows
    head_done: bool,
    /// all rows of blocks that are complete but not yet the head
    finished: HashMap<usize, Vec<Val>>,
    /// stop everything: the sink has enough, or the query was stopped
    stop: bool,
    most_todo: usize,
    window: usize,
    /// emptied buffers of complete rows, and of blocks, to use again: no thread grows or frees a large buffer while
    /// the others do the same (see Chunks)
    spare_out: Vec<Vec<Val>>,
    spare_block: Vec<Vec<Val>>,
}

impl Pipe {
    fn new(width: usize, tally: Option<Tally>) -> Pipe {
        Pipe {
            m: Mutex::new(PipeState { made: 1, ..PipeState::default() }), cv: Condvar::new(), width,
            tally: tally.map(|t| Tally { arg: t.arg, into: None }), counted: AtomicI64::new(0),
        }
    }

    /// Waits for a change. Wakes at least every 20 ms to look at the query's limits.
    fn wait<'a>(&self, g: MutexGuard<'a, PipeState>) -> MutexGuard<'a, PipeState> {
        let (mut g, _) = self.cv.wait_timeout(g, Duration::from_millis(20)).unwrap();
        if !g.stop && check_now() {
            g.stop = true;
            self.cv.notify_all();
        }
        g
    }

    fn halt(&self) {
        self.m.lock().unwrap().stop = true;
        self.cv.notify_all();
    }

    /// The query thread adds a block. False: stop.
    fn push(&self, block: Vec<Val>) -> bool {
        let mut g = self.m.lock().unwrap();
        while !g.stop && (g.todo.len() >= g.most_todo || g.made >= g.head + g.window) {
            g = self.wait(g);
        }
        if g.stop {
            return false;
        }
        let number = g.made;
        g.made += 1;
        g.todo.push_back((number, block));
        self.cv.notify_all();
        true
    }

    fn close(&self) {
        self.m.lock().unwrap().closed = true;
        self.cv.notify_all();
    }

    /// A helper takes the next block. None: there is no more work.
    fn take(&self) -> Option<(usize, Vec<Val>)> {
        let mut g = self.m.lock().unwrap();
        loop {
            if g.stop {
                return None;
            }
            if let Some(b) = g.todo.pop_front() {
                self.cv.notify_all();
                return Some(b);
            }
            if g.closed {
                return None;
            }
            g = self.wait(g);
        }
    }

    /// Hands in complete rows of block `number` (they are taken out of `rows`); `last`: the block has no more.
    /// False: stop.
    fn give(&self, number: usize, rows: &mut Vec<Val>, last: bool) -> bool {
        let mut g = self.m.lock().unwrap();
        if last && g.head != number {
            g.finished.insert(number, std::mem::take(rows));
            return !g.stop;
        }
        while !g.stop && (g.head != number || g.pieces.len() >= 4) {
            g = self.wait(g);
        }
        if g.stop {
            return false;
        }
        if !rows.is_empty() {
            // the full buffer goes on; an emptied one comes back in its place (made by the caller when there is none)
            let fresh = if last { Vec::new() } else { g.spare_out.pop().unwrap_or_default() };
            g.pieces.push_back(std::mem::replace(rows, fresh));
        }
        if last {
            g.head_done = true;
        }
        self.cv.notify_all();
        true
    }

    /// A buffer for the complete rows of one block: an emptied one, else a new one of the full size, so it never grows.
    fn out_buffer(&self) -> Vec<Val> {
        if self.tally.is_some() {
            return Vec::new();
        }
        let spare = self.m.lock().unwrap().spare_out.pop();
        spare.unwrap_or_else(|| Vec::with_capacity(PIECE + self.width))
    }

    /// A buffer for a block of rows of `vals` values.
    fn block_buffer(&self, vals: usize) -> Vec<Val> {
        let spare = self.m.lock().unwrap().spare_block.pop();
        spare.unwrap_or_else(|| Vec::with_capacity(vals))
    }

    /// A helper is through with a block: its buffer can be used again.
    fn block_back(&self, mut block: Vec<Val>) {
        block.clear();
        let mut g = self.m.lock().unwrap();
        if g.spare_block.len() < g.most_todo + 4 {
            g.spare_block.push(block);
        }
    }

    /// Gives the rows to the sink in the order of the blocks, until every block is through or something stops.
    fn drain(&self, sink: &mut (dyn FnMut(&[Val]) -> bool + Send)) {
        let mut g = self.m.lock().unwrap();
        loop {
            if g.stop {
                return;
            }
            if let Some(piece) = g.pieces.pop_front() {
                self.cv.notify_all();
                drop(g);
                for r in piece.chunks_exact(self.width) {
                    if !sink(r) {
                        self.halt();
                        return;
                    }
                }
                g = self.m.lock().unwrap();
                if g.spare_out.len() < g.window {
                    let mut piece = piece;
                    piece.clear();
                    g.spare_out.push(piece);
                }
                continue;
            }
            if g.head_done {
                g.head += 1;
                g.head_done = false;
                let head = g.head;
                if let Some(rows) = g.finished.remove(&head) {
                    if !rows.is_empty() {
                        g.pieces.push_back(rows);
                    } else if rows.capacity() > 0 && g.spare_out.len() < g.window {
                        g.spare_out.push(rows);
                    }
                    g.head_done = true;
                }
                self.cv.notify_all();
                continue;
            }
            if g.closed && g.head >= g.made {
                return;
            }
            g = self.wait(g);
        }
    }
}

/// What a walk through the steps of a join reports to.
trait Guide {
    /// Called for a row that matched step k - 1, before the FILTERs of that step are tested on it. True: the guide
    /// has taken the row and the walk does not follow it further. `stop` can be set to end the walk.
    fn take(&mut self, k: usize, row: &[Val], stop: &mut bool) -> bool;
    /// A complete row that passed every FILTER. False: end the walk.
    fn row(&mut self, row: &[Val]) -> bool;
    /// Objects step k passed over because the next step has nothing for them: work done, no row.
    fn passed(&mut self, _k: usize, _objects: u64) {}
}

/// A join as a walk: each row is followed through the steps one at a time (depth first), its variables bound in
/// place and unbound on the way back, so no row is copied until it is complete.
struct Walk<'a> {
    st: &'a Store,
    steps: &'a [Step<'a>],
    /// tests the FILTERs with these numbers on a row
    pass: &'a (dyn Fn(&[Val], &[usize]) -> bool + Sync),
    /// tests every FILTER that was still waiting when the join began, on a complete row
    final_ok: &'a (dyn Fn(&[Val]) -> bool + Sync),
    /// whether final_ok tests anything
    tests_at_end: bool,
    /// pairs of variables a FILTER requires to be equal. When one of a pair is bound to a term that "=" finds equal
    /// only to itself (IRI, blank node, string) and the other is still free in a pattern, the pattern is matched
    /// with that term in the free place: nothing else could pass the FILTER. For other values (numbers, dates) the
    /// place stays free and the FILTER decides.
    alias: &'a [(usize, usize)],
}

impl Walk<'_> {
    /// Follows `row` through the steps from `k`.
    fn from<G: Guide>(&self, k: usize, row: &mut Vec<Val>, g: &mut G, stop: &mut bool) {
        if k == self.steps.len() {
            if (self.final_ok)(row) && !g.row(row) {
                *stop = true;
            }
            return;
        }
        let st = self.st;
        let step = &self.steps[k];
        let t = step.t;
        let mut w = step.consts;
        for pos in 0..3 {
            if let PTerm::Var(v) = t[pos] {
                match row[v] {
                    Val::None => {
                        for (a, b) in self.alias {
                            let other = if *a == v { *b } else if *b == v { *a } else { continue };
                            if let Val::T(role, id) = row[other] {
                                if st.equal_only_to_itself(id) {
                                    match st.translate(role as usize, id, POS_ROLE[pos]) {
                                        Some(x) => w[pos] = Some(x),
                                        None => return, // that term is never in this place
                                    }
                                    break;
                                }
                            }
                        }
                    }
                    Val::T(role, id) => match st.translate(role as usize, id, POS_ROLE[pos]) {
                        Some(x) => w[pos] = Some(x),
                        None => return,
                    },
                    Val::I(_) | Val::X(_) => return,
                }
            }
        }
        if self.by_object(k, w, row, g, stop) {
            return;
        }
        self.matches(k, w, row, g, stop);
    }

    /// The triples that match step `k` with the places `w` fixed, each followed through the steps after it.
    fn matches<G: Guide>(&self, k: usize, w: [Option<u64>; 3], row: &mut Vec<Val>, g: &mut G, stop: &mut bool) {
        let st = self.st;
        let step = &self.steps[k];
        let t = step.t;
        st.each(w[0], w[1], w[2], &mut |sv, pv, ov, _| {
            if *stop || halted() {
                *stop = true;
                return false; // the scan of the table ends here
            }
            let mut set = [usize::MAX; 3];
            let mut ok = true;
            for (pos, val) in [sv, pv, ov].into_iter().enumerate() {
                if let PTerm::Var(v) = t[pos] {
                    match row[v] {
                        Val::None => {
                            row[v] = Val::T(POS_ROLE[pos] as u8, val);
                            set[pos] = v;
                        }
                        // a place that was fixed holds this value already: the table gave only such triples.
                        // Only a variable met twice in the pattern (bound at its first place just now) is compared.
                        Val::T(role, id) => ok = ok && (w[pos].is_some() || st.translate(role as usize, id, POS_ROLE[pos]) == Some(val)),
                        Val::I(_) | Val::X(_) => ok = false,
                    }
                }
            }
            if ok && !g.take(k + 1, row, stop) && (step.checks.is_empty() || (self.pass)(row, &step.checks)) {
                self.from(k + 1, row, g, stop);
            }
            for v in set {
                if v != usize::MAX {
                    row[v] = Val::None;
                }
            }
            !*stop
        });
    }

    /// A step that reads all triples of one predicate, when the next step is found through that predicate's object
    /// alone: the triples are read object by object (table 3 has them so), and for each object the next step is
    /// asked once whether it has any match. An object without one is passed over with all its subjects; they
    /// would each have asked the same and found nothing. The objects come in rising order, so where the next step
    /// needs the object as a subject, the cross list is read forward once and not searched for every object.
    ///
    /// The rows followed, and their order, are those `matches` would follow that reach the step after. False:
    /// this step is not of that kind and nothing was done.
    fn by_object<G: Guide>(&self, k: usize, w: [Option<u64>; 3], row: &mut Vec<Val>, g: &mut G, stop: &mut bool) -> bool {
        let st = self.st;
        let step = &self.steps[k];
        let (PTerm::Var(vs), PTerm::Var(vo)) = (&step.t[0], &step.t[2]) else { return false };
        let (vs, vo) = (*vs, *vo);
        let (None, Some(p), None) = (w[0], w[1], w[2]) else { return false };
        if k + 1 >= self.steps.len() || vs == vo || !self.alias.is_empty() || row[vs] != Val::None || row[vo] != Val::None {
            return false;
        }
        let next = &self.steps[k + 1];
        let has = |v: usize| next.t.iter().any(|x| matches!(x, PTerm::Var(y) if *y == v));
        if !has(vo) || has(vs) || matches!(next.t[1], PTerm::Var(y) if y == vo) {
            return false;
        }
        // the next step's places: what is fixed for this whole step, and where the object goes
        let mut wn = next.consts;
        let mut at = [false; 3];
        for pos in [0, 2] {
            if let PTerm::Var(v) = next.t[pos] {
                if v == vo {
                    at[pos] = true;
                    continue;
                }
                match row[v] {
                    Val::None => {}
                    Val::T(role, id) => match st.translate(role as usize, id, POS_ROLE[pos]) {
                        Some(x) => wn[pos] = Some(x),
                        None => return true, // the next step can never match: no row of this step leads on
                    },
                    Val::I(_) | Val::X(_) => return true,
                }
            }
        }
        if let PTerm::Var(v) = next.t[1] {
            match row[v] {
                Val::None => {}
                Val::T(role, id) => match st.translate(role as usize, id, PREDICATE) {
                    Some(x) => wn[1] = Some(x),
                    None => return true,
                },
                Val::I(_) | Val::X(_) => return true,
            }
        }
        let mut linked = Linked::new(st, p, wn, at);
        while let Some((i, ov, wn)) = linked.next() {
            row[vo] = Val::T(OBJECT as u8, ov);
            let (x, y) = st.subjects_at(i);
            for j in x..y {
                if *stop || halted() {
                    *stop = true;
                    break;
                }
                row[vs] = Val::T(SUBJECT as u8, st.subject_at(j));
                if !g.take(k + 1, row, stop) && (step.checks.is_empty() || (self.pass)(row, &step.checks)) {
                    self.matches(k + 1, wn, row, g, stop);
                }
            }
            row[vs] = Val::None;
            row[vo] = Val::None;
            if *stop {
                break;
            }
        }
        if linked.stopped {
            *stop = true;
        }
        let passed = linked.passed;
        g.passed(k, passed);
        true
    }

    /// Follows every row of `input` through all the steps and gives the complete rows to `sink`, in the order one
    /// thread alone finds them, until the sink returns false. A walk that turns out long is shared out over
    /// helper threads on the way (see Pipe).
    fn run<'e>(&'e self, input: &Rows, sink: &'e mut (dyn FnMut(&[Val]) -> bool + Send), tally: Option<Tally>) -> Vec<u64> {
        let width = input.width;
        let pipe = Pipe::new(width, tally);
        let pipe = &pipe;
        let single = width == 0 || HELPER.get() || threads() < 2;
        let (team, lease, seen) = thread::scope(|s| {
            let mut lead = Lead {
                scope: s, walk: self, pipe, sink: Some(sink), seen: vec![0; self.steps.len()], work: 0,
                ask_at: if single { u64::MAX } else { alone() }, split: usize::MAX, block: Vec::new(), block_vals: 0,
                own: Vec::new(), own_done: false, team: None, lease: None,
            };
            let mut row: Vec<Val> = Vec::with_capacity(width);
            let mut stop = false;
            for start in input.iter() {
                row.clear();
                row.extend_from_slice(start);
                self.from(0, &mut row, &mut lead, &mut stop);
                if stop {
                    break;
                }
            }
            lead.finish(stop);
            (lead.team.take(), lead.lease.take(), std::mem::take(&mut lead.seen))
        });
        if let Some(team) = team {
            team.end();
        }
        drop(lease);
        if let Some(into) = tally.and_then(|t| t.into) {
            into.fetch_add(pipe.counted.load(AtomicOrdering::Relaxed), AtomicOrdering::Relaxed);
        }
        seen
    }

    /// A helper thread: takes blocks of rows that are through the first `split` steps and follows them to the end.
    fn help(&self, pipe: &Pipe, split: usize, team: &Team) {
        team.enter();
        let mut row: Vec<Val> = Vec::with_capacity(pipe.width);
        while let Some((number, seeds)) = pipe.take() {
            let mut hand = Hand { pipe, number, out: pipe.out_buffer(), n: 0 };
            let mut stop = false;
            for seed in seeds.chunks_exact(pipe.width) {
                // the FILTERs of the last step before the split are tested here, not on the query's thread
                if self.steps[split - 1].checks.is_empty() || (self.pass)(seed, &self.steps[split - 1].checks) {
                    row.clear();
                    row.extend_from_slice(seed);
                    self.from(split, &mut row, &mut hand, &mut stop);
                    if stop {
                        break;
                    }
                }
            }
            pipe.block_back(seeds);
            if pipe.tally.is_some() {
                pipe.counted.fetch_add(hand.n, AtomicOrdering::Relaxed);
                if stop {
                    pipe.halt();
                    break;
                }
                continue;
            }
            if stop || !pipe.give(number, &mut hand.out, true) {
                pipe.halt();
                break;
            }
        }
    }
}

/// The guide of a helper: gathers the complete rows of its block and hands them in.
struct Hand<'a> {
    pipe: &'a Pipe,
    number: usize,
    out: Vec<Val>,
    /// rows counted, when the rows are only counted
    n: i64,
}

impl Guide for Hand<'_> {
    #[inline]
    fn take(&mut self, _k: usize, _row: &[Val], _stop: &mut bool) -> bool {
        false
    }

    #[inline]
    fn row(&mut self, row: &[Val]) -> bool {
        if let Some(t) = &self.pipe.tally {
            self.n += t.arg.is_none_or(|a| row[a] != Val::None) as i64;
            return true;
        }
        self.out.extend_from_slice(row);
        if self.out.len() < PIECE {
            return true;
        }
        let go_on = self.pipe.give(self.number, &mut self.out, false);
        if self.out.capacity() == 0 {
            self.out.reserve_exact(PIECE + self.pipe.width);
        }
        go_on
    }
}

/// The guide on the query's own thread. Alone at first: every complete row goes straight to the sink. After ALONE
/// matches it looks for the step below which to share the work out (`split`): the first one that has given some
/// rows by then and after which work is left. It starts the helpers, hands the sink to a thread of its own, and
/// from then on only makes blocks of rows for the helpers.
struct Lead<'s, 'e> {
    scope: &'s thread::Scope<'s, 'e>,
    walk: &'e Walk<'e>,
    pipe: &'e Pipe,
    sink: Option<&'e mut (dyn FnMut(&[Val]) -> bool + Send)>,
    /// matches each step has given so far
    seen: Vec<u64>,
    /// matches of all steps so far
    work: u64,
    /// the work at which to look for helpers (again)
    ask_at: u64,
    /// rows that are through this many steps go to the helpers; usize::MAX while alone
    split: usize,
    /// the block being filled, and how many values make it full
    block: Vec<Val>,
    block_vals: usize,
    /// complete rows of the walk this thread was in, below the split, when the helpers started: block 0
    own: Vec<Val>,
    own_done: bool,
    team: Option<Team>,
    lease: Option<Lease>,
}

impl<'s, 'e> Lead<'s, 'e> {
    /// Tries to start the helpers. False: stays alone for now.
    fn share(&mut self) -> bool {
        let walk = self.walk;
        let n = walk.steps.len();
        // below step d work is left when there are more steps, or FILTERs still to test on the rows of step d
        let split = (1..=n).find(|&d| {
            self.seen[d - 1] >= SEEDS_SEEN.min(alone()) && (d < n || !walk.steps[d - 1].checks.is_empty() || walk.tests_at_end)
        });
        let Some(split) = split else { return false };
        let lease = Lease::take();
        if lease.0 == 0 {
            return false;
        }
        let pipe = self.pipe;
        let counting = pipe.tally.is_some();
        // rows that are only counted keep their sink here: this thread counts the rows of the walk it is in
        let sink = if counting { None } else { self.sink.take() };
        if sink.is_none() && !counting {
            return false;
        }
        {
            let mut g = pipe.m.lock().unwrap();
            g.most_todo = 2 * lease.0;
            g.window = if counting { usize::MAX / 2 } else { 6 * lease.0 };
        }
        // a block is about BLOCK_WORK matches, judged by the work one row at the split has taken so far
        let each = (self.work / self.seen[split - 1]).max(1);
        self.block_vals = (BLOCK_WORK / each).clamp(1, 4096) as usize * pipe.width;
        let team = Team::start();
        if explain() {
            eprintln!("walk shared out below step {split} of {n}: {} helpers, blocks of {} rows", lease.0, self.block_vals / pipe.width);
        }
        if let Some(sink) = sink {
            let team = team.clone();
            self.scope.spawn(move || {
                team.enter();
                pipe.drain(sink);
            });
        } else {
            self.own_done = true; // nothing is handed in, so there is no block 0
        }
        for _ in 0..lease.0 {
            let team = team.clone();
            self.scope.spawn(move || walk.help(pipe, split, &team));
        }
        self.split = split;
        self.team = Some(team);
        self.lease = Some(lease);
        true
    }

    /// Called when the walk is over (`stopped`: it was ended early).
    fn finish(&mut self, stopped: bool) {
        if self.split == usize::MAX {
            return;
        }
        let mut ok = !stopped;
        if ok && !self.own_done {
            self.own_done = true;
            ok = self.pipe.give(0, &mut self.own, true);
        }
        if ok && !self.block.is_empty() {
            ok = self.pipe.push(std::mem::take(&mut self.block));
        }
        if ok { self.pipe.close() } else { self.pipe.halt() }
    }
}

impl Guide for Lead<'_, '_> {
    #[inline]
    fn take(&mut self, k: usize, row: &[Val], stop: &mut bool) -> bool {
        self.seen[k - 1] += 1;
        self.work += 1;
        if self.split == usize::MAX {
            if self.work < self.ask_at {
                return false;
            }
            if !self.share() {
                self.ask_at = self.work.saturating_mul(2);
                return false;
            }
        }
        if k != self.split {
            return false;
        }
        // The rows of the walk this thread was in below the split come before the rows of any later block.
        if !self.own_done {
            self.own_done = true;
            if !self.pipe.give(0, &mut self.own, true) {
                *stop = true;
                return true;
            }
        }
        self.block.extend_from_slice(row);
        if self.block.len() >= self.block_vals {
            let block = std::mem::replace(&mut self.block, self.pipe.block_buffer(self.block_vals));
            if !self.pipe.push(block) {
                *stop = true;
            }
        }
        true
    }

    #[inline]
    fn passed(&mut self, k: usize, objects: u64) {
        self.seen[k] += objects;
        self.work += objects;
    }

    #[inline]
    fn row(&mut self, row: &[Val]) -> bool {
        match self.sink.as_mut() {
            Some(sink) => sink(row),
            None => {
                self.own.extend_from_slice(row);
                self.own.len() < PIECE || self.pipe.give(0, &mut self.own, false)
            }
        }
    }
}

pub fn run(st: &Store, q: &Query) -> Result<Answer, String> {
    if let Some(a) = fast(st, q)? {
        return Ok(a);
    }
    let nv = q.vars.len();
    let select = q.select.clone();
    let counting = select.as_ref().is_some_and(|s| s.iter().any(|x| matches!(x, Select::Count(..))));
    // how many rows are needed at all: one for ASK; LIMIT (with OFFSET) when nothing reorders or merges the rows
    let need = if q.ask {
        Some(1)
    } else if q.order.is_empty() && !q.distinct && !counting && q.group_by.is_empty() {
        q.limit.map(|l| l.saturating_add(q.offset))
    } else {
        None
    };
    let cols: Vec<usize> = match &select {
        None => (0..nv).collect(),
        Some(items) => items.iter().map(|x| match x { Select::Var(v) => *v, Select::Count(_, _, a) => *a }).collect(),
    };
    // Patterns and FILTERs only, with nothing to sort or count: each row is projected (and, for DISTINCT, looked up
    // in the set of rows seen) as it is found, so only the answer is held in memory. In such a query a variable is
    // always bound from the same place of the same pattern, so equal terms have equal IDs.
    if !q.ask && q.order.is_empty() && !counting && q.group_by.is_empty() {
        let enough = q.limit.map(|l| l.saturating_add(q.offset)).unwrap_or(usize::MAX);
        let width = cols.len();
        let mut values: Vec<Val> = Vec::new();
        let mut rows = 0usize;
        let mut seen: HashSet<Vec<Val>, Quick> = HashSet::default();
        // A DISTINCT row of up to four columns is kept as its IDs alone, in one fixed piece: no memory is taken for
        // each row. The role of a column is the same in every row here (see above), so it is noted once.
        let small = q.distinct && (1..=4).contains(&width);
        let mut seen_small: HashSet<[u64; 4], Quick> = HashSet::default();
        let mut roles = [u8::MAX; 4];
        const UNBOUND: u64 = u64::MAX;
        let mut sink = |r: &[Val]| {
            if small {
                let mut key = [0u64; 4];
                for (i, c) in cols.iter().enumerate() {
                    key[i] = match r[*c] {
                        Val::T(role, id) => {
                            roles[i] = role;
                            id
                        }
                        _ => UNBOUND,
                    };
                }
                seen_small.insert(key);
                !(seen_small.len() & 0xfff == 0 && holding_bytes(seen_small.len() as u64 * 40)) && seen_small.len() < enough
            } else if q.distinct {
                // a DISTINCT answer is held once, in the set (about twice a row's size there)
                seen.insert(cols.iter().map(|c| r[*c]).collect());
                !(seen.len() & 0xfff == 0 && holding(2 * seen.len(), width)) && seen.len() < enough
            } else {
                values.extend(cols.iter().map(|c| r[*c]));
                rows += 1;
                !(rows & 0xfff == 0 && holding_bytes(values.len() as u64 * 16)) && rows < enough
            }
        };
        if enough > 0 && stream_bgp(st, &q.pattern, nv, q.limit.is_some(), &mut sink, None) {
            if small {
                rows = seen_small.len();
                values.reserve_exact(rows * width);
                for key in seen_small {
                    values.extend((0..width).map(|i| if key[i] == UNBOUND { Val::None } else { Val::T(roles[i], key[i]) }));
                }
            } else if q.distinct {
                rows = seen.len();
                values.reserve_exact(rows * width);
                for r in seen {
                    values.extend(r);
                }
            }
            // OFFSET and LIMIT
            let skip = q.offset.min(rows);
            values.drain(..skip * width);
            rows = (rows - skip).min(q.limit.unwrap_or(usize::MAX));
            values.truncate(rows * width);
            return Ok(Answer::Flat { vars: cols.iter().map(|c| q.vars[*c].clone()).collect(), width, rows, values });
        }
    }
    // One COUNT over patterns and FILTERs, without GROUP BY: the rows are counted as they are found, none is kept.
    if let (false, true, None, 0, Some([Select::Count(arg, false, alias)])) =
        (q.ask, q.group_by.is_empty(), q.limit, q.offset, select.as_deref())
    {
        let mut n = 0i64;
        let mut sink = |r: &[Val]| {
            if arg.is_none_or(|a| r[a] != Val::None) {
                n += 1; // COUNT(?x) skips rows where ?x is unbound
            }
            true
        };
        // with helper threads, each counts its own rows; those counts come back in `helped`
        let helped = AtomicI64::new(0);
        if stream_bgp(st, &q.pattern, nv, false, &mut sink, Some(Tally { arg: *arg, into: Some(&helped) })) {
            let n = n + helped.load(AtomicOrdering::Relaxed);
            return Ok(Answer::Rows { vars: vec![q.vars[*alias].clone()], rows: vec![vec![Val::I(n)]] });
        }
    }
    // COUNT with GROUP BY over patterns and FILTERs: each group is counted as its rows come, no row is kept
    let counted = if !q.ask && (counting || !q.group_by.is_empty()) { count_groups(st, q, nv) } else { None };
    let rows = match counted {
        Some(rows) => rows,
        None => {
            let mut rows = group(st, &q.pattern, Rows::unit(nv), nv, need)?;
            if q.ask {
                return Ok(Answer::Ask(!rows.is_empty()));
            }
            if counting || !q.group_by.is_empty() {
                rows = aggregate(st, &rows, q, nv);
            }
            rows
        }
    };
    let mut take: Vec<usize> = (0..rows.len()).collect();
    if !q.order.is_empty() {
        // the keys of many rows are worked out by several cores
        let keys: Vec<Vec<Ev>> = in_parts(rows.len(), spread(), &|range| -> Vec<Vec<Ev>> {
            range.map(|i| q.order.iter().map(|(e, _)| eval(st, e, rows.row(i))).collect()).collect()
        }).into_iter().flatten().collect();
        if keys.len() != rows.len() {
            return Err(stopped().unwrap_or_default()); // stopped on the way: pieces are missing
        }
        // equal keys keep the order the rows came in
        let cmp = |a: &usize, b: &usize| {
            for (k, (_, desc)) in q.order.iter().enumerate() {
                let o = order(&keys[*a][k], &keys[*b][k]);
                let o = if *desc { o.reverse() } else { o };
                if o != Ordering::Equal {
                    return o;
                }
            }
            a.cmp(b)
        };
        // with LIMIT and no DISTINCT only the first rows are needed: they are picked out, then put in order
        let first = q.limit.map(|l| l.saturating_add(q.offset)).filter(|n| !q.distinct && *n < take.len());
        if let Some(n) = first {
            if n == 0 {
                take.clear();
            } else {
                take.select_nth_unstable_by(n - 1, cmp);
                take.truncate(n);
            }
        }
        take.sort_unstable_by(cmp);
    }
    // the asked columns of the rows, in the asked order, as one run of values
    let width = cols.len();
    let mut values: Vec<Val> = Vec::with_capacity(take.len() * width);
    for i in &take {
        let r = rows.row(*i);
        values.extend(cols.iter().map(|c| r[*c]));
    }
    let mut count = take.len();
    drop(rows);
    if q.distinct && width > 0 {
        // Inside one role a term has one ID, so rows whose columns each hold one role are compared by ID. A column
        // that mixes roles (a UNION can do that) is compared by the terms' text.
        let one_role = (0..width).all(|c| {
            let mut role = None;
            values.chunks_exact(width).all(|r| match r[c] {
                Val::T(x, _) => *role.get_or_insert(x) == x,
                Val::None => true,
                Val::I(_) | Val::X(_) => role.is_none() && { role = Some(u8::MAX); true } || role == Some(u8::MAX),
            })
        });
        let mut kept: Vec<Val> = Vec::new();
        if one_role {
            let mut seen: HashSet<&[Val], Quick> = HashSet::default();
            for r in values.chunks_exact(width) {
                if seen.insert(r) {
                    kept.extend_from_slice(r);
                }
            }
        } else {
            let mut seen = HashSet::new();
            for r in values.chunks_exact(width) {
                if seen.insert(r.iter().map(|v| canonical(st, *v)).collect::<Vec<_>>()) {
                    kept.extend_from_slice(r);
                }
            }
        }
        count = kept.len() / width;
        values = kept;
    } else if q.distinct {
        count = count.min(1);
    }
    // OFFSET and LIMIT
    let skip = q.offset.min(count);
    values.drain(..skip * width);
    count = (count - skip).min(q.limit.unwrap_or(usize::MAX));
    values.truncate(count * width);
    Ok(Answer::Flat { vars: cols.iter().map(|c| q.vars[*c].clone()).collect(), width, rows: count, values })
}

/// A key that is equal for the same term in different roles (the term's text), for DISTINCT and GROUP BY.
fn canonical(st: &Store, v: Val) -> String {
    match v {
        Val::None => String::new(),
        Val::I(n) => format!("#{n}"),
        Val::X(n) => format!("x{n}"),
        Val::T(role, id) => st.text(role as usize, id),
    }
}

// ---------------------------------------------------------------- fast routes

fn fast(st: &Store, q: &Query) -> Result<Option<Answer>, String> {
    // OFFSET is handled only where the rows come in the asked order (the ORDER BY route at the end)
    if q.ask || (q.offset > 0 && q.order.is_empty()) {
        return Ok(None);
    }
    let (triple, filter) = match q.pattern.as_slice() {
        [Element::Triple(t)] => (t.clone(), None),
        [Element::Triple(t), Element::Filter(f)] => (t.clone(), Some(f.clone())),
        _ => return Ok(None),
    };
    let var = |t: &PTerm| match t { PTerm::Var(v) => Some(*v), _ => None };
    let (s, p, o) = (var(&triple[0]), var(&triple[1]), var(&triple[2]));
    let pid = match &triple[1] {
        PTerm::Term(t) => match st.lookup(PREDICATE, t) {
            Some(id) => Some(id),
            None => return Ok(None), // an unknown predicate: the general way gives the empty answer
        },
        _ => None,
    };
    let names = |cols: &[usize]| cols.iter().map(|c| q.vars[*c].clone()).collect::<Vec<_>>();
    let all_vars = s.is_some() && p.is_some() && o.is_some() && s != p && p != o && s != o;
    let sel = q.select.clone().unwrap_or_default();
    // COUNT over every quad
    if all_vars && filter.is_none() && q.order.is_empty() {
        if let (true, [Select::Count(arg, distinct, alias)]) = (q.group_by.is_empty(), sel.as_slice()) {
            let n = match (arg, distinct) {
                (_, false) => st.triples as i64,
                (Some(v), true) if Some(*v) == s => st.count(SUBJECT) as i64,
                (Some(v), true) if Some(*v) == p => st.count(PREDICATE) as i64,
                (Some(v), true) if Some(*v) == o => st.count(OBJECT) as i64,
                _ => return Ok(None),
            };
            return Ok(Some(Answer::Rows { vars: names(&[*alias]), rows: vec![vec![Val::I(n)]] }));
        }
        // GROUP BY ?p with COUNT(*): the predicate Lists
        if let ([Select::Var(g), Select::Count(arg, false, alias)], [gb]) = (sel.as_slice(), q.group_by.as_slice()) {
            if *g == *gb && Some(*g) == p && arg.is_none_or(|a| Some(a) == s || Some(a) == o) {
                let rows = st.predicate_counts().into_iter()
                    .map(|(id, n)| vec![Val::T(PREDICATE as u8, id), Val::I(n as i64)]).collect();
                return Ok(Some(Answer::Rows { vars: names(&[*g, *alias]), rows }));
            }
        }
    }
    let (Some(pid), Some(s), Some(o)) = (pid, s, o) else { return Ok(None) };
    if s == o {
        return Ok(None);
    }
    if filter.is_none() && q.order.is_empty() {
        // COUNT(?s) GROUP BY ?o under one predicate
        if let ([Select::Var(g), Select::Count(arg, false, alias)], [gb]) = (sel.as_slice(), q.group_by.as_slice()) {
            if *g == o && *gb == o && arg.is_none_or(|a| a == s) {
                let rows = st.group_by_object(pid).into_iter()
                    .map(|(ov, n)| vec![Val::T(OBJECT as u8, ov), Val::I(n as i64)]).collect();
                return Ok(Some(Answer::Rows { vars: names(&[o, *alias]), rows }));
            }
        }
        // DISTINCT ?o under one predicate
        if q.distinct && q.group_by.is_empty() && matches!(sel.as_slice(), [Select::Var(v)] if *v == o) {
            let rows = st.group_by_object(pid).into_iter().map(|(ov, _)| vec![Val::T(OBJECT as u8, ov)])
                .take(q.limit.unwrap_or(usize::MAX)).collect();
            return Ok(Some(Answer::Rows { vars: names(&[o]), rows }));
        }
    }
    // the plain columns asked for must be among ?s and ?o
    let cols: Vec<usize> = match &q.select {
        None => vec![s, o],
        Some(items) => {
            let mut c = Vec::new();
            for x in items {
                match x {
                    Select::Var(v) if *v == s || *v == o => c.push(*v),
                    _ => return Ok(None),
                }
            }
            c
        }
    };
    if q.distinct || !q.group_by.is_empty() {
        return Ok(None);
    }
    let pick = |pairs: Vec<(u64, u64)>| -> Vec<Vec<Val>> {
        pairs.into_iter().map(|(sv, ov)| cols.iter()
            .map(|c| if *c == s { Val::T(SUBJECT as u8, sv) } else { Val::T(OBJECT as u8, ov) }).collect()).collect()
    };
    // a number FILTER on the object
    if let Some(Expr::Cmp(a, op, b)) = &filter {
        if !q.order.is_empty() {
            return Ok(None);
        }
        let (opname, x) = match (a.as_ref(), b.as_ref()) {
            (Expr::Var(v), n) if *v == o && n.number().is_some() => (op_name(*op, false), n.number().unwrap()),
            (n, Expr::Var(v)) if *v == o && n.number().is_some() => (op_name(*op, true), n.number().unwrap()),
            _ => return Ok(None),
        };
        let Some(opname) = opname else { return Ok(None) };
        let mut rows = pick(st.filter_number(pid, opname, x));
        rows.truncate(q.limit.unwrap_or(usize::MAX));
        return Ok(Some(Answer::Rows { vars: names(&cols), rows }));
    }
    // any other FILTER that reads only ?o: tested once for each distinct object of the predicate, not once per row
    if let Some(f) = &filter {
        let mut used = Vec::new();
        expr_vars(f, &mut used);
        if !q.order.is_empty() || used.iter().any(|v| *v != o) {
            return Ok(None);
        }
        let mut row = vec![Val::None; q.vars.len()];
        let mut pairs = Vec::new();
        // a text filter: the text index gives the few literals that can match, when they are fewer than the values
        if let Some(cands) = needle(f, o).and_then(|piece| st.text_candidates(&piece)) {
            if cands.len() < st.distinct_objects(pid) {
                for ov in cands {
                    let subjects = st.subjects_with(pid, ov);
                    if subjects.is_empty() {
                        continue;
                    }
                    row[o] = Val::T(OBJECT as u8, ov);
                    if matches!(ebv(&eval(st, f, &row)), Some(true)) {
                        pairs.extend(subjects.into_iter().map(|sv| (sv, ov)));
                    }
                }
                let mut rows = pick(pairs);
                rows.truncate(q.limit.unwrap_or(usize::MAX));
                return Ok(Some(Answer::Rows { vars: names(&cols), rows }));
            }
        }
        st.object_groups_with(pid, &mut |ov, subjects| {
            row[o] = Val::T(OBJECT as u8, ov);
            if matches!(ebv(&eval(st, f, &row)), Some(true)) {
                pairs.extend(subjects.into_iter().map(|sv| (sv, ov)));
            }
        });
        let mut rows = pick(pairs);
        rows.truncate(q.limit.unwrap_or(usize::MAX));
        return Ok(Some(Answer::Rows { vars: names(&cols), rows }));
    }
    // ORDER BY ?o [?s] under one predicate: table 3 is already in that order
    let desc = match q.order.as_slice() {
        [(Expr::Var(v), d)] if *v == o => *d,
        [(Expr::Var(v), d), (Expr::Var(w), false)] if *v == o && *w == s => *d,
        _ => return Ok(None),
    };
    let Some(found) = st.order_by_object(pid, desc, q.limit.map(|l| l.saturating_add(q.offset)).unwrap_or(usize::MAX)) else {
        return Ok(None); // table 3's order is not ORDER BY's order for this predicate: sorted in the general way
    };
    let mut rows = pick(found);
    rows.drain(..q.offset.min(rows.len()));
    Ok(Some(Answer::Rows { vars: names(&cols), rows }))
}

/// A piece of text that every value passing the filter must contain, for the text index: the text of CONTAINS,
/// STRSTARTS or STRENDS on the variable, or the longest plain stretch of a REGEX pattern on it. None when the filter
/// does not need one (then every value is tested).
fn needle(e: &Expr, v: usize) -> Option<String> {
    match e {
        Expr::Call(f, args) if args.len() >= 2 && matches!(args[0], Expr::Var(x) if x == v) => {
            let Expr::Term(Term::Literal { value, .. }) = &args[1] else { return None };
            match f.as_str() {
                "CONTAINS" | "STRSTARTS" | "STRENDS" => Some(value.clone()),
                // only without flags, or with "i" alone (the text index folds case): x, q, s and m change what the
                // pattern's characters mean
                "REGEX" => match args.get(2) {
                    None => plain_run(value),
                    Some(Expr::Term(Term::Literal { value: flags, .. })) if flags.is_empty() || flags == "i" => plain_run(value),
                    Some(_) => None,
                },
                _ => None,
            }
        }
        Expr::And(a, b) => match (needle(a, v), needle(b, v)) {
            (Some(x), Some(y)) => Some(if x.chars().count() >= y.chars().count() { x } else { y }),
            (x, y) => x.or(y),
        },
        _ => None,
    }
}

/// The longest stretch of plain characters a regular expression needs; None when it has alternatives or groups.
fn plain_run(pat: &str) -> Option<String> {
    let c: Vec<char> = pat.chars().collect();
    let (mut best, mut run) = (String::new(), String::new());
    let mut i = 0;
    let end = |run: &mut String, best: &mut String| {
        if run.chars().count() > best.chars().count() {
            *best = run.clone();
        }
        run.clear();
    };
    while i < c.len() {
        let ch = c[i];
        if matches!(ch, '|' | '(' | ')' | '[' | ']' | '{' | '}') {
            return None;
        }
        let (lit, next) = match ch {
            '\\' if i + 1 < c.len() && !c[i + 1].is_alphanumeric() => (Some(c[i + 1]), i + 2),
            '\\' => (None, i + 2),
            '.' | '^' | '$' => (None, i + 1),
            _ => (Some(ch), i + 1),
        };
        match (lit, c.get(next)) {
            (Some(_), Some('*' | '?')) => {
                end(&mut run, &mut best);
                i = next + 1;
            }
            (Some(l), Some('+')) => {
                run.push(l);
                end(&mut run, &mut best);
                i = next + 1;
            }
            (Some(l), _) => {
                run.push(l);
                i = next;
            }
            (None, _) => {
                end(&mut run, &mut best);
                i = next;
            }
        }
    }
    end(&mut run, &mut best);
    if best.is_empty() { None } else { Some(best) }
}

fn expr_vars(e: &Expr, out: &mut Vec<usize>) {
    match e {
        Expr::Var(v) => out.push(*v),
        Expr::Cmp(a, _, b) | Expr::And(a, b) | Expr::Or(a, b) => {
            expr_vars(a, out);
            expr_vars(b, out);
        }
        Expr::Arith(_, a, b) => {
            expr_vars(a, out);
            expr_vars(b, out);
        }
        Expr::Not(a) | Expr::Neg(a) | Expr::Plus(a) => expr_vars(a, out),
        Expr::In(a, list, _) => {
            expr_vars(a, out);
            list.iter().for_each(|x| expr_vars(x, out));
        }
        Expr::Call(_, args) | Expr::Func(_, args) => args.iter().for_each(|a| expr_vars(a, out)),
        Expr::Term(_) | Expr::Exists(..) | Expr::Agg(_) => {}
    }
}

/// The operator for filter_number, with the sides swapped when the number is on the left.
fn op_name(op: Op, swapped: bool) -> Option<&'static str> {
    Some(match (op, swapped) {
        (Op::Gt, false) | (Op::Lt, true) => ">",
        (Op::Ge, false) | (Op::Le, true) => ">=",
        (Op::Lt, false) | (Op::Gt, true) => "<",
        (Op::Le, false) | (Op::Ge, true) => "<=",
        (Op::Eq, _) => "=",
        (Op::Ne, _) => return None,
    })
}

// ---------------------------------------------------------------- groups and patterns

/// What a group needs before its elements are evaluated.
struct Setup<'a> {
    /// the group's FILTERs, split at && (FILTER(a && b) keeps a row exactly when FILTER(a) and FILTER(b) both do)
    filters: Vec<&'a Expr>,
    /// the variables each FILTER reads
    fvars: Vec<Vec<usize>>,
    /// pairs of variables a FILTER requires to be equal: used to join parts that share no variable
    eq: Vec<(usize, usize)>,
    /// variables a FILTER fixes to an IRI, for the triple patterns of this group
    fixed: Vec<(usize, &'a Term)>,
    /// FILTERs that hold already: ?v = <iri> where every row got ?v bound to that IRI here
    done: Vec<bool>,
}

/// Reads the FILTERs of a group. FILTER(?v = <iri>) on a variable of one of the group's triple patterns: the patterns
/// are matched with the IRI in that place, as if it were written there, and the variable is bound to it in `rows`.
/// (Only IRIs: "=" on literals compares values, not terms.) None when such an IRI is never in that place, so the
/// group has no rows.
fn setup<'a>(st: &Store, g: &'a Group, rows: &mut Rows) -> Option<Setup<'a>> {
    let mut filters: Vec<&Expr> = Vec::new();
    for e in g {
        if let Element::Filter(f) = e {
            conjuncts(f, &mut filters);
        }
    }
    let fvars: Vec<Vec<usize>> = filters.iter().map(|f| {
        let mut v = Vec::new();
        expr_vars(f, &mut v);
        v
    }).collect();
    let mut eq = Vec::new();
    let mut found = Vec::new();
    for f in &filters {
        eq_pairs(f, &mut eq);
        fixed_iris(f, &mut found);
    }
    let mut fixed = Vec::new();
    let mut done = vec![false; filters.len()];
    for (v, term) in found {
        let pos = g.iter().find_map(|e| match e {
            Element::Triple(t) => t.iter().position(|x| matches!(x, PTerm::Var(w) if *w == v)),
            _ => None,
        });
        let Some(pos) = pos else { continue };
        let id = st.lookup(POS_ROLE[pos], term)?;
        let mut all = true;
        for r in rows.rows_mut() {
            if r[v] == Val::None {
                r[v] = Val::T(POS_ROLE[pos] as u8, id);
            } else {
                all = false;
            }
        }
        if all {
            // the conjunct that is exactly this equality holds for every row now
            for (k, f) in filters.iter().enumerate() {
                let mut one = Vec::new();
                fixed_iris(f, &mut one);
                if !matches!(f, Expr::And(..)) && one.len() == 1 && one[0].0 == v && one[0].1 == term {
                    done[k] = true;
                }
            }
        }
        fixed.push((v, term));
    }
    Some(Setup { filters, fvars, eq, fixed, done })
}

/// A triple pattern with the variables a FILTER fixes replaced by their IRIs.
fn with_fixed(t: &[PTerm; 3], fixed: &[(usize, &Term)]) -> [PTerm; 3] {
    let mut out = t.clone();
    for x in out.iter_mut() {
        if let PTerm::Var(v) = x {
            if let Some((_, term)) = fixed.iter().find(|(w, _)| w == v) {
                *x = PTerm::Term((*term).clone());
            }
        }
    }
    out
}

/// A group made only of triple patterns and FILTERs, evaluated one row at a time: each complete row that passes every
/// FILTER is handed to `sink`, which returns false to stop. Nothing is kept in between, so an answer with very many
/// rows needs memory only for what the sink keeps. `few`: only some rows are wanted (LIMIT). Returns false when the
/// group is not of this kind (nothing is done).
fn stream_bgp(st: &Store, g: &Group, nv: usize, few: bool, sink: &mut (dyn FnMut(&[Val]) -> bool + Send), tally: Option<Tally>) -> bool {
    if !g.iter().all(|e| matches!(e, Element::Triple(_) | Element::Filter(_))) {
        return false;
    }
    let mut rows = Rows::unit(nv);
    let Some(su) = setup(st, g, &mut rows) else { return true };
    if !su.eq.is_empty() && !few {
        return false; // every row is wanted: parts linked by an equality FILTER are hash joined (join_parts)
    }
    let bgp: Vec<[PTerm; 3]> = g.iter().filter_map(|e| match e {
        Element::Triple(t) => Some(with_fixed(t, &su.fixed)),
        _ => None,
    }).collect();
    let mut done = su.done;
    join(st, &bgp, rows, &su.filters, &su.fvars, &mut done, None, Some(sink), &su.eq, tally);
    true
}

fn group(st: &Store, g: &Group, input: Rows, nv: usize, need: Option<usize>) -> Result<Rows, String> {
    let mut rows = input;
    let mut bgp: Vec<[PTerm; 3]> = Vec::new();
    // A FILTER holds for its whole group, wherever it is written. Each one is tested as soon as the variables it reads
    // are bound (a bound value never changes), and at the end of the group at the latest.
    let Some(Setup { filters, fvars, eq, fixed, done }) = setup(st, g, &mut rows) else { return Ok(Rows::new(nv)) };
    let mut done = done;
    let last = g.iter().rposition(|e| !matches!(e, Element::Filter(_)));
    for (i, el) in g.iter().enumerate() {
        match el {
            Element::Triple(t) => {
                bgp.push(with_fixed(t, &fixed));
                continue;
            }
            Element::Filter(_) => continue,
            _ => {}
        }
        if !bgp.is_empty() {
            rows = join_parts(st, &bgp, rows, &eq, &filters, &fvars, &mut done, None);
            bgp.clear();
        }
        // the rows this element must give: known only when it is the last one and no FILTER is still waiting
        let inner_need = if Some(i) == last && done.iter().all(|d| *d) { need } else { None };
        match el {
            Element::Triple(_) | Element::Filter(_) => {}
            Element::Path(s, p, o, plus) => rows = path(st, s, p, o, *plus, rows),
            Element::Optional(inner) => rows = optional(st, inner, rows, nv)?,
            Element::Union(branches) => {
                let mut out = Rows::new(nv);
                for b in branches {
                    if inner_need.is_some_and(|n| out.len() >= n) {
                        break;
                    }
                    out.extend(&group(st, b, rows.clone(), nv, inner_need.map(|n| n - out.len()))?);
                    if holding(out.len(), nv) {
                        return Ok(Rows::new(nv));
                    }
                }
                rows = out;
            }
            Element::Group(inner) => rows = group(st, inner, rows, nv, inner_need)?,
        }
        apply_ready(st, &filters, &fvars, &mut done, &mut rows);
    }
    if !bgp.is_empty() {
        rows = join_parts(st, &bgp, rows, &eq, &filters, &fvars, &mut done, need);
    }
    let waiting: Vec<&Expr> = filters.iter().zip(&done).filter(|(_, d)| !**d).map(|(f, _)| *f).collect();
    if !waiting.is_empty() {
        rows.retain(|r| waiting.iter().all(|f| matches!(ebv(&eval(st, f, r)), Some(true))));
    }
    Ok(rows)
}

/// The parts of an expression joined by && at its top.
fn conjuncts<'a>(e: &'a Expr, out: &mut Vec<&'a Expr>) {
    match e {
        Expr::And(a, b) => {
            conjuncts(a, out);
            conjuncts(b, out);
        }
        _ => out.push(e),
    }
}

/// Tests each waiting FILTER on the rows that have all its variables bound, and marks it done when every row had.
fn apply_ready(st: &Store, filters: &[&Expr], fvars: &[Vec<usize>], done: &mut [bool], rows: &mut Rows) {
    for (k, f) in filters.iter().enumerate() {
        if done[k] || rows.is_empty() {
            continue;
        }
        let mut all = true;
        rows.retain(|r| {
            if fvars[k].iter().all(|v| r[*v] != Val::None) {
                matches!(ebv(&eval(st, f, r)), Some(true))
            } else {
                all = false;
                true
            }
        });
        done[k] = all;
    }
}

/// Variables a FILTER requires to equal an IRI (?v = <iri>, also inside &&).
fn fixed_iris<'a>(e: &'a Expr, out: &mut Vec<(usize, &'a Term)>) {
    match e {
        Expr::Cmp(a, Op::Eq, b) => match (a.as_ref(), b.as_ref()) {
            (Expr::Var(v), Expr::Term(t)) | (Expr::Term(t), Expr::Var(v)) if matches!(t, Term::Iri(_)) => out.push((*v, t)),
            _ => {}
        },
        Expr::And(a, b) => {
            fixed_iris(a, out);
            fixed_iris(b, out);
        }
        _ => {}
    }
}

/// Pairs of variables a FILTER requires to be equal (?a = ?b, also inside &&).
fn eq_pairs(e: &Expr, out: &mut Vec<(usize, usize)>) {
    match e {
        Expr::Cmp(a, Op::Eq, b) => {
            if let (Expr::Var(x), Expr::Var(y)) = (a.as_ref(), b.as_ref()) {
                out.push((*x, *y));
            }
        }
        Expr::And(a, b) => {
            eq_pairs(a, out);
            eq_pairs(b, out);
        }
        _ => {}
    }
}

/// A key equal for two values that "=" may find equal (the FILTER is still checked afterwards): numbers by value,
/// strings by text and language, other literals by text, IRIs and blank nodes by name. None for an error or unbound.
fn eq_key(st: &Store, v: Val) -> Option<String> {
    expr::eq_key(&expr::value(st, v))
}

fn pattern_vars(t: &[PTerm; 3]) -> Vec<usize> {
    t.iter().filter_map(|x| match x { PTerm::Var(v) => Some(*v), _ => None }).collect()
}

/// A basic graph pattern whose patterns fall into parts that share no variable is evaluated part by part, and the
/// parts are joined by hashing the values that an equality FILTER compares; without such a FILTER, as a product.
#[allow(clippy::too_many_arguments)]
fn join_parts(st: &Store, bgp: &[[PTerm; 3]], input: Rows, eq: &[(usize, usize)], filters: &[&Expr],
              fvars: &[Vec<usize>], done: &mut [bool], limit: Option<usize>) -> Rows {
    if limit.is_some() {
        // only some rows are wanted: followed one at a time, with the equalities used as lookups, the work can stop early
        return join(st, bgp, input, filters, fvars, done, limit, None, eq, None);
    }
    if input.len() != 1 || eq.is_empty() || bgp.len() < 2 {
        return join(st, bgp, input, filters, fvars, done, limit, None, &[], None);
    }
    // parts: patterns linked by shared variables (union-find over pattern indexes)
    let mut part: Vec<usize> = (0..bgp.len()).collect();
    fn root(p: &mut Vec<usize>, i: usize) -> usize {
        let mut i = i;
        while p[i] != i {
            p[i] = p[p[i]];
            i = p[i];
        }
        i
    }
    for i in 0..bgp.len() {
        for j in i + 1..bgp.len() {
            let (a, b) = (pattern_vars(&bgp[i]), pattern_vars(&bgp[j]));
            if a.iter().any(|v| b.contains(v) && input.row(0)[*v] == Val::None) {
                let (ri, rj) = (root(&mut part, i), root(&mut part, j));
                part[ri] = rj;
            }
        }
    }
    let mut groups: Vec<Vec<usize>> = Vec::new();
    let mut seen: HashMap<usize, usize> = HashMap::new();
    for i in 0..bgp.len() {
        let r = root(&mut part, i);
        let k = *seen.entry(r).or_insert_with(|| {
            groups.push(Vec::new());
            groups.len() - 1
        });
        groups[k].push(i);
    }
    if groups.len() < 2 {
        return join(st, bgp, input, filters, fvars, done, limit, None, &[], None);
    }
    let mut parts: Vec<(Vec<usize>, Rows)> = groups.iter().map(|g| {
        let pats: Vec<[PTerm; 3]> = g.iter().map(|i| bgp[*i].clone()).collect();
        let vars: Vec<usize> = pats.iter().flat_map(pattern_vars).collect();
        // FILTERs that read only this part are tested inside it; the group tests every FILTER again at its end
        let mut scratch = vec![false; filters.len()];
        (vars, join(st, &pats, input.clone(), filters, fvars, &mut scratch, None, None, &[], None))
    }).collect();
    let (mut vars, mut acc) = parts.remove(0);
    while !parts.is_empty() {
        // the next part: one linked to what is joined so far by an equality, else the first
        let k = parts.iter().position(|(pv, _)| eq.iter().any(|(a, b)|
            (vars.contains(a) && pv.contains(b)) || (vars.contains(b) && pv.contains(a)))).unwrap_or(0);
        let (pv, prow) = parts.remove(k);
        let pairs: Vec<(usize, usize)> = eq.iter().filter_map(|(a, b)| {
            if vars.contains(a) && pv.contains(b) { Some((*a, *b)) }
            else if vars.contains(b) && pv.contains(a) { Some((*b, *a)) } else { None }
        }).collect();
        acc = hash_join(st, &acc, &prow, &pairs, None, false);
        vars.extend(pv);
    }
    acc
}

/// Rows of `left` merged with the compatible rows of `right` whose values for each pair (left variable, right
/// variable) match. A pair whose values are all in one role on both sides is matched by ID when it is the same
/// variable, or when all its terms are equal only to themselves; any other pair by eq_key, the key of the values "="
/// may find equal. `cond`: FILTERs every merged row must pass. `optional`: a left row with no match is kept alone
/// (OPTIONAL). Variables bound on both sides must hold the same term.
///
/// The rows of `right` with one key are a chain through `next` (no list is made for each key), and when every pair is
/// matched by ID and there are at most two pairs, the key is those IDs themselves (nothing is allocated for a key).
fn hash_join(st: &Store, left: &Rows, right: &Rows, pairs: &[(usize, usize)], cond: Option<&[&Expr]>, optional: bool) -> Rows {
    #[derive(PartialEq, Eq, Hash)]
    enum K {
        Id(u64),
        Text(String),
    }
    // the one role a variable's terms are in, over all rows; None when they are in several or are counts
    let role_of = |rows: &Rows, v: usize| -> Option<u8> {
        let mut role = None;
        for r in rows.iter() {
            match r[v] {
                Val::T(x, _) => {
                    if *role.get_or_insert(x) != x {
                        return None;
                    }
                }
                Val::I(_) | Val::X(_) => return None,
                Val::None => {}
            }
        }
        role
    };
    // every term of the variable is one that "=" finds equal only to itself (IRI, blank node, string)
    let plain = |rows: &Rows, v: usize| rows.iter().all(|r| match r[v] {
        Val::T(_, id) => st.equal_only_to_itself(id),
        _ => true,
    });
    // By ID: the same variable on both sides (the same term is wanted), or two variables a FILTER sets equal whose
    // terms are all equal only to themselves; in both cases with one role on both sides.
    let by_id: Vec<bool> = pairs.iter().map(|(a, b)| {
        matches!((role_of(left, *a), role_of(right, *b)), (Some(x), Some(y)) if x == y)
            && (a == b || (plain(left, *a) && plain(right, *b)))
    }).collect();
    let small = !pairs.is_empty() && pairs.len() <= 2 && by_id.iter().all(|b| *b);
    let small_key = |r: &[Val], side: usize| -> Option<[u64; 2]> {
        let mut key = [0u64; 2];
        for (i, (a, b)) in pairs.iter().enumerate() {
            match r[if side == 0 { *a } else { *b }] {
                Val::T(_, x) => key[i] = x,
                _ => return None, // unbound: matches nothing
            }
        }
        Some(key)
    };
    let key_of = |r: &[Val], side: usize| -> Option<Vec<K>> {
        pairs.iter().zip(&by_id).map(|((a, b), id)| {
            let v = r[if side == 0 { *a } else { *b }];
            match (v, *id) {
                (Val::T(_, x), true) => Some(K::Id(x)),
                _ => eq_key(st, v).map(K::Text),
            }
        }).collect()
    };
    let same = |a: Val, b: Val| match (a, b) {
        (Val::T(r1, i1), Val::T(r2, i2)) if r1 == r2 => i1 == i2,
        _ => canonical(st, a) == canonical(st, b),
    };
    // head[key]: the first row of `right` with that key, plus one; next[i]: the following one, plus one (0: none).
    // Built from the last row to the first, so a chain gives the rows in their order.
    let mut next = vec![0u32; right.len()];
    let mut heads_small: HashMap<[u64; 2], u32, Quick> = HashMap::default();
    let mut heads: HashMap<Vec<K>, u32, Quick> = HashMap::default();
    if !pairs.is_empty() {
        for i in (0..right.len()).rev() {
            if i & 0xfff == 0 && halted() {
                return Rows::new(left.width);
            }
            let head = if small {
                small_key(right.row(i), 1).map(|k| heads_small.entry(k).or_insert(0))
            } else {
                key_of(right.row(i), 1).map(|k| heads.entry(k).or_insert(0))
            };
            if let Some(head) = head {
                next[i] = *head;
                *head = i as u32 + 1;
            }
        }
    }
    // The table is only read from here on, so with many rows on the left, pieces of them are looked up by several
    // cores; the pieces are put together in order.
    let all = AtomicUsize::new(0);
    let probe = |range: Range<usize>, out: &mut dyn FnMut(&[Val])| {
    let mut held = Held::new(&all);
    let mut m: Vec<Val> = Vec::with_capacity(left.width);
    for li in range {
        let l = left.row(li);
        if halted() {
            return;
        }
        let mut matched = false;
        // the rows of `right` to try: every one without pairs, else the chain of the key
        let (mut at, every) = if pairs.is_empty() {
            (if right.is_empty() { 0 } else { 1 }, true)
        } else if small {
            (small_key(l, 0).and_then(|k| heads_small.get(&k).copied()).unwrap_or(0), false)
        } else {
            (key_of(l, 0).and_then(|k| heads.get(&k).copied()).unwrap_or(0), false)
        };
        while at != 0 {
            let i = at as usize - 1;
            at = if every { if i + 1 < right.len() { at + 1 } else { 0 } } else { next[i] };
            let r = right.row(i);
            m.clear();
            m.extend_from_slice(l);
            let mut fits = true;
            for (v, x) in r.iter().enumerate() {
                match (m[v], *x) {
                    (_, Val::None) => {}
                    (Val::None, y) => m[v] = y,
                    (a, b) if same(a, b) => {}
                    _ => {
                        fits = false;
                        break;
                    }
                }
            }
            if !fits {
                continue;
            }
            if let Some(fs) = cond {
                if !fs.iter().all(|f| matches!(ebv(&eval(st, f, &m)), Some(true))) {
                    continue;
                }
            }
            matched = true;
            out(&m);
            held.more(left.width);
        }
        if optional && !matched {
            out(l);
            held.more(left.width);
        }
    }
    };
    let out = if left.len() >= spread() && threads() > 1 && !HELPER.get() {
        let parts = in_parts(left.len(), spread(), &|range| {
            let mut c = Chunks::new(left.width);
            probe(range, &mut |r| c.push(r));
            c
        });
        if STOP.get() {
            return Rows::new(left.width);
        }
        gather(parts, left.width)
    } else {
        let mut out = Rows::new(left.width);
        probe(0..left.len(), &mut |r| out.push(r));
        out
    };
    if STOP.get() {
        return Rows::new(left.width);
    }
    out
}

/// OPTIONAL, as the standard defines it: the group without its top-level FILTERs is evaluated once, joined to the rows
/// so far, and those FILTERs decide which merged rows count. With few rows so far, nothing to hash on, or less work
/// expected that way, the group is evaluated once per row instead (the rows' values then narrow it).
fn optional(st: &Store, inner: &Group, rows: Rows, nv: usize) -> Result<Rows, String> {
    let per_row = |rows: Rows| -> Result<Rows, String> {
        // with many rows, pieces of them are worked on by several cores; the pieces are put together in order
        let all = AtomicUsize::new(0);
        let parts = in_parts(rows.len(), spread() / 4, &|range| -> Result<Chunks, String> {
            let mut out = Chunks::new(nv);
            let mut one = Rows::unit(nv);
            let mut told = 0;
            for i in range {
                let r = rows.row(i);
                if halted() {
                    return Ok(Chunks::new(nv));
                }
                one.vals.copy_from_slice(r);
                let got = group(st, inner, one.clone(), nv, None)?;
                if got.is_empty() { out.push(r) } else { out.extend(&got) }
                if out.len() - told >= 0x1000 {
                    let more = out.len() - told;
                    told = out.len();
                    holding(all.fetch_add(more, AtomicOrdering::Relaxed) + more, nv);
                }
            }
            Ok(out)
        });
        if STOP.get() {
            return Ok(Rows::new(nv));
        }
        Ok(gather(parts.into_iter().collect::<Result<Vec<Chunks>, String>>()?, nv))
    };
    if rows.len() <= 64 {
        return per_row(rows);
    }
    let conds: Vec<&Expr> = inner.iter().filter_map(|e| match e { Element::Filter(f) => Some(f), _ => None }).collect();
    let body: Group = inner.iter().filter(|e| !matches!(e, Element::Filter(_))).cloned().collect();
    let certain = |rs: &Rows| -> Vec<bool> { (0..nv).map(|v| rs.iter().all(|r| r[v] != Val::None)).collect() };
    let left_bound = certain(&rows);
    // variables the group binds: those in its triple patterns
    let mut inner_vars = Vec::new();
    for e in &body {
        if let Element::Triple(t) = e {
            inner_vars.extend(pattern_vars(t));
        }
    }
    let mut pairs: Vec<(usize, usize)> = (0..nv).filter(|v| left_bound[*v] && inner_vars.contains(v)).map(|v| (v, v)).collect();
    let mut eq = Vec::new();
    for f in &conds {
        eq_pairs(f, &mut eq);
    }
    for (a, b) in eq {
        if left_bound[a] && inner_vars.contains(&b) && !left_bound[b] {
            pairs.push((a, b));
        } else if left_bound[b] && inner_vars.contains(&a) && !left_bound[a] {
            pairs.push((b, a));
        }
    }
    if pairs.is_empty() {
        return per_row(rows);
    }
    // Once per row, or the whole group once and a hash join? When the group is only triple patterns, the plan's
    // expected work decides: a lookup per row is far cheaper when the rows are few and the group is large.
    if body.iter().all(|e| matches!(e, Element::Triple(_))) {
        let bgp: Vec<[PTerm; 3]> = body.iter().filter_map(|e| match e { Element::Triple(t) => Some(t.clone()), _ => None }).collect();
        let per_row_work = rows.len() as f64 * expected_work(st, &bgp, &left_bound);
        let whole_work = expected_work(st, &bgp, &vec![false; nv]) + rows.len() as f64;
        if per_row_work < whole_work {
            return per_row(rows);
        }
    }
    let right = group(st, &body, Rows::unit(nv), nv, None)?;
    let right_bound = certain(&right);
    pairs.retain(|(_, b)| right_bound[*b]);
    if pairs.is_empty() {
        return per_row(rows);
    }
    Ok(hash_join(st, &rows, &right, &pairs, Some(&conds), true))
}

/// The ID a pattern position needs, from a constant term or a bound variable; Err(()) when it cannot match at all.
fn want(st: &Store, t: &PTerm, pos: usize, row: &[Val]) -> Result<Option<u64>, ()> {
    match t {
        PTerm::Term(term) => st.lookup(POS_ROLE[pos], term).map(Some).ok_or(()),
        PTerm::Var(v) => match row[*v] {
            Val::None => Ok(None),
            Val::T(role, id) => st.translate(role as usize, id, POS_ROLE[pos]).map(Some).ok_or(()),
            Val::I(_) | Val::X(_) => Err(()),
        },
    }
}

// ---- for tests of the planner; nothing here changes an answer

/// A join order to use in place of the planner's, for a join of exactly that many patterns.
static FORCED: Mutex<Option<Vec<usize>>> = Mutex::new(None);
static FORCING: AtomicBool = AtomicBool::new(false);
/// While on, each walk notes its order, the rows expected after each step and the rows that really came.
static TRACING: AtomicBool = AtomicBool::new(false);
#[allow(clippy::type_complexity)]
static TRACE: Mutex<Vec<(Vec<usize>, Vec<f64>, Vec<u64>)>> = Mutex::new(Vec::new());
/// The matches the last query's own thread looked at (all of its work when it ran on one thread).
static LAST_WORK: AtomicUsize = AtomicUsize::new(0);

/// Sets or clears the forced join order.
pub fn force_order(order: Option<Vec<usize>>) {
    FORCING.store(order.is_some(), AtomicOrdering::Relaxed);
    *FORCED.lock().unwrap() = order;
}

/// Switches the noting of walks on or off and gives what was noted so far: (order, expected rows, real rows).
#[allow(clippy::type_complexity)]
pub fn trace(on: bool) -> Vec<(Vec<usize>, Vec<f64>, Vec<u64>)> {
    TRACING.store(on, AtomicOrdering::Relaxed);
    std::mem::take(&mut *TRACE.lock().unwrap())
}

pub fn last_work() -> usize {
    LAST_WORK.load(AtomicOrdering::Relaxed)
}

/// True when the environment variable TRIGRAPH_OLD_PLAN is set: the planner then works without the pair counts (averages
/// only, no search over whole orders), so the two ways can be compared on one build.
fn old_plan() -> bool {
    static ON: OnceLock<bool> = OnceLock::new();
    *ON.get_or_init(|| std::env::var_os("TRIGRAPH_OLD_PLAN").is_some())
}

/// True when the environment variable TRIGRAPH_EXPLAIN is set: the join plans are then written to standard error.
fn explain() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var_os("TRIGRAPH_EXPLAIN").is_some())
}

/// The order in which the patterns of a join are matched.
///
/// `rows[i][s][o]`: the rows one match of pattern i is expected to give, by whether its subject and its object are
/// known (a constant or a bound variable) when it is matched. `vars[i]`: its variables. `known`: the variables bound
/// before the join.
///
/// For each pattern as the first one, the rest follow greedily: patterns sharing a known variable first (no cross
/// products), then the fewest expected rows. The order kept is the one with the least work: for each step, a lookup
/// for every row so far plus every row the step gives. Starting from the smallest pattern alone can be far worse: five classes first means every instance of
/// them next, where a start from a rare pattern reaches the same instances by lookups.
fn plan(facts: &Facts, known: &[bool], alias: &[(usize, usize)], input: usize) -> (f64, Vec<usize>) {
    let vars = &facts.vars;
    let n = vars.len();
    let mut best: Option<(f64, Vec<usize>)> = None;
    // The estimates are rough (they take the patterns as independent), so two orders whose work is close cannot be
    // told apart. The plain greedy order, which starts from the pattern the greedy rule itself would take, is kept
    // unless another start is expected to need less than half its work.
    let mut greedy: Option<(f64, Vec<usize>)> = None;
    let first = {
        let any = known.iter().any(|k| *k);
        (0..n).min_by(|&i, &j| {
            let apart = |i: usize| any && !vars[i].iter().flatten().any(|v| known[*v]);
            let expect = |i: usize| facts.expect(i, known, &[]);
            apart(i).cmp(&apart(j)).then(expect(i).total_cmp(&expect(j)))
        })
    };
    let known0 = known;
    for start in 0..n {
        let mut known = known.to_vec();
        let mut left: Vec<usize> = (0..n).collect();
        let mut order = Vec::with_capacity(n);
        let (mut card, mut cost) = (input as f64, 0.0);
        while !left.is_empty() {
            // a variable that a FILTER sets equal to a known one counts as known (see `alias` in the walk)
            for (a, b) in alias {
                if known[*a] || known[*b] {
                    known[*a] = true;
                    known[*b] = true;
                }
            }
            let any = known.iter().any(|k| *k);
            let pick = if order.is_empty() { start } else {
                let apart = |i: usize| any && !vars[i].iter().flatten().any(|v| known[*v]);
                let least = *left.iter().min_by(|&&i, &&j| {
                    apart(i).cmp(&apart(j)).then(facts.expect(i, &known, &order).total_cmp(&facts.expect(j, &known, &order)))
                }).unwrap();
                // The estimates cannot tell apart two patterns expected to give about the same (within twice the
                // least). Among those, the one is taken whose rows grow least where they do go on: a small average
                // can hide a few terms with very many partners, and the rows left are not a chance part.
                let most = 2.0 * facts.expect(least, &known, &order);
                *left.iter().filter(|&&i| apart(i) == apart(least) && facts.expect(i, &known, &order) <= most)
                    .min_by(|&&i, &&j| facts.if_linked(i, &known, &order).total_cmp(&facts.if_linked(j, &known, &order))
                        .then(facts.expect(i, &known, &order).total_cmp(&facts.expect(j, &known, &order))))
                    .unwrap_or(&least)
            };
            // the work of a step: one lookup for each row so far, and each row it gives
            cost += card;
            card *= facts.expect(pick, &known, &order);
            cost += card;
            left.retain(|i| *i != pick);
            order.push(pick);
            for v in vars[pick].iter().flatten() {
                known[*v] = true;
            }
        }
        // the first two steps cost less when the walk reads the first pattern object by object
        if n > 1 && alias.is_empty() {
            if let Some(w) = facts.by_object(order[0], order[1], known0) {
                cost += input as f64 * (w - 2.0 * facts.sizes[order[0]][0]).min(0.0);
            }
        }
        if explain() {
            eprintln!("plan start {start}: order {order:?} work {cost:.0}");
        }
        if Some(start) == first {
            greedy = Some((cost, order.clone()));
        }
        if best.as_ref().is_none_or(|(c, _)| cost < *c) {
            best = Some((cost, order));
        }
    }
    if let (Some((gc, _)), Some((bc, _))) = (&greedy, &best) {
        if *bc >= 0.5 * *gc {
            best = greedy;
        }
    }
    // Every order above goes on step by step with the pattern that gives the fewest rows next. That can put a
    // pattern that only multiplies rows before one that leads to a strong cut. When the work expected is large
    // enough to pay for it, all orders are searched (see `search`), and the best of them is taken under the same
    // rule: only when it is expected to need less than half the work.
    if let Some((kept, _)) = &best {
        if (3..=16).contains(&n) && ((1usize << n) * n * 16) as f64 <= *kept && !old_plan() {
            if let Some((cost, order)) = search(facts, known, alias, input) {
                if explain() {
                    eprintln!("plan search: order {order:?} work {cost:.0}");
                }
                if cost < 0.5 * *kept {
                    best = Some((cost, order));
                }
            }
        }
    }
    if explain() {
        eprintln!("plan kept: {:?}; expected rows [subject free/known][object free/known]: {:?}", best.as_ref().map(|b| &b.1), facts.rows);
    }
    best.unwrap_or_default()
}

/// The join order with the least expected work among all orders that make no product of unlinked patterns (unless
/// nothing is linked). For each set of patterns matched so far, the cheapest way to have matched them is kept, so
/// the search looks at each set once: 2^n sets with n next steps each, not n! orders.
fn search(facts: &Facts, known0: &[bool], alias: &[(usize, usize)], input: usize) -> Option<(f64, Vec<usize>)> {
    let n = facts.vars.len();
    let full = (1usize << n) - 1;
    let mut cost = vec![f64::INFINITY; full + 1];
    let mut card = vec![0.0f64; full + 1];
    let mut last = vec![u8::MAX; full + 1];
    cost[0] = 0.0;
    card[0] = input as f64;
    let mut placed: Vec<usize> = Vec::with_capacity(n);
    let mut known: Vec<bool> = Vec::with_capacity(known0.len());
    for set in 0..full {
        if cost[set].is_infinite() {
            continue;
        }
        placed.clear();
        known.clear();
        known.extend_from_slice(known0);
        for i in 0..n {
            if set >> i & 1 == 1 {
                placed.push(i);
                for v in facts.vars[i].iter().flatten() {
                    known[*v] = true;
                }
            }
        }
        loop {
            let mut changed = false;
            for (a, b) in alias {
                if known[*a] != known[*b] {
                    known[*a] = true;
                    known[*b] = true;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        let any = known.iter().any(|k| *k);
        let linked = |i: usize| !any || facts.vars[i].iter().flatten().any(|v| known[*v]);
        let some_linked = (0..n).any(|i| set >> i & 1 == 0 && linked(i));
        for i in 0..n {
            if set >> i & 1 == 1 || (some_linked && !linked(i)) {
                continue;
            }
            // the work of a step: one lookup for each row so far, and each row it gives
            let rows = card[set] * facts.expect(i, &known, &placed);
            let mut c = cost[set] + card[set] + rows;
            if placed.len() == 1 && alias.is_empty() {
                // the first two steps cost less when the walk reads the first pattern object by object
                if let Some(w) = facts.by_object(placed[0], i, known0) {
                    c += input as f64 * (w - 2.0 * facts.sizes[placed[0]][0]).min(0.0);
                }
            }
            let to = set | 1 << i;
            if c < cost[to] {
                cost[to] = c;
                card[to] = rows;
                last[to] = i as u8;
            }
        }
    }
    let mut order = Vec::with_capacity(n);
    let mut set = full;
    while set != 0 {
        let i = last[set];
        if i == u8::MAX {
            return None;
        }
        order.push(i as usize);
        set &= !(1 << i);
    }
    order.reverse();
    Some((cost[full], order))
}

/// What the plan needs to know of each pattern.
struct Facts {
    /// its constants as IDs (looked up once)
    consts: Vec<[Option<u64>; 3]>,
    /// its variables
    vars: Vec<[Option<usize>; 3]>,
    /// the rows one match is expected to give, by whether its subject and its object are known (a constant or a
    /// bound variable) when it is matched, taking the predicate's triples as spread evenly over its terms
    rows: Vec<[[f64; 2]; 2]>,
    /// its predicate's triples, distinct subjects and distinct objects (zeros when the predicate is a variable)
    sizes: Vec<[f64; 3]>,
    /// fan[j][i][a][b]: for a term taken from place a of pattern j (0 its subject, 1 its object), how many triples
    /// of pattern i's predicate have that term at place b, on average. It is the join size of the two predicates
    /// (Store::pair_counts) over the triples of the first. Only for places that hold one variable in both
    /// patterns, and only when the database has the pair counts.
    /// Kept as one run: the entry for (j, i) is at j * n + i. Empty when there are no pair counts to use.
    fan: Vec<[[Option<f64>; 2]; 2]>,
    /// for the same places: how many of pattern j's triples hold a term that pattern i's predicate has at its place
    /// (they have a partner), and the join size over those: the rows for one term that has a partner at all
    partner: Vec<[[Option<f64>; 2]; 2]>,
    among: Vec<[[Option<f64>; 2]; 2]>,
}

impl Facts {
    /// None when a constant is not in the data in its place: then no row can match.
    fn of(st: &Store, bgp: &[[PTerm; 3]]) -> Option<Facts> {
        let n = bgp.len();
        let mut consts: Vec<[Option<u64>; 3]> = Vec::with_capacity(n);
        let mut vars: Vec<[Option<usize>; 3]> = Vec::with_capacity(n);
        for t in bgp {
            let (mut c, mut v) = ([None; 3], [None; 3]);
            for pos in 0..3 {
                match &t[pos] {
                    PTerm::Term(term) => c[pos] = Some(st.lookup(POS_ROLE[pos], term)?),
                    PTerm::Var(x) => v[pos] = Some(*x),
                }
            }
            consts.push(c);
            vars.push(v);
        }
        let rows = consts.iter().map(|c| {
            let mut e = [[0.0; 2]; 2];
            for (sb, row) in e.iter_mut().enumerate() {
                for (ob, x) in row.iter_mut().enumerate() {
                    *x = st.rows_expected(c[0], sb == 1 || c[0].is_some(), c[1], c[2], ob == 1 || c[2].is_some());
                }
            }
            e
        }).collect();
        // A join of one pattern has nothing to look up here, and such joins can be made once for every row of a
        // query (OPTIONAL, UNION), so nothing is set up for them.
        let (mut sizes, mut fan, mut partner, mut among) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
        if n > 1 && st.has_pair_counts() && !old_plan() {
            sizes = consts.iter().map(|c| match c[1] {
                Some(p) => {
                    let (t, s, o) = st.predicate_sizes(p);
                    [t as f64, s as f64, o as f64]
                }
                None => [0.0; 3],
            }).collect();
            fan = vec![[[None; 2]; 2]; n * n];
            partner = fan.clone();
            among = fan.clone();
            for j in 0..n {
                for i in 0..n {
                    let (Some(pj), Some(pi)) = (consts[j][1], consts[i][1]) else { continue };
                    if i == j || sizes[j][0] == 0.0 {
                        continue;
                    }
                    for a in 0..2 {
                        for b in 0..2 {
                            if vars[j][a * 2].is_some() && vars[j][a * 2] == vars[i][b * 2] {
                                // Over all triples of j's predicate, when j takes them all. When j has a constant
                                // at its other end it takes few of them, picked by that constant (the things of
                                // one class, say), and the average over all says little about those: then over
                                // the triples that have a partner at all. A query is written to have answers.
                                let picked = consts[j][(1 - a) * 2].is_some();
                                let Some((size, with_partner)) = st.pair_join(pj, a == 1, pi, b == 1) else { continue };
                                let (size, with_partner) = (size as f64, with_partner as f64);
                                let over = if picked { with_partner } else { sizes[j][0] };
                                fan[j * n + i][a][b] = Some(if over > 0.0 { size / over } else { 0.0 });
                                partner[j * n + i][a][b] = Some(with_partner);
                                among[j * n + i][a][b] = Some(if with_partner > 0.0 { size / with_partner } else { 0.0 });
                            }
                        }
                    }
                }
            }
        }
        Some(Facts { consts, vars, rows, sizes, fan, partner, among })
    }

    /// The rows one match of pattern i is expected to give, with the variables `known` bound and the patterns
    /// `placed` matched before it.
    ///
    /// A variable bound by a pattern placed before holds terms as that pattern's predicate has them: a term that
    /// many of its triples hold comes that many times. So the rows are taken from the join size of the two
    /// predicates (`fan`), not from the predicate's average. With several patterns before that hold the variable,
    /// the largest is taken: properties of one thing mostly come together, and too few expected rows is the
    /// dearer mistake. Without pair counts, or for a variable bound some other way, the average is used.
    fn expect(&self, i: usize, known: &[bool], placed: &[usize]) -> f64 {
        self.rows_for(i, known, placed, false)
    }

    /// As `expect`, for a row that is known to have a partner in pattern i: the join size over the triples that
    /// have one, not over all. It says how far the rows can grow where they do go on. The average can be small
    /// only because few terms have a partner, each with very many.
    fn if_linked(&self, i: usize, known: &[bool], placed: &[usize]) -> f64 {
        self.rows_for(i, known, placed, true)
    }

    fn rows_for(&self, i: usize, known: &[bool], placed: &[usize], linked: bool) -> f64 {
        let vars = &self.vars[i];
        let is = |v: Option<usize>| v.is_none_or(|v| known[v]);
        let base = self.rows[i][is(vars[0]) as usize][is(vars[2]) as usize];
        if placed.is_empty() || self.fan.is_empty() {
            return base;
        }
        let n = self.vars.len();
        let [triples, subjects, objects] = self.sizes[i];
        if triples == 0.0 {
            return base;
        }
        // through place b of this pattern (0 subject, 1 object): the rows for one term coming from a pattern before
        let via = |b: usize| -> Option<f64> {
            let v = vars[b * 2].filter(|v| known[*v])?;
            let mut most: Option<f64> = None;
            for &j in placed {
                for a in 0..2 {
                    if self.vars[j][a * 2] == Some(v) {
                        let from = if linked { &self.among } else { &self.fan };
                        if let Some(f) = from[j * n + i][a][b] {
                            most = Some(most.map_or(f, |m| m.max(f)));
                        }
                    }
                }
            }
            most
        };
        // the part of the predicate's triples that this pattern's own constant leaves
        let own = self.rows[i][0][0] / triples;
        match (via(0), via(1)) {
            (Some(s), Some(o)) => (s / objects.max(1.0)).min(o / subjects.max(1.0)),
            (Some(s), None) if is(vars[2]) && vars[2].is_some() => s / objects.max(1.0),
            (None, Some(o)) if is(vars[0]) && vars[0].is_some() => o / subjects.max(1.0),
            (Some(s), None) => s * own,
            (None, Some(o)) => o * own,
            (None, None) => base,
        }
    }
}

impl Facts {
    /// The work of the first two steps when pattern `a` is read object by object and pattern `b` is found through
    /// the object alone (Walk::by_object, first_linked), not counting the rows `b` gives. Otherwise the two steps
    /// cost all triples of `a` twice. None when the join would not go that way, or the counts are missing.
    ///
    /// Counted in the planner's unit, one row or one lookup (measured at 20 to 30 ns), by the three ways of
    /// `Linked`: the subjects of `b`'s predicate lead, a third of a unit each (8 ns); or each object is turned
    /// into a subject, 1.2 units (30 ns), and the list read on, a tenth for each of its entries; or the object
    /// is turned and `b` asked, 4 units (100 ns). Where the object stays an object in `b`, asking costs 0.4
    /// units (10 ns). Then each triple of `a` that has a partner in `b` is passed on and looked up.
    fn by_object(&self, a: usize, b: usize, known: &[bool]) -> Option<f64> {
        if self.fan.is_empty() {
            return None;
        }
        let (ca, va, vb) = (&self.consts[a], &self.vars[a], &self.vars[b]);
        let (Some(vs), Some(vo)) = (va[0], va[2]) else { return None };
        if ca[1].is_none() || vs == vo || known[vs] || known[vo] || vb.contains(&Some(vs)) || vb[1] == Some(vo) {
            return None;
        }
        let n = self.vars.len();
        let mut with: Option<f64> = None;
        for place in 0..2 {
            if vb[place * 2] == Some(vo) {
                let w = self.partner[a * n + b][1][place]?;
                with = Some(with.map_or(w, |x| x.min(w)));
            }
        }
        let objects = self.sizes[a][2];
        let asking = if vb[0] == Some(vo) {
            let listed = self.consts[b][1].is_some() && vb[2] != Some(vo) && (vb[2].is_none() || !known[vb[2].unwrap()])
                && self.consts[b][2].is_none();
            let subjects = self.sizes[b][1];
            if listed && subjects <= 4.0 * objects {
                0.3 * subjects + 0.05 * objects
            } else if listed && subjects <= 30.0 * objects {
                1.2 * objects + 0.1 * subjects
            } else {
                4.0 * objects
            }
        } else {
            0.4 * objects
        };
        Some(asking + 2.0 * with?)
    }
}

/// The work the plan expects for a join of these patterns, for one input row with the variables `known` bound.
fn expected_work(st: &Store, bgp: &[[PTerm; 3]], known: &[bool]) -> f64 {
    match Facts::of(st, bgp) {
        Some(facts) => plan(&facts, known, &[], 1).0,
        None => 0.0,
    }
}

/// One pattern of a join, ready to run: its constants as IDs (looked up once) and the FILTERs to test after it.
struct Step<'a> {
    t: &'a [PTerm; 3],
    consts: [Option<u64>; 3],
    checks: Vec<usize>,
}

/// The matches of one step for one row, each passed to `f` as the row with the step's variables bound. The bound row
/// is made in `buf`, which is used again for every match: nothing is allocated for a match.
fn step_rows(st: &Store, step: &Step, row: &[Val], buf: &mut Vec<Val>, f: &mut dyn FnMut(&[Val])) {
    let t = step.t;
    let mut w = step.consts;
    for pos in 0..3 {
        if let PTerm::Var(v) = t[pos] {
            match row[v] {
                Val::None => {}
                Val::T(role, id) => match st.translate(role as usize, id, POS_ROLE[pos]) {
                    Some(x) => w[pos] = Some(x),
                    None => return,
                },
                Val::I(_) | Val::X(_) => return,
            }
        }
    }
    step_each(st, step, w, row, buf, f);
}

/// As `step_rows`, with the places of the pattern that are fixed already worked out (`w`).
fn step_each(st: &Store, step: &Step, w: [Option<u64>; 3], row: &[Val], buf: &mut Vec<Val>, f: &mut dyn FnMut(&[Val])) {
    let t = step.t;
    buf.clear();
    buf.extend_from_slice(row);
    st.each(w[0], w[1], w[2], &mut |sv, pv, ov, _| {
        if halted() {
            return false;
        }
        let mut set = [usize::MAX; 3];
        let mut ok = true;
        for (pos, val) in [sv, pv, ov].into_iter().enumerate() {
            if let PTerm::Var(v) = t[pos] {
                match buf[v] {
                    Val::None => {
                        buf[v] = Val::T(POS_ROLE[pos] as u8, val);
                        set[pos] = v;
                    }
                    // a place that was fixed holds this value already; only a variable met twice in the
                    // pattern (bound at its first place just now) is compared
                    Val::T(role, id) => ok = ok && (w[pos].is_some() || st.translate(role as usize, id, POS_ROLE[pos]) == Some(val)),
                    Val::I(_) | Val::X(_) => ok = false,
                }
            }
        }
        if ok {
            f(buf);
        }
        for v in set {
            if v != usize::MAX {
                buf[v] = Val::None;
            }
        }
        true
    });
}

/// True when, for this row, step `first` reads all triples of one predicate and step `next` is found through that
/// predicate's object alone: then `first_linked` can give the rows of `first` (see Walk::by_object for the idea).
fn linked_ok(first: &Step, next: &Step, row: &[Val]) -> bool {
    let (PTerm::Var(vs), PTerm::Var(vo)) = (&first.t[0], &first.t[2]) else { return false };
    let (vs, vo) = (*vs, *vo);
    if first.consts[0].is_some() || first.consts[1].is_none() || first.consts[2].is_some() {
        return false;
    }
    if vs == vo || row[vs] != Val::None || row[vo] != Val::None {
        return false;
    }
    let has = |v: usize| next.t.iter().any(|x| matches!(x, PTerm::Var(y) if *y == v));
    has(vo) && !has(vs) && !matches!(next.t[1], PTerm::Var(y) if y == vo)
}

/// The rows step `first` gives for one row, left out those whose object step `next` has nothing for: the same way
/// as Walk::by_object, for a join that keeps its rows. Only for a row that `linked_ok` holds for. The rows come in
/// the order the step alone would give them, each after the step's FILTERs, and go on to `next` as any rows do
/// (on several cores when they are many).
fn first_linked(st: &Store, first: &Step, next: &Step, row: &[Val], mid: &mut Vec<Val>,
                pass: &(dyn Fn(&[Val], &[usize]) -> bool + Sync), f: &mut dyn FnMut(&[Val])) {
    let (PTerm::Var(vs), PTerm::Var(vo), Some(p)) = (&first.t[0], &first.t[2], first.consts[1]) else { return };
    let (vs, vo) = (*vs, *vo);
    let mut wn = next.consts;
    let mut at = [false; 3];
    for pos in 0..3 {
        if let PTerm::Var(v) = next.t[pos] {
            if v == vo {
                at[pos] = true;
                continue;
            }
            match row[v] {
                Val::None => {}
                Val::T(role, id) => match st.translate(role as usize, id, POS_ROLE[pos]) {
                    Some(x) => wn[pos] = Some(x),
                    None => return, // the next step can never match: no row of this step leads on
                },
                Val::I(_) | Val::X(_) => return,
            }
        }
    }
    mid.clear();
    mid.extend_from_slice(row);
    let mut linked = Linked::new(st, p, wn, at);
    while let Some((i, ov, _)) = linked.next() {
        mid[vo] = Val::T(OBJECT as u8, ov);
        let (x, y) = st.subjects_at(i);
        for j in x..y {
            if halted() {
                return;
            }
            mid[vs] = Val::T(SUBJECT as u8, st.subject_at(j));
            if first.checks.is_empty() || pass(mid, &first.checks) {
                f(mid);
            }
        }
    }
}

/// The objects of one predicate, in table 3's order, that the next step of a join has something for. The next
/// step's places are `wn`; `at` marks where the object goes in it (as its subject, as its object).
///
/// Where the object goes in as the subject and the next step has a fixed predicate and a free object, the question
/// "is this term a subject of that predicate" is answered from table 1: that predicate's subjects are a sorted
/// list, the objects come sorted too, and a term has the same rank order in both roles. So the two lists are
/// read forward together and nothing is looked up in a table:
///
/// - the list is not much longer than the objects (up to 4 times): each subject of the list is turned into its
///   object ID (one read where the cross table is dense that way) and found among the objects by stepping forward;
/// - the list is longer (up to 30 times): each object is turned into its subject ID and the list read on to it;
/// - longer still: the next step is asked once for each object, as it is for every other kind of next step.
///
/// The numbers are from measurements: about 8 ns for a subject turned into an object, 30 ns the other way through
/// the list of pairs, 1 to 2 ns for an entry of the list read, 70 ns for a lookup in table 2.
struct Linked<'a> {
    st: &'a Store,
    wn: [Option<u64>; 3],
    at: [bool; 3],
    i: usize,
    end: usize,
    near: usize,
    list: Option<crate::store::Subjects<'a>>,
    /// the subjects lead: each is looked for among the objects
    led: bool,
    /// objects passed over, for the count of work
    passed: u64,
    /// the query was stopped while objects were passed over
    stopped: bool,
}

impl<'a> Linked<'a> {
    fn new(st: &'a Store, p: u64, wn: [Option<u64>; 3], at: [bool; 3]) -> Linked<'a> {
        let (i, end) = st.object_places(p);
        let (mut list, mut led) = (None, false);
        if let (true, false, Some(q), None) = (at[0], at[2], wn[1], wn[2]) {
            let (subjects, objects) = (st.subjects_count_of(q), (end - i) as u64);
            if subjects <= 30 * objects {
                list = Some(st.subjects_of(q));
                led = subjects <= 4 * objects;
            }
        }
        Linked { st, wn, at, i, end, near: 0, list, led, passed: 0, stopped: false }
    }

    /// The next such object: its place in table 3, the object, and the next step's places with it put in.
    fn next(&mut self) -> Option<(usize, u64, [Option<u64>; 3])> {
        let st = self.st;
        if self.led {
            let list = self.list.as_mut().unwrap();
            while self.i < self.end {
                let Some(sid) = list.step() else { break };
                if let Some(ov) = st.translate_rising(SUBJECT, sid, OBJECT, &mut self.near) {
                    self.i = st.object_place_from(self.i, self.end, ov);
                    if self.i < self.end && st.object_at(self.i) == ov {
                        self.i += 1;
                        self.wn[0] = Some(sid);
                        return Some((self.i - 1, ov, self.wn));
                    }
                }
                self.passed += 1;
                if self.passed & 0x3ff == 0 && halted() {
                    self.stopped = true;
                    return None;
                }
            }
            return None;
        }
        while self.i < self.end {
            let i = self.i;
            self.i += 1;
            let ov = st.object_at(i);
            if self.at[0] {
                match st.translate_rising(OBJECT, ov, SUBJECT, &mut self.near) {
                    Some(x) => self.wn[0] = Some(x),
                    None => {
                        self.passed += 1;
                        continue;
                    }
                }
            }
            if self.at[2] {
                self.wn[2] = Some(ov);
            }
            let found = match (&mut self.list, self.wn[0]) {
                (Some(list), Some(x)) => {
                    let found = list.reach(x);
                    if list.ended() {
                        self.i = self.end; // no later object can be a subject of that predicate
                    }
                    found
                }
                _ => st.any(self.wn[0], self.wn[1], self.wn[2]),
            };
            if found {
                return Some((i, ov, self.wn));
            }
            self.passed += 1;
            if self.passed & 0x3ff == 0 && halted() {
                self.stopped = true;
                return None;
            }
        }
        None
    }
}

/// Index nested-loop join of a basic graph pattern. The order of the patterns is fixed first (estimate). FILTERs of
/// the group are tested right after the step that binds the last variable they read. With `limit`, rows are followed
/// one at a time through every step (depth first) and the work stops when that many rows are complete; every FILTER
/// still waiting is then tested on the complete rows, so they are final. With `sink`, the same depth-first way hands
/// each complete row to the sink instead of keeping it, until the sink returns false; nothing is returned.
#[allow(clippy::too_many_arguments)]
fn join(st: &Store, bgp: &[[PTerm; 3]], input: Rows, filters: &[&Expr], fvars: &[Vec<usize>], done: &mut [bool],
        limit: Option<usize>, sink: Option<&mut (dyn FnMut(&[Val]) -> bool + Send)>, alias: &[(usize, usize)],
        tally: Option<Tally>) -> Rows {
    if input.is_empty() {
        return input;
    }
    let width = input.width;
    let mut bound: Vec<bool> = input.row(0).iter().map(|v| *v != Val::None).collect();
    let uniform = input.iter().all(|r| r.iter().zip(&bound).all(|(v, b)| (*v != Val::None) == *b));
    let mut placed: Vec<bool> = done.to_vec();
    let Some(facts) = Facts::of(st, bgp) else { return Rows::new(width) };
    let (all_consts, vars) = (&facts.consts, &facts.vars);
    let (_, mut order) = plan(&facts, &bound, alias, input.len());
    if FORCING.load(AtomicOrdering::Relaxed) {
        if let Some(f) = FORCED.lock().unwrap().as_ref().filter(|f| f.len() == bgp.len()) {
            order = f.clone();
        }
    }
    // for the planner test: the rows expected after each step of this order
    let noted = TRACING.load(AtomicOrdering::Relaxed).then(|| {
        let mut known = bound.clone();
        let mut card = input.len() as f64;
        let first = bound.clone();
        let mut cards: Vec<f64> = order.iter().enumerate().map(|(k, &i)| {
            for (a, b) in alias {
                if known[*a] || known[*b] {
                    known[*a] = true;
                    known[*b] = true;
                }
            }
            card *= facts.expect(i, &known, &order[..k]);
            for v in vars[i].iter().flatten() {
                known[*v] = true;
            }
            card
        }).collect();
        // read object by object, the first step looks at the pattern's objects and the triples with a partner
        if order.len() > 1 && alias.is_empty() {
            if let Some(w) = facts.by_object(order[0], order[1], &first) {
                let _ = w;
                let n = facts.vars.len();
                let with = (0..2).filter_map(|b| facts.partner[order[0] * n + order[1]][1][b]).fold(f64::INFINITY, f64::min);
                cards[0] = input.len() as f64 * (facts.sizes[order[0]][2] + with);
            }
        }
        (order.clone(), cards)
    });
    let mut steps: Vec<Step> = Vec::with_capacity(bgp.len());
    for pick in order {
        for v in vars[pick].iter().flatten() {
            bound[*v] = true;
        }
        let mut checks = Vec::new();
        for k in 0..filters.len() {
            if !placed[k] && fvars[k].iter().all(|v| bound[*v]) {
                placed[k] = true;
                checks.push(k);
            }
        }
        steps.push(Step { t: &bgp[pick], consts: all_consts[pick], checks });
    }
    let pass = |r: &[Val], ks: &[usize]| ks.iter().all(|k| {
        // a row that does not have every variable of the FILTER yet is kept: the group tests it at its end
        fvars[*k].iter().any(|v| r[*v] == Val::None) || matches!(ebv(&eval(st, filters[*k], r)), Some(true))
    });
    let depth_first = limit.is_some() || sink.is_some();
    if !depth_first {
        let mut rows = input;
        let mut at = 0;
        while at < steps.len() && !rows.is_empty() {
            let all = AtomicUsize::new(0);
            if rows.len() >= spread() {
                // Many rows: each piece of them goes through all the steps left, on a core of its own. The pieces
                // put together in their order are the rows the steps give one after the other.
                let parts = in_parts(rows.len(), spread(), &|range| -> Chunks {
                    through(st, &steps[at..], &rows, range, &pass, &all)
                });
                if STOP.get() {
                    return Rows::new(width); // stopped: the pieces are dropped, not put together
                }
                rows = gather(parts, width);
                at = steps.len();
            } else if at + 1 < steps.len() && (0..rows.len()).all(|i| linked_ok(&steps[at], &steps[at + 1], rows.row(i))) {
                // The step reads a whole predicate and the next one hangs on its object: only the rows whose
                // object the next step has something for are kept (first_linked).
                let mut next = Rows::new(width);
                let mut held = Held::new(&all);
                let mut mid = Vec::with_capacity(width);
                for i in 0..rows.len() {
                    if halted() {
                        break;
                    }
                    first_linked(st, &steps[at], &steps[at + 1], rows.row(i), &mut mid, &pass, &mut |r| {
                        next.push(r);
                        held.more(width);
                    });
                }
                rows = next;
                at += 1;
            } else {
                rows = through::<Rows>(st, &steps[at..at + 1], &rows, 0..rows.len(), &pass, &all);
                at += 1;
            }
            if STOP.get() {
                return Rows::new(width);
            }
        }
        if uniform {
            for (k, p) in placed.iter().enumerate() {
                done[k] = done[k] || *p;
            }
        }
        return rows;
    }
    // every FILTER not done before this join is tested in full on the complete rows, so the rows are final
    let waiting: Vec<usize> = (0..filters.len()).filter(|k| !done[*k]).collect();
    let final_ok = |r: &[Val]| waiting.iter().all(|k| matches!(ebv(&eval(st, filters[*k], r)), Some(true)));
    let walk = Walk { st, steps: &steps, pass: &pass, final_ok: &final_ok, tests_at_end: !waiting.is_empty(), alias };
    let mut out = Rows::new(width);
    match sink {
        Some(sink) => {
            let seen = walk.run(&input, sink, tally);
            if let Some((order, cards)) = noted {
                TRACE.lock().unwrap().push((order, cards, seen));
            }
        }
        None => {
            let n = limit.unwrap_or(usize::MAX);
            if n > 0 {
                let mut keep = |r: &[Val]| {
                    out.push(r);
                    !(out.len() & 0xfff == 0 && holding(out.len(), r.len())) && out.len() < n
                };
                let _ = walk.run(&input, &mut keep, None);
            }
        }
    }
    for d in done.iter_mut() {
        *d = true;
    }
    out
}

/// The rows `range` of `rows` taken through the steps, one step after the other: the rows the last step gives.
/// `all`: the rows held here by every thread working on this join.
fn through<O: Pile>(st: &Store, steps: &[Step], rows: &Rows, range: Range<usize>,
                    pass: &(dyn Fn(&[Val], &[usize]) -> bool + Sync), all: &AtomicUsize) -> O {
    let width = rows.width;
    let mut buf: Vec<Val> = Vec::with_capacity(width);
    let mut cur: Option<O> = None;
    let mut spare: Vec<Vec<Val>> = Vec::new();
    let mut told = 0;
    for step in steps {
        let mut next = O::fresh(width, std::mem::take(&mut spare));
        let mut held = Held::new(all);
        {
            let mut one = |row: &[Val]| -> bool {
                if halted() {
                    return false;
                }
                step_rows(st, step, row, &mut buf, &mut |r| {
                    if step.checks.is_empty() || pass(r, &step.checks) {
                        next.add(r);
                        held.more(width);
                    }
                });
                true
            };
            match &cur {
                None => {
                    for i in range.clone() {
                        if !one(rows.row(i)) {
                            break;
                        }
                    }
                }
                Some(c) => c.each(&mut one),
            }
        }
        // the rows of the step before are done with; their blocks are used again
        if let Some(old) = cur.take() {
            spare = old.recycle();
        }
        all.fetch_sub(told, AtomicOrdering::Relaxed);
        told = held.told;
        let empty = next.count() == 0;
        cur = Some(next);
        if empty || STOP.get() {
            break;
        }
    }
    cur.unwrap_or_else(|| O::fresh(width, Vec::new()))
}

/// A path of one predicate: one or more steps ("+") or zero or more ("*"), walked breadth first from the bound end.
fn path(st: &Store, s: &PTerm, p: &Term, o: &PTerm, plus: bool, input: Rows) -> Rows {
    let Some(pid) = st.lookup(PREDICATE, p) else {
        return if plus { Rows::new(input.width) } else { input }; // zero steps would still match; kept simple: no answer for "+"
    };
    let mut out = Rows::new(input.width);
    for row in input.iter() {
        let sv = want(st, s, 0, row);
        let ov = want(st, o, 2, row);
        match (sv, ov) {
            (Ok(Some(start)), _) => {
                // forward: objects reached from the subject
                let reached = walk(st, pid, start, true, plus);
                for (role, id) in reached {
                    if let Some(r) = bind(st, row, o, role, id) {
                        out.push(&r);
                    }
                }
            }
            (Ok(None), Ok(Some(end))) => {
                let reached = walk(st, pid, end, false, plus);
                for (role, id) in reached {
                    if let Some(r) = bind(st, row, s, role, id) {
                        out.push(&r);
                    }
                }
            }
            (Ok(None), Ok(None)) => {
                // neither end bound: walk from every subject of the predicate
                let mut starts = Vec::new();
                st.each(None, Some(pid), None, &mut |sv, _, _, _| { starts.push(sv); true });
                starts.dedup();
                for start in starts {
                    for (role, id) in walk(st, pid, start, true, plus) {
                        if let Some(r) = bind(st, row, s, SUBJECT, start).and_then(|r| bind(st, &r, o, role, id)) {
                            out.push(&r);
                        }
                    }
                }
            }
            _ => {}
        }
    }
    out
}

/// Terms reached from `from` (a subject ID when forward, an object ID when backward), as (role, ID).
fn walk(st: &Store, p: u64, from: u64, forward: bool, plus: bool) -> Vec<(usize, u64)> {
    let (here, there) = if forward { (SUBJECT, OBJECT) } else { (OBJECT, SUBJECT) };
    let mut seen: HashSet<u64> = HashSet::new();
    let mut out = Vec::new();
    if !plus {
        out.push((here, from));
        if let Some(x) = st.translate(here, from, there) {
            seen.insert(x);
        }
    }
    let mut queue = VecDeque::from([from]);
    while let Some(node) = queue.pop_front() {
        if halted() {
            break;
        }
        let mut found = Vec::new();
        if forward {
            st.each(Some(node), Some(p), None, &mut |_, _, ov, _| { found.push(ov); true });
        } else {
            st.each(None, Some(p), Some(node), &mut |sv, _, _, _| { found.push(sv); true });
        }
        for x in found {
            if seen.insert(x) {
                out.push((there, x));
                if let Some(next) = st.translate(there, x, here) {
                    queue.push_back(next);
                }
            }
        }
    }
    out
}

fn bind(st: &Store, row: &[Val], t: &PTerm, role: usize, id: u64) -> Option<Vec<Val>> {
    let mut r = row.to_vec();
    match t {
        PTerm::Var(v) => match r[*v] {
            Val::None => {
                r[*v] = Val::T(role as u8, id);
                Some(r)
            }
            Val::T(rr, x) => (st.translate(rr as usize, x, role) == Some(id)).then_some(r),
            Val::I(_) | Val::X(_) => None,
        },
        PTerm::Term(term) => (st.lookup(role, term) == Some(id)).then_some(r),
    }
}

// ---------------------------------------------------------------- aggregates

/// The groups of a query whose pattern is triple patterns and FILTERs only, counted while the rows are found: what
/// `aggregate` gives for the rows of `group`, without holding the rows. In such a pattern a variable is always bound
/// from the same place, so equal terms have equal IDs and the groups and COUNT(DISTINCT ?x) go by ID. None when
/// the pattern is not of this kind.
fn count_groups(st: &Store, q: &Query, nv: usize) -> Option<Rows> {
    let items = q.select.clone().unwrap_or_default();
    let counts: Vec<(Option<usize>, bool, usize)> = items.iter()
        .filter_map(|x| match x { Select::Count(a, d, al) => Some((*a, *d, *al)), _ => None }).collect();
    if counts.iter().any(|(arg, distinct, _)| *distinct && arg.is_none()) {
        return None; // COUNT(DISTINCT *) compares whole rows
    }
    let mut index: HashMap<Vec<Val>, usize, Quick> = HashMap::default();
    let mut keys: Vec<Vec<Val>> = Vec::new();
    let mut plain: Vec<i64> = Vec::new();
    let mut sets: Vec<HashSet<Val, Quick>> = Vec::new();
    let width = counts.len();
    let (mut held, mut next) = (0u64, 1u64 << 22);
    let mut sink = |r: &[Val]| {
        let key: Vec<Val> = q.group_by.iter().map(|v| r[*v]).collect();
        let k = match index.get(&key) {
            Some(k) => *k,
            None => {
                let k = keys.len();
                index.insert(key.clone(), k);
                keys.push(key);
                plain.extend(std::iter::repeat_n(0, width));
                sets.extend((0..width).map(|_| HashSet::default()));
                held += 96 + 16 * q.group_by.len() as u64 + 56 * width as u64;
                k
            }
        };
        for (c, (arg, distinct, _)) in counts.iter().enumerate() {
            let v = arg.map(|a| r[a]);
            if v == Some(Val::None) {
                continue; // COUNT(?x) skips rows where ?x is unbound
            }
            if *distinct {
                if sets[k * width + c].insert(v.unwrap()) {
                    held += 24;
                }
            } else {
                plain[k * width + c] += 1;
            }
        }
        // what is held is the groups and the different values, never the rows
        if held >= next {
            next = held + (1 << 22);
            return !holding_bytes(held);
        }
        true
    };
    if !stream_bgp(st, &q.pattern, nv, false, &mut sink, None) {
        return None;
    }
    if keys.is_empty() && q.group_by.is_empty() {
        keys.push(Vec::new());
        plain.extend(std::iter::repeat_n(0, width));
        sets.extend((0..width).map(|_| HashSet::default()));
    }
    let mut out = Rows::new(nv);
    for (k, key) in keys.iter().enumerate() {
        let mut row = vec![Val::None; nv];
        for (v, cell) in q.group_by.iter().zip(key) {
            row[*v] = *cell;
        }
        for (c, (_, distinct, alias)) in counts.iter().enumerate() {
            row[*alias] = Val::I(if *distinct { sets[k * width + c].len() as i64 } else { plain[k * width + c] });
        }
        out.push(&row);
    }
    Some(out)
}

fn aggregate(st: &Store, rows: &Rows, q: &Query, nv: usize) -> Rows {
    let items = q.select.clone().unwrap_or_default();
    let counts: Vec<(Option<usize>, bool, usize)> = items.iter()
        .filter_map(|x| match x { Select::Count(a, d, al) => Some((*a, *d, *al)), _ => None }).collect();
    let mut order: Vec<String> = Vec::new();
    let mut groups: HashMap<String, (Vec<Val>, Vec<i64>, Vec<HashSet<String>>)> = HashMap::new();
    for r in rows.iter() {
        let key: String = q.group_by.iter().map(|v| canonical(st, r[*v])).collect::<Vec<_>>().join("\u{1}");
        let g = groups.entry(key.clone()).or_insert_with(|| {
            order.push(key.clone());
            let mut first = vec![Val::None; nv];
            for v in &q.group_by {
                first[*v] = r[*v];
            }
            (first, vec![0; counts.len()], vec![HashSet::new(); counts.len()])
        });
        for (k, (arg, distinct, _)) in counts.iter().enumerate() {
            let v = arg.map(|a| r[a]);
            if v == Some(Val::None) {
                continue; // COUNT(?x) skips rows where ?x is unbound
            }
            if *distinct {
                g.2[k].insert(match v { Some(x) => canonical(st, x), None => format!("{r:?}") });
            } else {
                g.1[k] += 1;
            }
        }
    }
    if rows.is_empty() && q.group_by.is_empty() {
        order.push(String::new());
        groups.insert(String::new(), (vec![Val::None; nv], vec![0; counts.len()], vec![HashSet::new(); counts.len()]));
    }
    let made: Vec<Vec<Val>> = order.into_iter().map(|key| {
        let (mut row, n, sets) = groups.remove(&key).unwrap();
        for (k, (_, distinct, alias)) in counts.iter().enumerate() {
            row[*alias] = Val::I(if *distinct { sets[k].len() as i64 } else { n[k] });
        }
        row
    }).collect();
    let mut out = Rows::new(nv);
    for r in &made {
        out.push(r);
    }
    out
}

// ---------------------------------------------------------------- SPARQL JSON results

fn json_str(s: &str, out: &mut String) {
    out.push('"');
    json_piece(s, out);
    out.push('"');
}

/// A piece of text as it stands inside a JSON string (no quotes around it).
fn json_piece(s: &str, out: &mut String) {
    // stretches without a character to escape are copied whole (all such characters are single bytes)
    let bytes = s.as_bytes();
    let mut from = 0;
    for (i, c) in bytes.iter().enumerate() {
        if *c >= 0x20 && *c != b'"' && *c != b'\\' {
            continue;
        }
        out.push_str(&s[from..i]);
        from = i + 1;
        match c {
            b'"' => out.push_str("\\\""),
            b'\\' => out.push_str("\\\\"),
            b'\n' => out.push_str("\\n"),
            b'\r' => out.push_str("\\r"),
            b'\t' => out.push_str("\\t"),
            c => out.push_str(&format!("\\u{:04x}", *c as u32)),
        }
    }
    out.push_str(&s[from..]);
}

/// A term of the query's own as SPARQL JSON.
fn json_own(t: &Term, out: &mut String) {
    match t {
        Term::Iri(i) => {
            out.push_str("{\"type\":\"uri\",\"value\":");
            json_str(i, out);
        }
        Term::Blank(b) => {
            out.push_str("{\"type\":\"bnode\",\"value\":");
            json_str(b, out);
        }
        Term::Literal { value, datatype } => {
            out.push_str("{\"type\":\"literal\",\"value\":");
            json_str(value, out);
            if let Some(tag) = datatype.strip_prefix('@') {
                out.push_str(",\"xml:lang\":");
                json_str(tag, out);
            } else if datatype.strip_prefix(XSD) != Some("string") {
                out.push_str(",\"datatype\":");
                json_str(datatype, out);
            }
        }
    }
    out.push('}');
}

fn json_term(st: &Store, v: Val, extra: &[Term], out: &mut String) {
    match v {
        Val::None => {}
        Val::X(x) => {
            if let Some(t) = extra.get(x as usize) {
                json_own(t, out);
            }
        }
        Val::I(n) => {
            out.push_str("{\"type\":\"literal\",\"datatype\":\"http://www.w3.org/2001/XMLSchema#integer\",\"value\":\"");
            out.push_str(&n.to_string());
            out.push_str("\"}");
        }
        Val::T(role, id) => {
            let role = role as usize;
            // the term's text goes from the registry file into the answer; no string is made for it
            let text = |out: &mut String| st.with_lexical(role, id, |a, b| {
                out.push('"');
                json_piece(a, out);
                json_piece(b, out);
                out.push('"');
            });
            match st.id_dt(id) {
                DT_IRI => {
                    out.push_str("{\"type\":\"uri\",\"value\":");
                    text(out);
                    out.push('}');
                }
                DT_BLANK => {
                    out.push_str("{\"type\":\"bnode\",\"value\":");
                    text(out);
                    out.push('}');
                }
                dt => {
                    let name = &st.datatypes.names[dt as usize];
                    let name = name.strip_prefix("invalid:").unwrap_or(name);
                    out.push_str("{\"type\":\"literal\",\"value\":");
                    text(out);
                    if let Some(tag) = name.strip_prefix('@') {
                        out.push_str(",\"xml:lang\":");
                        json_str(tag, out);
                    } else if name.strip_prefix(XSD) != Some("string") {
                        out.push_str(",\"datatype\":");
                        json_str(name, out);
                    }
                    out.push('}');
                }
            }
        }
    }
}

pub fn to_json(st: &Store, a: &Answer) -> String {
    to_text(st, a, Format::Json)
}

/// The answer as text in a format.
pub fn to_text(st: &Store, a: &Answer, format: Format) -> String {
    let mut out = String::new();
    // the text of the answer counts against the memory limit too
    write_answer(st, a, format, &mut out, &mut |text| {
        holding_bytes(text.len() as u64);
    });
    out
}

/// The term a cell stands for.
fn cell_term(st: &Store, v: Val, extra: &[Term]) -> Option<Term> {
    match v {
        Val::None => None,
        Val::X(x) => extra.get(x as usize).cloned(),
        Val::I(n) => Some(Term::Literal { value: n.to_string(), datatype: format!("{XSD}integer") }),
        Val::T(role, id) => {
            let lexical = st.lexical(role as usize, id);
            Some(match st.id_dt(id) {
                DT_IRI => Term::Iri(lexical),
                DT_BLANK => Term::Blank(lexical),
                dt => {
                    let name = &st.datatypes.names[dt as usize];
                    Term::Literal { value: lexical, datatype: name.strip_prefix("invalid:").unwrap_or(name).to_string() }
                }
            })
        }
    }
}

fn xml_text(s: &str, out: &mut String) {
    for c in s.chars() {
        match c {
            '&' => out.push_str("&amp;"),
            '<' => out.push_str("&lt;"),
            '>' => out.push_str("&gt;"),
            '"' => out.push_str("&quot;"),
            c => out.push(c),
        }
    }
}

/// Writes the answer in a format (see write_json for `flush`). JSON is written by write_json. XML: SPARQL Query
/// Results XML Format. CSV: the values alone, IRIs and literals alike, a field in quotes where it holds a comma, a
/// quote or a line end. TSV: each term as in N-Triples. An ASK answer in CSV or TSV is the word true or false.
pub fn write_answer(st: &Store, a: &Answer, format: Format, out: &mut String, flush: &mut dyn FnMut(&mut String)) {
    if format == Format::Json || matches!(a, Answer::Graph(_)) {
        return write_json(st, a, out, flush);
    }
    let (vars, count, extra): (&[String], usize, &[Term]) = match a {
        Answer::Ask(b) => {
            match format {
                Format::Xml => out.push_str(&format!(
                    "<?xml version=\"1.0\"?>\n<sparql xmlns=\"http://www.w3.org/2005/sparql-results#\">\n<head/>\n<boolean>{b}</boolean>\n</sparql>\n")),
                Format::Csv => out.push_str(&format!("{b}\r\n")),
                _ => out.push_str(&format!("{b}\n")),
            }
            return;
        }
        Answer::Rows { vars, rows } => (vars, rows.len(), &[]),
        Answer::Flat { vars, rows, .. } => (vars, *rows, &[]),
        Answer::Full { vars, rows, extra, .. } => (vars, *rows, extra),
        Answer::Graph(_) => unreachable!(),
    };
    let row = |n: usize| -> &[Val] {
        match a {
            Answer::Rows { rows, .. } => &rows[n],
            Answer::Flat { width, values, .. } | Answer::Full { width, values, .. } => &values[n * width..(n + 1) * width],
            _ => &[],
        }
    };
    match format {
        Format::Xml => {
            out.push_str("<?xml version=\"1.0\"?>\n<sparql xmlns=\"http://www.w3.org/2005/sparql-results#\">\n<head>");
            for v in vars {
                out.push_str("<variable name=\"");
                xml_text(v, out);
                out.push_str("\"/>");
            }
            out.push_str("</head>\n<results>\n");
        }
        Format::Csv => {
            out.push_str(&vars.join(","));
            out.push_str("\r\n");
        }
        _ => {
            out.push_str(&vars.iter().map(|v| format!("?{v}")).collect::<Vec<_>>().join("\t"));
            out.push('\n');
        }
    }
    for n in 0..count {
        if format == Format::Xml {
            out.push_str("<result>");
        }
        for (k, v) in row(n).iter().enumerate() {
            let term = cell_term(st, *v, extra);
            match format {
                Format::Xml => {
                    let Some(term) = term else { continue };
                    out.push_str("<binding name=\"");
                    xml_text(&vars[k], out);
                    out.push_str("\">");
                    match &term {
                        Term::Iri(i) => {
                            out.push_str("<uri>");
                            xml_text(i, out);
                            out.push_str("</uri>");
                        }
                        Term::Blank(b) => {
                            out.push_str("<bnode>");
                            xml_text(b, out);
                            out.push_str("</bnode>");
                        }
                        Term::Literal { value, datatype } => {
                            if let Some(tag) = datatype.strip_prefix('@') {
                                out.push_str("<literal xml:lang=\"");
                                xml_text(tag, out);
                                out.push_str("\">");
                            } else if datatype.strip_prefix(XSD) != Some("string") {
                                out.push_str("<literal datatype=\"");
                                xml_text(datatype, out);
                                out.push_str("\">");
                            } else {
                                out.push_str("<literal>");
                            }
                            xml_text(value, out);
                            out.push_str("</literal>");
                        }
                    }
                    out.push_str("</binding>");
                }
                Format::Csv => {
                    if k > 0 {
                        out.push(',');
                    }
                    let text = match term {
                        None => String::new(),
                        Some(Term::Iri(i)) => i,
                        Some(Term::Blank(b)) => format!("_:{b}"),
                        Some(Term::Literal { value, .. }) => value,
                    };
                    if text.contains([',', '"', '\n', '\r']) {
                        out.push('"');
                        out.push_str(&text.replace('"', "\"\""));
                        out.push('"');
                    } else {
                        out.push_str(&text);
                    }
                }
                _ => {
                    if k > 0 {
                        out.push('\t');
                    }
                    if let Some(term) = term {
                        term.write(out);
                    }
                }
            }
        }
        out.push_str(match format {
            Format::Xml => "</result>\n",
            Format::Csv => "\r\n",
            _ => "\n",
        });
        if out.len() > (1 << 16) {
            flush(out);
            if halted() {
                return;
            }
        }
    }
    if format == Format::Xml {
        out.push_str("</results>\n</sparql>\n");
    }
}

/// Writes the answer as SPARQL JSON results into `out`. Whenever `out` holds more than 64 KB, `flush` is called; it
/// may send the text on and empty `out`, so a large answer need not be held as text all at once.
pub fn write_json(st: &Store, a: &Answer, out: &mut String, flush: &mut dyn FnMut(&mut String)) {
    let (vars, count) = match a {
        Answer::Ask(b) => {
            out.push_str(&format!("{{\"head\":{{}},\"boolean\":{b}}}"));
            return;
        }
        // a graph is written as N-Triples, a triple a line
        Answer::Graph(triples) => {
            for t in triples {
                for (k, term) in t.iter().enumerate() {
                    if k > 0 {
                        out.push(' ');
                    }
                    term.write(out);
                }
                out.push_str(" .\n");
                if out.len() > (1 << 16) {
                    flush(out);
                    if halted() {
                        return;
                    }
                }
            }
            return;
        }
        Answer::Rows { vars, rows } => (vars, rows.len()),
        Answer::Flat { vars, rows, .. } | Answer::Full { vars, rows, .. } => (vars, *rows),
    };
    let extra: &[Term] = match a {
        Answer::Full { extra, .. } => extra,
        _ => &[],
    };
    let row = |n: usize| -> &[Val] {
        match a {
            Answer::Rows { rows, .. } => &rows[n],
            Answer::Flat { width, values, .. } | Answer::Full { width, values, .. } => &values[n * width..(n + 1) * width],
            Answer::Ask(_) | Answer::Graph(_) => &[],
        }
    };
    out.reserve((64 + count * 64).min(1 << 17));
    out.push_str("{\"head\":{\"vars\":[");
    for (k, v) in vars.iter().enumerate() {
        if k > 0 {
            out.push(',');
        }
        json_str(v, out);
    }
    out.push_str("]},\"results\":{\"bindings\":[");
    let one = |n: usize, out: &mut String| {
        if n > 0 {
            out.push(',');
        }
        out.push('{');
        let mut first = true;
        for (k, v) in row(n).iter().enumerate() {
            if *v == Val::None {
                continue;
            }
            if !first {
                out.push(',');
            }
            first = false;
            json_str(&vars[k], out);
            out.push(':');
            json_term(st, *v, extra, out);
        }
        out.push('}');
    };
    if count < spread() || threads() < 2 {
        for n in 0..count {
            one(n, out);
            if out.len() > (1 << 16) {
                flush(out);
                if halted() {
                    return;
                }
            }
        }
    } else {
        // A long answer is written a stretch of rows at a time. Several cores write the pieces of a stretch, and
        // the pieces go out in the order of the rows, so the text is the same as written by one thread.
        const STRETCH: usize = 1 << 17;
        // bytes a row has taken so far, so that a piece is made at about its size at once and does not grow
        let mut each = 128;
        let mut n = 0;
        while n < count {
            let end = (n + STRETCH).min(count);
            let texts = in_parts(end - n, spread().min(STRETCH), &|range| {
                let mut text = String::with_capacity(range.len() * (each + each / 8));
                for i in range {
                    if i & 0xfff == 0 && halted() {
                        break;
                    }
                    one(n + i, &mut text);
                }
                text
            });
            if halted() {
                return;
            }
            each = texts.iter().map(|t| t.len()).sum::<usize>() / (end - n) + 1;
            for text in texts {
                out.push_str(&text);
                if out.len() > (1 << 16) {
                    flush(out);
                    if halted() {
                        return;
                    }
                }
            }
            n = end;
        }
    }
    out.push_str("]}}");
}
