// Copyright (c) 2026 Rajat Kumar Mondal. SPDX-License-Identifier: AGPL-3.0-or-later
//! A SPARQL Protocol endpoint over HTTP, with Rust's standard library only.
//!
//! GET /sparql?query=..., POST with application/x-www-form-urlencoded (query=...) or application/sparql-query; an
//! update by POST as application/sparql-update or update= in a form. The answer is SPARQL JSON, XML, CSV or TSV
//! results for SELECT and ASK, and N-Triples, Turtle, RDF/XML or JSON-LD for CONSTRUCT and DESCRIBE. One thread per
//! connection; the database is shared read-only.
//!
//! For a server that others can reach: a limit on the connections served at one time, a limit on the size
//! of a request and on the time a client may take to send it and to read the answer, and, when asked for, the header
//! that lets web pages of other sites read the answers.
//!
//! Keys (who may read, who may change), a request log, limits for each client address, and the
//! SPARQL 1.1 Graph Store Protocol at /data: GET gives a graph, PUT puts a file in its place, POST adds a file to
//! it, DELETE takes it out. A change is made beside the database (builder::change) and the server then reads the
//! new one; requests that are being answered go on reading the old one to their end.
//!
//! The endpoint speaks plain HTTP. On a network it stands behind a proxy that holds the certificate: a
//! request that comes from an address named as a trusted proxy has its client's address taken from the proxy's
//! X-Forwarded-For line, for the limits and the log. From any other address that line is not looked at.

use std::cell::Cell;
use std::collections::HashMap;
use std::io::{BufRead, BufReader, Read, Take, Write};
use std::net::{IpAddr, TcpListener, TcpStream};
use std::path::PathBuf;
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, RwLock};
use std::thread;
use std::time::{Duration, Instant};

use crate::builder;
use crate::eval;
use crate::graphout::{self, GraphFormat};
use crate::registry::GRAPH;
use crate::sparql;
use crate::store::Store;
use crate::term::Term;

thread_local! {
    /// What this thread's connection was answered with: the status and the bytes of the body. For the request log.
    static SAID: Cell<(u16, u64)> = const { Cell::new((0, 0)) };
}

fn url_decode(s: &str) -> String {
    let b = s.as_bytes();
    let mut out = Vec::with_capacity(b.len());
    let mut i = 0;
    while i < b.len() {
        match b[i] {
            b'+' => out.push(b' '),
            b'%' if i + 2 < b.len() => {
                match u8::from_str_radix(std::str::from_utf8(&b[i + 1..i + 3]).unwrap_or("zz"), 16) {
                    Ok(v) => {
                        out.push(v);
                        i += 2;
                    }
                    Err(_) => out.push(b'%'),
                }
            }
            c => out.push(c),
        }
        i += 1;
    }
    String::from_utf8_lossy(&out).into_owned()
}

fn form_value(body: &str, key: &str) -> Option<String> {
    body.split('&').find_map(|kv| {
        let (k, v) = kv.split_once('=')?;
        (url_decode(k) == key).then(|| url_decode(v))
    })
}

#[cfg(target_os = "macos")]
unsafe extern "C" {
    fn malloc_zone_pressure_relief(zone: *mut std::ffi::c_void, goal: usize) -> usize;
}
#[cfg(all(target_os = "linux", target_env = "gnu"))]
unsafe extern "C" {
    fn malloc_trim(pad: usize) -> i32;
}

/// Asks the memory allocator to give freed memory back to the operating system. After a query that held gigabytes,
/// the allocator would otherwise keep them for later use, and the process would go on looking that large.
pub fn give_back() {
    #[cfg(target_os = "macos")]
    unsafe {
        malloc_zone_pressure_relief(std::ptr::null_mut(), 0);
    }
    #[cfg(all(target_os = "linux", target_env = "gnu"))]
    unsafe {
        malloc_trim(0);
    }
}

/// Every value a key has in a form or a query string.
fn form_values(body: &str, key: &str) -> Vec<String> {
    body.split('&').filter_map(|kv| {
        let (k, v) = kv.split_once('=')?;
        (url_decode(k) == key).then(|| url_decode(v))
    }).collect()
}

/// Answers one SPARQL query text: SPARQL JSON results for SELECT and ASK, N-Triples for CONSTRUCT and DESCRIBE.
pub fn answer(st: &Store, text: &str, limits: &eval::Limits) -> Result<String, String> {
    answer_in(st, text, &[], &[], eval::Format::Json, limits)
}

/// As `answer`, with the dataset of the SPARQL Protocol (see sparql::parse_in) and the format of the result.
pub fn answer_in(st: &Store, text: &str, default: &[String], named: &[String], format: eval::Format, limits: &eval::Limits) -> Result<String, String> {
    answer_as(st, text, default, named, format, GraphFormat::NTriples, limits)
}

/// The PREFIX lines of a query, for writing its triples.
fn prefixes_of(plan: &sparql::Plan) -> Vec<(String, String)> {
    match plan {
        sparql::Plan::Full(ast) => ast.prefixes.clone(),
        sparql::Plan::Fast(_) => Vec::new(),
    }
}

/// As `answer_in`. `graph_format`: how the triples of CONSTRUCT and DESCRIBE are written.
pub fn answer_as(st: &Store, text: &str, default: &[String], named: &[String], format: eval::Format, graph_format: GraphFormat,
                 limits: &eval::Limits) -> Result<String, String> {
    let q = sparql::parse_in(text, default, named)?;
    let a = eval::run_limited(st, &q, limits)?;
    if let (eval::Answer::Graph(triples), true) = (&a, graph_format != GraphFormat::NTriples) {
        return crate::graphout::text_of(triples, graph_format, &prefixes_of(&q), &st.prefixes.list);
    }
    let json = eval::to_text(st, &a, format);
    match eval::stopped() {
        Some(why) => Err(why),
        None => Ok(json),
    }
}

/// What a server is started with.
#[derive(Clone, Default)]
pub struct Config {
    /// the limits of every query
    pub limits: eval::Limits,
    /// The value of Access-Control-Allow-Origin on every answer: "*" or one origin. With it a web page of that
    /// origin (of any, for "*") can read the answers. None: the header is not sent.
    pub allow_origin: Option<String>,
    /// connections served at one time; one more is told that the server is busy. 0: no limit
    pub max_connections: usize,
    /// The keys of those who may use the endpoint. None at all: anyone may read, and nobody may change anything.
    pub keys: Vec<Key>,
    /// With keys: a request that only reads needs none.
    pub public_read: bool,
    /// A file that gets a line for every request.
    pub log: Option<PathBuf>,
    /// The text of each query goes into the log too (else its length and a short hash).
    pub log_queries: bool,
    /// Requests of one client address answered at one time, and requests it may begin in a minute. 0: no limit.
    pub per_client: usize,
    pub per_minute: usize,
    /// The database folder, for changes through the Graph Store Protocol.
    pub db: PathBuf,
    /// The bytes a file sent to /data may have, and the memory a change may use for sorting.
    pub max_upload: u64,
    pub sort_mb: usize,
    /// The addresses of the proxies in front of this server. A request from one of them is counted and logged
    /// under the client address the proxy names (X-Forwarded-For).
    pub trusted: Vec<IpAddr>,
}

/// An address as a proxy writes it in X-Forwarded-For: 192.0.2.1, 192.0.2.1:4711, 2001:db8::1, [2001:db8::1]:4711.
fn address_of(text: &str) -> Option<IpAddr> {
    let text = text.trim().trim_matches('"');
    text.parse::<IpAddr>().ok()
        .or_else(|| text.parse::<std::net::SocketAddr>().ok().map(|a| a.ip()))
        .or_else(|| text.strip_prefix('[').and_then(|t| t.strip_suffix(']')).and_then(|t| t.parse().ok()))
        .map(|a| a.to_canonical())
}

impl Config {
    /// The address a request is counted and logged under. `peer`: where the connection comes from. `forwarded`:
    /// the request's X-Forwarded-For lines, joined by commas. A proxy adds the address it got the request from at
    /// the end of that list, so the client is the last address in it that is not itself a trusted proxy. What a
    /// client wrote into the list itself stands before that and is never taken. From a peer that is not a
    /// trusted proxy the list is not looked at.
    fn client_of(&self, peer: Option<IpAddr>, forwarded: &str) -> Option<IpAddr> {
        let peer = peer.map(|p| p.to_canonical());
        match peer {
            Some(p) if self.trusted.contains(&p) => {}
            _ => return peer,
        }
        for part in forwarded.rsplit(',') {
            match address_of(part) {
                Some(a) if self.trusted.contains(&a) => continue,
                Some(a) => return Some(a),
                None => break, // a part that is no address: what stands before it is not to be believed either
            }
        }
        peer
    }
}

/// A key: the name of its holder for the log, whether it may change the database, and the SHA-256 of the key
/// itself in hexadecimal. The key is not kept.
#[derive(Clone)]
pub struct Key {
    pub name: String,
    pub write: bool,
    pub hash: String,
}

/// The connections served at one time when nothing else is asked for.
pub const DEFAULT_CONNECTIONS: usize = 64;
/// The bytes a request's first line and headers may have together, and the bytes of its body.
const HEAD_MAX: u64 = 256 << 10;
const BODY_MAX: usize = 16 << 20;
/// The time a client has to send its request, and the time one write of the answer may wait for the client.
const REQUEST_TIME: Duration = Duration::from_secs(30);
const WRITE_TIME: Duration = Duration::from_secs(30);
/// One read waits this long at most, so the time above is looked at often enough.
const READ_STEP: Duration = Duration::from_secs(5);
/// The connections that are being told "busy" at one time; more than these are closed without a word.
const REFUSALS: usize = 32;

impl Config {
    /// The header lines every answer gets beside its own.
    fn extra(&self) -> String {
        match &self.allow_origin {
            Some(o) => format!("Access-Control-Allow-Origin: {o}\r\n"),
            None => String::new(),
        }
    }
}

/// Is this a value for Access-Control-Allow-Origin: "*", or one origin such as https://example.org or
/// http://localhost:3000 (scheme, host and maybe a port; no path, no blank, nothing that would start a new header).
pub fn origin_ok(o: &str) -> bool {
    if o == "*" {
        return true;
    }
    let Some(rest) = o.strip_prefix("https://").or_else(|| o.strip_prefix("http://")) else { return false };
    !rest.is_empty() && rest.bytes().all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'-' | b':' | b'[' | b']'))
}

fn respond(c: &mut TcpStream, status: &str, kind: &str, body: &[u8], extra: &str) {
    SAID.set((status[..3.min(status.len())].parse().unwrap_or(0), body.len() as u64));
    let head = format!("HTTP/1.1 {status}\r\nContent-Type: {kind}\r\nContent-Length: {}\r\n{extra}Connection: close\r\n\r\n",
                       body.len());
    let _ = c.write_all(head.as_bytes());
    let _ = c.write_all(body);
    let _ = c.flush();
}

/// One line of a request's head, with its line end. Err: the status to answer with, or "" when the client is gone.
/// A read that times out is tried again until `until`; what came before it stays in the line.
fn head_line(reader: &mut BufReader<Take<TcpStream>>, until: Instant) -> Result<String, &'static str> {
    let mut line = Vec::new();
    loop {
        match reader.read_until(b'\n', &mut line) {
            Ok(_) if line.ends_with(b"\n") => return Ok(String::from_utf8_lossy(&line).into_owned()),
            // the end without a line end: the head is longer than allowed, or the client closed the connection
            Ok(_) => return Err(if reader.get_ref().limit() == 0 { "431 Request Header Fields Too Large" } else { "" }),
            Err(e) if matches!(e.kind(), std::io::ErrorKind::WouldBlock | std::io::ErrorKind::TimedOut) => {}
            Err(_) => return Err(""),
        }
        if Instant::now() >= until {
            return Err("408 Request Timeout");
        }
    }
}

/// What all connections share.
struct Shared {
    cfg: Config,
    /// the database being read; a change puts a new one here
    store: RwLock<Arc<Store>>,
    log: Option<Mutex<std::fs::File>>,
    clients: Mutex<HashMap<IpAddr, Client>>,
    /// held while a change is made: one at a time
    changing: Mutex<()>,
    uploads: AtomicU64,
}

/// What is known of one client address: its requests being answered now, and those begun in the minute that
/// started at `since`.
struct Client {
    running: usize,
    since: Instant,
    begun: usize,
}

/// One request being answered for a client address: counted off when dropped.
struct Turn<'a>(&'a Shared, Option<IpAddr>);

impl Drop for Turn<'_> {
    fn drop(&mut self) {
        if let (Some(ip), Ok(mut clients)) = (self.1, self.0.clients.lock()) {
            if let Some(c) = clients.get_mut(&ip) {
                c.running = c.running.saturating_sub(1);
            }
        }
    }
}

impl Shared {
    /// Counts a request of this address in. Err: it is over a limit, with the seconds after which to come again.
    fn enter(&self, ip: Option<IpAddr>) -> Result<Turn<'_>, u64> {
        let (per_client, per_minute) = (self.cfg.per_client, self.cfg.per_minute);
        let Some(ip) = ip else { return Ok(Turn(self, None)) };
        if per_client == 0 && per_minute == 0 {
            return Ok(Turn(self, None));
        }
        let Ok(mut clients) = self.clients.lock() else { return Ok(Turn(self, None)) };
        let now = Instant::now();
        if clients.len() > 10_000 {
            clients.retain(|_, c| c.running > 0 || now.duration_since(c.since) < Duration::from_secs(60));
        }
        let c = clients.entry(ip).or_insert(Client { running: 0, since: now, begun: 0 });
        if now.duration_since(c.since) >= Duration::from_secs(60) {
            c.since = now;
            c.begun = 0;
        }
        if per_minute > 0 && c.begun >= per_minute {
            return Err(60u64.saturating_sub(now.duration_since(c.since).as_secs()).max(1));
        }
        if per_client > 0 && c.running >= per_client {
            return Err(1);
        }
        c.begun += 1;
        c.running += 1;
        Ok(Turn(self, Some(ip)))
    }

    fn store(&self) -> Arc<Store> {
        Arc::clone(&self.store.read().unwrap_or_else(|e| e.into_inner()))
    }
}

/// What the log says of a request beside its status.
#[derive(Default)]
struct Note {
    /// the client's address when a trusted proxy named it
    client: Option<IpAddr>,
    method: String,
    target: String,
    who: String,
    /// of a query: its length and a short hash, or its text
    query: String,
}

/// Today's date and time in UTC, as 2026-12-14T10:32:02Z.
fn utc_now() -> String {
    let secs = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map_or(0, |d| d.as_secs());
    let (days, rest) = (secs / 86400, secs % 86400);
    // days since 1970-01-01 to a date (the civil calendar, by Howard Hinnant's method)
    let z = days as i64 + 719_468;
    let era = z.div_euclid(146_097);
    let doe = z.rem_euclid(146_097);
    let yoe = (doe - doe / 1460 + doe / 36_524 - doe / 146_096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let (d, m) = (doy - (153 * mp + 2) / 5 + 1, if mp < 10 { mp + 3 } else { mp - 9 });
    let y = yoe + era * 400 + (m <= 2) as i64;
    format!("{y:04}-{m:02}-{d:02}T{:02}:{:02}:{:02}Z", rest / 3600, rest % 3600 / 60, rest % 60)
}

/// Base64 to bytes; None when the text is not Base64.
fn base64(text: &str) -> Option<Vec<u8>> {
    let mut out = Vec::with_capacity(text.len() * 3 / 4);
    let (mut bits, mut have) = (0u32, 0);
    for b in text.bytes() {
        let v = match b {
            b'A'..=b'Z' => b - b'A',
            b'a'..=b'z' => b - b'a' + 26,
            b'0'..=b'9' => b - b'0' + 52,
            b'+' | b'-' => 62,
            b'/' | b'_' => 63,
            b'=' => break,
            _ => return None,
        };
        bits = (bits << 6) | v as u32;
        have += 6;
        if have >= 8 {
            have -= 8;
            out.push((bits >> have) as u8);
        }
    }
    Some(out)
}

/// The key a request shows, when it is one of the server's: "Authorization: Bearer KEY", or Basic with the key as
/// the password (the name before it is not looked at). The key is hashed and the hashes are compared in a time
/// that does not depend on where they differ.
fn key_of<'a>(cfg: &'a Config, authorization: &str) -> Option<&'a Key> {
    let (scheme, rest) = authorization.trim().split_once(' ')?;
    let given = match scheme.to_ascii_lowercase().as_str() {
        "bearer" => rest.trim().to_string(),
        "basic" => String::from_utf8(base64(rest.trim())?).ok()?.split_once(':')?.1.to_string(),
        _ => return None,
    };
    let hash = crate::hash::sha256(given.as_bytes());
    let mut found = None;
    for k in &cfg.keys {
        let same = k.hash.len() == hash.len() && k.hash.bytes().zip(hash.bytes()).fold(0u8, |d, (a, b)| d | (a ^ b)) == 0;
        if same {
            found = Some(k);
        }
    }
    found
}

/// May this request do what it asks? Ok: the name for the log ("-" when no key was needed). Err: the status, the
/// words and a header line to answer with.
fn allowed(cfg: &Config, authorization: &str, change: bool) -> Result<String, (&'static str, &'static str, &'static str)> {
    const ASK: &str = "WWW-Authenticate: Bearer realm=\"trigraph\"\r\nWWW-Authenticate: Basic realm=\"trigraph\"\r\n";
    if cfg.keys.is_empty() {
        return if change {
            Err(("403 Forbidden", "this endpoint only reads: it was started without keys, and a change needs a key that may write", ""))
        } else {
            Ok("-".to_string())
        };
    }
    match key_of(cfg, authorization) {
        Some(k) if !change || k.write => Ok(k.name.clone()),
        Some(_) => Err(("403 Forbidden", "this key may read, not change", "")),
        None if !change && cfg.public_read => Ok("-".to_string()),
        None if authorization.is_empty() => Err(("401 Unauthorized", "a key is needed: send it as Authorization: Bearer KEY", ASK)),
        None => Err(("401 Unauthorized", "this key is not known", ASK)),
    }
}

fn handle(c: TcpStream, shared: &Shared) {
    SAID.set((0, 0));
    let began = Instant::now();
    let peer = c.peer_addr().ok().map(|a| a.ip());
    let mut note = Note::default();
    answer_one(c, shared, peer, &mut note);
    if let Some(log) = &shared.log {
        let (status, bytes) = SAID.get();
        if status != 0 {
            let line = format!("{} {} {} {} {} {} {}ms {}b{}\n", utc_now(), note.client.or(peer).map_or("-".to_string(), |p| p.to_string()),
                               if note.who.is_empty() { "-" } else { &note.who }, note.method.chars().take(16).collect::<String>(),
                               note.target.split('?').next().unwrap_or("").chars().take(200).collect::<String>(),
                               status, began.elapsed().as_millis(), bytes, note.query);
            if let Ok(mut f) = log.lock() {
                let _ = f.write_all(line.as_bytes());
            }
        }
    }
}

fn answer_one(mut c: TcpStream, shared: &Shared, peer: Option<IpAddr>, note: &mut Note) {
    let cfg = &shared.cfg;
    let limits = &cfg.limits;
    let extra = cfg.extra();
    let extra = extra.as_str();
    let until = Instant::now() + REQUEST_TIME;
    let _ = c.set_read_timeout(Some(READ_STEP));
    let _ = c.set_write_timeout(Some(WRITE_TIME));
    let mut reader = BufReader::new(match c.try_clone() {
        Ok(x) => x.take(HEAD_MAX),
        Err(_) => return,
    });
    let refuse = |c: &mut TcpStream, status: &str| {
        if !status.is_empty() {
            respond(c, status, "text/plain", status.split_once(' ').map_or(status, |x| x.1).as_bytes(), extra);
        }
    };
    let line = match head_line(&mut reader, until) {
        Ok(l) => l,
        Err(status) => return refuse(&mut c, status),
    };
    let mut parts = line.split_whitespace();
    let method = parts.next().unwrap_or("").to_string();
    let target = parts.next().unwrap_or("/").to_string();
    let (mut length, mut ctype, mut accept) = (0usize, String::new(), String::new());
    let (mut authorization, mut expect, mut host, mut has_length) = (String::new(), false, String::new(), false);
    let (mut forwarded, mut forwarded_proto) = (String::new(), String::new());
    loop {
        let h = match head_line(&mut reader, until) {
            Ok(h) => h,
            Err(status) => return refuse(&mut c, status),
        };
        if h == "\r\n" || h == "\n" {
            break;
        }
        if let Some((k, v)) = h.split_once(':') {
            match k.trim().to_ascii_lowercase().as_str() {
                "content-length" => {
                    length = v.trim().parse().unwrap_or(usize::MAX);
                    has_length = true;
                }
                "content-type" => ctype = v.trim().to_ascii_lowercase(),
                "accept" => accept = v.trim().to_ascii_lowercase(),
                "authorization" => authorization = v.trim().to_string(),
                "expect" => expect = v.trim().eq_ignore_ascii_case("100-continue"),
                "host" => host = v.trim().to_string(),
                "x-forwarded-for" => {
                    if !forwarded.is_empty() {
                        forwarded.push(',');
                    }
                    forwarded.push_str(v.trim());
                }
                "x-forwarded-proto" => forwarded_proto = v.trim().to_ascii_lowercase(),
                _ => {}
            }
        }
    }
    note.method = method.clone();
    note.target = target.clone();
    // the client's address: the connection's, or behind a trusted proxy the one the proxy names
    let client = cfg.client_of(peer, &forwarded);
    let through_proxy = peer.is_some_and(|p| cfg.trusted.contains(&p.to_canonical()));
    if through_proxy {
        note.client = client;
    }
    // the limits for each client address
    let _turn = match shared.enter(client) {
        Ok(turn) => turn,
        Err(wait) => {
            respond(&mut c, "429 Too Many Requests", "text/plain", b"too many requests from this address; try again later",
                    &format!("Retry-After: {wait}\r\n{extra}"));
            return;
        }
    };
    // (the database as it is now, the head of the request being read; a change made from here on is not seen by
    // this request)
    let store = shared.store();
    let st: &Store = &store;
    if target.split('?').next() == Some("/data") {
        return graph_store(c, reader, shared, st, note, Request { method: &method, target: &target, length, has_length, ctype: &ctype,
                                                                  accept: &accept, authorization: &authorization, expect, host: &host,
                                                                  https: through_proxy && forwarded_proto == "https" });
    }
    if length > BODY_MAX {
        return refuse(&mut c, "413 Content Too Large");
    }
    // the body: no more than its length is read (what the reader holds already counts toward it)
    reader.get_mut().set_limit(length as u64);
    let mut body = vec![0u8; length];
    let mut got = 0;
    while got < length {
        match reader.read(&mut body[got..]) {
            Ok(0) => return, // closed by the client
            Ok(n) => got += n,
            Err(e) if matches!(e.kind(), std::io::ErrorKind::WouldBlock | std::io::ErrorKind::TimedOut | std::io::ErrorKind::Interrupted) => {}
            Err(_) => return,
        }
        if got < length && Instant::now() >= until {
            return refuse(&mut c, "408 Request Timeout");
        }
    }
    drop(reader); // (its copy of the connection is closed: one open file less while the query runs)
    let body = String::from_utf8_lossy(&body).into_owned();
    let (path, qs) = target.split_once('?').unwrap_or((&target, ""));
    if !matches!(path, "/" | "/sparql" | "/query" | "/update") {
        respond(&mut c, "404 Not Found", "text/plain", b"not found", extra);
        return;
    }
    if method == "OPTIONS" {
        // what a browser asks before it sends a POST from a page of another site
        let more = match &cfg.allow_origin {
            Some(_) => format!("{extra}Access-Control-Allow-Methods: GET, POST, OPTIONS\r\nAccess-Control-Allow-Headers: Content-Type, Accept, Authorization\r\nAccess-Control-Max-Age: 86400\r\nAllow: GET, POST, OPTIONS\r\n"),
            None => "Allow: GET, POST, OPTIONS\r\n".to_string(),
        };
        respond(&mut c, "204 No Content", "text/plain", b"", &more);
        return;
    }
    // an update (SPARQL 1.1 Protocol, 2.2): POST of application/sparql-update, or of a form with update=
    let update = match method.as_str() {
        "POST" if ctype.starts_with("application/sparql-update") => Some(body.clone()),
        "POST" if !ctype.starts_with("application/sparql-query") => form_value(&body, "update"),
        _ => None,
    };
    if update.is_some() || path == "/update" {
        if let Some(k) = key_of(cfg, &authorization) {
            note.who = k.name.clone();
        }
        let answer: Result<String, (&str, String, &str)> = (|| {
            let text = match update {
                Some(text) => text,
                None if method != "POST" => return Err(("405 Method Not Allowed", "an update is sent with POST".to_string(), "Allow: POST, OPTIONS\r\n")),
                None => return Err(("400 Bad Request", "no update: POST it as application/sparql-update, or as update= in a form".to_string(), "")),
            };
            if shared.log.is_some() {
                note.query = if cfg.log_queries {
                    format!(" {}", text.split_whitespace().collect::<Vec<_>>().join(" "))
                } else {
                    format!(" update:{}:{}", text.len(), &crate::hash::sha256(text.as_bytes())[..8])
                };
            }
            note.who = allowed(cfg, &authorization, true).map_err(|(status, words, more)| (status, words.to_string(), more))?;
            // a request with a mistake in its text is told so before it waits for anything
            crate::update::check(&text).map_err(|e| ("400 Bad Request", e, ""))?;
            let form = if ctype.starts_with("application/sparql-update") { "" } else { body.as_str() };
            let dataset = |key: &str| -> Vec<String> { form_values(qs, key).into_iter().chain(form_values(form, key)).collect() };
            let opt = crate::update::Options {
                limits: eval::Limits { seconds: limits.seconds, bytes: limits.bytes, cancel: None },
                sort_mb: cfg.sort_mb, files: false, using: dataset("using-graph-uri"), using_named: dataset("using-named-graph-uri"),
            };
            let Ok(_one) = shared.changing.try_lock() else {
                return Err(("409 Conflict", "another change is being made; try again when it is done".to_string(), "Retry-After: 5\r\n"));
            };
            let done = crate::update::run(&cfg.db, &text, &opt).map_err(|e| ("400 Bad Request", e, ""))?;
            // the server reads the database as it is now
            let new = Store::open(&cfg.db).map_err(|e| ("500 Internal Server Error", e, ""))?;
            let statements = new.quads;
            if let Ok(mut store) = shared.store.write() {
                *store = Arc::new(new);
            }
            let ops: Vec<String> = done.iter().map(|d| format!("{{\"operation\": \"{}\", \"removed\": {}, \"added\": {}}}", d.operation, d.removed, d.added)).collect();
            Ok(format!("{{\"operations\": [{}], \"statements\": {}}}\n", ops.join(", "), statements))
        })();
        match answer {
            Ok(text) => respond(&mut c, "200 OK", "application/json", text.as_bytes(), extra),
            Err((status, words, more)) => respond(&mut c, status, "text/plain", words.as_bytes(), &format!("{more}{extra}")),
        }
        return;
    }
    match allowed(cfg, &authorization, false) {
        Ok(who) => note.who = who,
        Err((status, words, more)) => {
            respond(&mut c, status, "text/plain", words.as_bytes(), &format!("{more}{extra}"));
            return;
        }
    }
    // the dataset the protocol names beside the query: in the address, and in a form that is posted
    let form = if method == "POST" && !ctype.starts_with("application/sparql-query") { body.as_str() } else { "" };
    let dataset = |key: &str| -> Vec<String> { form_values(qs, key).into_iter().chain(form_values(form, key)).collect() };
    let (default_graphs, named_graphs) = (dataset("default-graph-uri"), dataset("named-graph-uri"));
    // the format of the result: format=json, xml, csv or tsv in the address or the form, else the Accept header
    let format = dataset("format").first().and_then(|f| eval::Format::named(f)).unwrap_or_else(|| eval::Format::accepted(&accept));
    // the same for the triples of CONSTRUCT and DESCRIBE: N-Triples unless Turtle, RDF/XML or JSON-LD is asked for
    let graph_format = dataset("format").first().and_then(|f| GraphFormat::named(f)).filter(|f| !f.with_graphs())
        .or_else(|| GraphFormat::accepted(&accept)).unwrap_or_default();
    let query = match method.as_str() {
        "GET" => form_value(qs, "query"),
        "POST" if ctype.starts_with("application/sparql-query") => Some(body.clone()),
        "POST" => form_value(&body, "query").or_else(|| form_value(qs, "query")),
        _ => None,
    };
    let Some(query) = query else {
        respond(&mut c, "400 Bad Request", "text/plain", b"no query", extra);
        return;
    };
    if shared.log.is_some() {
        note.query = if cfg.log_queries {
            format!(" {}", query.split_whitespace().collect::<Vec<_>>().join(" "))
        } else {
            format!(" query:{}:{}", query.len(), &crate::hash::sha256(query.as_bytes())[..8])
        };
    }
    // While the query runs, a second thread watches the connection. When the client closes it, the query is told to
    // stop, so it does not go on using the processor and memory for an answer nobody reads.
    let cancel = Arc::new(AtomicBool::new(false));
    let done = Arc::new(AtomicBool::new(false));
    if let Ok(w) = c.try_clone() {
        let (cancel, done) = (Arc::clone(&cancel), Arc::clone(&done));
        thread::spawn(move || {
            let _ = w.set_read_timeout(Some(std::time::Duration::from_millis(200)));
            let mut one = [0u8; 1];
            while !done.load(Ordering::Relaxed) {
                match w.peek(&mut one) {
                    Ok(0) => {
                        cancel.store(true, Ordering::Relaxed); // closed by the client
                        break;
                    }
                    Ok(_) => thread::sleep(std::time::Duration::from_millis(200)), // more bytes sent: not read here
                    Err(e) if matches!(e.kind(), std::io::ErrorKind::WouldBlock | std::io::ErrorKind::TimedOut) => {}
                    Err(_) => {
                        cancel.store(true, Ordering::Relaxed);
                        break;
                    }
                }
            }
        });
    }
    let limits = eval::Limits { cancel: Some(Arc::clone(&cancel)), ..limits.clone() };
    let mut prefixes = Vec::new();
    let result = sparql::parse_in(&query, &default_graphs, &named_graphs).map_err(|e| ("400 Bad Request", e))
        .and_then(|q| {
            prefixes = prefixes_of(&q);
            eval::run_limited(st, &q, &limits).map_err(|e| {
                (if eval::stopped().is_some() { "503 Service Unavailable" } else { "400 Bad Request" }, e)
            })
        });
    let a = match result {
        Ok(a) => a,
        Err((status, e)) => {
            done.store(true, Ordering::Relaxed);
            if !cancel.load(Ordering::Relaxed) {
                respond(&mut c, status, "text/plain", e.as_bytes(), extra);
            }
            if eval::stopped().is_some() {
                give_back(); // the rows of the stopped query are freed by now
            }
            return;
        }
    };
    // triples in another format than N-Triples: written whole first, so that what the format cannot say is told
    // with a status of its own and not in the middle of an answer
    if let (eval::Answer::Graph(triples), true) = (&a, graph_format != GraphFormat::NTriples) {
        let written = graphout::text_of(triples, graph_format, &prefixes, &st.prefixes.list);
        done.store(true, Ordering::Relaxed);
        if !cancel.load(Ordering::Relaxed) {
            match written {
                Ok(text) => respond(&mut c, "200 OK", graph_format.media_type(), text.as_bytes(), extra),
                Err(e) => respond(&mut c, "406 Not Acceptable", "text/plain", e.as_bytes(), extra),
            }
        }
        return;
    }
    // An answer up to 64 KB goes out whole, with its length. A larger one goes out in chunks as it is written, so
    // its text is never held all at once.
    let kind = a.media_type(format);
    let mut out = String::new();
    let mut chunked = false;
    let mut gone = false;
    let chunk = |c: &mut TcpStream, text: &mut String, chunked: &mut bool, gone: &mut bool| {
        if !*gone {
            let mut ok = true;
            if !*chunked {
                let head = format!("HTTP/1.1 200 OK\r\nContent-Type: {kind}\r\nTransfer-Encoding: chunked\r\n{extra}Connection: close\r\n\r\n");
                ok = c.write_all(head.as_bytes()).is_ok();
            }
            ok = ok && c.write_all(format!("{:x}\r\n", text.len()).as_bytes()).is_ok()
                && c.write_all(text.as_bytes()).is_ok() && c.write_all(b"\r\n").is_ok();
            SAID.set((200, SAID.get().1 + text.len() as u64));
            *gone = !ok; // the client closed the connection: nothing more is sent
        }
        *chunked = true;
        text.clear();
    };
    {
        let mut c2 = match c.try_clone() {
            Ok(x) => x,
            Err(_) => return,
        };
        eval::write_answer(st, &a, format, &mut out, &mut |text| chunk(&mut c2, text, &mut chunked, &mut gone));
    }
    done.store(true, Ordering::Relaxed);
    let large = chunked;
    drop(a);
    if large {
        give_back();
    }
    if cancel.load(Ordering::Relaxed) {
        return;
    }
    if !chunked {
        respond(&mut c, "200 OK", kind, out.as_bytes(), extra);
    } else if !gone {
        if !out.is_empty() {
            let _ = c.write_all(format!("{:x}\r\n", out.len()).as_bytes());
            let _ = c.write_all(out.as_bytes());
            let _ = c.write_all(b"\r\n");
            SAID.set((200, SAID.get().1 + out.len() as u64));
        }
        let _ = c.write_all(b"0\r\n\r\n");
        let _ = c.flush();
    }
}

/// A request to /data, as far as its head says.
struct Request<'a> {
    method: &'a str,
    target: &'a str,
    length: usize,
    has_length: bool,
    ctype: &'a str,
    accept: &'a str,
    authorization: &'a str,
    expect: bool,
    host: &'a str,
    /// the client reached a trusted proxy over HTTPS
    https: bool,
}

/// Reads what a client is still sending and throws it away, for 3 seconds and 32 MB at the most. A request that is
/// refused before its file was read is answered after this: a connection closed with unread bytes on it is
/// broken off, and the client would see that and not the answer.
fn drain(reader: &mut BufReader<Take<TcpStream>>, length: usize) {
    let until = Instant::now() + Duration::from_secs(3);
    reader.get_mut().set_limit(length.min(32 << 20) as u64);
    let mut piece = vec![0u8; 1 << 16];
    let mut left = length.min(32 << 20);
    while left > 0 && Instant::now() < until {
        match reader.read(&mut piece) {
            Ok(0) => break,
            Ok(n) => left = left.saturating_sub(n),
            Err(e) if matches!(e.kind(), std::io::ErrorKind::WouldBlock | std::io::ErrorKind::TimedOut | std::io::ErrorKind::Interrupted) => {}
            Err(_) => break,
        }
    }
}

/// The SPARQL 1.1 Graph Store HTTP Protocol at /data?graph=IRI and /data?default: GET and HEAD give the graph, PUT
/// puts the file that is sent in its place, POST adds it, DELETE takes the graph out.
fn graph_store(mut c: TcpStream, reader: BufReader<Take<TcpStream>>, shared: &Shared, st: &Store, note: &mut Note, r: Request) {
    // (the reader of the request is here until the file was read from it, or thrown away)
    let reader = std::cell::RefCell::new(Some(reader));
    let cfg = &shared.cfg;
    let extra = cfg.extra();
    let extra = extra.as_str();
    // (a client that waits for "100 Continue" has not sent its file; any other has, or is sending it)
    let unread = if r.expect || !r.has_length { 0 } else { r.length };
    let say = |c: &mut TcpStream, status: &str, words: &str, more: &str| {
        if !status.starts_with('2') {
            if let Some(reader) = reader.borrow_mut().as_mut() {
                drain(reader, unread);
            }
        }
        respond(c, status, "text/plain", words.as_bytes(), &format!("{more}{extra}"))
    };
    let qs = r.target.split_once('?').map_or("", |x| x.1);
    if r.method == "OPTIONS" {
        let more = "Access-Control-Allow-Methods: GET, HEAD, PUT, POST, DELETE, OPTIONS\r\nAccess-Control-Allow-Headers: Content-Type, Accept, Authorization\r\n\
                    Access-Control-Max-Age: 86400\r\nAllow: GET, HEAD, PUT, POST, DELETE, OPTIONS\r\n";
        return say(&mut c, "204 No Content", "", more);
    }
    let change = matches!(r.method, "PUT" | "POST" | "DELETE");
    if !change && !matches!(r.method, "GET" | "HEAD") {
        return say(&mut c, "405 Method Not Allowed", "use GET, HEAD, PUT, POST or DELETE", "Allow: GET, HEAD, PUT, POST, DELETE, OPTIONS\r\n");
    }
    if let Some(k) = key_of(cfg, r.authorization) {
        note.who = k.name.clone(); // (also when the key may not do what is asked: the log says whose it was)
    }
    match allowed(cfg, r.authorization, change) {
        Ok(who) => note.who = who,
        Err((status, words, more)) => return say(&mut c, status, words, more),
    }
    // which graph: ?graph=IRI, or ?default
    let named = form_value(qs, "graph");
    let default = qs.split('&').any(|kv| kv == "default" || kv.starts_with("default="));
    let graph: Option<Term> = match (&named, default) {
        (Some(g), false) if crate::turtle::has_scheme(g) && crate::turtle::iri_fault(g).is_none() => Some(Term::Iri(g.clone())),
        (None, true) => None,
        (Some(_), false) => return say(&mut c, "400 Bad Request", "graph= must be a full IRI such as http://example.org/graph", ""),
        _ => return say(&mut c, "400 Bad Request", "say which graph: /data?graph=IRI, or /data?default", ""),
    };
    let id = match &graph {
        Some(g) => st.lookup(GRAPH, g),
        None => Some(0),
    };
    if !change {
        // GET, HEAD: the statements of the graph: N-Triples, or Turtle, RDF/XML or JSON-LD when asked for (by the
        // Accept line, or by format= in the address)
        let Some(id) = id else { return say(&mut c, "404 Not Found", "there is no such graph", "") };
        let format = form_value(qs, "format").and_then(|f| GraphFormat::named(&f)).filter(|f| !f.with_graphs())
            .or_else(|| GraphFormat::accepted(r.accept)).unwrap_or_default();
        let kind = format.media_type();
        if r.method == "HEAD" {
            SAID.set((200, 0));
            let _ = c.write_all(format!("HTTP/1.1 200 OK\r\nContent-Type: {kind}\r\n{extra}Connection: close\r\n\r\n").as_bytes());
            return;
        }
        // the head goes out with the first piece of text: until then the answer can still be a refusal
        let (mut began, mut gone) = (false, false);
        let written = graphout::write_store(st, Some(&[id]), format, &[], &mut |text| {
            if !began {
                began = true;
                SAID.set((200, 0));
                gone = c.write_all(format!("HTTP/1.1 200 OK\r\nContent-Type: {kind}\r\nTransfer-Encoding: chunked\r\n{extra}Connection: close\r\n\r\n").as_bytes()).is_err();
            }
            if !gone && !text.is_empty() {
                gone = c.write_all(format!("{:x}\r\n", text.len()).as_bytes()).is_err() || c.write_all(text.as_bytes()).is_err()
                    || c.write_all(b"\r\n").is_err();
                SAID.set((200, SAID.get().1 + text.len() as u64));
            }
            text.clear();
            !gone
        });
        match written {
            // (what was sent is not whole: the connection is closed without the last chunk, which tells the client so)
            Err(_) if began => {}
            Err(e) => return say(&mut c, "406 Not Acceptable", &e, ""),
            Ok(_) if !gone => {
                let _ = c.write_all(b"0\r\n\r\n");
                let _ = c.flush();
            }
            Ok(_) => {}
        }
        return;
    }
    // a change. The file that is sent goes to the disk beside the database, then the database is changed with it.
    let format = match r.ctype.split(';').next().unwrap_or("").trim() {
        _ if r.method == "DELETE" => builder::Format::Lines,
        "text/turtle" | "application/x-turtle" => builder::Format::Turtle,
        "application/n-triples" | "text/plain" => builder::Format::Lines,
        "application/rdf+xml" | "application/xml" => builder::Format::RdfXml,
        other => {
            let words = format!("a graph is sent as text/turtle, application/n-triples or application/rdf+xml, not {other:?}");
            return say(&mut c, "415 Unsupported Media Type", &words, "");
        }
    };
    if r.method != "DELETE" && !r.has_length {
        return say(&mut c, "411 Length Required", "say how long the file is (Content-Length)", "");
    }
    if r.length as u64 > cfg.max_upload {
        let words = format!("the file has {} bytes; this server takes {} at the most", r.length, cfg.max_upload);
        return say(&mut c, "413 Content Too Large", &words, "");
    }
    let Ok(_one) = shared.changing.try_lock() else {
        return say(&mut c, "409 Conflict", "another change is being made; try again when it is done", "Retry-After: 5\r\n");
    };
    // (now that no other change can be made: is the graph there, in the database as it is at this moment?)
    let now = shared.store();
    let id = match &graph {
        Some(g) => now.lookup(GRAPH, g),
        None => Some(0),
    };
    drop(now);
    if r.method == "DELETE" && id.is_none() {
        return say(&mut c, "404 Not Found", "there is no such graph", "");
    }
    let db = &cfg.db;
    let name = db.file_name().map_or_else(|| "db".to_string(), |n| n.to_string_lossy().into_owned());
    let sent = db.parent().unwrap_or_else(|| std::path::Path::new(".")).join(format!(
        ".{name}.sent-{}-{}", std::process::id(), shared.uploads.fetch_add(1, Ordering::Relaxed)));
    let mut added: Vec<builder::Source> = Vec::new();
    if r.method != "DELETE" && r.length > 0 {
        if r.expect {
            let _ = c.write_all(b"HTTP/1.1 100 Continue\r\n\r\n");
        }
        let mut from = reader.borrow_mut().take().unwrap();
        from.get_mut().set_limit(r.length as u64);
        let written = (|| -> std::io::Result<usize> {
            let mut f = std::io::BufWriter::with_capacity(1 << 20, std::fs::File::create(&sent)?);
            let mut piece = vec![0u8; 1 << 16];
            let (mut got, mut quiet) = (0usize, Instant::now());
            while got < r.length {
                match from.read(&mut piece) {
                    Ok(0) => break,
                    Ok(n) => {
                        f.write_all(&piece[..n])?;
                        got += n;
                        quiet = Instant::now();
                    }
                    Err(e) if matches!(e.kind(), std::io::ErrorKind::WouldBlock | std::io::ErrorKind::TimedOut | std::io::ErrorKind::Interrupted) => {
                        if quiet.elapsed() > Duration::from_secs(60) {
                            break; // nothing came for a minute
                        }
                    }
                    Err(e) => return Err(e),
                }
            }
            f.flush()?;
            Ok(got)
        })();
        match written {
            Ok(got) if got == r.length => {}
            Ok(_) => {
                let _ = std::fs::remove_file(&sent);
                return say(&mut c, "400 Bad Request", "the file did not arrive whole", "");
            }
            Err(e) => {
                let _ = std::fs::remove_file(&sent);
                return say(&mut c, "500 Internal Server Error", &format!("the file could not be kept: {e}"), "");
            }
        }
        // relative IRIs in the file are resolved against the graph's own IRI, or against this address
        let base = match &graph {
            Some(Term::Iri(g)) => g.clone(),
            _ => format!("{}://{}/data", if r.https { "https" } else { "http" }, if r.host.is_empty() { "localhost" } else { r.host }),
        };
        added.push(builder::Source { base: Some(base), graph: graph.clone(), ..builder::Source::file(sent.clone(), format) });
    }
    reader.borrow_mut().take();
    // PUT and DELETE empty the graph first
    let empties = r.method != "POST";
    let gone: Vec<Term> = if empties { graph.iter().cloned().collect() } else { Vec::new() };
    let done = builder::change(db, &added, &gone, empties && graph.is_none(), cfg.sort_mb)
        .and_then(|stats| Store::open(db).map(|new| (stats, new)));
    let _ = std::fs::remove_file(&sent);
    match done {
        Ok((stats, new)) => {
            if let Ok(mut store) = shared.store.write() {
                *store = Arc::new(new);
            }
            let status = if r.method != "DELETE" && id.is_none() { "201 Created" } else { "200 OK" };
            let words = format!("{{\"statements\": {}, \"added\": {}}}\n", stats.quads, stats.files.iter().skip(1).map(|f| f.statements).sum::<u64>());
            respond(&mut c, status, "application/json", words.as_bytes(), extra);
        }
        // what a reader says of the file that was sent is the sender's to mend
        Err(e) => say(&mut c, "400 Bad Request", &e, ""),
    }
}

/// One place among the connections served at a time (or among those being told "busy"): given back when dropped.
struct Slot(Arc<AtomicUsize>);

impl Drop for Slot {
    fn drop(&mut self) {
        self.0.fetch_sub(1, Ordering::Relaxed);
    }
}

/// Tells a client that the server is busy. Its request's head is read first (for 2 s at most), so that the client
/// gets the answer and not a broken connection.
fn busy(mut c: TcpStream, cfg: &Config) {
    let until = Instant::now() + Duration::from_secs(2);
    let _ = c.set_read_timeout(Some(Duration::from_millis(500)));
    let _ = c.set_write_timeout(Some(Duration::from_secs(2)));
    if let Ok(x) = c.try_clone() {
        let mut reader = BufReader::new(x.take(HEAD_MAX));
        while let Ok(h) = head_line(&mut reader, until) {
            if h == "\r\n" || h == "\n" {
                break;
            }
        }
    }
    let text = format!("the server is busy: it serves {} connections at a time. Try again.", cfg.max_connections);
    respond(&mut c, "503 Service Unavailable", "text/plain", text.as_bytes(), &format!("Retry-After: 1\r\n{}", cfg.extra()));
}

#[cfg(unix)]
unsafe extern "C" {
    fn getrlimit(what: i32, lim: *mut [u64; 2]) -> i32;
    fn setrlimit(what: i32, lim: *const [u64; 2]) -> i32;
}

/// Asks the system for at least `need` open files for this process (a connection takes up to three). Returns how
/// many it may have after that, when the system tells it.
fn open_files(need: u64) -> Option<u64> {
    // the number of "open files" in the systems' lists of limits
    #[cfg(target_os = "macos")]
    const FILES: i32 = 8;
    #[cfg(target_os = "linux")]
    const FILES: i32 = 7;
    #[cfg(any(target_os = "macos", target_os = "linux"))]
    {
        let mut lim = [0u64; 2]; // the limit now, and the highest this process may set
        // Safety: both calls read or write the two numbers handed to them and nothing else.
        if unsafe { getrlimit(FILES, &mut lim) } != 0 {
            return None;
        }
        if lim[0] < need {
            // (macOS takes no number above 10,240 here, whatever the highest says)
            let want = [need.min(lim[1]).min(10_240).max(lim[0]), lim[1]];
            if unsafe { setrlimit(FILES, &want) } == 0 {
                lim = want;
            }
        }
        Some(lim[0])
    }
    #[cfg(not(any(target_os = "macos", target_os = "linux")))]
    {
        let _ = need;
        None
    }
}

/// Serves the database at `addr` (for example 127.0.0.1:8772) until the process is stopped.
pub fn serve(st: Arc<Store>, addr: &str, cfg: Config) -> std::io::Result<()> {
    let listener = TcpListener::bind(addr)?;
    // open files: three for a connection at most, and some for the process itself
    let need = if cfg.max_connections == 0 { 10_240 } else { (cfg.max_connections + REFUSALS) as u64 * 3 + 64 };
    if let Some(have) = open_files(need) {
        if cfg.max_connections > 0 && have < need {
            eprintln!("trigraph serve: the system lets this process have {have} open files; {} connections at a time can need {need}. \
                       Raise the limit (ulimit -n) or lower --max-connections.", cfg.max_connections);
        }
    }
    let log = match &cfg.log {
        Some(path) => Some(Mutex::new(std::fs::OpenOptions::new().create(true).append(true).open(path)?)),
        None => None,
    };
    let shared = Arc::new(Shared { cfg: cfg.clone(), store: RwLock::new(st), log, clients: Mutex::new(HashMap::new()),
                                   changing: Mutex::new(()), uploads: AtomicU64::new(0) });
    let cfg = Arc::new(cfg);
    let (open, refusing) = (Arc::new(AtomicUsize::new(0)), Arc::new(AtomicUsize::new(0)));
    for conn in listener.incoming() {
        let Ok(c) = conn else {
            thread::sleep(Duration::from_millis(10)); // (no connection can be taken just now: not asked again at once)
            continue;
        };
        let cfg = Arc::clone(&cfg);
        // (only this thread adds to the numbers, so a look and then an addition cannot let one too many in)
        if cfg.max_connections > 0 && open.load(Ordering::Relaxed) >= cfg.max_connections {
            if refusing.load(Ordering::Relaxed) < REFUSALS {
                refusing.fetch_add(1, Ordering::Relaxed);
                let slot = Slot(Arc::clone(&refusing));
                let _ = thread::Builder::new().spawn(move || {
                    let _slot = slot;
                    busy(c, &cfg)
                });
            }
            continue; // (a connection that is not answered is closed here)
        }
        open.fetch_add(1, Ordering::Relaxed);
        let slot = Slot(Arc::clone(&open));
        let shared = Arc::clone(&shared);
        // (when the system gives no thread, the connection is closed and its place given back)
        let _ = thread::Builder::new().spawn(move || {
            let _slot = slot;
            handle(c, &shared)
        });
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_client_behind_a_proxy() {
        let ip = |t: &str| t.parse::<IpAddr>().unwrap();
        let cfg = |trusted: &[&str]| Config {
            limits: eval::Limits::default(), allow_origin: None, max_connections: 0, keys: Vec::new(), public_read: false, log: None,
            log_queries: false, per_client: 0, per_minute: 0, db: PathBuf::new(), max_upload: 0, sort_mb: 0,
            trusted: trusted.iter().map(|t| ip(t)).collect(),
        };
        let proxied = cfg(&["127.0.0.1", "10.0.0.2"]);
        let of = |c: &Config, peer: &str, list: &str| c.client_of(Some(ip(peer)), list).unwrap().to_string();
        // the proxy's own entry is the last; what the client wrote itself stands before it and is not taken
        assert_eq!(of(&proxied, "127.0.0.1", "203.0.113.7"), "203.0.113.7");
        assert_eq!(of(&proxied, "127.0.0.1", "1.1.1.1, 203.0.113.7"), "203.0.113.7");
        assert_eq!(of(&proxied, "127.0.0.1", "203.0.113.7, 10.0.0.2"), "203.0.113.7"); // two proxies in a row
        assert_eq!(of(&proxied, "127.0.0.1", "203.0.113.7:4711"), "203.0.113.7");
        assert_eq!(of(&proxied, "127.0.0.1", "[2001:db8::1]:4711"), "2001:db8::1");
        assert_eq!(of(&proxied, "127.0.0.1", "\"[2001:db8::1]\""), "2001:db8::1");
        assert_eq!(of(&proxied, "::ffff:127.0.0.1", "203.0.113.7"), "203.0.113.7"); // the proxy over a mapped address
        // nothing to go by: the proxy's address
        assert_eq!(of(&proxied, "127.0.0.1", ""), "127.0.0.1");
        assert_eq!(of(&proxied, "127.0.0.1", "203.0.113.7, unknown"), "127.0.0.1");
        assert_eq!(of(&proxied, "127.0.0.1", "10.0.0.2"), "127.0.0.1");
        // a peer that is no trusted proxy: the line is not looked at
        assert_eq!(of(&proxied, "198.51.100.9", "203.0.113.7"), "198.51.100.9");
        assert_eq!(of(&cfg(&[]), "127.0.0.1", "203.0.113.7"), "127.0.0.1");
    }

    #[test]
    fn decodes_forms() {
        assert_eq!(form_value("a=1&query=SELECT+%3Fs+WHERE+%7B%7D", "query").unwrap(), "SELECT ?s WHERE {}");
        assert_eq!(url_decode("100%"), "100%");
    }

    #[test]
    fn origins() {
        for good in ["*", "https://example.org", "http://localhost:3000", "https://a-b.example.org:8443", "http://[::1]:8080"] {
            assert!(origin_ok(good), "{good}");
        }
        for bad in ["", "example.org", "https://", "https://example.org/", "https://a b", "https://a\r\nX: y", "ftp://a", "*, *", "null"] {
            assert!(!origin_ok(bad), "{bad}");
        }
    }
}
