// Copyright (c) 2026 Rajat Kumar Mondal. SPDX-License-Identifier: AGPL-3.0-or-later
//! Reading gzip files (RFC 1952, with DEFLATE of RFC 1951), written for this engine: no other library is used.
//!
//! `Gunzip` wraps a reader of compressed bytes and is itself a reader of the bytes they stand for, so the readers
//! of N-Triples, Turtle and RDF/XML take a compressed file as they take a plain one. `open` looks at the first
//! two bytes of a file and wraps it when they say gzip, whatever the file is named.
//!
//! What is held: 64 KB of compressed bytes, and the last 32 KB of output (which DEFLATE refers back to) with up to
//! 256 KB of new output. The check sum and the length at the end of each member are compared with what came out;
//! a file that fails them, or ends early, gives an error. A file of several members one after the other (as some
//! tools write) is read as one, and zero bytes between and after members are passed over, as gzip itself does.
//! Other bytes after a member are an error: they may be a member whose beginning is damaged, and leaving them
//! unread would lose its data without a word.

use std::fs::File;
use std::io::{self, Read, Seek, SeekFrom};
use std::path::Path;

const WINDOW: usize = 32768;
/// How much new output is made at a time.
const STEP: usize = 256 << 10;
/// The longest thing one symbol can add.
const MATCH: usize = 258;
/// Codes up to this length are found with one look in a table.
const FAST: u32 = 10;

/// Opens a file for reading; when it is a gzip file, what is read is its content.
pub fn open(path: &Path) -> io::Result<Box<dyn Read>> {
    let mut file = File::open(path)?;
    let mut magic = [0u8; 2];
    let mut got = 0;
    while got < 2 {
        match file.read(&mut magic[got..])? {
            0 => break,
            n => got += n,
        }
    }
    file.seek(SeekFrom::Start(0))?;
    if got == 2 && magic == [0x1f, 0x8b] {
        Ok(Box::new(Gunzip::new(file)))
    } else {
        Ok(Box::new(file))
    }
}

/// What to say when reading a file ended in the error `said`. A damaged gzip file gives wrong text before its
/// check sum is reached, and a reader of that text stops at the first thing it cannot read. So a gzip file is then
/// unpacked to its end, to nowhere: when that fails, the damage is the true cause and is said instead.
pub fn explain(path: &Path, said: String) -> String {
    if said.contains("the gzip file is damaged") {
        return said;
    }
    let damage = (|| -> io::Result<()> {
        let mut file = File::open(path)?;
        let mut magic = [0u8; 2];
        if file.read(&mut magic)? != 2 || magic != [0x1f, 0x8b] {
            return Ok(());
        }
        file.seek(SeekFrom::Start(0))?;
        io::copy(&mut Gunzip::new(file), &mut io::sink()).map(|_| ())
    })();
    match damage {
        Err(e) if e.kind() == io::ErrorKind::InvalidData => format!("{e} (the reader stopped at: {said})"),
        _ => said,
    }
}

const fn crc_tables() -> [[u32; 256]; 8] {
    let mut t = [[0u32; 256]; 8];
    let mut n = 0;
    while n < 256 {
        let mut c = n as u32;
        let mut k = 0;
        while k < 8 {
            c = if c & 1 != 0 { 0xEDB8_8320 ^ (c >> 1) } else { c >> 1 };
            k += 1;
        }
        t[0][n] = c;
        n += 1;
    }
    let mut n = 0;
    while n < 256 {
        let mut c = t[0][n];
        let mut k = 1;
        while k < 8 {
            c = t[0][(c & 0xff) as usize] ^ (c >> 8);
            t[k][n] = c;
            k += 1;
        }
        n += 1;
    }
    t
}

static CRC: [[u32; 256]; 8] = crc_tables();

/// CRC-32 as gzip uses it, eight bytes at a time.
fn crc32(mut crc: u32, data: &[u8]) -> u32 {
    crc = !crc;
    let mut chunks = data.chunks_exact(8);
    for c in &mut chunks {
        let lo = u32::from_le_bytes([c[0], c[1], c[2], c[3]]) ^ crc;
        let hi = u32::from_le_bytes([c[4], c[5], c[6], c[7]]);
        crc = CRC[7][(lo & 0xff) as usize] ^ CRC[6][((lo >> 8) & 0xff) as usize] ^ CRC[5][((lo >> 16) & 0xff) as usize]
            ^ CRC[4][(lo >> 24) as usize] ^ CRC[3][(hi & 0xff) as usize] ^ CRC[2][((hi >> 8) & 0xff) as usize]
            ^ CRC[1][((hi >> 16) & 0xff) as usize] ^ CRC[0][(hi >> 24) as usize];
    }
    for b in chunks.remainder() {
        crc = CRC[0][((crc ^ *b as u32) & 0xff) as usize] ^ (crc >> 8);
    }
    !crc
}

/// A Huffman code: for each symbol its length in bits, in the canonical order DEFLATE prescribes.
struct Code {
    /// For the next FAST bits of input: the symbol and its length, as symbol << 4 | length; 0 when the code is
    /// longer than FAST bits.
    fast: Vec<u16>,
    /// For the longer codes: how many codes there are of each length, and the symbols in code order.
    count: [u16; 16],
    symbol: Vec<u16>,
}

impl Code {
    fn new() -> Code {
        Code { fast: vec![0; 1 << FAST], count: [0; 16], symbol: Vec::new() }
    }

    /// Builds the code from the lengths. `one_ok`: a code with a single symbol is allowed (distances).
    fn build(&mut self, lengths: &[u8], one_ok: bool) -> Result<(), &'static str> {
        self.count = [0; 16];
        for l in lengths {
            self.count[*l as usize] += 1;
        }
        self.count[0] = 0;
        // more codes than the lengths leave room for, or fewer
        let mut left = 1i32;
        for len in 1..16 {
            left = (left << 1) - self.count[len] as i32;
            if left < 0 {
                return Err("a code table of the compressed data names too many codes");
            }
        }
        let used: u32 = self.count.iter().map(|c| *c as u32).sum();
        if left > 0 && !(one_ok && used <= 1) {
            return Err("a code table of the compressed data is not complete");
        }
        let mut offs = [0u16; 16];
        for len in 1..15 {
            offs[len + 1] = offs[len] + self.count[len];
        }
        self.symbol.clear();
        self.symbol.resize(lengths.len(), 0);
        for (sym, l) in lengths.iter().enumerate() {
            if *l != 0 {
                self.symbol[offs[*l as usize] as usize] = sym as u16;
                offs[*l as usize] += 1;
            }
        }
        // the table for short codes: a code is written with its first bit lowest in the input, so it is turned round
        self.fast.iter_mut().for_each(|e| *e = 0);
        let (mut code, mut index) = (0u32, 0usize);
        for len in 1..=FAST {
            for _ in 0..self.count[len as usize] {
                let sym = self.symbol[index];
                index += 1;
                let turned = (code.reverse_bits() >> (32 - len)) as usize;
                let mut at = turned;
                while at < (1 << FAST) {
                    self.fast[at] = (sym << 4) | len as u16;
                    at += 1 << len;
                }
                code += 1;
            }
            code <<= 1;
        }
        Ok(())
    }
}

const LEN_BASE: [u16; 29] = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_MORE: [u8; 29] = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const DIST_BASE: [u16; 30] = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145,
                              8193, 12289, 16385, 24577];
const DIST_MORE: [u8; 30] = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];
const ORDER: [usize; 19] = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];

enum State {
    /// Before a member: its header is read next.
    Member,
    /// Before a block.
    Block,
    /// Inside a block that is stored as it is: bytes still to copy.
    Stored(usize),
    /// Inside a block of codes.
    Codes,
    /// After the last block of a member: the check sum and the length come next.
    End,
    /// Nothing more.
    Done,
}

pub struct Gunzip<R: Read> {
    src: R,
    input: Vec<u8>,
    pos: usize,
    len: usize,
    src_done: bool,
    /// Bits taken from the input and not used yet, the next one lowest.
    bits: u64,
    have: u32,
    /// Output: the last WINDOW bytes that were given out, then the new ones. `out[served..filled]` waits to be read.
    out: Vec<u8>,
    filled: usize,
    served: usize,
    state: State,
    last_block: bool,
    members: u64,
    crc: u32,
    size: u32,
    literal: Code,
    distance: Code,
    failed: Option<String>,
}

impl<R: Read> Gunzip<R> {
    pub fn new(src: R) -> Gunzip<R> {
        Gunzip {
            src, input: vec![0; 64 << 10], pos: 0, len: 0, src_done: false, bits: 0, have: 0,
            out: vec![0; WINDOW + STEP + MATCH + 8], filled: 0, served: 0, state: State::Member, last_block: false,
            members: 0, crc: 0, size: 0, literal: Code::new(), distance: Code::new(), failed: None,
        }
    }

    /// Takes more compressed bytes into `bits`, as many as fit. At the end of the input there are fewer.
    #[inline]
    fn refill(&mut self) -> io::Result<()> {
        while self.have <= 56 {
            if self.pos == self.len {
                if self.src_done {
                    return Ok(());
                }
                self.len = loop {
                    match self.src.read(&mut self.input) {
                        Ok(n) => break n,
                        Err(e) if e.kind() == io::ErrorKind::Interrupted => {}
                        Err(e) => return Err(e),
                    }
                };
                self.pos = 0;
                if self.len == 0 {
                    self.src_done = true;
                    return Ok(());
                }
            }
            if self.len - self.pos >= 8 {
                // eight bytes at once; those that do not fit are taken again the next time
                let word = u64::from_le_bytes(self.input[self.pos..self.pos + 8].try_into().unwrap());
                self.bits |= word << self.have;
                let took = (63 - self.have) >> 3;
                self.pos += took as usize;
                self.have += took * 8;
                return Ok(());
            }
            self.bits |= (self.input[self.pos] as u64) << self.have;
            self.pos += 1;
            self.have += 8;
        }
        Ok(())
    }

    fn bad<T>(what: &str) -> Result<T, String> {
        Err(format!("the gzip file is damaged: {what}"))
    }

    /// The next `n` bits (at most 32) as a number.
    fn take(&mut self, n: u32) -> Result<u32, String> {
        if self.have < n {
            self.refill().map_err(|e| e.to_string())?;
            if self.have < n {
                return Self::bad("it ends in the middle");
            }
        }
        let v = (self.bits & ((1u64 << n) - 1)) as u32;
        self.bits >>= n;
        self.have -= n;
        Ok(v)
    }

    /// The header of a member. Ok(false): the input ends here.
    fn member(&mut self) -> Result<bool, String> {
        loop {
            self.refill().map_err(|e| e.to_string())?;
            if self.have == 0 && self.members > 0 {
                return Ok(false);
            }
            // zero bytes after a member are filling
            if self.members > 0 && self.have >= 8 && (self.bits & 0xff) == 0 {
                self.take(8)?;
                continue;
            }
            break;
        }
        if self.have < 16 || (self.bits & 0xffff) != 0x8b1f {
            if self.members == 0 {
                return Self::bad("it does not begin as a gzip file does");
            }
            return Self::bad("after the packed data come bytes that are no gzip data");
        }
        self.take(16)?;
        if self.take(8)? != 8 {
            return Self::bad("it is packed in a way that is not known (only deflate is)");
        }
        let flags = self.take(8)?;
        self.take(32)?; // the time
        self.take(16)?; // extra flags and the system
        if flags & 4 != 0 {
            for _ in 0..self.take(16)? {
                self.take(8)?;
            }
        }
        for flag in [8, 16] {
            // the name of the file, and a comment: text up to a zero byte
            if flags & flag != 0 {
                while self.take(8)? != 0 {}
            }
        }
        if flags & 2 != 0 {
            self.take(16)?;
        }
        self.members += 1;
        self.crc = 0;
        self.size = 0;
        Ok(true)
    }

    /// The start of a block: its kind, and for a block of codes the two code tables.
    fn block(&mut self) -> Result<(), String> {
        self.last_block = self.take(1)? == 1;
        match self.take(2)? {
            0 => {
                let drop = self.have % 8;
                self.take(drop)?;
                let n = self.take(16)?;
                if self.take(16)? != (!n & 0xffff) {
                    return Self::bad("the length of a stored block does not agree with its check");
                }
                self.state = State::Stored(n as usize);
            }
            1 => {
                let mut lengths = [8u8; 288];
                lengths[144..256].fill(9);
                lengths[256..280].fill(7);
                self.literal.build(&lengths, false).map_err(|e| format!("the gzip file is damaged: {e}"))?;
                // the fixed distance code has 32 codes of 5 bits; the last two stand for nothing
                self.distance.build(&[5u8; 32], false).map_err(|e| format!("the gzip file is damaged: {e}"))?;
                self.state = State::Codes;
            }
            2 => {
                let nlit = self.take(5)? as usize + 257;
                let ndist = self.take(5)? as usize + 1;
                let ncode = self.take(4)? as usize + 4;
                if nlit > 286 || ndist > 30 {
                    return Self::bad("a block names more codes than there are");
                }
                let mut first = [0u8; 19];
                for k in 0..ncode {
                    first[ORDER[k]] = self.take(3)? as u8;
                }
                let mut pre = Code::new();
                pre.build(&first, false).map_err(|e| format!("the gzip file is damaged: {e}"))?;
                let mut lengths = [0u8; 286 + 30];
                let mut k = 0;
                while k < nlit + ndist {
                    let sym = self.symbol_of(&pre)?;
                    let (value, times) = match sym {
                        0..=15 => (sym as u8, 1),
                        16 => {
                            if k == 0 {
                                return Self::bad("a code table repeats a length before there is one");
                            }
                            (lengths[k - 1], 3 + self.take(2)? as usize)
                        }
                        17 => (0, 3 + self.take(3)? as usize),
                        _ => (0, 11 + self.take(7)? as usize),
                    };
                    if k + times > nlit + ndist {
                        return Self::bad("a code table is longer than it says");
                    }
                    lengths[k..k + times].fill(value);
                    k += times;
                }
                if lengths[256] == 0 {
                    return Self::bad("a block has no code for its end");
                }
                self.literal.build(&lengths[..nlit], false).map_err(|e| format!("the gzip file is damaged: {e}"))?;
                self.distance.build(&lengths[nlit..nlit + ndist], true).map_err(|e| format!("the gzip file is damaged: {e}"))?;
                self.state = State::Codes;
            }
            _ => return Self::bad("a block is of a kind that does not exist"),
        }
        Ok(())
    }

    /// The next symbol of a code table that is not one of the two of the block (used while those are read).
    fn symbol_of(&mut self, code: &Code) -> Result<u16, String> {
        self.refill().map_err(|e| e.to_string())?;
        let (sym, len) = decode(code, self.bits);
        if len == 0 || len > self.have {
            return Self::bad("it ends in the middle, or holds a code that is in no table");
        }
        self.bits >>= len;
        self.have -= len;
        Ok(sym)
    }

    /// Makes output until STEP new bytes are there, or the file ends.
    fn fill(&mut self) -> Result<(), String> {
        // everything was given out: keep the last WINDOW bytes, which the data may refer back to
        let keep = self.filled.min(WINDOW);
        self.out.copy_within(self.filled - keep..self.filled, 0);
        self.filled = keep;
        self.served = keep;
        let from = keep;
        let limit = keep + STEP;
        let done = self.run(limit);
        // what came out is checked member by member, also when the making of it ended in an error
        self.crc = crc32(self.crc, &self.out[from..self.filled]);
        self.size = self.size.wrapping_add((self.filled - from) as u32);
        done
    }

    fn run(&mut self, limit: usize) -> Result<(), String> {
        while self.filled < limit {
            match self.state {
                State::Done => return Ok(()),
                State::Member => {
                    if !self.member()? {
                        self.state = State::Done;
                        return Ok(());
                    }
                    self.state = State::Block;
                }
                State::Block => self.block()?,
                State::Stored(left) => {
                    if left == 0 {
                        self.state = if self.last_block { State::End } else { State::Block };
                        continue;
                    }
                    // whole bytes: first those already taken into `bits`, then straight from the input
                    let mut n = 0;
                    while n < left && self.filled < limit && self.have >= 8 {
                        self.out[self.filled] = self.bits as u8;
                        self.bits >>= 8;
                        self.have -= 8;
                        self.filled += 1;
                        n += 1;
                    }
                    if n < left && self.filled < limit && self.have == 0 {
                        // `bits` can hold the start of bytes that were not counted as taken (see refill); they are
                        // read from the input itself now, so that start is dropped
                        self.bits = 0;
                        if self.pos == self.len {
                            self.refill().map_err(|e| e.to_string())?;
                            if self.have == 0 {
                                return Self::bad("it ends in the middle");
                            }
                            self.state = State::Stored(left - n);
                            continue;
                        }
                        let take = (left - n).min(limit - self.filled).min(self.len - self.pos);
                        self.out[self.filled..self.filled + take].copy_from_slice(&self.input[self.pos..self.pos + take]);
                        self.pos += take;
                        self.filled += take;
                        n += take;
                    }
                    self.state = State::Stored(left - n);
                }
                State::Codes => self.codes(limit)?,
                State::End => {
                    let drop = self.have % 8;
                    self.take(drop)?;
                    // the sums are of everything this member gave; the bytes made in this call are not counted yet
                    return Err(String::new());
                }
            }
        }
        Ok(())
    }

    /// Symbols of a block of codes, until the block ends or `limit` bytes of output are reached.
    fn codes(&mut self, limit: usize) -> Result<(), String> {
        while self.filled < limit {
            self.refill().map_err(|e| e.to_string())?;
            let (sym, len) = decode(&self.literal, self.bits);
            if len == 0 || len > self.have {
                return Self::bad("it ends in the middle, or holds a code that is in no table");
            }
            self.bits >>= len;
            self.have -= len;
            if sym < 256 {
                self.out[self.filled] = sym as u8;
                self.filled += 1;
                continue;
            }
            if sym == 256 {
                self.state = if self.last_block { State::End } else { State::Block };
                return Ok(());
            }
            let k = sym as usize - 257;
            if k >= 29 {
                return Self::bad("it holds a length that does not exist");
            }
            // after the refill at least 56 bits were there; a length and a distance need 48 at the most
            let more = LEN_MORE[k] as u32;
            let length = LEN_BASE[k] as usize + (self.bits & ((1 << more) - 1)) as usize;
            self.bits >>= more;
            self.have = self.have.saturating_sub(more);
            let (dsym, dlen) = decode(&self.distance, self.bits);
            if dlen == 0 || dlen > self.have || dsym >= 30 {
                return Self::bad("it ends in the middle, or holds a distance that does not exist");
            }
            self.bits >>= dlen;
            self.have -= dlen;
            let more = DIST_MORE[dsym as usize] as u32;
            if more > self.have {
                return Self::bad("it ends in the middle");
            }
            let dist = DIST_BASE[dsym as usize] as usize + (self.bits & ((1 << more) - 1)) as usize;
            self.bits >>= more;
            self.have -= more;
            if dist > self.filled {
                return Self::bad("it refers back to before its beginning");
            }
            let from = self.filled - dist;
            if dist >= length {
                self.out.copy_within(from..from + length, self.filled);
            } else {
                // the piece overlaps what it writes: it repeats itself
                for i in 0..length {
                    self.out[self.filled + i] = self.out[from + i];
                }
            }
            self.filled += length;
        }
        Ok(())
    }

    /// The check sum and the length at the end of a member.
    fn finish_member(&mut self) -> Result<(), String> {
        let crc = self.take(32)?;
        let size = self.take(32)?;
        if crc != self.crc {
            return Self::bad("what came out of it does not have the check sum the file names");
        }
        if size != self.size {
            return Self::bad("what came out of it does not have the length the file names");
        }
        self.state = State::Member;
        Ok(())
    }
}

/// The next symbol of a code in the input bits, and its length; length 0 when no code fits.
#[inline]
fn decode(code: &Code, bits: u64) -> (u16, u32) {
    let e = code.fast[(bits & ((1 << FAST) - 1)) as usize];
    if e != 0 {
        return (e >> 4, (e & 15) as u32);
    }
    // a longer code: bit by bit, as the canonical order allows
    let (mut value, mut first, mut index) = (0i32, 0i32, 0i32);
    for len in 1..16u32 {
        value |= ((bits >> (len - 1)) & 1) as i32;
        let count = code.count[len as usize] as i32;
        if value - count < first {
            return (code.symbol[(index + (value - first)) as usize], len);
        }
        index += count;
        first = (first + count) << 1;
        value <<= 1;
    }
    (0, 0)
}

impl<R: Read> Read for Gunzip<R> {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        if buf.is_empty() {
            return Ok(0);
        }
        while self.served == self.filled {
            if let Some(e) = &self.failed {
                return Err(io::Error::new(io::ErrorKind::InvalidData, e.clone()));
            }
            if matches!(self.state, State::Done) {
                return Ok(0);
            }
            let made = self.fill();
            let made = match made {
                // the end of a member was reached: now that its output is counted, its sums are compared
                Err(e) if e.is_empty() => self.finish_member(),
                other => other,
            };
            if let Err(e) = made {
                // what was made before the error is still given out; the error comes with the next call
                self.failed = Some(e);
            }
        }
        let n = buf.len().min(self.filled - self.served);
        buf[..n].copy_from_slice(&self.out[self.served..self.served + n]);
        self.served += n;
        Ok(n)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn unhex(s: &str) -> Vec<u8> {
        (0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap()).collect()
    }

    fn all<R: Read>(mut r: R) -> io::Result<Vec<u8>> {
        let mut out = Vec::new();
        r.read_to_end(&mut out)?;
        Ok(out)
    }

    struct Slow<'a>(&'a [u8]);
    impl Read for Slow<'_> {
        fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
            if self.0.is_empty() {
                return Ok(0);
            }
            buf[0] = self.0[0];
            self.0 = &self.0[1..];
            Ok(1)
        }
    }

    include!("gzip_cases.rs");

    #[test]
    fn reads_gzip() {
        for (name, packed, length, sum) in cases() {
            let packed = unhex(packed);
            let plain = all(Gunzip::new(&packed[..])).unwrap_or_else(|e| panic!("{name}: {e}"));
            assert_eq!((plain.len(), crate::hash::sha256(&plain).as_str()), (length, sum), "{name}");
            assert_eq!(all(Gunzip::new(Slow(&packed))).unwrap(), plain, "{name}, a byte at a time");
            // a file cut short, at every place, is an error and never a shorter answer taken for the whole
            for cut in [1, 5, packed.len() / 2, packed.len() - 9, packed.len() - 4, packed.len() - 1] {
                if cut < packed.len() && name != "two members" && name != "bytes after the end" {
                    assert!(all(Gunzip::new(&packed[..cut])).is_err(), "{name} cut at {cut}");
                }
            }
        }
    }

    #[test]
    fn refuses_damage() {
        let (_, packed, _, _) = cases().into_iter().find(|c| c.0 == "codes of the block").unwrap();
        let good = unhex(packed);
        let n = good.len();
        for (what, at) in [("the check sum", n - 8), ("the length", n - 4), ("the data", n / 2), ("the kind of packing", 2)] {
            let mut bad = good.clone();
            bad[at] ^= 0x55;
            let e = all(Gunzip::new(&bad[..])).unwrap_err().to_string();
            assert!(e.contains("damaged"), "{what}: {e}");
        }
        assert!(all(Gunzip::new(&b"plain text"[..])).unwrap_err().to_string().contains("does not begin as a gzip file"));
        // bytes after the end that are neither zeros nor a further member: they could be a member with a damaged start
        let mut more = good.clone();
        more.extend_from_slice(b"\0\0\x1f\x8c\x08\0");
        assert!(all(Gunzip::new(&more[..])).unwrap_err().to_string().contains("no gzip data"));
        assert!(all(Gunzip::new(&b""[..])).is_err());
    }

    #[test]
    fn check_sum() {
        assert_eq!(crc32(0, b"123456789"), 0xCBF4_3926);
        assert_eq!(crc32(crc32(0, b"1234"), b"56789"), 0xCBF4_3926);
        assert_eq!(crc32(0, b""), 0);
    }
}
