// Copyright (c) 2026 Rajat Kumar Mondal. SPDX-License-Identifier: AGPL-3.0-or-later
//! The digests SPARQL names (MD5, SHA1, SHA256, SHA384, SHA512), as lower-case hex text.

use std::sync::OnceLock;

fn hex(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        out.push_str(&format!("{b:02x}"));
    }
    out
}

/// The message with its padding: a 1 bit, zeros, and the length in bits (8 or 16 bytes, little or big endian).
fn padded(data: &[u8], block: usize, big_endian: bool) -> Vec<u8> {
    let len_bytes = block / 8;
    let mut m = data.to_vec();
    m.push(0x80);
    while (m.len() + len_bytes) % block != 0 {
        m.push(0);
    }
    let bits = (data.len() as u128) * 8;
    if big_endian {
        m.extend_from_slice(&bits.to_be_bytes()[16 - len_bytes..]);
    } else {
        m.extend_from_slice(&bits.to_le_bytes()[..len_bytes]);
    }
    m
}

pub fn md5(data: &[u8]) -> String {
    const S: [u32; 64] = [
        7, 12, 17, 22, 7, 12, 17, 22, 7, 12, 17, 22, 7, 12, 17, 22, 5, 9, 14, 20, 5, 9, 14, 20, 5, 9, 14, 20, 5, 9, 14, 20,
        4, 11, 16, 23, 4, 11, 16, 23, 4, 11, 16, 23, 4, 11, 16, 23, 6, 10, 15, 21, 6, 10, 15, 21, 6, 10, 15, 21, 6, 10, 15, 21,
    ];
    let k: Vec<u32> = (0..64).map(|i| ((i as f64 + 1.0).sin().abs() * 4294967296.0) as u32).collect();
    let mut h: [u32; 4] = [0x67452301, 0xefcdab89, 0x98badcfe, 0x10325476];
    for chunk in padded(data, 64, false).chunks_exact(64) {
        let w: Vec<u32> = chunk.chunks_exact(4).map(|b| u32::from_le_bytes([b[0], b[1], b[2], b[3]])).collect();
        let [mut a, mut b, mut c, mut d] = h;
        for i in 0..64 {
            let (f, g) = match i / 16 {
                0 => ((b & c) | (!b & d), i),
                1 => ((d & b) | (!d & c), (5 * i + 1) % 16),
                2 => (b ^ c ^ d, (3 * i + 5) % 16),
                _ => (c ^ (b | !d), (7 * i) % 16),
            };
            let f = f.wrapping_add(a).wrapping_add(k[i]).wrapping_add(w[g]);
            a = d;
            d = c;
            c = b;
            b = b.wrapping_add(f.rotate_left(S[i]));
        }
        h = [h[0].wrapping_add(a), h[1].wrapping_add(b), h[2].wrapping_add(c), h[3].wrapping_add(d)];
    }
    hex(&h.iter().flat_map(|x| x.to_le_bytes()).collect::<Vec<u8>>())
}

pub fn sha1(data: &[u8]) -> String {
    let mut h: [u32; 5] = [0x67452301, 0xEFCDAB89, 0x98BADCFE, 0x10325476, 0xC3D2E1F0];
    for chunk in padded(data, 64, true).chunks_exact(64) {
        let mut w = [0u32; 80];
        for (i, b) in chunk.chunks_exact(4).enumerate() {
            w[i] = u32::from_be_bytes([b[0], b[1], b[2], b[3]]);
        }
        for i in 16..80 {
            w[i] = (w[i - 3] ^ w[i - 8] ^ w[i - 14] ^ w[i - 16]).rotate_left(1);
        }
        let [mut a, mut b, mut c, mut d, mut e] = h;
        for (i, wi) in w.iter().enumerate() {
            let (f, k) = match i / 20 {
                0 => ((b & c) | (!b & d), 0x5A827999),
                1 => (b ^ c ^ d, 0x6ED9EBA1),
                2 => ((b & c) | (b & d) | (c & d), 0x8F1BBCDC),
                _ => (b ^ c ^ d, 0xCA62C1D6u32),
            };
            let t = a.rotate_left(5).wrapping_add(f).wrapping_add(e).wrapping_add(k).wrapping_add(*wi);
            e = d;
            d = c;
            c = b.rotate_left(30);
            b = a;
            a = t;
        }
        h = [h[0].wrapping_add(a), h[1].wrapping_add(b), h[2].wrapping_add(c), h[3].wrapping_add(d), h[4].wrapping_add(e)];
    }
    hex(&h.iter().flat_map(|x| x.to_be_bytes()).collect::<Vec<u8>>())
}

/// The first primes, for the constants of SHA-2 (the fractional parts of their square and cube roots).
fn primes(n: usize) -> Vec<u64> {
    let mut out: Vec<u64> = Vec::new();
    let mut x = 2u64;
    while out.len() < n {
        if out.iter().all(|p| x % p != 0) {
            out.push(x);
        }
        x += 1;
    }
    out
}

/// The first `bits` bits of the fractional part of the `root`-th root of `p` (root 2 or 3), by whole-number search.
fn root_bits(p: u64, root: u32, bits: u32) -> u64 {
    // the largest r with r^root <= p * 2^(root*bits): r is floor(p^(1/root) * 2^bits)
    let target = primitive(p, root * bits);
    let (mut lo, mut hi) = (0u128, 1u128 << (bits + 8));
    while lo < hi {
        let mid = (lo + hi + 1) / 2;
        if power_le(mid, root, &target) { lo = mid } else { hi = mid - 1 }
    }
    (lo & ((1u128 << bits) - 1)) as u64
}

/// p * 2^shift as limbs of 64 bits, lowest first.
fn primitive(p: u64, shift: u32) -> Vec<u64> {
    let mut v = vec![0u64; (shift / 64 + 2) as usize];
    let (word, bit) = ((shift / 64) as usize, shift % 64);
    v[word] = p << bit;
    if bit > 0 {
        v[word + 1] = p >> (64 - bit);
    }
    v
}

/// r^root <= target, with numbers of several limbs.
fn power_le(r: u128, root: u32, target: &[u64]) -> bool {
    let mut acc: Vec<u64> = vec![1];
    let r = [r as u64, (r >> 64) as u64];
    for _ in 0..root {
        let mut next = vec![0u64; acc.len() + 2];
        for (i, a) in acc.iter().enumerate() {
            let mut carry = 0u128;
            for (j, b) in r.iter().enumerate() {
                let cur = next[i + j] as u128 + (*a as u128) * (*b as u128) + carry;
                next[i + j] = cur as u64;
                carry = cur >> 64;
            }
            let mut k = i + 2;
            while carry > 0 && k < next.len() {
                let cur = next[k] as u128 + carry;
                next[k] = cur as u64;
                carry = cur >> 64;
                k += 1;
            }
        }
        acc = next;
    }
    let n = acc.len().max(target.len());
    for i in (0..n).rev() {
        let (a, b) = (acc.get(i).copied().unwrap_or(0), target.get(i).copied().unwrap_or(0));
        if a != b {
            return a < b;
        }
    }
    true
}

/// The constants of SHA-256, and those of SHA-384 and SHA-512: worked out once.
fn k256() -> &'static (Vec<u32>, Vec<u32>) {
    static K: OnceLock<(Vec<u32>, Vec<u32>)> = OnceLock::new();
    K.get_or_init(|| {
        let ps = primes(64);
        (ps.iter().map(|p| root_bits(*p, 3, 32) as u32).collect(), ps[..8].iter().map(|p| root_bits(*p, 2, 32) as u32).collect())
    })
}

fn k512() -> &'static (Vec<u64>, Vec<u64>) {
    static K: OnceLock<(Vec<u64>, Vec<u64>)> = OnceLock::new();
    K.get_or_init(|| {
        let ps = primes(80);
        (ps.iter().map(|p| root_bits(*p, 3, 64)).collect(), ps[..16].iter().map(|p| root_bits(*p, 2, 64)).collect())
    })
}

pub fn sha256(data: &[u8]) -> String {
    let (k, start) = k256();
    let mut h: Vec<u32> = start.clone();
    for chunk in padded(data, 64, true).chunks_exact(64) {
        let mut w = [0u32; 64];
        for (i, b) in chunk.chunks_exact(4).enumerate() {
            w[i] = u32::from_be_bytes([b[0], b[1], b[2], b[3]]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1);
        }
        let mut v = [h[0], h[1], h[2], h[3], h[4], h[5], h[6], h[7]];
        for i in 0..64 {
            let s1 = v[4].rotate_right(6) ^ v[4].rotate_right(11) ^ v[4].rotate_right(25);
            let ch = (v[4] & v[5]) ^ (!v[4] & v[6]);
            let t1 = v[7].wrapping_add(s1).wrapping_add(ch).wrapping_add(k[i]).wrapping_add(w[i]);
            let s0 = v[0].rotate_right(2) ^ v[0].rotate_right(13) ^ v[0].rotate_right(22);
            let maj = (v[0] & v[1]) ^ (v[0] & v[2]) ^ (v[1] & v[2]);
            let t2 = s0.wrapping_add(maj);
            v = [t1.wrapping_add(t2), v[0], v[1], v[2], v[3].wrapping_add(t1), v[4], v[5], v[6]];
        }
        for i in 0..8 {
            h[i] = h[i].wrapping_add(v[i]);
        }
    }
    hex(&h.iter().flat_map(|x| x.to_be_bytes()).collect::<Vec<u8>>())
}

fn sha2_64(data: &[u8], start: [u64; 8], out_words: usize) -> String {
    let k = &k512().0;
    let mut h = start;
    for chunk in padded(data, 128, true).chunks_exact(128) {
        let mut w = [0u64; 80];
        for (i, b) in chunk.chunks_exact(8).enumerate() {
            w[i] = u64::from_be_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]]);
        }
        for i in 16..80 {
            let s0 = w[i - 15].rotate_right(1) ^ w[i - 15].rotate_right(8) ^ (w[i - 15] >> 7);
            let s1 = w[i - 2].rotate_right(19) ^ w[i - 2].rotate_right(61) ^ (w[i - 2] >> 6);
            w[i] = w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1);
        }
        let mut v = h;
        for i in 0..80 {
            let s1 = v[4].rotate_right(14) ^ v[4].rotate_right(18) ^ v[4].rotate_right(41);
            let ch = (v[4] & v[5]) ^ (!v[4] & v[6]);
            let t1 = v[7].wrapping_add(s1).wrapping_add(ch).wrapping_add(k[i]).wrapping_add(w[i]);
            let s0 = v[0].rotate_right(28) ^ v[0].rotate_right(34) ^ v[0].rotate_right(39);
            let maj = (v[0] & v[1]) ^ (v[0] & v[2]) ^ (v[1] & v[2]);
            let t2 = s0.wrapping_add(maj);
            v = [t1.wrapping_add(t2), v[0], v[1], v[2], v[3].wrapping_add(t1), v[4], v[5], v[6]];
        }
        for i in 0..8 {
            h[i] = h[i].wrapping_add(v[i]);
        }
    }
    hex(&h[..out_words].iter().flat_map(|x| x.to_be_bytes()).collect::<Vec<u8>>())
}

pub fn sha512(data: &[u8]) -> String {
    let mut start = [0u64; 8];
    start.copy_from_slice(&k512().1[..8]);
    sha2_64(data, start, 8)
}

pub fn sha384(data: &[u8]) -> String {
    // the square roots of the ninth to the sixteenth prime
    let mut start = [0u64; 8];
    start.copy_from_slice(&k512().1[8..]);
    sha2_64(data, start, 6)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn known_digests() {
        assert_eq!(md5(b"abc"), "900150983cd24fb0d6963f7d28e17f72");
        assert_eq!(md5(b""), "d41d8cd98f00b204e9800998ecf8427e");
        assert_eq!(sha1(b"abc"), "a9993e364706816aba3e25717850c26c9cd0d89d");
        assert_eq!(sha256(b"abc"), "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
        assert_eq!(sha384(b"abc"), "cb00753f45a35e8bb5a03d699ac65007272c32ab0eded1631a8b605a43ff5bed8086072ba1e7cc2358baeca134c825a7");
        assert_eq!(sha512(b"abc"), "ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f");
        let long = vec![b'a'; 1000];
        assert_eq!(sha256(&long), "41edece42d63e8d9bf515a9ba6932e1c20cbc9f5a5d134645adb5db1b9737ea3");
    }
}
