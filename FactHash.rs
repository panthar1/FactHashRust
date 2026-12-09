// FactHash.rs — Copyright 2011-2026 Bobby Kramer
// Licensed under the Apache License, Version 2.0 — see LICENSE and NOTICE
//
// Rust port of FactHash.py. Digests match the Python 3 implementation.
//
// Usage (same calls as `from FactHash import FactHash`):
//   use facthash::FactHash;
//   let h = FactHash::new(); // Python: h = FactHash()
//   println!("{}", h.facthash_digest_string("hello"));

use num_bigint::{BigInt, Sign};
use std::fs::File;
use std::io::{ErrorKind, Read};
use std::sync::Mutex;

/// Default block size, in bytes. Python: `BLOCK_SIZE_BYTES`.
pub const BLOCK_SIZE_BYTES: usize = 256;

/// `facts[k] == (k + 1)!`. Grown to cover (B+1)*256^B for the largest B seen.
static FACTS: Mutex<Vec<BigInt>> = Mutex::new(Vec::new());

/// FactHash — factoradic mix hash.
///
/// Python: `h = FactHash()` or `h = FactHash(block_size_bytes=n)`.
#[derive(Clone, Debug)]
pub struct FactHash {
    /// Python instance attribute `BLOCK_SIZE_BYTES`.
    pub block_size_bytes: usize,
}

impl Default for FactHash {
    fn default() -> Self {
        Self::new()
    }
}

impl FactHash {
    /// Python: `FactHash()` / `FactHash(block_size_bytes=None)`.
    pub fn new() -> Self {
        Self::with_block_size(BLOCK_SIZE_BYTES)
    }

    /// Python: `FactHash(block_size_bytes=block_size_bytes)`.
    pub fn with_block_size(block_size_bytes: usize) -> Self {
        Self { block_size_bytes }
    }

    fn find_coefficient(k: &BigInt, total: &BigInt) -> BigInt {
        total / k
    }

    /// Largest `m` with `m! <= total`. Returns 0 when `total <= 0`.
    fn factorial_add_until_hits_total(&self, total: &BigInt) -> usize {
        if total.sign() != Sign::Plus {
            return 0;
        }
        ensure_facts(self.block_size_bytes);
        let facts = FACTS.lock().expect("facts lock");
        highest_m(&facts, total)
    }

    /// Python: `_FactHash__to_hex`. Latin-1, lowercase hex. Empty input is `""`.
    pub fn to_hex(&self, s: &str) -> String {
        if s.is_empty() {
            return String::new();
        }
        bytes_to_hex(&encode_latin1(s))
    }

    /// Python: `_FactHash__create_facts`. Index `k` holds `(k + 1)!`.
    /// Sized past `(B+1)*256^B`; grows if a larger B is requested later.
    pub fn create_facts(&self) -> Vec<BigInt> {
        ensure_facts(self.block_size_bytes);
        FACTS.lock().expect("facts lock").clone()
    }

    /// Python: `_FactHash__unique_val`. `((a + 1) * x) + y + 1`.
    pub fn unique_val(
        &self,
        x: impl Into<BigInt>,
        y: impl Into<BigInt>,
        a: impl Into<BigInt>,
    ) -> BigInt {
        let x = x.into();
        let y = y.into();
        let a = a.into();
        ((&a + 1) * &x) + &y + 1
    }

    /// Python: `factoradic_coefficients`.
    /// Returns `(m, [c_m, c_{m-1}, ..., c_1])` for `n >= 0`.
    pub fn factoradic_coefficients(&self, n: impl Into<BigInt>) -> (usize, Vec<BigInt>) {
        let n = n.into();
        if n.sign() != Sign::Plus {
            return (0, Vec::new());
        }
        ensure_facts(self.block_size_bytes);
        let facts = FACTS.lock().expect("facts lock");
        let m = highest_m(&facts, &n);
        let mut coeffs = Vec::with_capacity(m);
        let mut rem = n;
        for k in (1..=m).rev() {
            let fk = &facts[k - 1];
            let c = Self::find_coefficient(fk, &rem);
            rem -= fk * &c;
            coeffs.push(c);
        }
        (m, coeffs)
    }

    /// Python: `reconstruct_from_factoradic`. Inverse of [`factoradic_coefficients`].
    pub fn reconstruct_from_factoradic(&self, coeffs_high_to_low: &[BigInt]) -> BigInt {
        let m = coeffs_high_to_low.len();
        let mut total = BigInt::from(0);
        for (i, c) in coeffs_high_to_low.iter().enumerate() {
            let k = m - i;
            let mut fk = BigInt::from(1);
            for j in 2..=k {
                fk *= j as u32;
            }
            total += c * &fk;
        }
        total
    }

    /// Python: `_FactHash__injective_block_int`.
    /// `N = L * 256^B + body`.
    pub fn injective_block_int(&self, hex_str: &str) -> BigInt {
        let mut h = hex_str.replace("0x", "").replace('L', "");
        if h.len() % 2 == 1 {
            h.insert(0, '0');
        }
        let mut raw = if h.is_empty() {
            Vec::new()
        } else {
            decode_hex(&h)
        };
        let b = self.block_size_bytes;
        if raw.len() > b {
            raw.truncate(b);
        }
        let l = raw.len();
        let body = if l == 0 {
            if b == 0 {
                vec![0x80]
            } else {
                let mut v = vec![0u8; b];
                v[0] = 0x80;
                v
            }
        } else {
            raw.resize(b, 0);
            raw
        };
        let body_int = BigInt::from_bytes_be(Sign::Plus, &body);
        (BigInt::from(l as u128) << (8 * b)) | body_int
    }

    /// Python: `format_kappa(block_digest(...))`.
    pub fn find_coe_hex_string(&self, n_in: &str) -> String {
        format_kappa(&self.block_digest(n_in))
    }

    /// Single-block digest as an integer (format with `format_kappa` later).
    pub fn block_digest(&self, n_in: &str) -> BigInt {
        let n = n_in.replace("0x", "").replace('L', "");
        let original_hex_len = n.len();
        let mut coe_mult = if n.is_empty() {
            BigInt::from(0)
        } else {
            parse_hex(&n)
        };
        let tmp_n = coe_mult.clone();
        let n_int = self.injective_block_int(&n);
        let highest_tmp_fact = self.factorial_add_until_hits_total(&n_int);
        let digits = factoradic_digits(&n_int, highest_tmp_fact);
        if highest_tmp_fact > 0 {
            coe_mult = chain_unique_vals(&coe_mult, &digits);
        }

        // (B5) m=0: kappa = -(len+1). m>=1: kappa = M0 - (2*n0*m + 1).
        let kappa = if highest_tmp_fact == 0 {
            -BigInt::from(original_hex_len + 1)
        } else {
            &coe_mult - ((&tmp_n * 2 * BigInt::from(highest_tmp_fact as u64)) + 1)
        };
        do_xor_on_hex(&format_kappa(&kappa), &n)
    }

    /// Python: `facthash_digest_number(input_num)`.
    ///
    /// `input_num` is a non-negative integer (`i32`, `i64`, `u64`, [`BigInt`], …).
    /// Negative values raise in Python and panic here.
    pub fn facthash_digest_number(&self, input_num: impl Into<BigInt>) -> String {
        let input_num = input_num.into();
        if input_num.sign() == Sign::Minus {
            panic!("facthash_digest_number does not accept negative integers");
        }
        let hk = input_num.to_str_radix(16);
        format_kappa(&self.block_digest(&hk))
    }

    /// Python: `facthash_digest_string(str_input)`.
    ///
    /// The string is encoded as Latin-1 (code points 0..=255), same as Python.
    pub fn facthash_digest_string(&self, str_input: &str) -> String {
        let c = self.to_hex(str_input);
        let block_hex = self.block_size_bytes.saturating_mul(2);
        if c.len() <= block_hex {
            return format_kappa(&self.block_digest(&c));
        }
        if block_hex == 0 {
            // Python slices an empty block forever. Refuse instead of hanging.
            panic!("FactHash block_size_bytes=0 cannot digest a non-empty string");
        }
        let mut result = BigInt::from(0);
        let mut first = true;
        let mut offset = 0;
        while offset < c.len() {
            let end = (offset + block_hex).min(c.len());
            let block_k = self.block_digest(&c[offset..end]);
            if first {
                result = block_k;
                first = false;
            } else {
                result = fold_block(&result, &block_k);
            }
            offset = end;
        }
        format_kappa(&result)
    }

    /// Python: `facthash_digest_file(file_input)`.
    ///
    /// `None` in Python (file missing or unreadable) is [`None`] here.
    /// An empty file hashes to `"0"`, which is not the empty-string digest.
    pub fn facthash_digest_file(&self, file_input: &str) -> Option<String> {
        let mut file = File::open(file_input).ok()?;
        if self.block_size_bytes == 0 {
            return Some(format_kappa(&BigInt::from(0)));
        }
        let mut result = BigInt::from(0);
        let mut first = true;
        let mut buf = vec![0u8; self.block_size_bytes];
        loop {
            let n = read_chunk(&mut file, &mut buf)?;
            if n == 0 {
                break;
            }
            let hex = bytes_to_hex(&buf[..n]);
            let block_k = self.block_digest(&hex);
            if first {
                result = block_k;
                first = false;
            } else {
                result = fold_block(&result, &block_k);
            }
        }
        Some(format_kappa(&result))
    }
}

/// Python multi-block: `(result * (block_k | 1) + block_k) & ((1 << W) - 1)`
/// with `W = max(1, bit_length(result), bit_length(block_k))`.
fn fold_block(result: &BigInt, block_k: &BigInt) -> BigInt {
    let wr = result.bits();
    let wk = block_k.bits();
    let w = wr.max(wk).max(1);
    let mask = (BigInt::from(1) << w) - 1;
    let odd = block_k | BigInt::from(1);
    (result * odd + block_k) & mask
}

/// Factoradic digits of `n >= 0` with `m` places: `digits[k - 1]` is the
/// coefficient of k!.  These are the remainders of dividing by 2, 3, 4, ...,
/// the same digits Python takes greedily from the top place down.  Consecutive
/// divisors are combined while their product fits in 32 bits, so one pass over
/// the 32-bit words divides by several of them.
fn factoradic_digits(n: &BigInt, m: usize) -> Vec<u32> {
    let mut words = n.magnitude().to_u32_digits();
    let mut digits = Vec::with_capacity(m);
    let mut place = 1usize;
    while place <= m {
        let mut divisor = (place + 1) as u64;
        let mut group = 1usize;
        while place + group <= m && divisor * (place + group + 1) as u64 <= u32::MAX as u64 {
            divisor *= (place + group + 1) as u64;
            group += 1;
        }
        let mut remainder = 0u64;
        for word in words.iter_mut().rev() {
            let current = (remainder << 32) | *word as u64;
            *word = (current / divisor) as u32;
            remainder = current % divisor;
        }
        while words.last() == Some(&0) {
            words.pop();
        }
        for i in 0..group {
            let d = (place + i + 1) as u64;
            digits.push((remainder % d) as u32);
            remainder /= d;
        }
        place += group;
    }
    digits
}

/// Python's loop `coe_mult = coe_mult * unique_val(c_k, k, m) + 1` for k = m down
/// to 1, where unique_val = c_k·(m + 1) + k + 1.  Consecutive steps s ↦ s·u + 1
/// compose to s ↦ s·mul + add, so several are applied per pass while `mul` fits
/// in 64 bits.
fn chain_unique_vals(start: &BigInt, digits: &[u32]) -> BigInt {
    let m = digits.len() as u64;
    let mut words = start.magnitude().to_u64_digits();
    let mut place = digits.len();
    while place > 0 {
        let mut mul = 1u64;
        let mut add = 0u64;
        while place > 0 {
            let u = digits[place - 1] as u64 * (m + 1) + place as u64 + 1;
            match mul.checked_mul(u) {
                Some(next) => {
                    // add < mul, so add·u + 1 <= mul·u and fits.
                    add = add * u + 1;
                    mul = next;
                    place -= 1;
                }
                None => break,
            }
        }
        let mut carry = add as u128;
        for word in words.iter_mut() {
            let current = *word as u128 * mul as u128 + carry;
            *word = current as u64;
            carry = current >> 64;
        }
        if carry != 0 {
            words.push(carry as u64);
        }
    }
    let halves: Vec<u32> = words
        .iter()
        .flat_map(|&w| [w as u32, (w >> 32) as u32])
        .collect();
    BigInt::from_biguint(Sign::Plus, num_bigint::BigUint::new(halves))
}

fn highest_m(facts: &[BigInt], total: &BigInt) -> usize {
    let mut lo: i32 = 0;
    let mut hi: i32 = facts.len() as i32 - 1;
    let mut ans = 0usize;
    while lo <= hi {
        let mid = ((lo + hi) / 2) as usize;
        if &facts[mid] <= total {
            ans = mid + 1;
            lo = mid as i32 + 1;
        } else {
            hi = mid as i32 - 1;
        }
    }
    ans
}

/// Build/extend the factorial table until the last entry exceeds `limit`.
fn ensure_facts(block_size_bytes: usize) {
    let limit = BigInt::from(block_size_bytes + 1) << (8 * block_size_bytes);
    let mut facts = FACTS.lock().expect("facts lock");
    if let Some(last) = facts.last() {
        if last > &limit {
            return;
        }
    }
    let (mut i, mut tmp) = if facts.is_empty() {
        (1usize, BigInt::from(1))
    } else {
        (facts.len() + 1, facts.last().unwrap().clone())
    };
    loop {
        tmp *= i;
        facts.push(tmp.clone());
        if tmp > limit {
            break;
        }
        i += 1;
    }
}

/// Python: `_FactHash__format_kappa`.
pub fn format_kappa(kappa: &BigInt) -> String {
    match kappa.sign() {
        Sign::Minus => format!("-{}", (-kappa).to_str_radix(16)),
        _ => kappa.to_str_radix(16),
    }
}

fn parse_kappa(num: &str) -> BigInt {
    let num = num.replace("0x", "").replace('L', "");
    if num.is_empty() {
        return BigInt::from(0);
    }
    if let Some(rest) = num.strip_prefix('-') {
        -parse_hex(rest)
    } else {
        parse_hex(&num)
    }
}

/// 2011 combiner: XOR kappa with the message hex tiled to kappa's hex width.
fn do_xor_on_hex(num: &str, blk: &str) -> BigInt {
    if blk.is_empty() {
        return parse_kappa(num);
    }
    let width = num.len();
    let mut tiled = blk.to_string();
    while tiled.len() <= width {
        tiled = tiled.repeat(2);
    }
    parse_hex(&tiled[..width]) ^ parse_kappa(num)
}

fn parse_hex(s: &str) -> BigInt {
    BigInt::parse_bytes(s.as_bytes(), 16)
        .unwrap_or_else(|| panic!("invalid hexadecimal integer: {s}"))
}

fn encode_latin1(s: &str) -> Vec<u8> {
    s.chars()
        .map(|c| {
            let u = u32::from(c);
            if u > 255 {
                panic!(
                    "FactHash strings must be Latin-1 (U+0000..=U+00FF); got U+{u:04X}"
                );
            }
            u as u8
        })
        .collect()
}

fn bytes_to_hex(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0f) as usize] as char);
    }
    out
}

fn decode_hex(h: &str) -> Vec<u8> {
    fn val(c: u8) -> u8 {
        match c {
            b'0'..=b'9' => c - b'0',
            b'a'..=b'f' => c - b'a' + 10,
            b'A'..=b'F' => c - b'A' + 10,
            _ => panic!("non-hex digit in block"),
        }
    }
    let b = h.as_bytes();
    assert!(b.len() % 2 == 0, "hex length must be even");
    let mut out = Vec::with_capacity(b.len() / 2);
    let mut i = 0;
    while i < b.len() {
        out.push((val(b[i]) << 4) | val(b[i + 1]));
        i += 2;
    }
    out
}

fn read_chunk(file: &mut File, buf: &mut [u8]) -> Option<usize> {
    let mut filled = 0;
    while filled < buf.len() {
        match file.read(&mut buf[filled..]) {
            Ok(0) => break,
            Ok(n) => filled += n,
            Err(e) if e.kind() == ErrorKind::Interrupted => continue,
            Err(_) => return None,
        }
    }
    Some(filled)
}

#[cfg(test)]
mod python_parity {
    use super::FactHash;
    use num_bigint::BigInt;
    use std::fs;

    fn latin1(bytes: &[u8]) -> String {
        bytes.iter().copied().map(char::from).collect()
    }

    #[test]
    fn file_digest_matches_the_same_bytes_as_a_string() {
        let h = FactHash::new();
        let dir = std::env::temp_dir();
        let small = dir.join("facthash_rust_small.bin");
        let empty = dir.join("facthash_rust_empty.bin");
        let bytes = [0u8, 1, 2, 255];
        fs::write(&small, bytes).unwrap();
        fs::write(&empty, b"").unwrap();
        let from_file = h.facthash_digest_file(small.to_str().unwrap()).unwrap();
        assert_eq!(from_file, h.facthash_digest_string(&latin1(&bytes)));
        assert_eq!(
            h.facthash_digest_file(empty.to_str().unwrap()).as_deref(),
            Some("0")
        );
        assert_eq!(h.facthash_digest_file("no-such-facthash-file-zz"), None);
        assert_eq!(
            h.facthash_digest_string("hello"),
            h.facthash_digest_string("hello")
        );
    }

    #[test]
    fn factoradic_matches_python() {
        let h = FactHash::new();
        let cases: &[(i32, usize, &[i32])] = &[
            (0, 0, &[]),
            (1, 1, &[1]),
            (2, 2, &[1, 0]),
            (5, 2, &[2, 1]),
            (23, 3, &[3, 2, 1]),
            (24, 4, &[1, 0, 0, 0]),
            (25, 4, &[1, 0, 0, 1]),
            (100, 4, &[4, 0, 2, 0]),
            (720, 6, &[1, 0, 0, 0, 0, 0]),
            (1000, 6, &[1, 2, 1, 2, 2, 0]),
            (6912, 7, &[1, 2, 3, 3, 0, 0, 0]),
        ];
        for &(n, m, coeffs) in cases {
            let (got_m, got) = h.factoradic_coefficients(n);
            assert_eq!(got_m, m, "m for {n}");
            let expect: Vec<BigInt> = coeffs.iter().copied().map(BigInt::from).collect();
            assert_eq!(got, expect, "coeffs for {n}");
            assert_eq!(h.reconstruct_from_factoradic(&got), BigInt::from(n));
        }
        assert_eq!(h.unique_val(2, 3, 4), BigInt::from(14));
        let h2 = FactHash::with_block_size(2);
        assert_eq!(h2.injective_block_int("6162"), BigInt::from(156002));
    }

    #[test]
    fn factoradic_roundtrip_prefix() {
        let h = FactHash::new();
        for n in 0..2000 {
            let (m, coeffs) = h.factoradic_coefficients(n);
            if m == 0 {
                assert_eq!(n, 0);
                continue;
            }
            assert_eq!(h.reconstruct_from_factoradic(&coeffs), BigInt::from(n));
        }
    }
}
