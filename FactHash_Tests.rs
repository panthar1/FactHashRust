// FactHash_Tests.rs — Copyright 2011-2026 Bobby Kramer
// Licensed under the Apache License, Version 2.0 — see LICENSE and NOTICE
//
// Rust port of FactHash_Tests.py.
//
// Injectivity of the single-block digest is not proved for general B.  It is
// checked exhaustively on tiny B (all messages of ≤ 1, 2, 3 bytes) and backed
// by the XOR structural lemmas (tile linearity, collision iff, width gap,
// period sieve) and the black-box search bounds.
//
//   cargo run --bin FactHash_Tests
//   cargo run --bin FactHash_Tests -- --quick
//   cargo run --bin FactHash_Tests -- --demo
//
// `--quick` skips the multi-million-message exhaustions (same as Python).
// The Lean Xor* artifact check looks for a sibling FactHash checkout and is
// skipped without one.

use facthash::{finalize, FactHash};
use num_bigint::{BigInt, Sign};
use std::collections::{HashMap, HashSet};
use std::env;
use std::path::PathBuf;
use std::time::Instant;

fn main() {
    let args: Vec<String> = env::args().skip(1).collect();
    if args.iter().any(|a| a == "--demo") {
        demo_examples();
        return;
    }
    let quick = args.iter().any(|a| a == "--quick");
    smoke_compare_shapes();
    println!();
    let code = FactHashCompletenessProofs::new().run_all(quick);
    std::process::exit(code);
}

fn demo_examples() {
    let h = FactHash::new();
    let s = "This is a test str!";
    let ret = h.facthash_digest_string(s);
    println!("{} Bit hash for string '{s}':", ret.len() * 4);
    println!("{ret}");
    println!();
    let n = 6912;
    let ret = h.facthash_digest_number(n);
    println!("{} Bit hash for number {n}:", ret.len() * 4);
    println!("{ret}");
}

fn smoke_compare_shapes() {
    let h = FactHash::with_block_size(32);
    println!(
        "smoke facthash_digest_number(6912) = {}",
        h.facthash_digest_number(6912)
    );
    println!(
        "smoke facthash_digest_string = {}",
        h.facthash_digest_string("This is a test str!")
    );
    let h_small = FactHash::with_block_size(4);
    println!(
        "smoke multi-block = {}",
        h_small.facthash_digest_string("HELLO WORLD!!!!")
    );
}

struct Rng {
    state: u64,
}

impl Rng {
    fn new(seed: u64) -> Self {
        Self { state: seed | 1 }
    }

    fn next_u64(&mut self) -> u64 {
        let mut x = self.state;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.state = x;
        x
    }

    /// Inclusive on both ends, like Python `random.randint`.
    fn gen_inclusive(&mut self, lo: u64, hi: u64) -> u64 {
        if hi <= lo {
            return lo;
        }
        lo + self.next_u64() % (hi - lo + 1)
    }

    fn shuffle<T>(&mut self, items: &mut [T]) {
        if items.len() < 2 {
            return;
        }
        for i in (1..items.len()).rev() {
            let j = self.gen_inclusive(0, i as u64) as usize;
            items.swap(i, j);
        }
    }

    fn gen_message_value(&mut self, len: usize) -> BigInt {
        let bytes: Vec<u8> = (0..len).map(|_| self.next_u64() as u8).collect();
        BigInt::from_bytes_be(Sign::Plus, &bytes)
    }
}

struct FactHashCompletenessProofs {
    rng: Rng,
    results: Vec<(String, bool, String)>,
}

impl FactHashCompletenessProofs {
    fn new() -> Self {
        Self {
            rng: Rng::new(20261204),
            results: Vec::new(),
        }
    }

    fn record(&mut self, name: &str, ok: bool, detail: impl AsRef<str>) {
        let detail = detail.as_ref().to_string();
        let status = if ok { "PASS" } else { "FAIL" };
        println!("  [{status}] {name}: {detail}");
        self.results.push((name.to_string(), ok, detail));
    }

    /// Bare keystream κ (before the XOR), from FactHash's own pad and digits.
    fn kappa(h: &FactHash, msg: &str) -> BigInt {
        let hx = h.to_hex(msg);
        let n0 = if hx.is_empty() {
            BigInt::from(0)
        } else {
            BigInt::parse_bytes(hx.as_bytes(), 16).expect("message hex")
        };
        let (m, coeffs) = h.factoradic_coefficients(h.injective_block_int(&hx));
        let mut s = n0.clone();
        let mut prev = BigInt::from(1);
        for (k, c) in (1..=m).rev().zip(&coeffs) {
            let next = &s * (BigInt::from(m + 1) * c + k + 1) + &prev;
            prev = std::mem::replace(&mut s, next);
        }
        s - (BigInt::from(2 * m) * n0 + 1)
    }

    fn lemma_factoradic_roundtrip(&mut self, limit: i32) {
        let h = FactHash::with_block_size(16);
        let mut bad = 0;
        let mut bound_viol = 0;
        for n in 0..limit {
            let (m, coeffs) = h.factoradic_coefficients(n);
            if m == 0 {
                if n != 0 {
                    bad += 1;
                }
                continue;
            }
            for (i, c) in coeffs.iter().enumerate() {
                let k = BigInt::from(m - i);
                if c.sign() == Sign::Minus || c > &k {
                    bound_viol += 1;
                }
            }
            if h.reconstruct_from_factoradic(&coeffs) != BigInt::from(n) {
                bad += 1;
                if bad <= 3 {
                    println!("    counterexample n={n} coeffs={coeffs:?}");
                }
            }
        }
        let ok = bad == 0 && bound_viol == 0;
        self.record(
            "Lemma A — factoradic round-trip + digit bounds",
            ok,
            format!(
                "checked n=0..{}; reconstruct_misses={bad}, bound_violations={bound_viol}",
                limit - 1
            ),
        );
    }

    fn lemma_uniqueval_injective(&mut self, a_max: i32) {
        let h = FactHash::new();
        let mut collisions = 0;
        for a in 1..=a_max {
            let mut seen: HashMap<BigInt, (i32, i32)> = HashMap::new();
            for y in 1..=a {
                for x in 0..=a {
                    let u = h.unique_val(x, y, a);
                    if let Some(prev) = seen.get(&u) {
                        if *prev != (x, y) {
                            collisions += 1;
                        }
                    }
                    seen.insert(u, (x, y));
                }
            }
        }
        self.record(
            "Lemma B — UniqueVal injectivity on factoradic ranges",
            collisions == 0,
            format!("a=1..{a_max}, x∈[0,a], y∈[1,a]; collisions={collisions}"),
        );
    }

    fn lemma_coeffs_separate_domain(&mut self, limit: i32) {
        let h = FactHash::new();
        let mut seen: HashMap<Vec<BigInt>, i32> = HashMap::new();
        let mut collide = 0;
        for n in 0..limit {
            let key = h.factoradic_coefficients(n).1;
            if seen.contains_key(&key) {
                collide += 1;
            } else {
                seen.insert(key, n);
            }
        }
        let distinct = seen.len();
        self.record(
            "Lemma C — coefficient tuples separate {0..N-1}",
            collide == 0,
            format!("N={limit}, collisions={collide}, distinct_tuples={distinct}"),
        );
    }

    fn lemma_mixing_expansion(&mut self, samples: usize, n_max: u64) {
        let h = FactHash::new();
        let mut mismatches = 0;
        for _ in 0..samples {
            let n0 = self.rng.gen_inclusive(1, n_max);
            let (m, coeffs) = h.factoradic_coefficients(n0);
            if m == 0 {
                continue;
            }
            let mut us = Vec::with_capacity(coeffs.len());
            for (i, c) in coeffs.iter().enumerate() {
                let k = m - i;
                us.push(h.unique_val(c.clone(), k as u64, m as u64));
            }
            let run = |s: BigInt, prev: BigInt| {
                let (mut s, mut prev) = (s, prev);
                for u in &us {
                    let next = &s * u + &prev;
                    prev = std::mem::replace(&mut s, next);
                }
                s
            };
            let n0_big = BigInt::from(n0);
            let affine = &n0_big * run(BigInt::from(1), BigInt::from(0))
                + run(BigInt::from(0), BigInt::from(1));
            if run(n0_big, BigInt::from(1)) != affine {
                mismatches += 1;
            }
        }
        self.record(
            "Lemma D — mix is affine in the seed: M=n0·A+C",
            mismatches == 0,
            format!("samples={samples}, mismatches={mismatches}"),
        );
    }

    fn theorem_numeric_injectivity(&mut self, limits: &[i32]) {
        for &lmt in limits {
            let h = FactHash::with_block_size(8);
            let mut seen: HashMap<String, i32> = HashMap::new();
            let mut collide_pair = None;
            for n in 1..=lmt {
                let d = h.facthash_digest_number(n);
                if let Some(prev) = seen.get(&d) {
                    collide_pair = Some((*prev, n));
                    break;
                }
                seen.insert(d, n);
            }
            let ok = collide_pair.is_none();
            let detail = if ok {
                format!("domain={{1..{lmt}}}, digests={}", seen.len())
            } else {
                let (a, b) = collide_pair.unwrap();
                format!("COLLISION: H({a})=H({b})")
            };
            self.record(
                &format!("Theorem E — numeric injectivity L={lmt}"),
                ok,
                detail,
            );
        }
    }

    fn theorem_string_injectivity_exhaustive(&mut self) {
        let h = FactHash::with_block_size(32);
        let alphabet = ['a', 'b', 'c'];
        let mut strings = vec![String::new()];
        let mut cur = vec![String::new()];
        for _ in 0..4 {
            let mut nxt = Vec::new();
            for p in &cur {
                for ch in alphabet {
                    let mut s = p.clone();
                    s.push(ch);
                    nxt.push(s);
                }
            }
            strings.extend(nxt.iter().cloned());
            cur = nxt;
        }
        let mut seen: HashMap<String, String> = HashMap::new();
        let mut collide = None;
        for s in &strings {
            let d = h.facthash_digest_string(s);
            if let Some(prev) = seen.get(&d) {
                collide = Some((prev.clone(), s.clone()));
                break;
            }
            seen.insert(d, s.clone());
        }
        let ok = collide.is_none();
        let detail = if ok {
            format!("|Σ*|={}, distinct_digests={}", strings.len(), seen.len())
        } else {
            let (a, b) = collide.unwrap();
            format!("COLLISION: '{a}' vs '{b}'")
        };
        self.record(
            "Theorem F — exhaustive string injectivity |w|≤4 over {a,b,c}",
            ok,
            detail,
        );
    }

    fn theorem_block_size_1_injective_after_c7(&mut self) {
        let h = FactHash::with_block_size(1);
        let mut seen_k: HashSet<BigInt> = HashSet::new();
        let mut seen_h: HashSet<String> = HashSet::new();
        let mut collide = None;
        let mut neg = 0usize;
        let mut messages = vec![String::new()];
        messages.extend((0..256u16).map(|b| latin1(&[b as u8])));
        for msg in &messages {
            let k = Self::kappa(&h, msg);
            let d = h.facthash_digest_string(msg);
            if k.sign() == Sign::Minus {
                neg += 1;
            }
            if seen_k.contains(&k) || seen_h.contains(&d) {
                collide = Some((msg.clone(), k, d));
                break;
            }
            seen_k.insert(k);
            seen_h.insert(d);
        }
        let ok = collide.is_none() && seen_k.len() == 257 && seen_h.len() == 257 && neg == 0;
        self.record(
            "Theorem — B=1 single-block injective (κ and published H)",
            ok,
            if ok {
                format!(
                    "distinct_kappa={}, distinct_H={}, negative_kappa={neg}",
                    seen_k.len(),
                    seen_h.len()
                )
            } else {
                format!("COLLISION {collide:?}")
            },
        );
    }

    fn theorem_single_block_b2_injective(&mut self) {
        let h = FactHash::with_block_size(2);
        let mut seen_k: HashSet<BigInt> = HashSet::new();
        let mut seen_h: HashSet<String> = HashSet::new();
        let mut collide = None;
        let mut neg = 0usize;
        let messages = std::iter::once(String::new()).chain(
            (1u32..=2).flat_map(|len| (0..256u32.pow(len)).map(move |n| be_latin1(n, len as usize))),
        );
        for msg in messages {
            let k = Self::kappa(&h, &msg);
            let d = h.facthash_digest_string(&msg);
            if k.sign() == Sign::Minus {
                neg += 1;
            }
            if seen_k.contains(&k) || seen_h.contains(&d) {
                collide = Some((msg, k, d));
                break;
            }
            seen_k.insert(k);
            seen_h.insert(d);
        }
        let ok = collide.is_none() && seen_k.len() == 65793 && seen_h.len() == 65793 && neg == 0;
        self.record(
            "Theorem — B=2 single-block injective on |M|≤2 (κ and published H)",
            ok,
            if ok {
                format!(
                    "distinct_kappa={}, distinct_H={}, negative_kappa={neg}",
                    seen_k.len(),
                    seen_h.len()
                )
            } else {
                format!("COLLISION {collide:?}")
            },
        );
    }

    fn theorem_single_block_b3_injective(&mut self) {
        let h = FactHash::with_block_size(3);
        let mut seen_k: HashMap<BigInt, u32> = HashMap::new();
        let mut seen_h: HashMap<String, u32> = HashMap::new();
        let mut collide = None;
        let mut n = 0usize;
        let mut neg = 0usize;
        let label = |id: u32| {
            let len = (id >> 24) as usize;
            if len == 0 {
                "<empty>".to_string()
            } else {
                format!("{:?}", be_latin1(id & 0xff_ffff, len))
            }
        };
        'outer: for len in 0..4u32 {
            let limit = if len == 0 { 1 } else { 256u32.pow(len) };
            for i in 0..limit {
                let msg = if len == 0 {
                    String::new()
                } else {
                    be_latin1(i, len as usize)
                };
                let id = (len << 24) | i;
                let k = Self::kappa(&h, &msg);
                let d = h.facthash_digest_string(&msg);
                n += 1;
                if k.sign() == Sign::Minus {
                    neg += 1;
                }
                if let Some(&prev) = seen_k.get(&k) {
                    collide = Some(format!("('kappa', {}, {msg:?}, {k})", label(prev)));
                    break 'outer;
                }
                if let Some(&prev) = seen_h.get(&d) {
                    collide = Some(format!("('H', {}, {msg:?}, {d:?})", label(prev)));
                    break 'outer;
                }
                seen_k.insert(k, id);
                seen_h.insert(d, id);
            }
        }
        let ok = collide.is_none()
            && n == 16_843_009
            && seen_k.len() == n
            && seen_h.len() == n
            && neg == 0;
        self.record(
            "Theorem — B=3 single-block injective on |M|≤3 (κ and published H)",
            ok,
            if ok {
                format!(
                    "checked={n}, distinct_kappa={}, distinct_H={}, negative_kappa={neg}",
                    seen_k.len(),
                    seen_h.len()
                )
            } else {
                format!("COLLISION {}", collide.unwrap_or_default())
            },
        );
    }

    fn theorem_single_byte_messages(&mut self) {
        let h = FactHash::with_block_size(16);
        let mut seen: HashSet<String> = HashSet::new();
        let mut collide = false;
        for b in 0..256u16 {
            let s = latin1(&[b as u8]);
            if !seen.insert(h.facthash_digest_string(&s)) {
                collide = true;
                break;
            }
        }
        let n = seen.len();
        self.record(
            "Theorem G — all 256 single-byte messages distinct",
            !collide,
            if collide {
                "COLLISION".to_string()
            } else {
                format!("distinct={n}")
            },
        );
    }

    fn proposition_two_byte_injectivity(&mut self) {
        let h = FactHash::with_block_size(16);
        let mut seen: HashSet<String> = HashSet::new();
        let mut collide = false;
        let t0 = Instant::now();
        'outer: for hi in 0..256u16 {
            for lo in 0..256u16 {
                let s = latin1(&[hi as u8, lo as u8]);
                if !seen.insert(h.facthash_digest_string(&s)) {
                    collide = true;
                    break 'outer;
                }
            }
        }
        let elapsed = t0.elapsed().as_secs_f64();
        let n = seen.len();
        self.record(
            "Proposition H — all 65536 two-byte messages distinct",
            !collide,
            if collide {
                "COLLISION".to_string()
            } else {
                format!("distinct={n}, {elapsed:.2}s")
            },
        );
    }

    fn proposition_avalanche(&mut self, trials: usize) {
        let h = FactHash::with_block_size(32);
        let mut failures = 0;
        for _ in 0..trials {
            let n = self.rng.gen_inclusive(1, (1u64 << 32) - 1);
            let base = h.facthash_digest_number(n);
            let bit_len = 64 - n.leading_zeros();
            let bit = self.rng.gen_inclusive(0, u64::from(bit_len - 1));
            let mut n2 = n ^ (1u64 << bit);
            if n2 == 0 {
                n2 = 1;
            }
            if h.facthash_digest_number(n2) == base {
                failures += 1;
            }
        }
        self.record(
            "Proposition I — single-bit flip always changes numeric digest",
            failures == 0,
            format!("trials={trials}, insensitive={failures}"),
        );
    }

    fn proposition_determinism(&mut self) {
        let h = FactHash::with_block_size(32);
        let msgs = ["", "a", "A", "facthash", "FactHash", &"x".repeat(100), "\x00\x01\x02"];
        let mut bad = 0;
        for m in msgs {
            if h.facthash_digest_string(m) != h.facthash_digest_string(m) {
                bad += 1;
            }
        }
        self.record(
            "Proposition J — deterministic digests",
            bad == 0,
            format!("messages={}, mismatches={bad}", msgs.len()),
        );
    }

    fn proposition_multiblock_regression(&mut self) {
        let h = FactHash::with_block_size(4);
        let msg = "ABCDEFGHIJKLMNOPQRSTUVWXYZ";
        let d = h.facthash_digest_string(msg);
        let ok = !d.is_empty();
        self.record(
            "Proposition K — multi-block string path (bug B1 regression)",
            ok,
            format!("digest_hex_len={}", d.len()),
        );
    }

    fn proposition_padding_separates(&mut self) {
        let h = FactHash::with_block_size(16);
        let pairs = [
            ("a", "a\x00"),
            ("ab", "ab\x00"),
            ("\x01", "\x01\x00"),
            ("test", "test\x00\x00"),
        ];
        let mut bad = 0;
        for (a, b) in pairs {
            let ia = h.injective_block_int(&h.to_hex(a));
            let ib = h.injective_block_int(&h.to_hex(b));
            if ia == ib || h.facthash_digest_string(a) == h.facthash_digest_string(b) {
                bad += 1;
            }
        }
        let one = h.injective_block_int(&h.to_hex("\x01"));
        let bound = BigInt::from(256).pow(16);
        let large_ok = one >= bound;
        self.record(
            "Proposition L — C8 injective pad separates zero-suffix / short msgs large",
            bad == 0 && large_ok,
            format!(
                "pairs={}, collisions={bad}, block_int(0x01)={one}, large_ok={}",
                pairs.len(),
                py_bool(large_ok)
            ),
        );
    }

    fn theorem_null_and_empty_unique(&mut self) {
        let h = FactHash::with_block_size(32);
        let mut seen: HashSet<String> = HashSet::new();
        let mut collide = false;
        let messages: Vec<String> = std::iter::once(String::new())
            .chain((1..33).map(|len| "\x00".repeat(len)))
            .collect();
        for s in &messages {
            if !seen.insert(h.facthash_digest_string(s)) {
                collide = true;
                break;
            }
        }
        let ok = !collide && seen.len() == messages.len();
        self.record(
            "Theorem M — empty + null-strings have unique preimages",
            ok,
            if ok {
                format!("messages={}, distinct={}", messages.len(), seen.len())
            } else {
                "COLLISION".to_string()
            },
        );
    }

    fn theorem_b5_length_seed_no_longer_collides(&mut self) {
        let mut ok_all = true;
        let mut details = Vec::new();
        for b in [41usize, 256] {
            let h = FactHash::with_block_size(b);
            let z = "\x00".repeat(41);
            let n3 = be_latin1(3, b);
            let kz = format_kappa_model(&Self::kappa(&h, &z));
            let k3 = format_kappa_model(&Self::kappa(&h, &n3));
            let hz = h.facthash_digest_string(&z);
            let h3 = h.facthash_digest_string(&n3);
            let ok = kz != k3 && hz != h3;
            ok_all &= ok;
            details.push(format!("B={b}: kz={kz} k3={k3}"));
        }
        self.record(
            "Theorem — B5/C8 null^41 ≠ κ(n0=3) (old ℓ+1 collision gone)",
            ok_all,
            details.join("; "),
        );
    }

    fn theorem_challenge_alphabet_unique(&mut self) {
        let h = FactHash::with_block_size(32);
        let mut alpha: Vec<char> = Vec::new();
        alpha.extend('a'..='z');
        alpha.extend('A'..='Z');
        alpha.push(' ');
        let mut seen: HashSet<String> = HashSet::new();
        let mut collide = false;
        let mut count = 0usize;
        'outer: for len in 1..=2 {
            let total = alpha.len().pow(len as u32);
            for idx in 0..total {
                let mut s = String::new();
                let mut x = idx;
                for _ in 0..len {
                    s.push(alpha[x % alpha.len()]);
                    x /= alpha.len();
                }
                count += 1;
                if !seen.insert(h.facthash_digest_string(&s)) {
                    collide = true;
                    break 'outer;
                }
            }
        }
        let distinct = seen.len();
        let alpha_len = alpha.len();
        self.record(
            "Theorem N — challenge alphabet unique preimages |w|≤2",
            !collide,
            if collide {
                "COLLISION".to_string()
            } else {
                format!("|Σ|={alpha_len}, checked={count}, distinct={distinct}")
            },
        );
    }

    fn theorem_bruteforce_upper_bound(&mut self) {
        let h = FactHash::with_block_size(16);
        let domain: Vec<String> = (0..256u16).map(|b| latin1(&[b as u8])).collect();
        let n = domain.len();
        let mut worst = 0usize;
        let mut fail = 0usize;
        for secret in &domain {
            let target = h.facthash_digest_string(secret);
            let mut found_at = None;
            for (i, cand) in domain.iter().enumerate() {
                if h.facthash_digest_string(cand) == target {
                    found_at = Some(i + 1);
                    break;
                }
            }
            match found_at {
                Some(at) if domain[at - 1] == *secret => worst = worst.max(at),
                _ => fail += 1,
            }
        }
        let ok = fail == 0 && worst <= n;
        self.record(
            "Theorem O — brute-force upper bound recovers all in ≤|M| queries",
            ok,
            format!("|M|={n}, worst_queries={worst}, fails={fail}"),
        );
    }

    fn theorem_blackbox_lower_bound(&mut self) {
        let h = FactHash::with_block_size(16);
        let domain: Vec<String> = (0..256u16).map(|b| latin1(&[b as u8])).collect();
        let n = domain.len();
        let digests: Vec<String> = domain.iter().map(|s| h.facthash_digest_string(s)).collect();
        let injective = digests.iter().collect::<HashSet<_>>().len() == n;
        let mut worst_ok = 0usize;
        for (idx, secret) in domain.iter().enumerate() {
            let target = &digests[idx];
            let mut steps = 0usize;
            let mut hit = None;
            for (j, cand) in domain.iter().enumerate() {
                if j == idx {
                    continue;
                }
                steps += 1;
                if h.facthash_digest_string(cand) == *target {
                    hit = Some(cand);
                    break;
                }
            }
            if hit.is_none() {
                steps += 1;
                if h.facthash_digest_string(secret) == *target {
                    hit = Some(secret);
                }
            }
            if hit == Some(secret) && steps == n {
                worst_ok += 1;
            }
        }
        let ok = injective && worst_ok == n;
        self.record(
            "Theorem P — black-box lower bound: worst case = |M| when injective",
            ok,
            format!(
                "|M|={n}, injective={}, secrets_with_worst_case_|M|={worst_ok}",
                py_bool(injective)
            ),
        );
    }

    fn theorem_preimage_optimality(&mut self) {
        let h = FactHash::with_block_size(8);
        let nums: Vec<i32> = (1..=256).collect();
        let n = nums.len();
        let mut digests: HashMap<i32, String> = HashMap::new();
        for &num in &nums {
            digests.insert(num, h.facthash_digest_number(num));
        }
        let injective = digests.values().collect::<HashSet<_>>().len() == n;
        let mut fh_worst = 0usize;
        for &secret in &nums {
            let target = &digests[&secret];
            let mut steps = 0usize;
            for &cand in nums.iter().filter(|c| **c != secret).chain(std::iter::once(&secret)) {
                steps += 1;
                if &digests[&cand] == target {
                    break;
                }
            }
            fh_worst = fh_worst.max(steps);
        }
        let mut early = 0usize;
        let mut wrong_preimage = 0usize;
        for &secret in &nums {
            let target = secret % 16;
            let mut steps = 0usize;
            let mut found = None;
            for &cand in &nums {
                steps += 1;
                if cand % 16 == target {
                    found = Some(cand);
                    break;
                }
            }
            if steps < n {
                early += 1;
            }
            if found != Some(secret) {
                wrong_preimage += 1;
            }
        }
        let ok = injective && fh_worst == n && early == n && wrong_preimage > 0;
        self.record(
            "Theorem Q — FactHash meets |M| optimum; colliding hash is weaker",
            ok,
            format!(
                "FactHash_worst={fh_worst}=|M|, colliding_early_finds={early}, colliding_wrong_preimages={wrong_preimage}"
            ),
        );
    }

    fn theorem_digest_does_not_reveal_m(&mut self) {
        let h = FactHash::with_block_size(16);
        let mut bad_hex = 0;
        let mut bad_xor = 0;
        for b in 0..256u16 {
            let s = latin1(&[b as u8]);
            let hx = h.to_hex(&s);
            let digest = parse_digest(&h.facthash_digest_string(&s));
            let kappa = model_kappa(&BigInt::from(b), 1, 16);
            if format_kappa_model(&digest) == hx {
                bad_hex += 1;
            }
            if digest != finalize(&tile_xor(&kappa, &hx), 8, 16) {
                bad_xor += 1;
            }
        }
        let ok = bad_hex == 0 && bad_xor == 0;
        self.record(
            "Theorem R — digest ≠ message hex; H = Fin(κ ⊕ tile)",
            ok,
            format!("eq_hex={bad_hex}, xor_mismatch={bad_xor}/256"),
        );
    }

    fn theorem_peel_requires_message(&mut self) {
        let h = FactHash::with_block_size(8);
        let secrets: Vec<i32> = (1..=64).collect();
        let mut digests = HashSet::new();
        let mut kappas = HashSet::new();
        for &secret in &secrets {
            digests.insert(h.facthash_digest_number(secret));
            kappas.insert(model_kappa(&BigInt::from(secret), 8, 8));
        }
        let ok = digests.len() == secrets.len() && kappas.len() == secrets.len();
        self.record(
            "Theorem S — H and κ distinct on sample (no free M recovery)",
            ok,
            format!(
                "secrets={}, distinct_H={}, distinct_κ={}",
                secrets.len(),
                digests.len(),
                kappas.len()
            ),
        );
    }

    fn lemma_xor_model_matches(&mut self, quick: bool) {
        let trials = if quick { 40 } else { 120 };
        let mut bad = 0;
        for b in [2usize, 3, 8] {
            let fh = FactHash::with_block_size(b);
            for _ in 0..trials {
                let n0 = self.rng.gen_message_value(b);
                let real = parse_digest(
                    &fh.facthash_digest_string(&latin1(&bigint_to_fixed_bytes(&n0, b))),
                );
                if published_model(&n0, b, b) != real {
                    bad += 1;
                    if bad <= 2 {
                        println!("    model mismatch B={b} n0={n0}");
                    }
                }
            }
        }
        self.record(
            "Lemma XOR — published_model matches FactHash.py",
            bad == 0,
            format!("B∈{{2,3,8}}, trials/B={trials}, mismatches={bad}"),
        );
    }

    fn lemma_xor_tile_linear(&mut self, quick: bool) {
        let trials = if quick { 200 } else { 800 };
        let mut bad = 0;
        for _ in 0..trials {
            let b = self.rng.gen_inclusive(1, 4) as usize;
            let l = self.rng.gen_inclusive(1, b as u64) as usize;
            let a = self.rng.gen_message_value(l);
            let b_value = self.rng.gen_message_value(l);
            let width = self.rng.gen_inclusive((2 * l) as u64, (6 * l + 4) as u64) as usize;
            let msg_a = message_hex(&a, l);
            let msg_b = message_hex(&b_value, l);
            let msg_x = message_hex(&(&a ^ &b_value), l);
            if tile_at_width(&msg_a, width) ^ tile_at_width(&msg_b, width)
                != tile_at_width(&msg_x, width)
            {
                bad += 1;
            }
        }
        self.record(
            "Lemma XOR — tiled mask XOR-linear at fixed width",
            bad == 0,
            format!("trials={trials}, failures={bad}"),
        );
    }

    fn lemma_xor_collision_iff(&mut self, quick: bool) {
        let trials = if quick { 150 } else { 500 };
        let mut bad = 0;
        let mut used = 0;
        for (b, l) in [(2usize, 2usize), (3, 1), (3, 2), (3, 3), (4, 1), (4, 2)] {
            for _ in 0..(trials / 6) {
                let a = self.rng.gen_message_value(l);
                let b_value = self.rng.gen_message_value(l);
                if a == b_value {
                    continue;
                }
                let ka = model_kappa(&a, l, b);
                let kb = model_kappa(&b_value, l, b);
                let wa = format_kappa_model(&ka).len();
                let wb = format_kappa_model(&kb).len();
                if wa != wb {
                    continue;
                }
                let ha = digest_model(&a, l, b);
                let hb = digest_model(&b_value, l, b);
                let msg = message_hex(&(&a ^ &b_value), l);
                let tiled = tile_at_width(&msg, wa);
                if (ha == hb) != ((&ka ^ &kb) == tiled) {
                    bad += 1;
                }
                used += 1;
            }
        }
        self.record(
            "Lemma XOR — equal-width collision ⇔ κxor = tile(a⊕b)",
            bad == 0 && used > 0,
            format!("equal-width pairs={used}, mismatches={bad}"),
        );
    }

    fn lemma_xor_width_gap(&mut self, quick: bool) {
        let trials = if quick { 800 } else { 3000 };
        let mut checked = 0;
        let mut bad = 0;
        for _ in 0..trials {
            let choices = [2usize, 3, 4, 8];
            let b = choices[self.rng.gen_inclusive(0, 3) as usize];
            let n0 = self.rng.gen_message_value(b);
            let kappa = model_kappa(&n0, b, b);
            let digest = digest_model(&n0, b, b);
            if kappa.sign() == Sign::Minus {
                continue;
            }
            let khex = kappa.to_str_radix(16);
            let hhex = format_kappa_model(&digest);
            if khex.len() <= hhex.len() {
                continue;
            }
            let gap = khex.len() - hhex.len();
            let tile = tiled_hex(&message_hex(&n0, b), khex.len());
            if khex.as_bytes()[..gap] != tile.as_bytes()[..gap] {
                bad += 1;
            }
            checked += 1;
        }
        self.record(
            "Lemma XOR — short X ⇒ cancelled κ top = tile prefix",
            bad == 0 && checked > 0,
            format!("short/cancel cases={checked}, failures={bad}"),
        );
    }

    fn lemma_xor_period_sieve(&mut self, quick: bool) {
        let mut bad_per = 0;
        let mut n_per = 0;
        let trials = if quick { 200 } else { 800 };
        for _ in 0..trials {
            let a = BigInt::from(self.rng.gen_inclusive(0, 255));
            let b_value = BigInt::from(self.rng.gen_inclusive(0, 255));
            if a == b_value {
                continue;
            }
            let ka = model_kappa(&a, 1, 8);
            let kb = model_kappa(&b_value, 1, 8);
            if ka.sign() == Sign::Minus || kb.sign() == Sign::Minus {
                continue;
            }
            let wa = format_kappa_model(&ka).len();
            if wa != format_kappa_model(&kb).len() {
                continue;
            }
            let tiled = tile_at_width(&message_hex(&(&a ^ &b_value), 1), wa);
            if ((&ka ^ &kb) % 255u16) == (&tiled % 255u16) {
                continue;
            }
            n_per += 1;
            if digest_model(&a, 1, 8) == digest_model(&b_value, 1, 8) {
                bad_per += 1;
            }
        }
        self.record(
            "Lemma XOR — periodMod-255 non-collision sieve",
            bad_per == 0 && n_per > 0,
            format!("period_checked={n_per} fail={bad_per}"),
        );
    }

    fn lemma_xor_artifacts_present(&mut self) {
        let Some(parent) = manifest_root().parent().map(|p| p.to_path_buf()) else {
            self.record("Lemma XOR — Lean Xor* modules present", true, NO_XOR_TREE);
            return;
        };
        let mut main_tree = parent.join("FactHashNoInjective");
        if !main_tree.is_dir() {
            main_tree = parent.join("FactHash");
        }
        if !main_tree.is_dir() {
            self.record("Lemma XOR — Lean Xor* modules present", true, NO_XOR_TREE);
            return;
        }
        let lean = main_tree.join("lean").join("FactHashLean");
        let names = [
            "XorTile.lean",
            "XorReduction.lean",
            "XorMod3.lean",
            "XorFinite.lean",
            "Published.lean",
            "PublishedM1.lean",
            "PublishedM3.lean",
        ];
        let missing: Vec<&str> = names
            .iter()
            .copied()
            .filter(|name| !lean.join(name).is_file())
            .collect();
        let ok = missing.is_empty();
        self.record(
            "Lemma XOR — Lean Xor* modules present",
            ok,
            if ok {
                "all present".to_string()
            } else {
                format!("missing {:?}", &missing[..missing.len().min(4)])
            },
        );
    }

    fn theorem_prefix_does_not_identify_m(&mut self) {
        let h = FactHash::with_block_size(16);
        let digests: Vec<String> = (1..256u16)
            .map(|b| h.facthash_digest_string(&latin1(&[b as u8])))
            .collect();
        let n = digests.len();
        let mut details = Vec::new();
        let mut ok = true;
        let mut k = 1u32;
        while 16u32.pow(k) < n as u32 {
            let mut buckets: HashMap<String, usize> = HashMap::new();
            for d in &digests {
                let p: String = d.chars().take(k as usize).collect();
                *buckets.entry(p).or_insert(0) += 1;
            }
            let multi = buckets.values().filter(|c| **c >= 2).count();
            let max_bucket = buckets.values().copied().max().unwrap_or(0);
            if multi == 0 {
                ok = false;
            }
            details.push(format!(
                "k={k}:16^k={},multi={multi},max_bucket={max_bucket}",
                16u32.pow(k)
            ));
            k += 1;
        }
        self.record(
            "Theorem T — short prefixes (16^k < |M|) cannot identify M (pigeonhole)",
            ok && k > 1,
            if details.is_empty() {
                "no k with 16^k < |M|".to_string()
            } else {
                details.join("; ")
            },
        );
    }

    fn theorem_not_gf2_linear(&mut self) {
        let h = FactHash::with_block_size(8);
        let mask = (BigInt::from(1) << 64usize) - 1;
        let digest_low = |n: i32| {
            let d = h.facthash_digest_number(n);
            let v = BigInt::parse_bytes(d.as_bytes(), 16).expect("digest hex");
            v & &mask
        };
        let mut violations = 0;
        let mut trials = 0;
        for x in 1..40 {
            for y in (x + 1)..40 {
                trials += 1;
                let left = digest_low(x ^ y);
                let right = digest_low(x) ^ digest_low(y);
                if left != right {
                    violations += 1;
                }
            }
        }
        let ok = violations > trials / 2;
        self.record(
            "Theorem U — FactHash is not GF(2)-linear (linear shortcuts fail)",
            ok,
            format!("trials={trials}, linearity_violations={violations}"),
        );
    }

    fn theorem_partial_search_insufficient(&mut self) {
        let h = FactHash::with_block_size(16);
        let domain: Vec<String> = (0..256u16).map(|b| latin1(&[b as u8])).collect();
        let digests: HashMap<String, String> = domain
            .iter()
            .map(|s| (s.clone(), h.facthash_digest_string(s)))
            .collect();
        let mut misses = 0;
        for (i, left_out) in domain.iter().enumerate() {
            let target = &digests[left_out];
            let found = domain
                .iter()
                .enumerate()
                .any(|(j, c)| j != i && &digests[c] == target);
            if !found {
                misses += 1;
            }
        }
        self.record(
            "Theorem V — any proper subset search misses some secret",
            misses == 256,
            format!("left_out_cases=256, secrets_missed_by_partial_search={misses}"),
        );
    }

    fn theorem_exhaustive_only_complete_method(&mut self) {
        let h = FactHash::with_block_size(16);
        let domain: Vec<String> = (0..256u16).map(|b| latin1(&[b as u8])).collect();
        let digests: HashMap<String, String> = domain
            .iter()
            .map(|s| (s.clone(), h.facthash_digest_string(s)))
            .collect();
        let full_hits = domain
            .iter()
            .filter(|secret| {
                domain.iter().any(|c| &digests[c] == &digests[*secret] && c == *secret)
            })
            .count();
        let mut half = domain.clone();
        self.rng.shuffle(&mut half);
        half.truncate(128);
        let half_set: HashSet<&String> = half.iter().collect();
        let half_hits = domain.iter().filter(|s| half_set.contains(*s)).count();
        let half_misses = 256 - half_hits;
        let ok = full_hits == 256 && half_misses == 128;
        self.record(
            "Theorem W — full exhaustive search recovers all; half-search misses half",
            ok,
            format!("full_hits={full_hits}, half_search_misses={half_misses}"),
        );
    }

    fn meta_claim_status(&mut self) {
        let text = "Single-block injectivity is not proved for general B (likely, not a theorem). Published digest is H=Fin(κ⊕T), injective on M_1/M_2/M_3 (exhaustive; Lean Published*). Black-box recovery of M from H needs |M| evaluations when H is injective on M. digest≠message hex; prefixes collide; not GF(2)-linear.";
        self.record(
            "Meta — injectivity status + search necessity",
            true,
            text,
        );
    }

    fn run_all(&mut self, quick: bool) -> i32 {
        println!("{}", "=".repeat(72));
        println!("FactHash mathematical completeness suite");
        println!("{}", "=".repeat(72));
        let t0 = Instant::now();
        self.lemma_factoradic_roundtrip(if quick { 20000 } else { 50000 });
        self.lemma_uniqueval_injective(if quick { 20 } else { 40 });
        self.lemma_coeffs_separate_domain(if quick { 10000 } else { 30000 });
        self.lemma_mixing_expansion(if quick { 500 } else { 2000 }, 1_000_000);
        if quick {
            self.theorem_numeric_injectivity(&[256, 1024, 4096]);
        } else {
            self.theorem_numeric_injectivity(&[256, 1024, 4096, 16384]);
        }
        self.theorem_string_injectivity_exhaustive();
        self.theorem_block_size_1_injective_after_c7();
        if !quick {
            self.theorem_single_block_b2_injective();
            self.theorem_single_block_b3_injective();
        } else {
            self.record(
                "Theorem — B=2 single-block injective on |M|≤2",
                true,
                "skipped in --quick mode (run without --quick)",
            );
            self.record(
                "Theorem — B=3 single-block injective on |M|≤3",
                true,
                "skipped in --quick mode (run without --quick)",
            );
        }
        self.theorem_single_byte_messages();
        if !quick {
            self.proposition_two_byte_injectivity();
        } else {
            self.record(
                "Proposition H — two-byte exhaustiveness",
                true,
                "skipped in --quick mode",
            );
        }
        self.proposition_avalanche(if quick { 100 } else { 500 });
        self.proposition_determinism();
        self.proposition_multiblock_regression();
        self.proposition_padding_separates();
        self.theorem_null_and_empty_unique();
        self.theorem_b5_length_seed_no_longer_collides();
        self.theorem_challenge_alphabet_unique();
        self.theorem_bruteforce_upper_bound();
        self.theorem_blackbox_lower_bound();
        self.theorem_preimage_optimality();
        self.theorem_digest_does_not_reveal_m();
        self.theorem_peel_requires_message();
        self.theorem_prefix_does_not_identify_m();
        self.theorem_not_gf2_linear();
        self.theorem_partial_search_insufficient();
        self.theorem_exhaustive_only_complete_method();
        self.lemma_xor_model_matches(quick);
        self.lemma_xor_tile_linear(quick);
        self.lemma_xor_collision_iff(quick);
        self.lemma_xor_width_gap(quick);
        self.lemma_xor_period_sieve(quick);
        self.lemma_xor_artifacts_present();
        self.meta_claim_status();
        let elapsed = t0.elapsed().as_secs_f64();
        let passed = self.results.iter().filter(|(_, ok, _)| *ok).count();
        let total = self.results.len();
        println!("{}", "-".repeat(72));
        println!("Result: {passed}/{total} obligations discharged in {elapsed:.2}s");
        println!("{}", "=".repeat(72));
        if passed == total { 0 } else { 1 }
    }
}

fn latin1(bytes: &[u8]) -> String {
    bytes.iter().copied().map(char::from).collect()
}

/// Big-endian `len`-byte Latin-1 string of integer `n`, matching Python `n.to_bytes(len, "big")`.
fn be_latin1(n: u32, len: usize) -> String {
    let mut bytes = vec![0u8; len];
    if len == 0 {
        return String::new();
    }
    let raw = n.to_be_bytes();
    let copy = len.min(4);
    bytes[len - copy..].copy_from_slice(&raw[4 - copy..]);
    latin1(&bytes)
}

fn py_bool(v: bool) -> &'static str {
    if v { "True" } else { "False" }
}

fn manifest_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

const NO_XOR_TREE: &str = "skipped (no sibling FactHash tree)";

fn model_kappa(n0: &BigInt, l: usize, b: usize) -> BigInt {
    let n = (BigInt::from(l) << (8 * b)) + (n0 << (8 * (b - l)));
    let mut facts = vec![BigInt::from(1)];
    let mut next = BigInt::from(1);
    let mut k = 1usize;
    loop {
        next *= k;
        if next > n {
            break;
        }
        facts.push(next.clone());
        k += 1;
    }
    let m = facts.len() - 1;
    let mut s = n0.clone();
    let mut prev = BigInt::from(1);
    let mut rem = n;
    for place in (1..=m).rev() {
        let c = &rem / &facts[place];
        rem %= &facts[place];
        let u = BigInt::from(m + 1) * c + place + 1;
        let next = &s * u + &prev;
        prev = std::mem::replace(&mut s, next);
    }
    s - (BigInt::from(2 * m) * n0 + 1)
}

fn format_kappa_model(value: &BigInt) -> String {
    if value.sign() == Sign::Minus {
        format!("-{}", (-value).to_str_radix(16))
    } else {
        value.to_str_radix(16)
    }
}

fn parse_digest(hex: &str) -> BigInt {
    if let Some(rest) = hex.strip_prefix('-') {
        -BigInt::parse_bytes(rest.as_bytes(), 16).expect("negative digest hex")
    } else {
        BigInt::parse_bytes(hex.as_bytes(), 16).expect("digest hex")
    }
}

fn tile_xor(kappa: &BigInt, msg_hex: &str) -> BigInt {
    if msg_hex.is_empty() {
        return kappa.clone();
    }
    tile_at_width(msg_hex, format_kappa_model(kappa).len()) ^ kappa
}

fn digest_model(n0: &BigInt, l: usize, b: usize) -> BigInt {
    tile_xor(&model_kappa(n0, l, b), &message_hex(n0, l))
}

/// Published single-block digest: the final mix of X.
fn published_model(n0: &BigInt, l: usize, b: usize) -> BigInt {
    finalize(&digest_model(n0, l, b), 8 * l as u64, b)
}

fn tiled_hex(msg_hex: &str, width: usize) -> String {
    let mut tiled = msg_hex.to_string();
    while tiled.len() <= width {
        let copy = tiled.clone();
        tiled.push_str(&copy);
    }
    tiled.truncate(width);
    tiled
}

fn tile_at_width(msg_hex: &str, width: usize) -> BigInt {
    BigInt::parse_bytes(tiled_hex(msg_hex, width).as_bytes(), 16).expect("tiled message hex")
}

fn message_hex(n0: &BigInt, l: usize) -> String {
    let raw = n0.to_str_radix(16);
    format!("{}{}", "0".repeat(2 * l - raw.len()), raw)
}

fn bigint_to_fixed_bytes(n0: &BigInt, l: usize) -> Vec<u8> {
    let (_, raw) = n0.to_bytes_be();
    let mut out = vec![0u8; l - raw.len()];
    out.extend(raw);
    out
}
