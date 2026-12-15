// FactHash — current examples (Rust)
// Copyright 2011-2026 Bobby Kramer
// Licensed under the Apache License, Version 2.0 — see LICENSE and NOTICE
//
// Port of test.py. Calls and arguments match the Python examples.
//
//   cargo run --bin test
//
// Python:
//   h = FactHash()
//   h.facthash_digest_string(msg)
//   h.facthash_digest_number(n)
//   h.facthash_digest_file(path)

use facthash::FactHash;

fn example_string() {
    let h = FactHash::new();
    let msg = "This is a test str!";
    let ret = h.facthash_digest_string(msg);
    println!("string '{msg}'");
    println!("{} Bit hash returned below:", ret.len() * 4);
    println!("{ret}");
}

fn example_nums() {
    let h = FactHash::new();
    let n = 6912;
    let ret = h.facthash_digest_number(n);
    println!("number {n}");
    println!("{} Bit hash returned below:", ret.len() * 4);
    println!("{ret}");
}

fn example_file() {
    let h = FactHash::new();
    let path = "README.md";
    let ret = h.facthash_digest_file(path);
    println!("file '{path}'");
    match ret {
        Some(ret) => {
            println!("{} Bit hash returned below:", ret.len() * 4);
            println!("{ret}");
        }
        None => {
            println!("None Bit hash returned below:");
            println!("None");
        }
    }
}

fn example_chars() {
    let h = FactHash::new();
    let limit = 20;
    let mut s = "a".to_string();
    println!("chars: 'a'.. ({limit} times)");
    for _ in 0..limit {
        println!("{}", h.facthash_digest_string(&s));
        s.push('a');
    }
}

fn example_num_range() {
    let h = FactHash::new();
    let limit = 20;
    println!("nums: 1..{limit}");
    for i in 1..=limit {
        println!("{i} {}", h.facthash_digest_number(i));
    }
}

fn main() {
    example_string();
    example_nums();
    example_file();
    example_chars();
    example_num_range();
}
