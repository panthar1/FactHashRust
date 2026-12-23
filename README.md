# FactHash Rust Implementation

This repository contains the **Rust implementation** of FactHash ([paper](https://github.com/panthar1/FactHash/blob/main/papers/FactHash-Unique-Preimage.pdf)), a hashing algorithm with a tunable fixed-size input block and a digest 2× to 4× the size of the block. Its digests match the Python reference exactly. The Python reference implementation, the full details, the proofs and the Lean formalization are in the [main FactHash repository](https://github.com/panthar1/FactHash).

### FactHash Implementations

| Repository | Description |
|---|---|
| [FactHash (Python)](https://github.com/panthar1/FactHash) | Original Python implementation of FactHash, with proofs and paper |
| [FactHashJS](https://github.com/panthar1/FactHashJS) | JavaScript implementation of FactHash. |
| [FactHashJava](https://github.com/panthar1/FactHashJava) | Java implementation of FactHash. |
| [FactHashPHP](https://github.com/panthar1/FactHashPHP) | PHP implementation of FactHash. |
| [FactHashC](https://github.com/panthar1/FactHashC) | C implementation of FactHash. |
| [FactHashRust](https://github.com/panthar1/FactHashRust) | Rust implementation of FactHash. |

## Use in your project

This Rust library is the `facthash` crate in [`FactHash.rs`](FactHash.rs). Add it as a path dependency and keep [`LICENSE`](LICENSE) with redistributed copies. `FactHash::new()` uses a 256-byte block size. `FactHash::with_block_size(n)` selects another block size.

```toml
[dependencies]
facthash = { path = "../FactHashRust" }
```

```rust
use facthash::FactHash;

fn main() {
    let h = FactHash::new();

    let digest = h.facthash_digest_string("hello");
    println!("string: {digest}");

    // Raw bytes are hashed as Latin-1, the same encoding the Python library uses.
    let bytes = [0x68_u8, 0x69];
    let text: String = bytes.iter().copied().map(char::from).collect();
    println!("bytes: {}", h.facthash_digest_string(&text));

    println!("number: {}", h.facthash_digest_number(6912));

    match h.facthash_digest_file("README.md") {
        Some(digest) => println!("file: {digest}"),
        None => println!("file: could not be read"),
    }
}
```

Strings passed to `facthash_digest_string` must be Latin-1 (code points `U+0000` through `U+00FF`). `facthash_digest_number` takes a non-negative integer. `facthash_digest_file` returns `None` when the path cannot be read, and an empty file hashes to `"0"`. More examples are in [`test.rs`](test.rs).

## Proofs

This Rust repository does not include formal proofs. For the proof papers, Lean formalization, and current proof status, visit the [main FactHash GitHub repository](https://github.com/panthar1/FactHash).

## License

**Apache License 2.0** — see [`LICENSE`](LICENSE).

The 2011 release used the GPL. The project has been **relicensed to Apache-2.0** so others can use and redistribute it more freely while keeping attribution to Bobby Kramer as the creator.

## Files

### Rust implementation

| File | Role |
|------|------|
| [`FactHash.rs`](FactHash.rs) | Rust library |
| [`Cargo.toml`](Cargo.toml) | Crate manifest |
| [`test.rs`](test.rs) | Usage examples |
| [`FactHash_Tests.rs`](FactHash_Tests.rs) | Mathematical regression suite |

### Other files

| File | Role |
|------|------|
| [`LICENSE`](LICENSE) | Apache License 2.0 |
| `COPYRIGHT` | Copyright and relicensing note |
| `.gitignore` | Ignores the Cargo `target/` directory |

## Build and tests

Run the examples and the regression suite with Cargo:

```sh
cargo run --bin test
cargo test --lib
cargo run --release --bin FactHash_Tests -- --quick
```

`FactHash_Tests` also accepts `--demo`. Without `--quick`, the suite includes the large single-block exhaustions and needs much more time and memory.

## Historical version

The original 2011 sources and version history are maintained in the [main FactHash GitHub repository](https://github.com/panthar1/FactHash).

## Challenge

**2026 challenge** (256-byte block size). Challenge and proof context are available in the [main FactHash GitHub repository](https://github.com/panthar1/FactHash). Call the digest below `H(M)`:

```
H(M) = 29b3a12e893241d31f50f54693e3fb62cb3d7613f1669b74f79adc75125842149f55cdafc1360ecdb8e4dd2405c279208e3af0dd84d8d9bbb365c68da162423e660c463903ce501e6a958131f4027eef093129deb85c9061bfaaa4a3b1e2bfc0ade801f27e87e9a1110ccdb5bf5337d388e32de5ad4cdd0130c52fdfad2743b884109210b86d1a0da0ba1931d4c70930333e306d222d54984b59d8556e63ae7f55457427c9b6ab9eebab87240e59e6992d506a54f90f2b4201f547ccb71313575e43d58296ba75efe9fd27ce5f640d0fe99f90ef8990af13f0937993300f4eb367849010309d587bceececbcdcc803c03dc9f80ffbfd62685c0364bd1392b8879948711518ef1adfa33847ecf7011133ac4e8917a1405ead16809a7ced5d8977dfce61eaaba387653ebf2a521c42be1cb536aa0273dbb116d4c85d909adcfe833d13d5dba733fcfe40731d6b892dd0db39dc6c720c8bcaad426170439ce309c667e766fcae933f2d6b07823b8c67b219b9d841e31dae0a191325f8ef52b96da6e54aff5e983dd6a2cd44b8fce7f56d49856428e05c6f907dd2288a18aa7a2369f86edf9a7cf569e8349e93c2c521e2246a3f043c1fa50dba9ad4e0ccea73e3204e8ba25385bb91c51320b3b7be596ff3c6aa0088c91212af66d3f4af61754ff82d9d94fc351c1a92a60a7e1441e0c14e94e2da79827387e252602c27bac095f38f57ca5f269923a5a87fe6d1a53b1ef37c223861db628936dcf2262de56a9faa5bd6b7df16347fabb4dc
```

Find either:

- the original message `M` such that `facthash_digest_string(M) = H` under the **current** algorithm, or
- any other attack on that `H` (collision, second preimage, etc.) under the current code.

**Hint:** `M` is an ASCII string using characters found on a standard keyboard, shorter than one block.

I will also **still accept answers to the 2011 challenge** described in the [main FactHash GitHub repository](https://github.com/panthar1/FactHash) (that digest is under the historical 2011 implementation only — digests differ from 2026).

Please notify me if you find an answer to either challenge, and I will confirm promptly.

---

Thanks.  
Bobby Kramer
