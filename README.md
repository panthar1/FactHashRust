# FactHash Rust Implementation

This repository contains the **Rust implementation** of FactHash. FactHash is a **variable length** hashing algorithm. This repository does not include the formal proofs, Python reference implementation, or Lean formalization; for those, visit the [main FactHash GitHub repository](https://github.com/panthar1/FactHash).

What sets FactHash apart from typical hashes (SHA-2, SHA-3, …) is a **fixed-length block input** (the block size $B$ is itself **variable** — choose any security amount you want via `BLOCK_SIZE_BYTES`; default 256 bytes) with a **variable-length output digest**: once $B$ is chosen, every input block is that width after padding, and the resulting digest is the full keystream $\kappa$ (bit length grows with the mix), not a truncated fixed-width tag. 

The FactHash keystream $\kappa$ has been [proven injective](https://github.com/panthar1/FactHash/blob/main/papers/FactHash-Unique-Preimage.pdf): distinct single-block messages give distinct $\kappa$. The published digest adds one final step, an XOR of $\kappa$ with the tiled message (the 2011 combiner), which stops a modular (CRT) attack that recovers messages from bare $\kappa$. **That last XOR step is not proved to preserve injectivity for $B\ge 4$.** It is **proved in Lean to be collision-free on $\mathcal{M}_2$ and $\mathcal{M}_3$** (all 65,793 messages of up to 2 bytes; all 16.8 million of up to 3 bytes). Same-width collisions must hit a truncated Top2 birthday and then clear proved period/parity sieves; under the residual, expected colliding pairs are about $2^{-33}$ at 4-byte blocks and about $2^{-117}$ at 16-byte blocks. See the [short proof](https://github.com/panthar1/FactHash/blob/main/papers/FactHash-Short-Proof.pdf), section *The final XOR step*.

#### With FactHash, you choose your own security level based on your needs!

### FactHash Implementations

| Repository | Description |
|---|---|
| [FactHash (Python)](https://github.com/panthar1/FactHash) | Original Python implementation of FactHash, with proofs and papers |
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

`FactHash_Tests` also accepts `--demo` and `--seals`. Without `--quick`, the suite includes the large single-block exhaustions and needs much more time and memory.

## Historical version

The original 2011 sources and version history are maintained in the [main FactHash GitHub repository](https://github.com/panthar1/FactHash).

## Challenge

**2026 challenge** (256-byte block size). Challenge and proof context are available in the [main FactHash GitHub repository](https://github.com/panthar1/FactHash). Call the digest below `H(M)`:

```
H(M) = c0d41906cb7b78a7355ce751f84bcd7785f3b19e8653721de7dd772df2ecf9865b032bfe5eac770680103f19a1df998a350251eb84ec914b10efd493ddf672a2a230a8260829f428557a6337bbe45b11bfbab87fc80d5b6487e378b925c27758ad556cc1c1448b09f147b4722a7742ec81999a43ea411694cba8eb4e0fa213289f7c4e49798cbb90f951cdc307eb41a450f6c95a1026dafd62de66ff9fc5a50a7d3fc0ef9463475d39ee4b036d7352f453738ead332d38cbb762f479748050731edd4fcf6078ac760856a31f44e1f7833802072d84b2784e3c78bf26e0bdee3182c6eb3af2181db5e069f8b398d5697c67eb78f7f2a8cf4123cfdea20081bf17b7d49c159e8b1e30f728db3bee4f263d515e6f6b00733fe310f09a9076ffdb0b04608443a8622889b40cfc24c06e386527ffaa807577c540bf7325e116ea284bc20a34c45ac73d11671a6d96925b8a601f2aa9effc8454b0ee025bfde3545d54b50b2c4815fcebd1cabadca35c647437bdbc23a2251322fec79bec2effe1fdb6e845eb2f93ecb716097d828024573c8ec1c468232ef8d359d65c9a5f0f8b6f46265ee74c2273024b30fda505d19aa9fac2182f41d356c2280f44cc417d4e79aa3bf083aecb757c031dec70f66a109793c9c3c87ab97fd8f6f82bd0d042e3349906a4fdcd220fb9899300786213fb37e89994db83504d05d8f46a94b3bdfaf447199634999469243ce43de92ead5436477f09c34b33416de59591bd5c8aa372c244fdc954c34c87252f2e940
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
