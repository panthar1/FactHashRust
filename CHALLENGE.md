# FactHash Rust challenge (2026)

**Target:** the Rust implementation in [`FactHash.rs`](FactHash.rs), using its default 256-byte block size.

Call the digest below `H(M)`:

```
H(M) = 29b3a12e893241d31f50f54693e3fb62cb3d7613f1669b74f79adc75125842149f55cdafc1360ecdb8e4dd2405c279208e3af0dd84d8d9bbb365c68da162423e660c463903ce501e6a958131f4027eef093129deb85c9061bfaaa4a3b1e2bfc0ade801f27e87e9a1110ccdb5bf5337d388e32de5ad4cdd0130c52fdfad2743b884109210b86d1a0da0ba1931d4c70930333e306d222d54984b59d8556e63ae7f55457427c9b6ab9eebab87240e59e6992d506a54f90f2b4201f547ccb71313575e43d58296ba75efe9fd27ce5f640d0fe99f90ef8990af13f0937993300f4eb367849010309d587bceececbcdcc803c03dc9f80ffbfd62685c0364bd1392b8879948711518ef1adfa33847ecf7011133ac4e8917a1405ead16809a7ced5d8977dfce61eaaba387653ebf2a521c42be1cb536aa0273dbb116d4c85d909adcfe833d13d5dba733fcfe40731d6b892dd0db39dc6c720c8bcaad426170439ce309c667e766fcae933f2d6b07823b8c67b219b9d841e31dae0a191325f8ef52b96da6e54aff5e983dd6a2cd44b8fce7f56d49856428e05c6f907dd2288a18aa7a2369f86edf9a7cf569e8349e93c2c521e2246a3f043c1fa50dba9ad4e0ccea73e3204e8ba25385bb91c51320b3b7be596ff3c6aa0088c91212af66d3f4af61754ff82d9d94fc351c1a92a60a7e1441e0c14e94e2da79827387e252602c27bac095f38f57ca5f269923a5a87fe6d1a53b1ef37c223861db628936dcf2262de56a9faa5bd6b7df16347fabb4dc
```

Find either:

- the original message `M` such that `FactHash::new().facthash_digest_string(M)` returns `H` under the **current Rust implementation**, or
- any other attack on that `H` (collision, second preimage, etc.) under the current code.

**Hint:** `M` is an ASCII string using characters found on a standard keyboard, shorter than one block.

Answers to the **2011** challenge in the [main FactHash GitHub repository](https://github.com/panthar1/FactHash) are **still welcome** (historical implementation only; digests differ).

Please notify me if you find an answer to either challenge, and I will confirm promptly.
