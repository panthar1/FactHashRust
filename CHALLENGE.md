# FactHash C challenge (2026)

**Target:** the C implementation in [`FactHash.c`](FactHash.c), using its fixed 256-byte block size.

Call the digest below `H(M)`:

```
H(M) = c0d41906cb7b78a7355ce751f84bcd7785f3b19e8653721de7dd772df2ecf9865b032bfe5eac770680103f19a1df998a350251eb84ec914b10efd493ddf672a2a230a8260829f428557a6337bbe45b11bfbab87fc80d5b6487e378b925c27758ad556cc1c1448b09f147b4722a7742ec81999a43ea411694cba8eb4e0fa213289f7c4e49798cbb90f951cdc307eb41a450f6c95a1026dafd62de66ff9fc5a50a7d3fc0ef9463475d39ee4b036d7352f453738ead332d38cbb762f479748050731edd4fcf6078ac760856a31f44e1f7833802072d84b2784e3c78bf26e0bdee3182c6eb3af2181db5e069f8b398d5697c67eb78f7f2a8cf4123cfdea20081bf17b7d49c159e8b1e30f728db3bee4f263d515e6f6b00733fe310f09a9076ffdb0b04608443a8622889b40cfc24c06e386527ffaa807577c540bf7325e116ea284bc20a34c45ac73d11671a6d96925b8a601f2aa9effc8454b0ee025bfde3545d54b50b2c4815fcebd1cabadca35c647437bdbc23a2251322fec79bec2effe1fdb6e845eb2f93ecb716097d828024573c8ec1c468232ef8d359d65c9a5f0f8b6f46265ee74c2273024b30fda505d19aa9fac2182f41d356c2280f44cc417d4e79aa3bf083aecb757c031dec70f66a109793c9c3c87ab97fd8f6f82bd0d042e3349906a4fdcd220fb9899300786213fb37e89994db83504d05d8f46a94b3bdfaf447199634999469243ce43de92ead5436477f09c34b33416de59591bd5c8aa372c244fdc954c34c87252f2e940
```

Find either:

- the original message `M` such that `facthash_digest_string(M, &digest)` returns `H` under the **current C implementation**, or
- any other attack on that `H` (collision, second preimage, etc.) under the current code.

**Hint:** `M` is an ASCII string using characters found on a standard keyboard, shorter than one block.

Answers to the **2011** challenge in the [main FactHash GitHub repository](https://github.com/panthar1/FactHash) are **still welcome** (historical implementation only; digests differ).

Please notify me if you find an answer to either challenge, and I will confirm promptly.
