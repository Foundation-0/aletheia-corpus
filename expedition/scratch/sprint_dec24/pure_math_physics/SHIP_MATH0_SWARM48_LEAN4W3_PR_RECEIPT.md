# math0 ship receipt

| Field | Result |
| --- | --- |
| PR | https://github.com/Foundation-0/math0/pull/611 |
| Branch | `studies/lean4-wave3-hadamard-permutation-crouzeix-trace` |
| Commit | `e8ccc2b6518097e69e6b844c1febefba7aee93a9` |
| Files | 13 total: 11 sealed deliverables, `README.md` and `SHA256SUMS.txt`. No briefs, references or logs. |
| Verifiers | 6/6 passed without references under all required flags. RC=0, 0 B stderr, `PYCACHE=0`. |
| Stdout | Byte-identical across modes. Static: 490 B, `1f480186f1983b3a067d34a169c64511b92fd03da830f5e3378d66f8d8800bd5`. Independent: 742 B, `2fb6026d7e158108846b45779f7f04a614cb5b8e509c70d7c09d04d0036e6865`. |
| Manifest | `sha256sum -c SHA256SUMS.txt` passed 12/12. |
| Prose | Local and live gates passed with 0 failures and 0 warnings. Leak scans found 0 hits. |
| Live body | Byte-identical to the gated local body. |
| Status | `uncompiled_source`. No `lake build` or `leanchecker --fresh` ran. |
| Cleanup | Temporary clone, PR bodies and verification artifacts removed. |
