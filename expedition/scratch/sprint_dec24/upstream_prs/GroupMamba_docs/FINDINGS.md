# GroupMamba staging findings

- Local commit `66a2d68038ca5c099c55e99c37ff58d633522a10` on `fix/cross-scan-nonsquare-backward` from `c1800ed262e995de3c645348e7e0202e8385f334`. Clean worktree.
- Upstream had zero PRs. Issues #1, #2, #4, #5 and #6 were open. #5 and #6 had zero comments at recheck.
- Changed `classification/models/csms6s.py` lines 108 and 185 and added `tests/test_cross_scan.py`. The tree has one copy of `csms6s.py` and no detection or segmentation source directories.
- CPU Python 3.12.16 and PyTorch 2.15.0+cu132. For the finite-difference probe, inputs were `arange(4*H*W)/16` shaped `(2,2,H,W)`, output weights were `(arange(numel) % 17 - 8)/8`, and the central step was `2^-16`.

| Shape | Max grad error before → after (scan order 1, 2, 3, 4) | Base gradcheck failures |
| --- | --- | --- |
| (3, 5) | (0.0, 1.875, 0.0, 1.875) → (0.0, 0.0, 0.0, 0.0) | 2, 4 |
| (4, 6) | (0.0, 2.0, 0.0, 2.0) → (0.0, 0.0, 0.0, 0.0) | 2, 4 |
| (4, 4) | (0.0, 0.0, 0.0, 0.0) → (0.0, 0.0, 0.0, 0.0) | None |
| (7, 11) | (0.0, 2.0, 0.0, 2.0) → (0.0, 0.0, 0.0, 0.0) | 2, 4 |

- Square outputs and gradients matched by byte comparison across all four scans. Shared SHA-256 `b74de89377441af5b6e45f98585059ac8e415d9ec808e890d014be46c85de7a5`.
- R4 unittest `-I -B` RC=0, `-I -O -B` RC=0, `-I -B -W error` RC=0. Zero bare asserts in the test. The base test reproduced six Jacobian errors. All 16 cases passed `gradcheck` after the fix.
- Apros `--dupes` receipts for PR_BODY.md, ISSUE5_COMMENT.md and ISSUE6_COMMENT.md each returned RC=0 with zero warnings.

```text
6283882d811d8d6c0b4ae2f0fc9b8de710221bba3f5adde9f417854b7ad77a8f  GroupMamba/classification/models/csms6s.py
d2e57050c6e0e06d1bda568289b8587ce0fb3088ac4c69de5ccfb66487172696  GroupMamba/tests/test_cross_scan.py
c6272e76c3b27a7664040a6b391d962d25e61de07c02c22a53443fa175f97753  GroupMamba_docs/PR_BODY.md
6693e6fd226c131c0b308e1935616c9e056dca0e09f48022623fa561976ba432  GroupMamba_docs/ISSUE5_COMMENT.md
da78274c578aac4aa42ff9872f44b93574887fed01d3f87e6fd7037c946b75cc  GroupMamba_docs/ISSUE6_COMMENT.md
```
