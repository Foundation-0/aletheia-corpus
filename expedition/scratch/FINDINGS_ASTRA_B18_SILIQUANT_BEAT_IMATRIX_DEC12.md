# SmolLM2-135M CPU verification
[PR #153](https://github.com/Moissanite-Labs/siliquant/pull/153) · [Results](https://github.com/Moissanite-Labs/siliquant/pull/153#issuecomment-7659113803) · `1670cef91071e547660f021a45b0669437ee4e1f`
[CI](https://github.com/Moissanite-Labs/siliquant/actions/runs/49021379812) · [CodeQL](https://github.com/Moissanite-Labs/siliquant/actions/runs/49021375879) · All 11 checks passed on this commit.
llama.cpp b13171, 512 Frankenstein tokens or random IDs (seed 42), 8,192 Alice tokens, 4,080 scored predictions. KL is in nats vs F16.

| Scope | Export | Bytes | PPL | KL | Top-1 % |
|---|---|---:|---:|---:|---:|
| A · 30 | RTN | 232,731,008 | 13.096271 | 0.068208 | 84.902 |
| A | Weighted grid only | 232,731,008 | 12.362204 | 0.016714 | 91.324 |
| A | Unweighted grid + Cholesky | 232,731,008 | 12.921063 | 0.064901 | 84.485 |
| A | Legacy PC-WSC | 232,731,008 | 12.436990 | 0.019751 | 91.005 |
| A | PC-WSC-W, zero passes | 232,731,008 | 12.337035 | 0.016965 | 92.108 |
| A | PC-WSC-W, one pass | 232,731,008 | 12.388857 | 0.017148 | 91.789 |
| A | PC-WSC-W, random | 232,731,008 | 12.408269 | 0.023117 | 90.221 |
| A | Stock matched + imatrix | 232,731,200 | 12.345360 | 0.018522 | 91.912 |
| B · 210 | Mixed RTN | 91,726,208 | 15.370147 | 0.241378 | 70.270 |
| B | Weighted grid only | 91,726,208 | 13.586978 | 0.109118 | 81.176 |
| B | PC-WSC-W, zero passes | 91,726,208 | 13.189927 | 0.097478 | 82.181 |
| B | PC-WSC-W, one pass | 91,726,208 | 13.209830 | 0.093099 | 81.691 |
| B | PC-WSC-W, random | 91,726,208 | 13.589617 | 0.123032 | 80.245 |
| B | Stock mixed + imatrix | 91,726,400 | 13.557780 | 0.117733 | 80.098 |
| B | Stock Q4_0 + imatrix | 91,892,288 | 13.720861 | 0.134411 | 79.191 |
| B | Stock Q4_K_S + imatrix | 102,039,104 | 12.725016 | 0.043779 | 86.985 |
| B | Same preset, 27 Q4_K substitutions | 102,039,104 | 12.768986 | 0.042067 | 87.451 |

**Matched wins** on A with zero passes and B with either text fit. One pass on A lost PPL by 0.043497. Stock Q4_K_S + imatrix beat mixed text on both metrics at 10,312,896 more bytes.
C11 pack/decode Mparams/s measured 0.887256/2083.877699 for Q4_K and 2.270808/1710.140389 for Q4_0. Zero Python/C11 or GGML mismatches. No regressions on 103,680 blocks.
Peak RSS in KiB reached 71,872 for full text export, 978,504 for Transformers and 1,172,768 sampled across a legacy process tree. Repacking reproduced the full text hash.
All three isolated modes passed 63 package/integration tests and 740 legacy checks across 68 scripts each. Five checks used private certificate copies and a Gemma shape test used synthetic K/V.
Strict C11, ASan, UBSan, audit-check and all 57 PR files passed. Zero detected secrets, host paths, bare asserts or bytecode. WEIGHTS=0. Clean worktree and scratch removed.
