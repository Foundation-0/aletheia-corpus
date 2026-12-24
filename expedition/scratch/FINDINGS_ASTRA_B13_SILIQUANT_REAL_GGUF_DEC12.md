# SmolLM2-135M CPU verification
[PR #153](https://github.com/Moissanite-Labs/siliquant/pull/153) · [Measurements](https://github.com/Moissanite-Labs/siliquant/pull/153#issuecomment-7658388845) · `61feaa42ba73ee806b68d9d2d47dfa4573ea3d96`
[CI passed](https://github.com/Moissanite-Labs/siliquant/actions/runs/49016515264) on Python 3.11, 3.12 and 3.13. All 11 GitHub checks passed, including CodeQL.
Stock llama.cpp b13171 loaded FP16 with zero warnings/errors. All 8,192 IDs matched Transformers. After 512 tokens, max |Δ| = 2.2172927856445312e-05 across 49,152 logits and both top-1 IDs were 253.
Calibration used 512 Frankenstein tokens or uniform IDs (seed 42). Alice supplied 16 × 512 disjoint evaluation tokens, 4,080 scored predictions. File bpw includes metadata. Speed includes process startup and scoring.

| Export | Bytes | File bpw | PPL | KL (nats) | Top-1 % | Eval tok/s |
|---|---:|---:|---:|---:|---:|---:|
| FP16 | 270,885,216 | 16.110334 | 12.1101 | 0.000000 | 100.000 | 381.266 |
| RTN | 232,731,008 | 13.841192 | 13.096271 | 0.068208 | 84.902 | 438.997 |
| PC-WSC text | 232,731,008 | 13.841192 | 12.43699 | 0.019751 | 91.005 | 429.785 |
| PC-WSC random | 232,731,008 | 13.841192 | 12.476811 | 0.027188 | 89.730 | 429.130 |
| Stock matched | 232,731,008 | 13.841192 | 12.844632 | 0.055401 | 85.049 | 377.665 |
| Stock matched + imatrix | 232,731,200 | 13.841204 | 12.34536 | 0.018522 | 91.912 | 427.010 |
| Stock Q4_K_S | 102,038,912 | 6.068552 | 13.399497 | 0.087728 | 82.132 | 428.915 |
| Stock Q4_K_S + imatrix | 102,039,104 | 6.068563 | 12.725016 | 0.043779 | 86.985 | 427.056 |
| Text ridge 0 | 232,731,008 | 13.841192 | 12.472377 | 0.028711 | 89.657 | 421.991 |
| Text ridge 0.05 | 232,731,008 | 13.841192 | 12.417335 | 0.021311 | 90.539 | 430.846 |

**WIN vs RTN** at identical bytes on 30 down projections. Stock imatrix won the matched tensor mix. Default Q4_K_S had 180 width fallbacks.
At a = 0 / 0.05 / 0.15, worst first-layer block condition was 73,089 / 1,617 / 550 at N = 512. At N = 128 all six blocks had rank 128 and only a = 0 failed. Maximum relative column-energy error vs imatrix was 4.4341e-6 over 210 projections.
Pre-RoPE adjacent key cosine over 512 tokens and 90 heads had min 0.444478, median 0.867231, p90 0.905697, max 0.954987 and 81/90 ≥ 0.72.
Peak RSS in KiB was 63,432 for PC-WSC text, 526,572 for imatrix and 981,220 for Transformers. All ten GGUF hashes reproduced.
47 package/integration tests and 68 legacy CPU scripts (740 checks) passed per mode in `-I -B`, `-I -O -B` and `-I -B -W error`. C11 `-O3 -Wall -Wextra -Werror`, ASan and UBSan passed.
A legacy test stopped at 1,622,128 KiB summed RSS during a compiler launch. Its individual peak is unknown. With compilation first, reruns peaked at 937,536 KiB summed and showed shared-page double counting.
`aletheia audit-check .` passed. `aletheia audit-check --safety-scan .` returned FAIL with 0 findings, 2 oversized JSONs and 14 undecodable files (11 assets and 3 build outputs).
Safety scans passed on all 51 PR files and all 1,147 tracked UTF-8 files with an 8 MiB limit. Zero detected secrets, host paths, bare assertions or bytecode caches.
WEIGHTS=0. Clean worktree. Temporary checkpoint, GGUF files and CPU runtime removed.
