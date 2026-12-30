# VERDICT: KEEP_V1

**Keep B3.** The frozen challenger `F0_R0` reduced fresh pooled KL from 0.04369115 to 0.04154268 and ARC-C KL from 0.03891785 to 0.03739079.
**Three vetoes** remain. GSM8K KL rose by 0.00140027, perplexity rose on all four splits, and the B3 reflection won 2/56 windows. No HF release staged.

## Selection before test access

Fixed Gemma-4-E4B-IT J_local_80 (J80), 343 FP16 scale tensors, codes, embeddings, BF16 rounding and 30 tanh(z/30). Only final RMSNorm changed.
F and R denote NLL weights in fit and Hyper ranking. The suffix 05 means 0.05. Fit used rows 0–47, Hyper 56–63 and Selection 48–55.
BEST_KL minimized mean Hyper and Selection KL over pure-KL-ranked finalists. Strict zero hinge and the separate 27-point grid both chose #0 with identical bytes.
All 27 F05 Hyper records matched S23 exactly, including folds. #21 reproduced the S23 +R SHA-256. Indices start at zero.

| Readout | Proposal | Hinge / step / penalty | Hyper KL | Hyper NLL | Selection KL |
|---|---:|---|---:|---:|---:|
| B3 | — | — | 0.04411234635470919 | 3.817222 | 0.042973099 |
| J80 | — | — | 0.0446424930431987 | 3.802849 | 0.042660302 |
| **F0_R0** and grid | #0 | 0 / 0.5 / .002 | 0.04254268014098159 | 3.893266 | 0.040791796 |
| F0_R05 | #1 | 0 / 0.5 / .02 | 0.04286894964414734 | 3.835891 | 0.040866608 |
| F05_R0 | #26 | .05 / 1.5 / .2 | 0.043000591099541075 | 3.827927 | 0.041225677 |
| F05_R05 | #21 | .05 / 1 / .002 | 0.0444997261258713 | 3.781584 | 0.042433403 |
| Scalar | αw | α = 0.9566873312 | 0.042943696800149075 | 3.842206 | 0.041006181 |

## Fresh kill gates

| Paired contrast, first minus second | Δ pooled KL | Δ ARC-C KL | ARC-C wins | Decision |
|---|---:|---:|---:|---|
| Ranking at F05, #26 − #21 | −0.00166296 | −0.00058783 | 7/8 | Survives |
| Remove fit NLL at R0, #0 − #26 | −0.00072663 | −0.00013049 | 5/8 | Helps |
| Remove fit NLL at R05, #1 − #21 | −0.00180468 | −0.00059741 | 7/8 | Helps |
| Diagonal #0 − scalar | −0.00043793 | −0.00001395 | 5/8 | Small ARC-C difference |

The fit effect survives at both rankings. Each comparison includes reselection within the same grid. It cannot isolate the gradient from curvature or the selected hinge.
Both #21 and #26 beat B3 on fresh ARC-C. The old replay below measures how much of S23’s loss reranking recovered. The scalar (1 DOF) captures most of the diagonal (2,560 DOF) gain over J80 on ARC-C.
**Promotion fails.** Hyper, Selection, pooled KL, three split KLs, all retention floors and wins (56 ≥ 54 vs A, 49 ≥ 48 vs B3) pass.
Nulls retain the challenger norm. null_A won 0/56 vs A. null_B3 beat B3 on WikiText-2 windows 4 and 7 (zero-based), exceeding the zero-win limit.
GSM8K window 2 contributed +0.014436 KL vs B3. J80 already trailed there by 0.013640. All eight windows count.

| Fresh split | B3 KL | BEST_KL | B3 PPL | BEST PPL | Retained | Wins A / B3 |
|---|---:|---:|---:|---:|---:|---:|
| WikiText-2 | 0.05264683 | 0.04952256 | 79.70 | 86.14 | 127.67% | 8 / 7 |
| Wiki 16K | 0.04581587 | 0.04326811 | 92.96 | 103.42 | 122.62% | 32 / 30 |
| GSM8K | 0.02251096 | 0.02391123 | 11.04 | 11.50 | 109.17% | 8 / 5 |
| ARC-C | 0.03891785 | 0.03739079 | 20.08 | 21.00 | 110.57% | 8 / 7 |
| Pool | 0.04369115 | 0.04154268 | 65.71 | 72.07 | 121.62% | 56 / 49 |

Each set has 22,528 targets. Wiki 16K uses 32 independent 512-target windows. Each other split uses 8 × 256. ARC-C measures next-token fidelity.
Pool weights are (1, 8, 1, 1)/11 in split order. H is mean student softmax entropy in nats. PPL = exp(mean NLL). Wins count strictly lower window KL out of 56.
Retention = (KL_A − KL_arm)/(KL_A − KL_J80), computed after averaging. Floors are 99% per split and 99.3% pooled. Tables round for display.

## FRESH · primary gate

| Arm | Pool KL | NLL | PPL | H | Pool retained | ARC-C KL | ARC-C retained | Wins A / B3 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| A | 0.05582938 | 4.299987 | 73.699 | 1.268147 | 0.000% | 0.04790229 | 0.000% | 0 / 0 |
| B3 | 0.04369115 | 4.185211 | 65.707 | 1.344625 | 103.330% | 0.03891785 | 94.505% | 56 / 0 |
| J_local_80 | 0.04408233 | 4.169681 | 64.695 | 1.369456 | 100.000% | 0.03839547 | 100.000% | 56 / 29 |
| F0_R0 | 0.04154268 | 4.277601 | 72.067 | 1.263576 | 121.619% | 0.03739079 | 110.568% | 56 / 49 |
| F0_R0_grid | 0.04154268 | 4.277601 | 72.067 | 1.263576 | 121.619% | 0.03739079 | 110.568% | 56 / 49 |
| F0_R05 | 0.04212759 | 4.208490 | 67.255 | 1.319340 | 116.640% | 0.03751169 | 109.296% | 56 / 48 |
| F05_R0 | 0.04226931 | 4.199451 | 66.650 | 1.322466 | 115.434% | 0.03752128 | 109.195% | 56 / 48 |
| F05_R05 | 0.04393227 | 4.148546 | 63.342 | 1.351033 | 101.277% | 0.03810911 | 103.012% | 56 / 27 |
| scalar | 0.04198061 | 4.216209 | 67.776 | 1.299043 | 117.891% | 0.03740475 | 110.421% | 56 / 47 |
| null_A | 0.10336753 | 4.296551 | 73.446 | 1.285744 | -404.682% | 0.08127588 | -351.049% | 0 / 0 |
| null_B3 | 0.04638295 | 4.310744 | 74.496 | 1.217842 | 80.415% | 0.04071645 | 75.586% | 55 / 2 |

## DIAGNOSTIC_OLD_TEST · S23 replay only, excluded from promotion

| Arm | Pool KL | NLL | PPL | H | Pool retained | ARC-C KL | ARC-C retained | Wins A / B3 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| A | 0.05908279 | 4.105556 | 60.676 | 1.199732 | 0.000% | 0.04796478 | 0.000% | 0 / 1 |
| B3 | 0.04715206 | 3.997066 | 54.438 | 1.268974 | 99.289% | 0.04063444 | 116.871% | 55 / 0 |
| J_local_80 | 0.04706663 | 3.983447 | 53.702 | 1.291573 | 100.000% | 0.04169264 | 100.000% | 53 / 26 |
| F0_R0 | 0.04509269 | 4.084591 | 59.418 | 1.196575 | 116.427% | 0.04110297 | 109.401% | 55 / 44 |
| F0_R0_grid | 0.04509269 | 4.084591 | 59.418 | 1.196575 | 116.427% | 0.04110297 | 109.401% | 55 / 44 |
| F0_R05 | 0.04537001 | 4.019922 | 55.697 | 1.246470 | 114.119% | 0.04099591 | 111.108% | 55 / 46 |
| F05_R0 | 0.04554403 | 4.012310 | 55.274 | 1.249079 | 112.671% | 0.04105339 | 110.192% | 54 / 44 |
| F05_R05 | 0.04703633 | 3.964225 | 52.679 | 1.276090 | 100.252% | 0.04213177 | 92.999% | 53 / 22 |
| scalar | 0.04545985 | 4.027757 | 56.135 | 1.227758 | 113.372% | 0.04125365 | 106.999% | 54 / 43 |
| null_A | 0.10631513 | 4.106891 | 60.758 | 1.215755 | -393.073% | 0.08305652 | -559.486% | 0 / 0 |
| null_B3 | 0.05009833 | 4.113590 | 61.166 | 1.155251 | 74.770% | 0.04407159 | 62.071% | 50 / 2 |

On the old ARC-C windows #26 improved on #21 by 0.00107838 KL but still lost to B3 by 0.00041895. Removing fit NLL at R0 worsened old ARC-C KL by 0.00004958.
A, B3, J80 and #21 exactly reproduced the S23 split and window scores and all 704 logit block hashes. Both reflections use the S24 challenger norm.

## Integrity and receipts

- [Protocol](deliverable/PROTOCOL.md) and [freeze.sha256](deliverable/freeze.sha256) sealed before window construction. Freeze SHA-256 `f14217e4d96c4520b8d5b4fe5e81e4a10f27255e9e4209fdb6dc9f0fd9db5c24`.
- [Input hashes](deliverable/results/inputs.json) matched S23 selection for J80 and +R and S23 inputs for A, B3 and teacher. No scale sweep. [Selection](deliverable/results/selection.json) binds all candidates.
- [Overlap](deliverable/results/overlap.json) records 63 rejected and 56 accepted windows. Zero shared token 8-grams and zero shared 64-character substrings against fit, Hyper, Selection, S23 tests and prompts, and between fresh windows.
- [Split metrics](deliverable/results/by_split.csv) and [1,232 window records](deliverable/results/by_window.csv) give unrounded values. [Decision](deliverable/results/decision.json) uses fresh scores only.
- [Cold reload](deliverable/results/cold.json) matched 176/176 fresh and 176/176 diagnostic blocks. `max_abs_logit_diff == 0.0`. Header and 667 other tensors unchanged.
- All GPU jobs used the host guard. The initial fit redirected the guard lock with the cache. Repeating under the default lock reproduced every score and candidate hash before freeze.
- Zero OOMs. After `torch.cuda.empty_cache()`, `memory_allocated == 0` for all six jobs. Final `nvidia-smi` 2 MiB (<50 MiB).
- **WEIGHTS=0** added under `expedition/`. Generated tensors and caches reside in `~/.cache/gemma-e4b-strike24/`. Unrelated pre-existing fixtures were untouched.
