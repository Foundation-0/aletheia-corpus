# Strike 1b · FAIL · 1/4 gates passed
Seeds in order 17 / 29 / 43. A gate requires all three seeds. Positive LM gains mean lower BPB.
The hybrid recovered distant bindings reliably. Its CPython advantage varied by seed and the boundary mixer missed both speed targets.
[HF job 6b2d2617b24e6835cb64244c](https://huggingface.co/jobs/ahrazzle/6b2d2617b24e6835cb64244c) · one NVIDIA L4 · 547.891 s queued · 547.505 s running · $0.121668 prorated at $0.80/h.
## G1b-1 FAIL · Pure ridge at 2,048 · target ≤2.770 BPB
Repaired 3.27956 / 3.30448 / 3.29084 BPB. Gain vs historical 3.171 is -0.10856 / -0.13348 / -0.11984 BPB.
Decay only · 2.75819 / 2.79837 / 2.68451 BPB.
NoPE only · 3.51503 / 3.51507 / 3.50935 BPB.
Keeping RoPE with multi-scale decay beat the combined repair on every seed. Only seeds 17 and 43 cleared 2.770 in that isolated arm.
## G1b-2 FAIL · 376,707 held-out CPython bytes at 4,096 · 617 updates per arm
| BPB | Window-512 | DeltaNet | Hybrid | Window − hybrid |
|---|---|---|---|---|
| [0, 4096) | 2.45686 / 2.49281 / 2.39154 | 2.57457 / 2.61553 / 2.52819 | 2.46522 / 2.41607 / 2.40289 | -0.00837 / 0.07674 / -0.01135 |
| [0, 512) | 2.57824 / 2.60595 / 2.50935 | 2.67738 / 2.72596 / 2.64425 | 2.58740 / 2.54571 / 2.52384 | -0.00916 / 0.06024 / -0.01449 |
| [512, 2048) | 2.47903 / 2.51386 / 2.41653 | 2.59848 / 2.63647 / 2.55232 | 2.48903 / 2.43808 / 2.42377 | -0.01000 / 0.07578 / -0.00723 |
| [2048, 4096) | 2.40325 / 2.44254 / 2.33664 | 2.52493 / 2.56614 / 2.47452 | 2.41004 / 2.36022 / 2.35048 | -0.00679 / 0.08232 / -0.01385 |
| [512, 4096) | 2.43759 / 2.47485 / 2.37284 | 2.55825 / 2.59800 / 2.50977 | 2.44583 / 2.39550 / 2.38369 | -0.00824 / 0.07936 / -0.01085 |

1/3 seeds met both targets. Mean gain was +0.01901 BPB overall and +0.02009 after position 512 (target ≥0.05).
Of 5,280 earlier-tile identifier repeats in the original audit, 1,353 now share a tile and 3,927 still cross resets.
## G1b-3 PASS · 48 identifiers at cosine 0.80 · 24,576 queries per seed
Window 0.427 / 0.407 / 0.321% · DeltaNet 0.818 / 0.789 / 0.964% · Hybrid 99.402 / 99.422 / 99.638%.
After shuffling definition values, hybrid accuracy fell to 0.391 / 0.521 / 0.391% on 1,536 queries per seed.
Targets are <5%, <25%, ≥90%, respectively. Code bytes actively write to memory. Queries span 2,049–4,095.
## G1b-4 FAIL · Synchronized mixer forward + backward · median of 21 steps
| L / seed | BF16 Flash ms | Window ms | DeltaNet ms | Ridge64 ms | Boundary128 ms | Mixed ms | FP32 boundary / Flash |
|---|---|---|---|---|---|---|---|
| 4096 / 17 | 1.040 | 1.487 | 9.283 | 10.676 | 3.967 | 4.150 | 3.813× |
| 4096 / 29 | 1.047 | 1.519 | 9.506 | 10.206 | 3.999 | 4.004 | 3.821× |
| 4096 / 43 | 1.043 | 1.466 | 9.197 | 10.323 | 4.072 | 4.127 | 3.904× |
| 8192 / 17 | 3.715 | 3.322 | 23.844 | 21.919 | 6.575 | 6.340 | 1.770× |
| 8192 / 29 | 4.171 | 3.439 | 23.727 | 22.398 | 6.458 | 6.191 | 1.548× |
| 8192 / 43 | 4.045 | 3.355 | 24.247 | 22.067 | 6.634 | 6.288 | 1.640× |

Limits are 2.50× and 1.35×. Mixed uses BF16 KᵀV and QW, FP32 Gram and solves.

LM parameters 1,579,968 single / 1,580,265 hybrid. Fixed per-chunk decays give 64 / 249 / 2,173 token half-lives at C=128.
Exact prefixes 288 on L4 and 511 on CPU. Caught 6/6 planted faults. Local CUDA hidden and uninitialized. WEIGHTS=0.
See [verdict](STAGE1B_VERDICT.json) for unrounded comparisons and [protocol](protocol.md) for controls. Verify with `sha256sum -c SHA256SUMS`.
