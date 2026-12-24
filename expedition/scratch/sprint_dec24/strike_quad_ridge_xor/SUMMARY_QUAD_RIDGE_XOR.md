# Quad-Ridge XOR · FAIL · 2/4 gates passed
One HF NVIDIA L4 · 5.2 s queued · 625.8 s running · estimated $0.1391 at $0.80/h · WEIGHTS=0.
## G1 FAIL · Additive XOR binding
Mean top-1 accuracy (%) across seeds 17 / 29 / 43, 256 tables per seed per row. Each seed must pass separately.

| Input d · grid | Window | Delta | Lin | Quad | Quad shuffled | Quad deranged | Quad cross-episode | Quad fixed state |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 32 · 2×2 | 0.46 | 32.91 | 43.00 | 48.60 | 39.06 | 34.86 | 0.29 | 100.00 |
| 32 · 8×8 | 0.36 | 12.78 | 12.87 | 12.67 | 12.30 | 12.50 | 0.37 | 97.55 |
| 64 · 2×2 | 0.46 | 35.81 | 45.15 | 51.50 | 42.22 | 36.62 | 0.42 | 100.00 |
| 64 · 8×8 | 0.29 | 12.88 | 13.00 | 14.44 | 12.30 | 12.46 | 0.37 | 100.00 |

Live queries span 2049–4095 with RoPE and decay. The fixed control reads immediately after all writes at one phase.
The synthetic test uses the four memory rules directly, with no trained decoder. The LM trains the matched networks.
At d=64 and fixed state, Lin scored 47.36% / 13.36% on 2×2 / 8×8. The linear obstruction concerns exact fits.
Across 12 live cells, Window <5% in 12, Delta <15% in 6, Lin <15% in 6, Quad ≥90% in 0 and shuffled Quad <5% in 0.
Uniform shuffling preserves 1/n labels on average. The failed shuffle hard-zeroed G1.
## G2 PASS · Synthetic gauge tests
3× gain, independent 2–3× vector gains and matched reflections gave at most 0.000 pp loss live and 0.000 pp fixed (limit 1 pp).
0/313,344 live predictions changed. Largest absolute live score shift was 1.00e-13.
## G3 FAIL · CPython held-out BPB · lower wins
376,707 bytes, matching both Strike 1b hashes. Each cell lists seeds 17 / 29 / 43 in order.

| L · target positions | Window-512 | DeltaNet | Lin-Ridge-Gamma | Quad-Ridge-Gamma | Window + Quad |
|---|---|---|---|---|---|
| 2048 · [0,2048) | 2.2941 / 2.3258 / 2.3141 | 2.4458 / 2.5488 / 2.4187 | 2.7582 / 2.7984 / 2.6845 | 2.9661 / 2.7466 / 2.9670 | — |
| 2048 · [512,2048) | 2.2757 / 2.3086 / 2.2957 | 2.4315 / 2.5351 / 2.4059 | 2.7332 / 2.7754 / 2.6629 | 2.9450 / 2.7260 / 2.9461 | — |
| 4096 · [0,4096) | 2.4569 / 2.4928 / 2.3930 | 2.5746 / 2.6155 / 2.5282 | 2.7668 / 2.8123 / 2.7448 | 2.8551 / 2.9432 / 2.9416 | 2.4678 / 2.4066 / 2.4244 |
| 4096 · [512,4096) | 2.4377 / 2.4748 / 2.3745 | 2.5583 / 2.5980 / 2.5098 | 2.7431 / 2.7906 / 2.7231 | 2.8354 / 2.9237 / 2.9214 | 2.4487 / 2.3887 / 2.4044 |

At 2048, Quad averaged 2.89322 BPB and Lin 2.74702 (historical 2.7470).
Quad matched or beat Lin on 2/12 paired slices and beat Delta on 0/12.
Both hybrid branches used RoPE. Window − hybrid after 512 at 4096 was -0.01100 / +0.08616 / -0.02994 BPB (mean +0.01507, 1/3 wins).
Parameters total 1,579,968 per baseline, 1,580,265 for Quad and 1,580,562 for hybrid. Quad lifts 32→64 and widens the FFN.
## G4 PASS · Verification and scoring
Alternating rank 0→1 on both grids. Modular table ranks 3→4 and 15→44. See [proof and limitations](MATH.md).
438 exact prefix checks, 0 errors. Rejected 7/7 faults. Maximum serial error 2.91e-14.
Smoothed scores (ε=0.05), with XOR anchored at 1/256→1 and LM at 8→0 BPB. Quad XOR 0.26650→0.00000, LM 0.63248, joint 0.41477→0.00000 after hard zero.
See [verdict and seed-level measurements](STAGE1_VERDICT.json) and [protocol](PROTOCOL.md). Verify with `sha256sum -c SHA256SUMS`.
