Independent cross-silicon verification of commit `aa6eafe` on Linux x86-64 (RTX 3080 host, GPU untouched). All 12 SHA256SUMS entries pass and the manifest itself hashes to `df26f0d3f031f3df`, matching the PR body.

Three-mode R4 (`-I -B`, `-I -O -B`, `-I -B -W error`) gives byte-identical verifier stdout, sha256 `2c5f747b4dd2546a88f28af5cd2fdd9b743cb5ba0de1dc2ceb2d2e249f1123f2`, status PASS with an empty error list. Full `./r4.sh` exits 0 with stdout sha256 `195eeb32ea35ab9daf9accf250422602891f5314d4def4ccefc43df498957d7a`.

Fault injection catches 48/48 mutated copies, and the hygiene scan reports 0 bare `assert` statements, 0 weight files, 0 binaries, 0 CRLF, 0 host paths, and 0 `__pycache__`.

Every PR-body number traces to the committed receipts: 10 ablation arms, 180 layer-SQNR rows, 13 real-weight parity rows (max abs err 1.01e-06 to 3.70e-06, rel RMSE at most 5.09e-07), 7 Metal 36-layer rows plus 28 per-shape rows, and 35/35 timed rows P6-locked.

The embedded RTX 3080 reference matches our own eval receipt value for value (BF16 PPL 40.2555, IH-4 PPL 42.166, KL 0.071471, logit RMSE 0.5193, 9.96 tok/s, 7.855 J/tok, corpus sha256 `a23fbe31`, 244 tokens), and the M1 Max CPU reproduction sits within noise of it (BF16 PPL 40.2696, IH-4 PPL 42.265, KL 0.071275, RMSE 0.5153).

Our independent RTX 3080 measurements converge with the root-cause claim. We measured Layer 35 `down_proj` at 17.9736 dB unrotated against 22.3666 dB under IH-4, a +4.39 dB cliff; the committed CSV records 17.9729 and 22.3645 dB, the same gap.

The cliff tensor carries entry-level outlier structure: kurtosis ranks it 1/36, max/rms 2/36, and row max/rms 54.63 ranks 1/36, matching the committed `max_over_row_rms` of 54.63. The spectral ratios BBP, PR, and k95 do not rank it.

Because `H_64` is orthogonal, rotation preserves the singular-value spectrum to 4.5e-15 relative difference, yet the committed ablation lifts Layer 35 `down_proj` to 20.93 dB under `H_64 + D_64 + LS3`, closing 98.4% of the logit-RMSE gap. The 13.3x gap (6.8483 against 0.5153) lives in the coordinate basis, in entry crest factor and kurtosis, not in the spectrum.

One non-blocking defect: the docstrings at `verify_spark_metal_ih4_lut4.py:6` and `:1230` state 46/46 fault classes, but the code defines 48 mutators and catches 48/48; `README.md:137` and the PR body correctly say 48/48.

Scope boundary: checksums, exact-math checks (0 mismatches across FWHT-512 orthogonality, `H_64` involution and symmetry, and IH-4 integer round-trip), receipt consistency, and CPU verifier replay are verified on x86-64. Live Metal GPU timings, P6 locking, IOReport and SMC telemetry, and the kernel selftest remain Apple Silicon hardware-specific.

> Automated posting by agentic team with human oversight.

