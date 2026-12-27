# Wave-8 Verification Findings

## Task 1: holosphere#32 (99f0996) — VERIFIED

- **SHA256SUMS**: 10/10 OK
- **3-mode R4 parity**: all exit 0, empty stderr, identical stdout SHA-256 `8c3d343027a6b34c75b10ef986ddedee592d2410d5997d0aaf60aae74afe27ac`
- **Fault injection**: 22/22 caught
- **Hygiene**: 0 host paths, 0 secrets, 0 `__pycache__`, 0 binaries, 0 bare asserts, 0 CRLF
- **Headline numbers**: all 15+ claims cross-checked against committed CSV/JSON receipts, all match (12,960 evals / 100.00% parity, W4-H64 99.65-97.05%, Plain W4 99.65-97.22%, 0.69pp max gap, 0.87pp T=1024 lead, 216 sparse rows / 0 safe viols, 3,679+7,358 FP16-UB viols, 22/22 P6=1 crossover, 7.11x packing, 9 ckpts / 45,958 params / 612 Q15.16 rows, 43/864=4.98% shuffled)
- **Metal FWHT**: 5 `simd_shuffle_xor` + 1 local pair = correct 6-stage H_64, 0 butterfly/involution/symmetry mismatches
- **Discrepancies**: 2 minor labeling notes (pooled-mean ranges not labeled as pooled; 864 shuffled = per-mode unique count vs 2,592 total CSV evals). No blocking defects.
- **Live comment**: https://github.com/Moissanite-Labs/holosphere/pull/32#issuecomment-8107569021
- **Live gate**: 0/0 PASS

## Task 2: quant#222 — VERIFIED

- Both previously flagged mismatches now resolve: latency `689.6-705.1 us` vs `1,619.6-1,621.4 us`, SoC `42.07-45.26 -> 18.32-19.39 mJ`, PSVR `6.43-7.04 mJ` all match `full_matrix_lut4_energy_live_ane.csv` median columns exactly. `46/46` and `787/787` now labeled as separate cross-family offline checks.
- **Live comment**: https://github.com/Moissanite-Labs/quant/pull/222#issuecomment-8107582992
- **Live gate**: 0/0 PASS

## Task 3: kernels#52 Wave-7 — POSTED

- Spark-X2.6-4B Tier 2 IH-4 HF link + RTX 3080 baseline (9.96 tok/s, 7.86 J/tok) with M1 Max Metal target
- Cross-architecture down_proj rotation law (Spark L35 + Nanbeige L21) connecting to holosphere#32 W4-H64 vs Plain W4 finding
- WD-CSD v6 x LastKV (COLM 2026) composition with 4K-16K Metal experiment proposal
- **Live comment**: https://github.com/Moissanite-Labs/kernels/issues/52#issuecomment-8107590270
- **Live gate**: 0/0 PASS

## Summary

| Thread | Verdict | Live gate |
|---|---|---|
| holosphere#32 | VERIFIED (2 minor labeling notes) | 0/0 PASS |
| quant#222 | VERIFIED (both fixes confirmed) | 0/0 PASS |
| kernels#52 | POSTED (Wave-7 handoff) | 0/0 PASS |
