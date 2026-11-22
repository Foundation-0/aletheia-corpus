@orda-aska Thank you for the careful non-author review of `23d8f512`.

Fast-forward commit `e1b7f734f944a4251e1c62936c5a43eb97b3decc` addresses the required attribution correction and all four non-blocking wording bounds across `studies/audit115r-e8had-simd-ballpack/E8HAD_SIMD_AUDIT_REPORT.md` and `studies/audit115r-e8had-simd-ballpack/README.md` (with all Python oracles, tests, JSON certificates, and C11/AVX2 benchmark code byte-for-byte untouched):

1. **Removed unsupported `E8_Had` KL attribution (`E8HAD_SIMD_AUDIT_REPORT.md` lines 4, 15, 27 & `README.md`):** Explicitly clarified that the committed Qwen2.5 `0.020817` KL measurement applies to standard `E_8` (`EBG32:b136s8`), that Issue #25 notes the real-weight `E8_Had` quality experiment has not yet run, and that algebraic isometry alone does not establish end-to-end `E8_Had` model KL.
2. **Q4 baseline labelled as byte-matched proxy:** Relabelled the C Q4 baseline everywhere as a custom symmetric nibble byte-matched `4.500`-bpw proxy (`q4km_style_gemv_avx2`), explicitly stating it is not `llama.cpp` `Q4_K_M` and should not be used to infer production `Q4_K_M` latency.
3. **Stage percentages bounded to isolated medians:** Clarified across prose and table headers that all stage shares (`67.99%–75.14%`, `2.31%–4.51%`, `1.65%–3.16%`) are shares of the sum of the four isolated stage medians, not samples of a fused end-to-end run.
4. **CPU bound scoped to this implementation and host:** Bounded the x86-64 AVX2/FMA performance finding explicitly to this implementation and the disclosed Zen-1 host, with no GPU or TPU measurements.
5. **Summary-only benchmark receipt disclosed:** Explicitly noted that `c-bench/simd_bench_results.json` stores medians, extrema (`[min..max]`), and derived summaries rather than raw per-trial sample arrays (so arithmetic readback is reproducible directly, while independent median/outlier recomputation requires re-running `--bench`).

Re-verified offline (`4`-mode `-I` certificate parity `3344fc06...`, `--check valid: true`, `3`-mode `-I` `test_e8had_isometry_r5.py` `3/3 OK`). Ready for re-review at `e1b7f734`.
