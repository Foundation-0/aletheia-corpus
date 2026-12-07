# Read-Only Independent Algebraic & Systems Audit: `EXP-UZU-FEISTEL-TRELLIS-HAD163-SILIKERNELS`

You are performing a focused, read-only adversarial audit of the 4 artifacts in the current working directory (`studies/uzu-feistel-had163-braid`):
1. `BF16BitPack.lean` + `VerifyAxioms.lean` (Pure-`Init` Lean `4.36.0`, 45 public theorems)
2. `stage1_feistel_had163_verify.py` (pure Python stdlib exact-Q oracle + 4-arm matched-null Stage-1 benchmark)
3. `feistel_trellis_bench.c` (C11 ASan/UBSan micro-kernel)
4. `stage1_results.json` (canonical 5-seed output)

Do NOT edit any files (you are in read-only mode). Check specifically for:
1. **Lean Soundness & Non-Vacuity:** Any vacuous theorem statements, wrong `trymirai/uzu` constants (`0xCFCCB83F`, `0x584B4AA3`, `0x85EBCA6B`, `0x43004300`, `0x6400`, `Had.16.3` masks), hidden `sorry`/escape hatches, or mismatch between `BF16BitPack.lean` definitions and `trymirai/uzu` `trellis.h`/`moe_trellis.h`.
2. **Oracle & Benchmark Integrity:** Any shared-code circularity, train/eval leakage (`X_cal` vs `X_test` in `ActGram-EF` `Arm D1`), rate-accounting mismatch across Arms A/B/C/D0/D1, or invalid R5 negative controls.
3. **C11 Safety & Timing Honesty:** Any potential UB, alignment hazards, or misleading throughput framing (`Arm D / Arm B` amortized GEMV vs explicit per-row unrotation).
4. **Scientific Verdict Accuracy:** Verify whether `BRAID_WIN` at 2-bit/3-bit (+ honest 4-bit `D0` codebook-ceiling, `SOP-22b` sparsity crossover `p_nnz*`, and `N_cal=K` Gaussian-null `ActGram-EF` overfitting disclosures) is mathematically and empirically justified by `stage1_results.json`.

Respond concisely (`<= 18` lines total, no host `/home/` paths): list `VERDICT: PASS|CONDITIONAL|FAIL`, exact counts `P0: X | P1: Y | P2: Z`, and 1 bullet per finding (if any) with `file:line`.
