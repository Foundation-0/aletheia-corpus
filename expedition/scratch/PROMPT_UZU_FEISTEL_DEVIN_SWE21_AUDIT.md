# Independent Algebraic & Systems Audit: `EXP-UZU-FEISTEL-TRELLIS-HAD163-SILIKERNELS`

Read (do NOT edit!) the 5 files in the current directory (`studies/uzu-feistel-had163-braid`):
1. `BF16BitPack.lean` + `VerifyAxioms.lean`
2. `stage1_feistel_had163_verify.py`
3. `feistel_trellis_bench.c`
4. `stage1_results.json`

Write ONLY your concise audit report (`<= 20` lines, zero `/home/` host paths) to `$HOME/Projects/expedition/scratch/DEVIN_UZU_FEISTEL_SWE21_AUDIT.md` and exit immediately. Do NOT run long benchmarks or modify any study files.

Verify:
1. Lean 4.36.0 theorem statements vs `trymirai/uzu` constants (`0xCFCCB83F`, `0x584B4AA3`, `0x85EBCA6B`, `0x43004300`, `0x6400`, `Had.16.3` masks) — check for any vacuity or definition mismatch.
2. Python `stage1_feistel_had163_verify.py` — check for train/eval leakage (`X_cal` vs `X_test` in `ActGram-EF` `Arm D1`), rate-accounting fairness across Arms A/B/C/D0/D1, and R5 negative control validity.
3. C11 `feistel_trellis_bench.c` — check for UB, alignment hazards, or misleading timing framing.
4. `stage1_results.json` — verify whether `BRAID_WIN` at 2-bit/3-bit (with disclosed 4-bit `D0` codebook-ceiling, `SOP-22b` sparsity crossover `p_nnz*`, and `N_cal=K` Gaussian-null `ActGram-EF` overfitting) is justified.

Format: `VERDICT: PASS|CONDITIONAL|FAIL`, `P0: X | P1: Y | P2: Z`, and 1 crisp bullet per finding (`file:line`).
