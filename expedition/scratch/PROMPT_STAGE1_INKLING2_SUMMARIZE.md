# Task: Verify `STAGE1_RESULTS.json` & Write Executive `FINDINGS.md` (`<=35 lines`)

Fast clean pass (`<=45s`). **STRICT `H4`: zero Claude.**

1. Inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/stage1_inkling2_tomography/`:
   - Wait up to 45s if an existing `stage1_inkling2_control_plane_tomography.py` process is finishing its run (`pgrep -fa stage1_inkling2`); if still hung after 45s, terminate it cleanly (`kill`) so zero orphan processes remain, and confirm `STAGE1_RESULTS.json` is valid, complete JSON (if corrupted by an interrupted write, rerun `CUDA_VISIBLE_DEVICES="" [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B stage1_inkling2_control_plane_tomography.py` cleanly once!).
   - Verify zero bare `assert`s (`rg -n "^\s*assert " stage1_inkling2_control_plane_tomography.py` = 0 hits).
   - Inspect `STAGE1_RESULTS.json` using a short Python script (`python3 -I -B`) to extract ALL exact metrics:
     * Bytes downloaded, runtime, tensor count, script SHA-256,
     * Per-family summary table (`rel_frob`, `rel_spec`, `cos_sim`, `PR / min(m,n)`, top-1/top-8 energy) across:
       - Loop controllers (`down`, `forget`, `gain` AND `{attn, k, v, mlp}`),
       - `attn_res` & `middle_cycle_cross_pass` / `cross_pass`,
       - MoE Routers (by zone `L0-5`, `L6-17`, `L18-19`, `L20-23`),
       - RMSNorms,
       - Attention `Q/K/V/O` (by zone & projection),
       - NVFP4 Experts (exact **4-bit nibble flip %**, byte flip %, **FP8 block-scale changed %** and relative shift across `L0, L5, L11, L17, L19`),
       - MXFP8 Experts (`L22` FP8 byte flip %, relative Frobenius shift, scale shift).
     * ALL hypothesis test statistics + raw & Holm-Bonferroni $p$-values + permutation null results + PASS/FALSIFIED/SURPRISE verdicts for H1–H5!
     * Identify the **#1 genuine SOP-25 expectation-mismatch surprise** in the real numbers (do NOT fabricate or hype — report exact numbers honestly!).
2. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/stage1_inkling2_tomography/FINDINGS.md` (**strictly `<=35 lines`**) with all exact numbers, verdicts, and the #1 surprise.
