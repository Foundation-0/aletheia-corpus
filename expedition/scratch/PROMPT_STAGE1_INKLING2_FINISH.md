# Task: Optimize & Run Already-Written `stage1_inkling2_control_plane_tomography.py` (`$0` CPU-Only)

**STRICT `H4` COMPLIANCE:** Zero Claude. CPU-ONLY (`CUDA_VISIBLE_DEVICES=""`), `<2 GiB` RAM.

## Current State (Already Done!)
Inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/stage1_inkling2_tomography/`:
- `local_header.json` (195,722 B) and `remote_header.json` (195,722 B) are ALREADY downloaded and byte-identical!
- `stage1_inkling2_control_plane_tomography.py` (1,192 lines) is ALREADY written — the previous run hit its wall-clock deadline while running it.

## Your Job (Target <=150s total!)
1. **Diagnose why the script was slow (1 command):** Inspect its HTTP fetch + SVD / permutation loops (check if it does sequential unpooled `urllib` connections, full `svd` instead of `svdvals`/`eigvalsh(ΔW^T ΔW)`, or downloads too many bytes).
2. **Make it blazingly fast (<90s runtime!) without sacrificing ANY scientific exactness:**
   - Resolve the final redirected CDN URL ONCE and reuse a persistent HTTP session (`requests.Session()` with `ThreadPoolExecutor(max_workers=8)` for Range fetches!).
   - Keep total HTTP Range transfer cleanly bounded (`<= 450 MiB` — 100% of all 144 rank-64 loop controllers ~56 MiB, 100% of `attn_res`/`cross_pass`, 100% of 24 MoE routers, 100% of RMSNorms, sampled Attention Q/K/V/O across 6 representative layers `L0, L6, L11, L17, L19, L22` ~220 MiB, PLUS first 8 experts + block scales across 6 layers `L0, L5, L11, L17, L19, L22` ~30 MiB!).
   - Use fast exact singular values via `torch.linalg.svdvals` (or `eigvalsh(M @ M.T)` on the smaller dimension — for `64×2304` loop controllers `M @ M.T` is `64×64` and runs in **0.1 ms**!! Even for `2304×3072` attention, `torch.linalg.svdvals` in float32 with multi-threaded BLAS runs in ~0.3s!).
   - Keep all 5 preregistered hypotheses (**H1** Control-Plane Concentration, **H2** `forget` vs `gain` vs `down` + `{attn,k,v,mlp}` asymmetry, **H3** Architectural Zone Gradient `L0-5` vs `L6-17` vs `L18-19` vs `L20-23`, **H4** Subspace Orthogonality / `SGQ4` check across loop channels, **H5** NVFP4 nibble-flip & scale-shift rate vs MXFP8 byte-flip rate) + **10,000-permutation matched nulls + Holm-Bonferroni correction** + **zero bare `assert`s** + exact script SHA-256!
3. **Run & Verify:**
   - Execute `CUDA_VISIBLE_DEVICES="" [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B stage1_inkling2_control_plane_tomography.py` (check runtime, verify exit code 0, verify `STAGE1_RESULTS.json` is written and complete).
   - Also run quick `python3 -I -O -B` parity check on any pure math/stat checks or verify zero bare `assert`s (`rg -n "^\s*assert " stage1_inkling2_control_plane_tomography.py` = 0 hits).
4. **Write Crisp Executive `FINDINGS.md` (`<=35 lines`)** at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/stage1_inkling2_tomography/FINDINGS.md`:
   - Exact bytes downloaded, runtime, tensor count diffed, script SHA-256,
   - Compact headline table of `rel_frob`, `rel_spec`, `cos_sim`, `PR / min(m,n)` across EVERY tensor family (Loop Controllers split by `down`/`forget`/`gain`, `attn_res`/`cross_pass`, Routers, RMSNorms, Attention `Q/K/V/O`, NVFP4 Experts nibble-flip% & scale-shift%, MXFP8 Experts),
   - Exact Holm-Bonferroni $p$-values and PASS/FALSIFIED/SURPRISE verdicts for H1–H5,
   - Top SOP-25 surprise finding (whatever genuinely violates prior expectation!).
