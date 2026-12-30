# Task: Ship Door 40 Honest Live RTX 3080 Braided Architecture Study PR to `Moissanite-Labs/kernels`

You are a meticulous PR packaging and verification worker. Ship the completed, honestly audited RTX 3080 study from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door40_braided_nextgen_arch/` as a clean, self-contained PR to `Moissanite-Labs/kernels`.

## Scientific Truth to Preserve Faithfully (Law 4 — Honest Negative + Positive Structural Verdict!)
This study executed live on an NVIDIA GeForce RTX 3080 Laptop GPU (`8 GiB` VRAM, `SM_86`, `183.4s` wall clock, `exit_allocated_bytes = 0`, `peak_allocated_bytes = 825.7 MiB`, `2 MiB` post-exit VRAM, audited via `audit40.py` `replay: true`, `7/7` corruptions rejected, SHA-256 `2362e84a...`):
- **Overall preregistered verdict: `KILL`** (`2/6` gates `PASS`, `4/6` gates `KILL`) — report this transparently upfront!
- **What PASSED and is a genuine positive structural discovery (`KG-2 PASS`, `KG-4 PASS`, `micro_survived: true`):**
  1. **Exact Mixed-Precision Algebraic Boundary (live RTX 3080):** `Kalman_CSp1_Adjoint` FP32 achieves **`100.0%` (`576/576`) `2T` accuracy across all 3 seeds at `L=256` & `L=1024`** and **`0.0000 bpb` positive drift** (`2.9436 bpb` vs RoPE `4.2188 bpb`, `+0.9361` drift). Quantizing FFN + output ONLY with `Zorn 8D + LUT4` (`Kalman_FFN_Output_Q`) preserves **`100.0%` `2T` accuracy across all seeds** and **`0.0000 bpb` drift** (`2.9528 bpb`, `+0.0092 bpb`), `destructive: false`. In stark contrast, quantizing the signed quaternion transport or Kalman gates (`Kalman_All_Q` / `Kalman_Gates_Q` / `Kalman_Transport_Q`) triggers catastrophic destructive interference (`destructive: true`, dropping seed 811 `2T` from `100%` to `27.78%–28.65%`, losing `416/576` hits!).
  2. **Standalone Microbenchmarks (`micro_survived: true`):** `zorn_q` vs `dense_q_core` hits **`1.5857x`** at `m=1` and **`1.1202x`** at `m=16`; `rank_bmm` hits **`1.1460x`** in isolated training matmul.
  3. **Core Cached Decode:** FP32 `Kalman_CSp1_Adjoint` core beats RoPE by **`1.47x` (`L=256`), `1.51x` (`L=1024`), `1.63x` (`L=2048`)**.
- **What FAILED (`KG-1`, `KG-3`, `KG-5`, `KG-6` KILL) — and the exact hardware/algorithmic causes discovered:**
  1. **L2-Cache Crossover Scale Wall (`KG-1`, `KG-3`):** At small model width (`d=256`), weights fit inside the RTX 3080's `4 MiB` L2 cache, so launching a separate Triton `zorn_q` LUT4 kernel incurs launch/dequant overhead that slows end-to-end cached decode (`0.47x` incremental at `L=2048`, `0.77x` joint) even though `zorn_q` wins `1.59x` on large memory-bandwidth-bound matrices (`m=1` micro).
  2. **End-to-End `rank_bmm` Training Overhead (`KG-5`):** Median end-to-end training ratio was `0.6067x` despite `1.1460x` isolated micro speedup due to autograd/reshape/kernel-launch overhead at small width.
  3. **Metric vs. Symbolic Routing Split (`KG-6`):** Scalar Riccati innovation routing detects metric surprise rather than symbolic graph syntax (`+5` hits vs RoPE online, `+1` matched), whereas exact typed graph execution achieves `100%` (`280/280`, `0/280` matched-twin swap).
- **Transparent Amendment Logged:** Include `PREREG_AMENDMENT_RSS.md` (explaining the GPU-mode host RSS cap adjustment `2 GiB -> 6 GiB` after the initial `2 GiB` CPU-sandbox guard aborted at `2.4 GiB` during PyTorch+CUDA+Triton LLVM JIT startup, with `PREREG_DOOR40.md` and all `KG-1..KG-6` untouched).
- **Apple Silicon M1 Max Handoff Note for `@orda-aska`:** Note explicitly in the PR body that Apple Silicon Unified Memory (large SLC + unified bandwidth profile) shifts the L2/SLC crossover width $d^*$ and invites `@orda-aska` to test both the mixed-precision boundary and the L2/SLC crossover width on M1 Max!

## Mandatory Packaging Constraints (Zero Exceptions)
1. **Stage ONLY inside `$HOME/.cache/pr_stage/kernels-door40/`** — NEVER clone or stage in `/tmp`! Delete after push & live PR verify.
2. **Exclude large binary data or logs:**
   - Do NOT commit `astra_ultra_door40.log`, `__pycache__`, or `data/*.parquet` if large/redundant (check sizes first — if `data/` parquets are small and already committed in `Moissanite-Labs/kernels#85` or tiny synthetic/public `< 5 MB`, inspect carefully; do NOT commit third-party copyrighted corpora, include data SHA-256 receipts & fetch/build instructions instead!).
   - Keep all Python/Triton sources, `gpu/STAGE1_VERDICT.json`, `gpu/STAGE1_VERDICT_aborted_rss2gib.json`, `PREREG_AMENDMENT_RSS.md`, `GRAPH_PROTOCOL.md`, `schemes_door25.json` (renamed cleanly!), report/README, and `SHA256SUMS`.
3. **Target repo, branch & path:**
   - Clone `Moissanite-Labs/kernels` (`origin/main`) into `$HOME/.cache/pr_stage/kernels-door40/`.
   - Match the `studies/` convention of `#85` and `#86`!
   - Branch: `feat/mixed-precision-csp1-zorn-braid-study`
   - Staged directory: `studies/mixed-precision-csp1-zorn-braid/`
4. **Hygiene & External Writing Gate (SOP-24 `apros`):**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`.
   - Scrub ALL internal IDs from README, PR title/body, filenames, and report (`Door 40`, `door40`, `Door 30`, `door30`, `Door 28`, `Door 26`, `Door 25`, `LPI-`, `SOP-`, `CS-`, `Track S`, `EXP-Q`, `sprint_dec`, `codex_ultra_blitz`, `astra`, `ultra`, `codex`, `vibe`, `blitz`, `gemini`, `claude`, `opus`, `[REDACTED_SECRET:unix_home_path]`). Note: keep exact SHA-256 reference notes intact, and if renaming `.py` files breaks `STAGE1_VERDICT.json`'s `prereg_sha256` replay in `audit40.py`, preserve the original `audit` verification transcript AND document cleanly or keep internal module names neutral without internal track IDs while ensuring the staged audit verifier passes cleanly on the staged tree! (Verify `python3 -I -B` runs cleanly with exit 0 on the staged tree!)
   - Run `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on the PR body AND `README.md` — require **0/0** errors!
   - Hygiene grep across the staged tree confirming **0 hits** for `/home/`, `LPI-`, `SOP-`, `CS-`, `astra`, `ultra`, `codex`, `vibe`, `blitz`, `sprint_dec`, `__pycache__`.
5. **Push, Open PR & Cleanup:**
   - Commit cleanly, push to `origin`, open PR on `Moissanite-Labs/kernels` via `gh pr create`.
   - Confirm live PR via `gh pr view`, remove `$HOME/.cache/pr_stage/kernels-door40/`.
6. **Receipt:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door40_braided_nextgen_arch/KERNELS_DOOR40_PR_RECEIPT.md` with PR URL, branch, commit SHA, staged file count, audit verification receipt, `apros 0/0`, hygiene grep `0`, and cleanup confirmation.
