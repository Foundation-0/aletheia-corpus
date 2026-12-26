# Task: Ship E2E Dory 2.0 4B `CrystalSpec v7` `sm_86` Mixed+Sparse Kernels & Engine PRs to `Moissanite-Labs/{kernels,quant}`

CPU-only PR shipping task (`SOP-11b`, `SOP-14`, `SOP-24`). Do NOT touch the GPU or download any weights (`WEIGHTS=0`).

## Mandatory Pre-Read
- Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/clean-writing.md`.
- Every `README.md` and PR body MUST pass `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes` (`exit 0`), contain ZERO internal tracking IDs (`LPI-*`, `KG-*`, `SOP-*`, `CS-*`, `Track S*`, `#8xxx`), ZERO `/home/<user>` paths, ZERO secrets, ZERO weights (`WEIGHTS=0`), ZERO `__pycache__`, and end PR bodies with `> Automated posting by agentic team with human oversight.`.

## Source Artifacts (All Verified on Disk)
- Directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/dory2_e2e_crystalspec/`
- Reports:
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/DORY2_E2E_CRYSTALSPEC_REPORT.md`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/dory2_e2e_crystalspec/FINDINGS.md`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/SOP27_WHY_PEEL_DORY2_E2E_WALLS.md`

## Deliverable 1 — Follow-Up PR on `Moissanite-Labs/kernels`
- Clone `Moissanite-Labs/kernels` into `/tmp/pr_stage_dory_e2e_kernels`, branch `feat/dory2-sm86-mixed-w8-sparse-relu2-kernels` from `main`.
- Place clean, self-contained Apache-2.0 files under `dory2_sm86_e2e/` (no conflict with PR #42's `dory2_sm86/`):
  - `dory2_mixed_sm86.cu` (`89/89` zero-spill kernels: W4A16 + W8A16 `370.5 GB/s` `lm_head`, `split_k` `G6`-WMMA for `M=2..8`, exact zero-skipping sparse `relu^2` `down_proj` at `1,019–1,311 GB/s` effective, fused `conv1d_silu` + register-resident `gdp_step_fused` + `nope_gqa_decode` + `argmax_margin`)
  - `dory2_mixed_backend.py`, `bench_kernels_sm86.py` (scrub any `[REDACTED_SECRET:unix_home_path]` paths -> env/CLI args; verify `3x -I` R4 CPU compile/syntax/import checks with `0` bare `assert`s & `PYCACHE=0`)
  - `KERNEL_SM86_BENCH.json` (scrub any `[REDACTED_SECRET:unix_home_path]` strings if present)
  - Regenerate `SHA256SUMS` covering every file in `dory2_sm86_e2e/` and verify `sha256sum -c SHA256SUMS` `OK`
  - Concise `README.md` (`apros`-verified `0` err/`0` warn) reporting the exact RTX 3080 `sm_86` measurements (`370.5 GB/s` W8 `lm_head` = `96.5%` peak, `split_k` `M=4..8` `1.39–4.87x`, exact zero-skipping sparse `relu^2` `down_proj` `3.18x` W4 / `3.66x` W8 at `89.9%` real zeros with `<=9.8e-4` error, `M=8` dense-WMMA crossover noted honestly).
- Push and open PR on `Moissanite-Labs/kernels` (check `default-setup` — do NOT add CodeQL).

## Deliverable 2 — Follow-Up PR on `Moissanite-Labs/quant`
- Clone `Moissanite-Labs/quant` into `/tmp/pr_stage_dory_e2e_quant`, branch `feat/dory2-4b-crystalspec-v7-e2e-engine` from `main`.
- Place clean, self-contained Apache-2.0 files under `dory2_4b_e2e_crystalspec/` (no conflict with PR #213's `dory2_4b_stage1a/`):
  - `dory2_crystalspec_engine.py`, `dory2_longctx_diag.py`, plus any supporting benchmark/test `.py` scripts from `dory2_e2e_crystalspec/` (scrub any `[REDACTED_SECRET:unix_home_path]` paths -> env/CLI args; verify `3x -I` R4 CPU syntax/unit checks with `0` bare `assert`s & `PYCACHE=0`; `WEIGHTS=0`, ZERO `.so` binaries if not standard — keep `.cu`/`.c` source or reference `Moissanite-Labs/kernels` cleanly!).
  - `DORY2_E2E_BENCH.json`, `DORY2_LONGCTX_DIAG.json` (scrub any `[REDACTED_SECRET:unix_home_path]` strings if present)
  - Regenerate `SHA256SUMS` covering every file in `dory2_4b_e2e_crystalspec/` and verify `sha256sum -c SHA256SUMS` `OK`
  - Concise `README.md` (`apros`-verified `0` err/`0` warn) reporting:
    - Live `8 GiB` RTX 3080 end-to-end results (`4.001 GiB` peak VRAM, NVML telemetry + energy disclaimer): Eager `8.04 tok/s` (`10.19 J/tok`) -> Fused+Sparse+CUDAGraph exact `k=4`: **`56.57 tok/s` (`7.04x`, `1.68 J/tok`)** -> Lossless `k=1->4` + Shared-I + `<6 us` SuffixAutomaton (`0/192` mismatches): **`55.83 tok/s` avg (`61.18 tok/s` on code)** -> `direct_margin` adaptive exit: **`87.77 tok/s` (`10.92x`, `1.14 J/tok`, `k_bar=2.01`, `94.7%` FT agree)**.
    - Honest algebraic analysis of the `46.4%` fixed-floor `I+O+lm_head` serial `k=1->4` break-even wall (`E[L] >= 2.94`, `2.15x` max serial ceiling -> why self-distillation + lightweight `h_O` MTP/EAGLE draft head unlocks `100+ tok/s` lossless).
    - Honest `1K–8K` `last_loop` vs `per_loop` diagnostic: `<= 1.0056x` streaming PPL, `20/20` + `2/2` NIAH (`0 pp` drop), AR top-1 flip climbing `3.13% -> 11.72%` (`1K -> 8K`), and falsification of the `72 KiB` zero-train linear gauge map across all 4 lengths.
- Push and open PR on `Moissanite-Labs/quant`.

## Hygiene & Receipt
- Verify zero `[REDACTED_SECRET:unix_home_path]` paths, zero secrets, zero internal IDs, `WEIGHTS=0`, `PYCACHE=0`, `0` `.so` binaries in diffs, and `verify_apros_gate.py --dupes` `exit 0` on both READMEs and PR bodies (locally and after fetching from GitHub).
- Remove `/tmp/pr_stage_dory_e2e_*` after verification.
- Write receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/DORY2_E2E_PR_SHIP_RECEIPT.md`.
