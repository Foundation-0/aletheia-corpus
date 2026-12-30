# Brief: Exact Verification, Honest SOP-25 Diagnosis & PR Ship for Multi-Lane SpinorFlow + Graph Coprocessor GPU Benchmark

## Context & Workspace
Working directory: `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra3_multilane_spinor_graph_gpu`

An earlier GPU experiment completed:
- `PREREGISTRATION.json` & `PREREGISTRATION.sha256` (`cc8c1b9e1d71bd8a29b354923694aa4f096052f2282abba12f3f6eae54f77985`)
- `astra3_model.py`, `astra3_tasks.py`, `train_astra3.py`, `verify_astra3_exact.py`, `run_guarded.sh`
- `results/summary.json` (RTX 3080 Laptop GPU, 44.0s, 63.7 MiB peak VRAM, real NVML 20.865 W, 501.5 tok/J)
- Key verified findings already in `results/summary.json`:
  1. **Deterministic Graph Coprocessor vs. Neural Baselines:** `100%` (`1.0`) exact accuracy at `L=20, 40, 80` across all 5 structured tasks (`DAG`, `S4xZ2`, `S5`, `copy`, `reach`), while vanilla & SpinorFlow neural baselines decay near `0%` on `DAG` (`L=40: 0.008 / 0.004`, `L=80: 0.0`).
  2. **Bare-Zeeman vs. Drifting External Memory:** `1.0` bare recall vs `0.0–0.0156` drifting recall across held-out seeds.
  3. **Exact Affine Regularization Scaling Law (`df_eff` Invariance):** When doubling width `D -> 2D`, keeping effective degrees of freedom `df_eff = D / (1 + lambda)` invariant requires exact affine scaling **`lambda' = 2*lambda + 1`** (NOT naive linear `2*lambda` or constant `lambda`).
  4. **Honest Frictions / Mismatches Requiring SOP-25 Diagnosis:**
     - `router_test_accuracy = 0.485` (modest/partial — diagnose honestly why the lightweight router struggles and whether a structural/typed-grammar feature fixes it in a SEPARATE post-hoc ablation!).
     - `reach` scrambled null = `0.996` (order-scrambling edges does NOT destroy graph reachability because undirected/edge-set reachability is permutation-invariant! Diagnose this honestly and construct a true structure-breaking edge-rewiring null in a post-hoc ablation!).
     - `auroc_deconv` vs `auroc_nodeconv`: wins modestly on `DAG` (`0.634 vs 0.603`) and `copy` (`0.636 vs 0.575`), near-parity on `S4xZ2`/`S5` (`~0.49`) — report honestly without inflation!

## CRITICAL INTEGRITY & HOST SAFETY RULES (MUST OBEY)
1. **STRICT PREREGISTRATION INTEGRITY:** Do **NOT** modify `PREREGISTRATION.json` or massage synthetic tasks to artificially inflate scores! Report ALL preregistered results from `results/summary.json` verbatim. Any improved test (e.g., edge-rewiring null for `reach`, width-scaling `lambda' = 2*lambda + 1` paraphrase/retrieval ablation, or typed-feature router ablation) MUST be placed in a clearly separate `posthoc_ablation.py` + `results/posthoc_ablation.json` labeled `POST-HOC ABLATION`.
2. **HOST GUARD (`K-06`, NO GPU+Lean overlap):** For any GPU script (`posthoc_ablation.py`), run strictly via:
   `PYTHONDONTWRITEBYTECODE=1 $HOME/.venvs/aletheia-gpu/bin/python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 300 -- $HOME/.venvs/aletheia-gpu/bin/python3 -I -B posthoc_ablation.py`
   AND check that no `lake` or `leanchecker` process is running first (`pgrep -x lake || pgrep -x leanchecker` empty). Keep GPU VRAM `< 512 MiB` and finish in `< 120s`, logging real NVML telemetry (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run` + hardware measurement disclaimer).
3. **Zero PyTorch weight files in Git:** `WEIGHTS=0` (code, exact verifiers, JSON summaries, README, report only). Stage PR clone strictly under `$HOME/.cache/pr_stage/<slug>/` (NEVER `/tmp`), and delete after push.

## Tasks (Execute End-to-End)
1. **Exact Verifier R4 Audit:**
   - Inspect `verify_astra3_exact.py`, `astra3_model.py`, `astra3_tasks.py`, `train_astra3.py`, and `results/summary.json`.
   - Run `verify_astra3_exact.py` 3× under R4 parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` using `$HOME/.venvs/aletheia-gpu/bin/python3` or system `python3` if stdlib-only), confirming zero bare `assert`s and byte-identical deterministic SHA-256. Also verify the exact rational identity for `df_eff = D/(1+lambda)` invariance under `lambda' = 2*lambda + 1` in `fractions.Fraction`.

2. **Run ONE Clean Guarded Post-Hoc Ablation (`posthoc_ablation.py`, `< 120s` GPU):**
   - Test `lambda' = 2*lambda + 1` vs naive `2*lambda` vs fixed `lambda` across widths `D in {256, 480, 960}` on realistic held-out retrieval/generalization seeds (3+ seeds, matched nulls, real NVML telemetry).
   - Add a genuine structure-breaking **edge-rewiring null** for `reach` (confirming coprocessor drops cleanly toward chance when graph edges are rewired rather than merely reordered!) alongside the original edge-order permutation check.
   - Save `results/posthoc_ablation.json` (labeled clearly as post-hoc, keeping `results/summary.json` untouched!).

3. **Write Comprehensive Honest Report:**
   - Write `ASTRA3_MULTILANE_GPU_REPORT.md` in the workspace (`astra3_multilane_spinor_graph_gpu/ASTRA3_MULTILANE_GPU_REPORT.md`) AND copy to `../astra3_spinorflow_multilane_graph_gpu/ASTRA3_MULTILANE_GPU_REPORT.md`.
   - Include: exact preregistered scorecard across all 5 tasks + seeds, bare vs drifting memory, exact `lambda' = 2*lambda + 1` proof + empirical width-scaling table, honest SOP-25 diagnosis of `reach` null / router / Wiener deconvolution, real NVML energy metrics + laptop GPU caveat, and explicit `N0/N1` + `PARTIAL/VERIFIED` scope accounting.

4. **Ship Clean PR to `Moissanite-Labs` with Mandatory `apros` Gate:**
   - Read `$HOME/.agents/skills/apros/SKILL.md` first.
   - Inspect `Moissanite-Labs/weft-loom` and `Moissanite-Labs/kernels` (`gh repo view`, `gh pr list`) to pick the best canonical repo (prefer `Moissanite-Labs/weft-loom` for architecture/coprocessor/memory experiments unless `kernels` fits better) and a clean folder path with zero collisions.
   - Stage in `$HOME/.cache/pr_stage/multilane_spinor_coprocessor/`, include code, exact verifier, `PREREGISTRATION.json`, JSON results, `README.md`, and `SHA256SUMS` (`WEIGHTS=0`, zero `__pycache__`).
   - Run 3× R4 exact verifier + `sha256sum -c SHA256SUMS` in the fresh staged clone, confirm zero `/home/` paths, zero secrets, zero internal IDs (`ASTRA-*`, `DSV4PRO-*`, `EXP-Q*`, `LPI-*`, `SOP-*`, `CS-*`, `Track *`), zero model/vendor/CLI names, zero em dashes, zero `@`-mentions.
   - Pass `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes --strict` (`0/0`) on `README.md`, staged PR body, and re-fetched live PR body. End PR body with: `Posted via an automated research workflow on behalf of ahrazzle.`
   - Open PR, verify live PR body with `verify_apros_gate.py`, delete staging dir, and write `ASTRA3_PR_RECEIPT.md` (`<= 60 lines`) with PR URL, commit SHA, R4 SHA-256, NVML table, and `apros 0/0` confirmation.
