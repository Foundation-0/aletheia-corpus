# Brief: Past-Value Recovery Strikes — Ship `CrystalSpinor v2` (`A3+fp_loss+BoundedLLG`) to `siliconcordat/weft` & Test Stein-Shrinkage 3-Term `E1` (`LPI-352`)

CPU-only. ZERO GPU usage. ZERO Claude (H4 strictly enforced). ZERO `git push`. ZERO `gh pr create` (coordinator runs standalone push + PR).

## Part A: Prepare Clean Decoupled `CrystalSpinor v2` (`A3 + fp_loss + BoundedLLG`) PR on `siliconcordat/weft`
1. Inspect `[REDACTED_SECRET:unix_home_path]/Projects/weft-c11-port` (`origin = https://github.com/siliconcordat/weft.git`), its directory layout, existing Python/experiments/tests conventions, and `origin/main` (`5ac9e21` or newer — read-only fetch if needed; do NOT mutate the main checkout on `feat/cleanroom-c11-parquet-bpe-bfd`).
2. Create an isolated git worktree at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/weft_crystalspinor_v2_wt` on branch `feat/crystalspinor-v2-a3-causal-quant-fploss` off `origin/main`.
3. Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v2_probe/{CRYSTALSPINOR_V2_RECEIPT.md,PEEL_B1_RECEIPT.md,crystalspinor_v2.py,verify_a3_causal_quant.py,verify_b1_peel_q.py}` and `crystalspinor_v0/crystalspinor_l6_split.py`.
4. Port ONLY the verified passing components cleanly (decoupled from killed `B1`!):
   - **`A3` Per-Row Causal Activation Quantizers** (W8A8 & Q1.15 row-wise causal scaling eliminating future-token prefix leakage: `0` diffs vs `1,536` W8A8 / `892` Q1.15 global diffs, `max_future_grad == 0.0`, with clear note on Q1.15 STE option).
   - **`fp_loss + BoundedLLG` Contracting-Attractor Stabilizer** (improving `K=6->8` extrapolation drift on `3/3` seeds, $\hat\lambda \in [-1.14, -0.90]$, `97.3%-98.9%` kick recovery).
   - Self-contained CPU verifier + exact-$\mathbb Q$ causal/regime oracle (ZERO external scratch imports! Must run cleanly standalone inside `siliconcordat/weft` with `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (`CUDA_VISIBLE_DEVICES=""`) AND pass `3x -I -B`, `-I -O -B`, `-I -B -W error` byte-identically!).
   - Clean `README.md` / experiment doc matching `siliconcordat/weft` style (honest Law-4 scope: CPU causality exact, RTX 3080 Stage-1 metrics cited with exact NVML/seed/control disclosure, `B1` excluded with exact algebraic reason).
5. Hygiene audit across ALL added/modified files: ZERO `/home/<user>` paths, ZERO secrets, ZERO internal IDs (`LPI-`, `EXP-Q`, `Track S`, `SOP-`, `CS-`, `KG-`, `AUDIT-`), ZERO model/CLI/vendor names.
6. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/clean-writing.md`, draft `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v2_probe/WEFT_CRYSTALSPINOR_V2_PR_BODY.md` ending with `> Automated posting by agentic team with human oversight.`, and verify with `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes` (`exit 0`!).
7. Commit locally on `feat/crystalspinor-v2-a3-causal-quant-fploss` (NO push!).

## Part B: Stage-1 CPU Test — Stein-Shrinkage / Empirical-Bayes 3-Term `E1` Cross-Term Ridge (`SiliQuant`)
1. Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/siliquant_e1_ridge_probe/{PEEL_E1_RECEIPT.md,SOP27_WHY_PEEL_SILIQUANT_E1.md,verify_e1_peel_q.py}`.
2. In `PEEL_E1_RECEIPT.md`, the exact 3-term law $a_* = (B-C)/(A-C)$ ($C=-\mathbb E[SE]$) cleared `6/6` rival budgets with oracle $C$ and beat legacy magnitude proxy `10/12`, while unregularized sample $\hat C_{\text{cal}}$ exceeded the `15.085e-6` variance budget (`38.252e-6`).
3. Build `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/siliquant_e1_ridge_probe/verify_e1_stein_shrinkage.py` (scratch-only, ZERO edits to `[REDACTED_SECRET:unix_home_path]/Projects/siliquant`!) testing **strictly calibration-only** (ZERO peeking at held-out!) shrinkage estimators for the spectral/scalar codec cross-moment $\hat C$:
   - Exact Ledoit-Wolf / James-Stein variance-weighted shrinkage $\hat C_k^{\text{JS}} = w_k \hat C_k + (1-w_k)\bar C$ where $w_k = \max\left(0, 1 - \frac{\widehat{\mathrm{Var}}(\hat C_k)}{\mathrm{MS}(\hat C)}\right)$ estimated strictly from calibration fold variance / jackknife!
   - Also test pooled-scalar-sign shrinkage toward $\bar C$ and 2-fold calibration cross-validation shrinkage weight $\lambda \in [0, 1]$.
   - Evaluate on the EXACT SAME 3-seed × 3-pole pinned H64 + native E8 PC-WSC fixtures + matched scrambled-sign & spectral null rivals (`3x -I -B`, `-I -O -B`, `-I -B -W error` byte-identical!).
4. Record honest Law-4 verdict (`PROMOTE_TO_STAGE2` ONLY if strictly calibration-only Stein-shrunk 3-term ridge beats ALL matched rivals across anti/mixed cells and fails under scrambled-sign null; otherwise honest `PARTIAL/HOLD` with exact excess-risk numbers!).

## Deliverable
Write concise receipt (`<=30 lines`) at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/WEFT_AND_E1_STEIN_RECEIPT.md` with worktree path, branch, commit SHA, 3-mode verification hashes, hygiene & `apros` gate results, and Stein-shrinkage `E1` exact verdict & numbers.
