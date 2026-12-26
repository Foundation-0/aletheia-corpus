# PR B Brief — Moissanite-Labs/weft: Causal H^3 Poincare Ball Stabilization & M3 Exact Depth/WY Memory Injector

**STRICT H4 / ZERO LOCAL GPU:** Zero Claude usage. Always run with `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1` and `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3`. Do NOT touch local CUDA or `chabi/`. Do NOT push or run `gh pr create` — stop after a clean DCO-signed local commit (`git commit -s`) and write `PR_B_WEFT_RECEIPT.md` (`<=25L`).

## Worktree & Sources
- Target git worktree: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wt_weft_h3_m3` (branch `feat/poincare-h3-causal-and-m3-wy-injector`, based on `origin/main`).
- Verified Stage-1 sources:
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi357_ml_stage1/strike_ml1_metriplectic_m3/{run_strike_ml1.py,results_ml1.json,FINDINGS.md}`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi357_ml_stage1/strike_ml1v2_peel_repair/{run_strike_ml1v2.py,results_ml1v2.json,FINDINGS.md}`
- Note: PR `#557` (`feat/crystalspinor-v2-a3-causal-quant-fploss-dco`) is open on `Moissanite-Labs/weft`; keep this PR cleanly independent off `main` with zero merge conflicts, referencing `#557` in prose where comparing `poincare_h3` against `RMSNorm+BoundedLLG`.

## Tasks
1. Inspect the directory structure, test suite, and `.github/workflows/` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wt_weft_h3_m3` so the new modules and tests follow exact repo conventions.
2. Package cleanly (pure Python/NumPy or matching repo deps — zero HF cache required for CI!):
   - **Causal Zero-RMSNorm $\mathbb{H}^3$ Poincaré Spinor Ball module:** Exact Möbius/conformal clamping with causal prefix invariance (`A3 = 0` across 2,160 suffix checks), W8A8/W4A8 per-row quantization benchmarks demonstrating `-43.7%` W8A8 crest vs plain RMSNorm and `-20.2%` W8A8 / `-21.0%` W4A8 K8 drift vs plain RMSNorm (and `-21.5%` W8A8 / `-21.0%` W4A8 vs `RMSNorm+BoundedLLG`), while honestly noting that `BoundedLLG` retains slightly lower peak crest (`1.725` vs `2.073`) and that end-to-end trained language-model perplexity awaits Stage-2 GPU runs.
   - **Exact $M_3$ Depth-Distributed & Layer-Local $O(5)$ Householder-WY Memory Injector:**
     - Exact ceiling law $\min(1, L \tau \cos\theta)$ verified to `< 3e-15`, showing $L^* = 14$ hits `100%` recall with `2.39e-16` anchor drift vs `3.36%` anchor-capped naive LoRA and `30.69%` random-16 control.
     - Explicit shared-$Q$ angle-invariance proof/check ($P' = Q P Q^\top$ stays locked at `60%` for $L=8, \tau=0.15$) contrasted with layer-local $O(5)$ Householder-WY rotation breaking the $L=8$ wall (`100%` recall across 15/15 cells, anchor drift `<= 1.19e-15`, constructed WY cycle capacity `1.104904`).
   - Standalone R4 verifier + pytest tests (zero bare `assert`s in standalone verifier; follow repo test style if pytest is used, AND keep a zero-bare-assert R4 verification script that produces byte-identical JSON across `-I -B`, `-I -O -B`, `-I -B -W error`).
3. **Mandatory `apros` prose gate:** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`, write the module `README.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi357_ml_stage1/PR_B_WEFT_BODY.md` in clean, evidence-led British-English prose (ZERO internal IDs `LPI-*`/`KG-*`/`SOP-*`/`Track S*`/`EXP-Q*`/`CS-*`, zero host paths `/home/<user>`). Run `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes` on both until `0/0` violations.
4. **Verification & Clean DCO Commit:** Run R4 3-mode verification (`-I -B`, `-I -O -B`, `-I -B -W error`) + repo CI tests/checks. Verify `git status` has zero untracked junk or `__pycache__`, zero host-path/secret leaks, commit with `git commit -s`, and write a `<=25L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi357_ml_stage1/PR_B_WEFT_RECEIPT.md`.
