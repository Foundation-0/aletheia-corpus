# Closer: Verify, Commit, Push `kerr_newman_phase2_polar` to `Foundation-0/continuum#106` & Post Reply to `orda-aska` on `#102`

## Context
The scientific solver, results, and verifier for Phase 2 of the Kerr-Newman interior polar-clustered PDE study have already been produced and staged at:
`$HOME/.cache/pr_stage/continuum_106_phase2/studies/equilibrium-resolution-obstructions/kerr_newman_phase2_polar/`
(with `THIRD_BOUNCE_PREREGISTRATION.md` already committed & pushed at `4fd5a2e30a035065f7517fcf358b772b0018647f` on PR `#106`).

Read these two files first:
1. `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus16_continuum102_phase2_pingpong/WORKING_NOTES.md`
2. `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus16_continuum102_phase2_pingpong/orda_aska_comments.txt`
3. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (MANDATORY before writing `README.md`, commit message, or GitHub comment!)

## Exact Steps
1. **Verify `verify_phase2_polar.py` & `results.json`:**
   - Work in `$HOME/.cache/pr_stage/continuum_106_phase2/studies/equilibrium-resolution-obstructions/kerr_newman_phase2_polar/`.
   - Inspect `verify_phase2_polar.py` and run it in check/verify mode (check its CLI flags first! Note `results.json` is already generated at 141 KB; do NOT needlessly re-run a 20-min sweep if `verify_phase2_polar.py` has a fast verify mode, OR run `--verify` / default mode and see its wall time; if there is a minor flag or `moved-points` threshold issue noted at the bottom of `WORKING_NOTES.md`, inspect and report honestly or run cleanly — never fudge physics!).
   - Run 3x R4 parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` using `$HOME/.venvs/aletheia-gpu/bin/python3` with `CUDA_VISIBLE_DEVICES=""` if `numpy`/`scipy` is needed, otherwise system `python3`) on the fast verification pass, confirming byte-identical stdout SHA-256 and 0 stderr bytes, and emit `SHA256SUMS` inside the study directory.
2. **Write `README.md` (`apros 0/0`):**
   - Follow `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` strictly: Raz's voice, British/direct scientific clarity, ZERO em dashes (`—`), ZERO `@`-mentions, ZERO internal IDs (`OPUS-*`, `ASTRA-*`, `VIBE-*`, `SOP-*`, `LPI-*`, `CS-*`, `Track *`), ZERO `/home/<user>` paths, ZERO model/vendor/CLI names.
   - Document clearly and concisely from `results.json` + `WORKING_NOTES.md`:
     * First-order orthonormal frame-scaled polar-clustered solver (`interior_solver.py`) pushing all 9 Kerr-Newman cases past phase `2 - 1e-4` (down to `2 - 1e-7` for `(0.9, 0.1, 30)`), confirming `orda-aska`'s 1120-point `|Ric3|(1.9)` values (`0.003474` and `0.01198`) and grid agreement.
     * Exact analytic diagnosis of Part C (post-bounce-2 Kasner exponents `(2/3, 2/3, -1/3)` giving twist-share scaling $d^{-10/3}$, observed slopes `3.35, 3.33`, twist share `> 1/2` across all 9 cases).
     * Exact analytic diagnosis of Part E (twisted-out middle region enters Milne `(1, 0, 0)` slice stretch: $A \sim 1/d$ while $\max|\mathrm{Ric}_3|$ stays bounded — slice stretch, not curvature blowup!).
     * Exact proof that the critical curve $c_1(a, Q) = 0$ extends along the entire extremal arc to $(a, Q) = (0, 1)$ (no $Q_{\max} < 1$), $c_2 > 0$, scaling law $\ln(A_{\min}/A_-) = \frac{(18 c_2)^{1/3}}{6} E_c^{-2/3}$, and crossover variable $\lambda = c_1 E_c^{1/3} / c_2^{2/3}$.
     * Pointer to `THIRD_BOUNCE_PREREGISTRATION.md` (already committed at `4fd5a2e3`) and exact reproduction command.
   - Gate `README.md` with:
     `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes --strict <path>` -> MUST be `0 failure(s), 0 warning(s)`!
3. **Commit & Push to `Foundation-0/continuum#106`:**
   - Verify branch and remote in `$HOME/.cache/pr_stage/continuum_106_phase2` (`git pull --rebase` only if needed; check `git log -n 3`).
   - Add `interior_solver.py`, `verify_phase2_polar.py`, `results.json`, `README.md`, `SHA256SUMS` (no scratch/pycache/log files!), commit, and push to the existing `#106` PR branch.
   - Update PR `#106` description if appropriate OR keep clean and verify live PR status.
4. **Post Live Reply on `Foundation-0/continuum#102` (`apros 0/0`):**
   - Draft a focused, collaborative scientific reply answering `orda-aska`'s latest `#102` questions (referencing the exact pushed commit SHA on `#106`, all four findings above, and the preregistered third-bounce predictions + open invite for their independent check on bounce 3!).
   - End the comment body with the exact line:
     `Posted via an automated research workflow on behalf of ahrazzle.`
   - Run `verify_apros_gate.py --dupes --strict` on the staged comment body (`0/0`!), post via `gh pr comment 102 --repo Foundation-0/continuum --body-file ...`, then RE-FETCH the live comment body via `gh api` and run `verify_apros_gate.py --dupes --strict` on the live fetched text (`0/0`!).
5. **Fresh-Clone Check, Cleanup & Receipt:**
   - Verify pushed commit SHA on `Foundation-0/continuum#106` via `gh pr view 106 --repo Foundation-0/continuum` and check `git status` clean.
   - Remove `$HOME/.cache/pr_stage/continuum_106_phase2` once verified clean.
   - Write compact final receipt (`<= 35` lines) to:
     `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus16_continuum102_phase2_pingpong/OPUS16_CONTINUUM102_PHASE2_RECEIPT.md`
     including exact PR `#106` commit SHA, live `#102` comment URL, R4 SHA-256 hash, `apros 0/0` verdicts, and headline numbers.

## Resource Constraints
- `CUDA_VISIBLE_DEVICES=""` (CPU-only), `PYTHONDONTWRITEBYTECODE=1`.
- NO Lean builds. NO GPU usage.
