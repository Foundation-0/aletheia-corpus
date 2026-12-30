# VIBE-OPUS20-CONT-PINGPONG: Push Third-Bounce Diagnosis to `Foundation-0/continuum#106` & Reply to Peer on `Foundation-0/continuum#102` (Zero Lean, Zero GPU, Strict `apros 0/0`)

## Mandatory First Step
Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` BEFORE drafting any `README.md`, report edits, or GitHub PR comment.

## Source & Target
- **Source directory (read-only originals):**
  `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus20_continuum102_third_bounce/`
  (Inspect `OPUS20_THIRD_BOUNCE_REPORT.md`, `R4.json`, `SHA256SUMS`, `verify_*.py`, `interior.cpp`, `results*.json`, etc. — EXCLUDE `ref/`, `*.log`, `*.o`, compiled binaries, `__pycache__`!)
- **Target repo:** `Foundation-0/continuum`
- **Target branch (existing open draft PR #106):** `feat/equilibrium-resolution-obstructions`
- **Target subfolder:** `studies/equilibrium-resolution-obstructions/kerr_newman_third_bounce_diagnosis/`
- **Reply target PR:** `Foundation-0/continuum#102` (replying to comment `8213339644` and `8209327107`)
- **Stage clone:** `$HOME/.cache/pr_stage/opus20_cont_ship/` (NEVER `/tmp`; delete after verification!)

## Step 1 — Stage & Verify Clean Study Commit on `Foundation-0/continuum#106`
1. Clone `Foundation-0/continuum` into `$HOME/.cache/pr_stage/opus20_cont_ship/continuum` and checkout `feat/equilibrium-resolution-obstructions` (verify `HEAD` matches PR `#106`).
2. Copy the clean source scripts, `interior.cpp`, stored result JSONs, verifier(s), and report into `studies/equilibrium-resolution-obstructions/kerr_newman_third_bounce_diagnosis/`:
   - Strip ANY `/home/<user>` paths, internal IDs (`OPUS-20`, `OPUS-*`, `ASTRA-*`, `EXP-Q*`, `SOP-*`, `LPI-*`, `CS-*`, `K-*`), or model/vendor/CLI names from `README.md`, `REPORT.md`, scripts, and JSONs!
   - Ensure `verify_*.py` runs standalone with ZERO `./ref/` dependency (or cleanly checks stored outputs + analytic identities + `>= 30` mutations on a fresh clone!) and passes **`3× R4` parity** (`-I -B`, `-I -O -B`, `-I -B -W error`, byte-identical stdout SHA-256, empty stderr, zero bare `assert`s!).
   - Generate `SHA256SUMS` inside `kerr_newman_third_bounce_diagnosis/` and verify `sha256sum -c SHA256SUMS` on a fresh clone.
   - Gate `README.md` (and `REPORT.md` if present) with `python3 -I -B $HOME/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` → **MUST be `0 failure(s), 0 warning(s)`!**
3. Commit and push to `origin feat/equilibrium-resolution-obstructions` (updating PR `#106`), verifying the new commit SHA appears on `gh pr view 106 -R Foundation-0/continuum --json headRefOid`.

## Step 2 — Post Crisp, High-Signal `apros 0/0` Ping-Pong Comment on `Foundation-0/continuum#102`
Read the full `OPUS20_THIRD_BOUNCE_REPORT.md` carefully so every number, formula, and honest caveat in your PR `#102` comment is 100% accurate and directly answers all four open items from comments `8213339644` and `8209327107`:
1. **`T5` 15% discrepancy resolved (`0.1%` convergence + causal bug in `drift()`/`step()`):**
   - In `verify_quiet_stretch.py`, `drift()` returns a displacement per step while `step()` divides by the step size to turn it into a velocity — so halving `cfl` doubles the pole moves without shrinking them (`cfl = 0.9 -> 2.00e-5`, `0.45 -> 2.98e-4`, `0.225 -> 0.139`, `0.1125 -> 3.84` blowup). Scaling the pace with the step eliminates the blowup (`2.00e-5 -> 1.51e-5 -> 1.36e-5 -> 1.355e-5`).
   - With the grid frozen from phase `2.001` (matching your running second attempt!), `(0.9, 0.1, 30)` passes **all `T1`-`T7`** with `400 / 560 / 800` points agreeing to `0.1%` (`max |Ric_3| = 4.05e-7 E_c`, confirmed in 64-bit, 80-bit, and 67-digit MPFR; note double-precision round-off noise at `1200+` points).
   - Bonus closed form: after phase `2`, `|Ric_3|` tracks $\cos^{4/3}(\pi(\text{phase}-2)/2)$ to within `0.4%`.
   - Honest note: the C++ port (`interior.cpp`) starts from PR `#102`'s own slices, so agreement checks the arithmetic and grid rather than giving an independent PDE solver.
2. **Unresolved `E_c = 100` cases `(0.5, 0.5, 100)` and `(0.2, 0.9, 100)` (still open — neither crosses phase `2` yet):**
   - Not float64 exhaustion (`80`-bit fails in the same range as `64`-bit on `(0.2, 0.9, 100)`), and no singularity seen so far: conserved clock $W = \alpha\sqrt{\eta} = C\sin T \sin y$ pushes phase `2` many more decades away in $2 - \text{phase}$.
   - Using a conformal-gauge bridge on `(0.5, 0.5, 100)`, we followed the interior to the equivalent of $2 - 3 \times 10^{-25}$ (about seven decades past $2 - 5 \times 10^{-18}$, with `N=800` and `1600` agreeing and `|Ric_3| < 1.5e-4`), still before phase `2` — so `T1`-`T7` remain open for both `E_c = 100` cases.
3. **Momentum constraint normalization:**
   - Divide by the **energy-constraint terms**. Divided by its own individual terms, the ratio sits near `~100%` regardless of injected constraint error (blind to real violations), whereas energy-constraint normalization detects injected errors cleanly.
4. **Curvature floor rule (`E_c / 10^6` weakness):**
   - Summarize the exact lower bound and one-input upper estimate derived in the report, stating honestly that a closed formula in $\kappa(Q, a)$ and $E_c$ alone was not found.
5. Include the direct link to the pushed commit / folder on `Foundation-0/continuum#106` and end the comment with:
   `Posted via an automated research workflow on behalf of ahrazzle.`
6. **Strict `apros 0/0` Check (ZERO `@`-mentions, ZERO em dashes, ZERO internal IDs/host paths/model names!):**
   - Gate staged comment file with `verify_apros_gate.py --dupes --strict` → **`0 failure(s), 0 warning(s)`!**
   - Post via `gh pr comment 102 -R Foundation-0/continuum --body-file ...`.
   - Re-fetch the live posted comment via `gh api` / `gh pr view 102 --json comments` and verify **`verify_apros_gate.py --dupes --strict` `0 failure(s), 0 warning(s)`** on the LIVE comment! (If any warning appears, edit the comment immediately until live `0/0`!)

## Step 3 — Cleanup & Receipt
- Delete `$HOME/.cache/pr_stage/opus20_cont_ship/`.
- Write a concise `<= 30`-line receipt to `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus20_continuum102_third_bounce/OPUS20_CONTINUUM_PINGPONG_RECEIPT.md` with PR `#106` commit SHA, PR `#102` live comment URL/ID, `3× R4` SHA-256, mutation-kill count, and `apros 0/0` live confirmations.
