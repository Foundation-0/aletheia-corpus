Complete and ship the nearly-finished Pure-Init Lean 4 (`v4.36.0`) + exact-Z/Q Python certification PR already in `/tmp/verge_quartic_sos` on branch `feat/quartic-sos-persistent-gap` for `Foundation-0/verge`.

### Existing Work Already on Disk (DO NOT rewrite from scratch — inspect & finish!)
- `/tmp/verge_quartic_sos/lean/VergeCore/Quartic/{Arithmetic,Polynomial,Moment,Forms,Sphere}.lean`
- `/tmp/verge_quartic_sos/lean/VergeCore.lean` and `/tmp/verge_quartic_sos/lean/VerifyAxioms.lean`
- `/tmp/verge_quartic_sos/studies/quartic_sos_persistent_gap/verify.py`

### Finish Checklist (Ship Cleanly!)
1. **Inspect & Complete `verify.py` (`studies/quartic_sos_persistent_gap/verify.py`):**
   - Ensure pure stdlib ONLY (`int`, `fractions.Fraction`, `math`, `json`, `hashlib`, `pathlib`), ZERO floats, ZERO bare `assert`s (explicit `check(cond, label)` counting `total` and `failures`).
   - Ensure ALL 4 pillars are verified and written into deterministic `studies/quartic_sos_persistent_gap/QUARTIC_SOS_GAP_CERT.json` (sorted keys, exact integers/rational strings, zero timestamps):
     - Pillar 1: Zero-sqrt Choi-Lam positivity identity + strictly positive `Q_eps = Q_CL + eps * S_2^2` (`eps > 0`),
     - Pillar 2: Strictly PD `10x10` moment matrix `M_2(L) > 0` (exact rational LDL^T / Bareiss pivots > 0) proving `L(Q_eps) < 0` so `Q_eps ∉ Σ_{4,4}`,
     - Pillar 3: Exact homogenization-to-sphere lifting `L_sph` on `S^3` proving strict degree-4 Lasserre gap (`gamma <= L_sph(Q_CL) < 0 = min_{S^3} Q_CL`),
     - Pillar 4: Hilbert `n=3` ternary SOS slices (`z=0`, `w=x`, `z=y`), exact Reznick degree-6 multiplier `S_2 * Q_CL` test (report honest exact verdict: explicit rational degree-6 SOS decomposition if in `Σ_{4,6}`, or exact separating obstruction if not!), exact `S^2` cubic `xyz` degree-4 Lasserre contrast, and negative controls (invalid moment matrix fails LDL^T, sign-flip mutant fails positivity).
   - Run 3x parity: `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` — confirm `failures=0` and bit-identical `QUARTIC_SOS_GAP_CERT.json` across all 3 runs!
   - Mirror `verify.py` and `QUARTIC_SOS_GAP_CERT.json` into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/quartic_sos_persistent_gap/`.

2. **Verify All Pure-Init Lean 4 (`v4.36.0`) Theorems & Axioms:**
   - Ensure `lean/VerifyAxioms.lean` checks `#print axioms` on EVERY new theorem in `VergeCore.Quartic.*` and confirms EVERY theorem has `[]` axioms (zero `sorry`, zero `axiom`, zero `propext`/`Classical.choice`/`Quot.sound`)!
   - If `S_2 * Q_CL` admits a compact exact degree-6 SOS identity (or obstruction), include it if quick; otherwise keep the existing rock-solid `VergeCore.Quartic.*` theorems and note exact Python verification honestly in `README.md`.
   - Under `flock /tmp/lean_build.lock`:
     - Run `lake build` (`RC=0`, `0` warnings!),
     - Run `lake env "$HOME/.local/bin/leanchecker" --fresh VergeCore` AND `lake env "$HOME/.local/bin/leanchecker" --fresh VerifyAxioms` (`RC=0`, NO `-j 1` flag!).
   - Count exact number of theorems in `lean/VergeCore/Quartic/*.lean`.

3. **Docs, `SHA256SUMS`, Hygiene Audit, Commit, Push & PR:**
   - Write concise, direct `studies/quartic_sos_persistent_gap/README.md` (direct mathematical prose, author: Ahraz Arifuddin, ZERO internal tracking IDs like `Rank *`/`EXP-*`/`SOP-*`/`P662`/`LPI-*`, ZERO `/home/<user>` paths, ZERO AI/vendor/CLI mentions!).
   - Generate `studies/quartic_sos_persistent_gap/SHA256SUMS` covering `README.md`, `verify.py`, `QUARTIC_SOS_GAP_CERT.json`, and the `lean/VergeCore/Quartic/*.lean` files (using relative paths from `studies/quartic_sos_persistent_gap` or inside the study dir + verify `sha256sum -c SHA256SUMS` PASS!).
   - Run `$HOME/.local/bin/aletheia audit-check /tmp/verge_quartic_sos/studies/quartic_sos_persistent_gap` AND `$HOME/.local/bin/aletheia audit-check /tmp/verge_quartic_sos/lean/VergeCore/Quartic` (`status=PASS`, `0` leaks, `0` bare asserts).
   - Commit cleanly on `feat/quartic-sos-persistent-gap` (NO `Co-Authored-By` or AI mentions!), push `git push -q -u origin feat/quartic-sos-persistent-gap`, and open PR via `gh pr create --repo Foundation-0/verge --base main --head feat/quartic-sos-persistent-gap ...`!
   - Write concise receipt (`<=22` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/quartic_sos_verge_lean_pr_receipt.txt` with: `PR_URL`, `COMMIT_SHA`, `LEAN_THEOREM_COUNT`, `AXIOMS`, `LEANCHECKER_RC`, `PY_3X_CHECKS`, `CERT_SHA256`, `EPS_CERT`, `S2_QCL_DEG6_VERDICT`, `S2_CUBIC_VERDICT`, `AUDIT_CHECK`, and `SHA256SUMS_STATUS`.
