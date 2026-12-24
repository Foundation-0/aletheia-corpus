# Task: Open `Foundation-0/math0` PR for Universal Curvature-Rigidity Law + 4 Companion Lean 4 Modules & Update Trackers

## Step 0 — Read `apros` Voice Skill
Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` so the `README.md`, PR description, and tracker updates are in Raz's voice with clean public prose (no local filesystem paths or internal scratch tracking IDs).

## Step 1 — Create Clean Git Worktree From `origin/main`
Do NOT modify the existing working tree at `[REDACTED_SECRET:unix_home_path]/Projects/math0` (it is on `palomar/all-r-fcq`).
Instead:
```bash
git -C [REDACTED_SECRET:unix_home_path]/Projects/math0 fetch origin main
git -C [REDACTED_SECRET:unix_home_path]/Projects/math0 worktree add -b feat/universal-curvature-rigidity-wave /tmp/math0_ucr_wt origin/main
```

## Step 2 — Stage, Use Public Namespace `CurvatureRigidity`, and Re-Verify ALL 5 Lean 4 Modules
Create `/tmp/math0_ucr_wt/studies/abc-curvature-rigidity/lean/` and copy these 5 compiled Lean 4.36.0 files:
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/LPI153_UNIVERSAL_LAW/UniversalCurvatureRigidity.lean`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/STRIKES_LPI152/AbcSharp70.lean`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/STRIKES_LPI152/Erdos977OrderClass.lean`
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/STRIKES_LPI152/ManyTermsUnlocks.lean`
5. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/STRIKES_LPI152/BrownianGramDirichlet.lean`

**Clean Packaging & Compilation Gate:**
- In `UniversalCurvatureRigidity.lean`, rename the draft namespace `Astra` to the descriptive mathematical namespace `CurvatureRigidity` (and strip any local filesystem paths or internal scratch IDs in header comments across all 5 files).
- Run a grep check across all 5 staged `.lean` files confirming 0 occurrences of `/home/`, `LPI-`, `SOP-`, `scratch/`, or `Astra`.
- Re-verify **ALL 5 staged `.lean` files** against the pinned `lsernau/abc-lean` checkout (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo`, commit `6b1a33c1a32933e35fb9584b09ac00f74f4eea16`) under the serialization lock:
  ```bash
  cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo
  for f in UniversalCurvatureRigidity AbcSharp70 Erdos977OrderClass ManyTermsUnlocks BrownianGramDirichlet; do
    flock /tmp/aletheia_lean_abc.lock lake env lean "/tmp/math0_ucr_wt/studies/abc-curvature-rigidity/lean/${f}.lean"
  done
  ```
- Confirm **exit code 0, 0 `sorry`, 0 warnings**, and record exact theorem counts, `#print axioms` (`[propext, Classical.choice, Quot.sound]` only), and `sha256sum` for all 5 files!

## Step 3 — Write `studies/abc-curvature-rigidity/README.md` & `SHA256SUMS`
Write a crisp, high-signal `apros`-voiced `studies/abc-curvature-rigidity/README.md` containing:
- Headline **Universal Curvature-Rigidity Law** master distance inequality + dual absorption form + tightened adelic height rigidity + Dirichlet–Bessel energy inequality + explicit tripod curved-cone obstruction (`-3 < 0`).
- Honest **Unified Geometric Skeleton vs. Branch-Specific Flesh** scope table (Zeta/RH, Vojta/abc, Mordell, Artin).
- Concise summary of all 5 Lean 4 modules (including unconditional `abc` at `K = 70` & FLT $N > 2^{2^{70}}+6$, Erdős #977 $P^+(a^n\pm 1) > n^{2-\eta}$ & full simple-prime mass law, many-term Diophantine unlocks & the genuine $k=8$ Fermat surface obstruction, Brownian-Gram $LDL^\top$/tridiagonal inverse/Dirichlet energy, and the negative Gaussian GHZ rate finding).
- Exact reproduction instructions against `lsernau/abc-lean` commit `6b1a33c1a32933e35fb9584b09ac00f74f4eea16` (`lake env lean`), exact theorem counts, standard-axiom verification receipts, and `SHA256SUMS` file.

## Step 4 — Commit, Push, Open PR on `Foundation-0/math0` & Update Trackers
1. Commit on branch `feat/universal-curvature-rigidity-wave` in `/tmp/math0_ucr_wt` and push:
   ```bash
   git -C /tmp/math0_ucr_wt push -u origin feat/universal-curvature-rigidity-wave
   ```
2. Open a clean `apros`-voiced PR on `Foundation-0/math0` (`gh pr create -R Foundation-0/math0 --base main --head feat/universal-curvature-rigidity-wave ...`).
3. Post concise, clean `apros`-voiced updates (zero repo-management noise, zero internal IDs!) on:
   - `Foundation-0/math0#54` (Breakthrough Tracker — highlighting the headline Universal Curvature-Rigidity Law, unconditional `K=70` `abc`/FLT, Erdős #977 full simple-prime mass, many-term Diophantine unlocks + $k=8$ wall, and Brownian-Gram Dirichlet–Bessel, linking the new PR).
   - `Foundation-0/math0#173` (Erdős Tracker — linking the unconditional Erdős #977 proof & full non-Wieferich simple-prime mass identity in the new PR).
4. Clean up the temporary worktree:
   ```bash
   git -C [REDACTED_SECRET:unix_home_path]/Projects/math0 worktree remove /tmp/math0_ucr_wt
   ```

## Output Summary
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/LPI153_UNIVERSAL_LAW/SUMMARY_MATH0_PR.md` (**strictly `<=25 lines`**): PR URL & number, commit SHA, all 5 file `sha256sum`s & `lake env lean` exit=0 receipts, tracker comment URLs (`#54`, `#173`), and zero-leak grep verdict.
