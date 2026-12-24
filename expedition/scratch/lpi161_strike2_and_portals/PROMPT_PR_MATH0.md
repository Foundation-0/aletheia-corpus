Open a clean, verified PR on `Foundation-0/math0` shipping the two verified pure-math modules from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi161_strike2_and_portals/math_resurrections/`:
1. **5-adic Tropical Farkas Alternative & Exact Gaussian Factorization (`280182 ± i = (2 ± i)^9 (-103 ± 172i)`):**
   - `verify_fb02_tropical_farkas_z5.py` + `StrikeLocal.lean`
2. **Erdos Problem #311 Six-Form Relaxation Branch-Crossing & Exact Degree-8 Algebraic Certificate (with explicit honest scope attribution to prior `#185` bound — certifies exact crossing root `a_0 = 5/(2(q_0+2))` and rules out smooth stationarity `qF'(q)=F(q)`, without claiming an improved upper bound):**
   - `verify_fb13_erdos311_variational.py` + `Strike311.lean`
- Source report: `REPORT_STRIKE2A_MATH.md`

MANDATORY HYGIENE & PROSE RULES:
1. First read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (and `source-examples.md` in the same folder if present) and follow its prose rules for README and PR description (concise, honest scope, direct causal prose, zero hype).
2. Inspect `[REDACTED_SECRET:unix_home_path]/Projects/math0` directory layout, `lakefile.toml`/`lakefile.lean`, and recent commits (`git -C [REDACTED_SECRET:unix_home_path]/Projects/math0 log -n 8 --oneline`) so Lean modules and Python scripts match repo conventions cleanly.
3. Create an isolated worktree off latest `origin/main` in `/tmp/wt_math0_tropical_erdos311` on branch `feat/tropical-farkas-z5-and-erdos311-crossing` (NEVER dirty `[REDACTED_SECRET:unix_home_path]/Projects/math0`).
4. **ZERO internal identifiers or private paths anywhere in committed files or PR text:** NO `LPI-*`, `SOP-*`, `CS-*`, `FB-*`, `EXP-*`, `Track S*`, `AUDIT-*`, model/CLI names, or `[REDACTED_SECRET:unix_home_path]` paths! Rename filenames cleanly (`verify_tropical_farkas_z5.py`, `verify_erdos311_branch_crossing.py`, and clean Lean module names matching `math0`'s namespace).
5. Verify ALL committed artifacts inside the worktree:
   - Both Python scripts pass full `3x R4` (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) with zero bare `assert`s.
   - Both Lean modules compile cleanly via `lake build <Module>` and pass `$HOME/.local/bin/leanchecker --fresh` (zero `sorry`/`admit`/custom `axiom`s; note standard axioms `propext`/`Classical.choice`/`Quot.sound` honestly on abstract theorems and 0 axioms on finite local checks).
   - Zero `[REDACTED_SECRET:unix_home_path]` or internal ID leaks via `rg`.
6. Commit cleanly, `git push -u origin feat/tropical-farkas-z5-and-erdos311-crossing`, open the PR with `gh pr create --repo Foundation-0/math0`, remove the temporary worktree, and write a <=15-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi161_strike2_and_portals/math_resurrections/PR_RECEIPT_MATH0.md` with PR URL, commit SHA, file paths, 3x R4 & Lean receipts.
