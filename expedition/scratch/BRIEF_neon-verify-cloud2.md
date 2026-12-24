# Pure-Neon Strike: Local Lean 4.36.0 Verification, SOP-27 Peel, and `Foundation-0/math0` PR for Two Strict Ramsey Multiplicity Records ($K_5$ and $K_6$)

## Strict Rules
- **Pure-Neon Local Execution:** Do NOT invoke external CLIs (`codex`, `vibe`, `hermes`, `claude`, `opencode`, `qwen`, `devin`, `muse`, `commandcode`). Use only built-in tools, Python (`python3 -I -B`), and native Lean 4.36.0 (`$HOME/.local/bin/lean`, `$HOME/.local/bin/leanchecker`).
- **Zero Leaks & `apros` Prose:** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before writing public `README.md`, `PR_BODY.md`, and `HEADLINER_ENTRY.json`. Zero `[REDACTED_SECRET:unix_home_path]` paths, zero internal IDs (`LPI-*`, `SOP-*`, `CS-*`, `EXP-*`, `cloud2`), zero model/CLI/vendor names, zero `Co-Authored-By` trailers. Author/committer: `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`.
- **Zero 3rd-Party Pushes (`SOP-23`):** Stage our `Foundation-0/math0` PR locally ONLY (do NOT push; coordinator pushes to `Foundation-0/math0`). Do NOT push or open any PR on `teorth/optimizationproblems` (if verified strictly beating current `teorth` main, write a draft PR body in `verified/TEORTH_PR_DRAFT.md` for PI review!).

## Input
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/cloud2_teorth_optimization_records/PART1_LEAN.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/cloud2_teorth_optimization_records/PART2_PYTHON.md`
- Working output dir: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/cloud2_teorth_optimization_records/verified/`

## Tasks
1. **Extract & Independently Verify Locally:**
   - Extract the Pure-Init Lean file to `verified/RamseyMultiplicityK5K6Records.lean` and Python oracle to `verified/verify_ramsey_k5_k6.py`.
   - Compile natively with `$HOME/.local/bin/lean -DwarningAsError=true` (generate `.olean`) and run `$HOME/.local/bin/leanchecker -v` + `--fresh`. Confirm `#print axioms` lies strictly within `[propext, Classical.choice, Quot.sound]`, 0 `sorry`, 0 `admit`, 0 `axiom`, 0 `native_decide`, 0 `unsafe`.
   - Run `3× R4` (`-I -B`, `-I -O -B`, `-I -B -W error`) on `verified/verify_ramsey_k5_k6.py`, confirming 0 AST `Assert` nodes and all negative controls rejected.
   - **Independent Catalogue Check & Further Tightening Probe:** Check exact fractions against the `teorth/optimizationproblems` catalogue (if readable via `gh` or curl/git shallow read, check current main values for $K_5$ and $K_6$!). Also test in exact-$\mathbb{Q}$ Python whether an even slightly better nearby rational witness $r$ or extended $K_6$ refinement strictly beats these two fractions even further (if so, verify & include it in Lean 4.36.0!).
2. **SOP-27 Why-Peel:**
   - Peel the balanced signed cube construction (`512`-part for $K_5$, `2048`-part for $K_6$): why does the exact rational $r$ beat the catalogue value, and what is the true continuous algebraic optimum (e.g., exact minimizer of the polynomial $f(r)$ vs asymmetric layer probabilities)? Write `verified/SOP27_PEEL.md`.
3. **Stage Clean `Foundation-0/math0` PR (ONLY IF VERIFIED_PASS; Do NOT Push):**
   - Clone `Foundation-0/math0` (`--depth 1`) to `/tmp/pr_math0_ramsey_k5_k6`, create branch `feat/ramsey-multiplicity-k5-k6-records`.
   - Place verified Lean file, Python oracle, and `apros`-voiced `README.md` under `studies/ramsey-multiplicity-k5-k6/`.
   - Write `verified/PR_BODY.md`, `verified/HEADLINER_ENTRY.json` (valid JSON matching `math0#200` `site/records.json` `headliners` schema), and `verified/TEORTH_PR_DRAFT.md` (for PI sign-off if it beats live `teorth/optimizationproblems`).
   - Run zero-leak grep across staged dir + PR bodies. Commit as `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`. Do NOT push.
4. **Finish Protocol (SOP-17):**
   - Write compact `verified/FINDINGS.md` (`<=30L`, exact verified fractions, gap over prior catalogue, `leanchecker -v` & `3× R4` receipts, SHA-256 hashes, branch & commit SHA).
   - Call `post_message` (`<=8L`/`<=1500B` `[done]` with `FINDINGS.md` path, SHA-256, verdict, commit SHA) AND `swarm_wait` in the same final turn.
