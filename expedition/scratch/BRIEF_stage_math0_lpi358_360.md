Stage a clean, DCO-signed PR branch in an isolated git worktree of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/repos/math0` uniting our three verified Mathlib Lean 4.33.1 studies on **Scale-Reversal, Equidistant Equilibrium, and Time-Quotient Metriplectic Flow** (`156` Lean theorems + `19,287` exact-$\mathbb{Q}$ checks).

## Source Artifacts (Read-Only, in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/scale_reversal_duality/`)
1. `ScaleReversalDuality.lean` (40 Lean theorems) + `verify_scale_reversal_duality.py` (882 checks) + `SCALE_REVERSAL_DUALITY_EXPLORATION.md` + `LPI358_RECEIPT.md`
2. `EquilibriumEquidistance.lean` (61 Lean theorems) + `PureGradientFlow.lean` (1 Lean theorem) + `verify_equilibrium_equidistance.py` (4,026 checks) + `LPI358B_EQUILIBRIUM_EQUIDISTANCE.md` + `LPI358B_RECEIPT.md`
3. `TimeQuotientMetriplectic.lean` (54 Lean theorems, already passed `leanchecker --fresh`) + `verify_time_quotient_metriplectic.py` (14,379 checks) + `LPI360_TIME_QUOTIENT_WHY_PEEL_AND_ML.md` + `LPI360_RECEIPT.md`

## Exact Tasks
1. Create an isolated worktree from `origin/main` of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/repos/math0`:
   ```bash
   git -C [REDACTED_SECRET:unix_home_path]/Projects/expedition/repos/math0 worktree add -b feat/scale-reversal-equilibrium-metriplectic /tmp/math0_equilibrium_metriplectic_wt origin/main
   ```
   (Check how `[REDACTED_SECRET:unix_home_path]/Projects/expedition/repos/math0/lean/.lake` is configured; reuse cached `.lake/packages` so you do NOT redownload Mathlib! Make sure `.lake/` stays untracked/gitignored.)
2. Add the 4 Lean modules under `lean/Math0/`:
   - `lean/Math0/ScaleReversalDuality.lean`
   - `lean/Math0/EquilibriumEquidistance.lean`
   - `lean/Math0/PureGradientFlow.lean`
   - `lean/Math0/TimeQuotientMetriplectic.lean`
   - Import all 4 in `lean/Math0.lean` (ensure ZERO namespace/theorem name collisions across the 4 files and existing `Math0` modules!).
   - Strip ALL internal IDs (`LPI-358`, `LPI-358b`, `LPI-358c`, `LPI-359`, `LPI-360`, `SOP-`, `CS-`, `EXP-Q`, `KG-`, `AUDIT-`, `Track S`) and `/home/` paths from comments/namespaces (e.g. rename namespace `LPI358B` -> `Math0.PureGradientFlow` or `Math0.EquilibriumEquidistance`, etc. cleanly if needed!).
   - Build all 4 modules with `lake build` and `-DwarningAsError=true` (zero warnings, zero `sorry`/`admit`/`axiom`/`implemented_by`/`opaque`/`native_decide`; audit `#print axioms` on all 156 theorems -> only `propext`, `Classical.choice`, `Quot.sound`).
   - **DO NOT run `leanchecker --fresh` inside this task** (the coordinator will run `leanchecker --fresh` standalone right after commit so you don't hit timeout!).
3. Add the unified study under `studies/scale-reversal-equilibrium-metriplectic/`:
   - `verify_scale_reversal_duality.py`
   - `verify_equilibrium_equidistance.py`
   - `verify_time_quotient_metriplectic.py`
   (Strip any internal IDs or `/home/` paths; verify ALL THREE exit 0 with empty stderr, 0 floats, 0 `assert`, and byte-identical stdout across `-I -B`, `-I -O -B`, and `-I -B -W error`!)
   - `SCALE_REVERSAL_DUALITY.md`, `EQUILIBRIUM_EQUIDISTANCE.md`, `TIME_QUOTIENT_METRIPLECTIC.md` (clean public versions of the 3 exploration docs — ZERO internal IDs, ZERO `/home/` paths, ZERO model/CLI/vendor names, ZERO private scratch paths, preserving EVERY mathematical claim, counterexample, and falsifier losslessly!).
   - `README.md`: First read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`. Write a crisp, jargon-free first-principles human introduction explaining the unifying arc (scale-dependent sign reversals & U-shaped windows -> equidistant equilibrium & $N=6$ octahedron optimality -> Loschmidt reversal, Schwarzschild lapse vs proper time, symmetric gradient non-oscillation vs nonlinear spiral counterexample, LLG/GENERIC metriplectic layers and optimal dissipation-vs-memory tradeoff $L(c)=A/(1-c)+B/c$), followed by exact reproduction commands, full theorem inventory accounting for **100% of extracted Lean declarations** across all 4 Lean files, and honest `N0`/`N1` scope limits!
4. Run ALL verification gates:
   - `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/lossless_coverage_gate.py` verifying EVERY Lean declaration across the 4 Lean files is accounted for in `studies/scale-reversal-equilibrium-metriplectic/README.md` (`SILENTLY_DROPPED=0`).
   - `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes` on `studies/scale-reversal-equilibrium-metriplectic/README.md`, all 3 study `.md` files, and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/scale_reversal_duality/MATH0_EQUILIBRIUM_METRIPLECTIC_PR_BODY.md` — MUST exit 0 with `0 failure(s), 0 warning(s)`!
   - Grep all staged files + PR body for ZERO occurrences of `/home/`, `LPI-`, `SOP-`, `CS-`, `EXP-Q`, `KG-`, `AUDIT-`, `Track S`, `claude`, `gpt-`, `astra`, `gemini`, `codex`, `opus`, `sonnet`.
5. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/scale_reversal_duality/MATH0_EQUILIBRIUM_METRIPLECTIC_PR_BODY.md` (`apros`-compliant, plain-language opening + Lean summary + Python verifier summary + honest check note, ending with `> Automated posting by agentic team with human oversight.`). Note honestly in the PR body whether fresh kernel replay passed for `TimeQuotientMetriplectic` and will be completed for the other three modules before merge (or leave a crisp line ready for coordinator).
6. Stage and create ONE clean DCO-signed commit (`git -C /tmp/math0_equilibrium_metriplectic_wt commit -s -m "feat(math0): add scale-reversal, equidistant equilibrium, and time-quotient metriplectic studies"`). Do NOT commit `.lake/` or `__pycache__/`. Verify `git status` is clean.
7. **DO NOT run `git push` or `gh pr create`!**
8. Write a compact <=25-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/scale_reversal_duality/MATH0_LPI358_360_STAGE_RECEIPT.md` with worktree path, branch name, commit SHA, Lean theorem counts + axiom union, 3-mode Python hashes, `lossless_coverage_gate` result, `verify_apros_gate` result, and PR body SHA-256.
