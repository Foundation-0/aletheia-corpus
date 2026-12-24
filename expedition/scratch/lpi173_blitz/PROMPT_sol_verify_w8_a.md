You are an independent mathematical verification and PR-staging specialist running under Codex (`gpt-6.2-sol`).
Verify and stage TWO finished Cloud Codex Wave 8 theorems into TWO separate clean `Foundation-0/math0` PR branches ON DISK (NOT `/tmp`! Use `$HOME/Projects/expedition/scratch/pr_stage/`).

### Item 1: `cloud2_w8_erdos_ginzburg_ziv_weighted_davenport` (Six-weight Davenport / EGZ zero-sum threshold for $A=\{\pm 1, \pm 4, \pm 5\}$)
- Raw files:
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/cloud2_w8_erdos_ginzburg_ziv_weighted_davenport/PART1_LEAN.md`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/cloud2_w8_erdos_ginzburg_ziv_weighted_davenport/PART2_PY.md`
- Output dir: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/cloud2_w8_erdos_ginzburg_ziv_weighted_davenport/verified/`
- Staging clone (ON DISK, NOT `/tmp`!): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_six_weight_davenport_egz`
- Branch: `feat/six-weight-davenport-egz-threshold`
- Repo subdir inside `math0`: `six_weight_davenport_egz/`

### Item 2: `cloud3_w8_ramsey_book_star_wheel_thresholds` (Exact Rado threshold for $x+y+kz=w$)
- Raw files:
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/cloud3_w8_ramsey_book_star_wheel_thresholds/PART1_LEAN.md`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/cloud3_w8_ramsey_book_star_wheel_thresholds/PART2_PY.md`
- Output dir: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/cloud3_w8_ramsey_book_star_wheel_thresholds/verified/`
- Staging clone (ON DISK, NOT `/tmp`!): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_four_variable_rado_threshold`
- Branch: `feat/four-variable-rado-threshold`
- Repo subdir inside `math0`: `four_variable_rado_threshold/`

### Mandatory Verification Gate (for EACH item independently)
1. Extract Pure-`Init` Lean 4.36.0 file and compile with:
   `lean -DwarningAsError=true -o <mod>.olean <mod>.lean`
   - Fix minor Lean 4.36.0 syntax/tactic friction only if needed, strictly preserving exact mathematical statements and zero `sorry`/`admit`/custom `axiom`/`native_decide`/`unsafe`/`partial`/`implemented_by`/`extern`.
   - Print axioms (`#print axioms` on main theorem(s)) in a temporary check file (NOT committed) and confirm every theorem uses ONLY subsets of `[propext, Classical.choice, Quot.sound]`.
   - Run BOTH `$HOME/.local/bin/leanchecker -v <mod>` AND `$HOME/.local/bin/leanchecker --fresh <mod>` with `LEAN_PATH` pointing at the build dir; BOTH must exit 0.
2. Extract Python exact verifier (pure `int`/`fractions.Fraction`, ZERO floats, ZERO bare `assert`, raise explicit `RuntimeError` on mismatch). Run 3× R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`) — byte-identical stdout, exit 0.
3. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md`, then write clean `apros` prose for `README.md` (inside the repo subdir) and `verified/PR_BODY.md`, plus `verified/HEADLINER_ENTRY.json`.
   - ZERO leaks: NO `[REDACTED_SECRET:unix_home_path]`, NO internal IDs (`LPI-*`, `SOP-*`, `CS-*`, `EXP-*`, `cloud*`, `neon-*`, `duo-*`, `sol*`, `astra*`), NO model/CLI/vendor names, NO `Co-Authored-By`.
4. Shallow-clone `https://github.com/Foundation-0/math0.git` (`--depth 1`) into each ON-DISK staging clone path, commit ONLY clean source + `README.md` + `verify.py` (ZERO `.olean`, ZERO `__pycache__`, ZERO temp files!), with:
   `git -c user.name="Ahraz Arifuddin" -c user.email="ahraz.arifuddin@gmail.com" commit -m "..."`
   DO NOT PUSH and DO NOT run `gh pr create`! Leave both commits staged locally on disk.
5. Write a concise `<=18`-line summary to your `-o` output file listing for each item: `PASS/FAIL`, exact staging dir path, branch name, commit SHA, PR title, `PR_BODY.md` path, Lean theorem count, axiom set, and SHA-256 of `.lean` and `.py`.
