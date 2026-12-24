You are an independent mathematical verification and PR-staging specialist running under Codex (`gpt-6.2-sol`).
Verify and stage TWO finished Cloud Codex theorems into TWO separate clean `Foundation-0/math0` PR branches on DISK (NOT `/tmp`! Use `$HOME/Projects/expedition/scratch/pr_stage/`).

### Item 1: `cloud1_w7_formal_conjectures_open_combo` (Mixed-path list-coloring obstruction threshold)
- Raw files:
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/cloud1_w7_formal_conjectures_open_combo/PART1_LEAN.md`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/cloud1_w7_formal_conjectures_open_combo/PART2_PY.md`
- Output dir: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/cloud1_w7_formal_conjectures_open_combo/verified/`
- Staging clone (ON DISK, NOT `/tmp`!): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_mixed_path_list_coloring`
- Branch: `feat/mixed-path-list-coloring-threshold`
- Repo subdir inside `math0`: `mixed_path_list_coloring/`

### Item 2: `cloud2_w7_number_theory_covering_systems_sierpinski` (Exact 2-adic law for lacunary cubic-orbit Hankel minors)
- Raw file:
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/cloud2_w7_number_theory_covering_systems_sierpinski/CLOUD_OUTPUT.md`
- Output dir: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/cloud2_w7_number_theory_covering_systems_sierpinski/verified/`
- Staging clone (ON DISK, NOT `/tmp`!): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_cubic_orbit_hankel_2adic`
- Branch: `feat/cubic-orbit-hankel-2adic-law`
- Repo subdir inside `math0`: `cubic_orbit_hankel_2adic/`

### Mandatory Verification Gate (for EACH item independently)
1. Extract Lean 4.36.0 (`Init`-only) file and compile with:
   `lean -DwarningAsError=true -o <mod>.olean <mod>.lean`
   - If minor Lean 4.36.0 syntax/tactic fixes are needed, fix them strictly preserving exact mathematical statements and zero `sorry`/`admit`/custom `axiom`/`native_decide`/`unsafe`/`partial`/`implemented_by`/`extern`.
   - Print axioms (`#print axioms` on main theorem(s)) in a temporary check file (NOT committed) and confirm every theorem uses ONLY subsets of `[propext, Classical.choice, Quot.sound]`.
   - Run BOTH `$HOME/.local/bin/leanchecker -v <mod>` AND `$HOME/.local/bin/leanchecker --fresh <mod>` with `LEAN_PATH` pointing at the build dir; BOTH must exit 0.
2. Extract Python exact verifier (pure `int`/`fractions.Fraction`, ZERO floats, ZERO bare `assert`, raise explicit `RuntimeError` on mismatch). Run 3× R4 parity:
   - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify.py`
   - `PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B verify.py`
   - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error verify.py`
   Confirm byte-identical stdout and exit 0.
3. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md`, then write clean `apros` prose for `README.md` (inside the repo subdir) and `verified/PR_BODY.md`.
   - ZERO leaks: NO `[REDACTED_SECRET:unix_home_path]`, NO internal IDs (`LPI-*`, `SOP-*`, `CS-*`, `EXP-*`, `cloud*`, `neon-*`, `duo-*`, `sol*`, `astra*`), NO model/CLI/vendor names, NO `Co-Authored-By`.
   - Include a crisp `verified/HEADLINER_ENTRY.json` matching `Foundation-0/math0#200` schema (`title`, `category`, `statement`, `status`, `files`, `lean_theorems`, `branch`, `pr_title`).
4. Clone `https://github.com/Foundation-0/math0.git` shallow (`--depth 1`) into the ON-DISK staging clone path, create the branch, commit ONLY clean source + `README.md` + `verify.py` (ZERO `.olean`, ZERO `__pycache__`, ZERO temp files!), with:
   `git -c user.name="Ahraz Arifuddin" -c user.email="ahraz.arifuddin@gmail.com" commit -m "..."`
   DO NOT PUSH and DO NOT run `gh pr create`! Leave both commits staged locally on disk.
5. Write a concise `<=18`-line summary to your `-o` output file listing for each item: `PASS/FAIL`, exact staging dir path, branch name, commit SHA, PR title, `PR_BODY.md` path, Lean theorem count, axiom set, and SHA-256 of `.lean` and `.py`.
