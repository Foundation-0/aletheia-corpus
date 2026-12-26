You are an independent mathematical verification and PR-staging specialist running under Codex (`gpt-6.2-sol`).
Verify and stage TWO finished Cloud Codex theorems into TWO separate clean `Foundation-0/math0` PR branches on DISK (NOT `/tmp`! Use `$HOME/Projects/expedition/scratch/pr_stage/`).

### Item 1: `cloud3_w7_discrete_geometry_packing_helly_radon` (Exact piercing of separated three-direction lattice arrangements)
- Raw files:
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/cloud3_w7_discrete_geometry_packing_helly_radon/PART1_LEAN.md`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/cloud3_w7_discrete_geometry_packing_helly_radon/PART2_PY.md`
- Output dir: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/cloud3_w7_discrete_geometry_packing_helly_radon/verified/`
- Staging clone (ON DISK, NOT `/tmp`!): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_three_direction_lattice_piercing`
- Branch: `feat/three-direction-lattice-piercing`
- Repo subdir inside `math0`: `three_direction_lattice_piercing/`

### Item 2: `cloud4_w7_algebraic_combinatorics_posets_matroids` (Arbitrary rational log-concavity thresholds under triangular dilation)
- Raw file:
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/cloud4_w7_algebraic_combinatorics_posets_matroids/PART1_LEAN.md`
  - Note: write an independent zero-shared-code exact Python (`int`/`fractions.Fraction`, 0 floats, 0 bare asserts) verifier testing exact coefficient inequalities, sharp boundaries, and negative controls across a wide grid of `(m, n, q_i, p_i)`.
- Output dir: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/cloud4_w7_algebraic_combinatorics_posets_matroids/verified/`
- Staging clone (ON DISK, NOT `/tmp`!): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_triangular_dilation_log_concavity`
- Branch: `feat/triangular-dilation-log-concavity-thresholds`
- Repo subdir inside `math0`: `triangular_dilation_log_concavity/`

### Mandatory Verification Gate (for EACH item independently)
1. Extract Lean 4.36.0 (`Init`-only) file and compile with:
   `lean -DwarningAsError=true -o <mod>.olean <mod>.lean`
   - Fix minor Lean 4.36.0 syntax/tactic friction only if needed, strictly preserving exact mathematical statements and zero `sorry`/`admit`/custom `axiom`/`native_decide`/`unsafe`/`partial`/`implemented_by`/`extern`.
   - Print axioms (`#print axioms` on main theorem(s)) in a temporary check file (NOT committed) and confirm every theorem uses ONLY subsets of `[propext, Classical.choice, Quot.sound]`.
   - Run BOTH `$HOME/.local/bin/leanchecker -v <mod>` AND `$HOME/.local/bin/leanchecker --fresh <mod>` with `LEAN_PATH` pointing at the build dir; BOTH must exit 0.
2. Run 3× R4 exact Python parity (`PYTHONDONTWRITEBYTECODE=1 python3 -I -B`, `-I -O -B`, `-I -B -W error`) — byte-identical stdout, exit 0, 0 floats, 0 bare asserts.
3. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md`, then write clean `apros` prose for `README.md` (inside the repo subdir) and `verified/PR_BODY.md`.
   - ZERO leaks: NO `[REDACTED_SECRET:unix_home_path]`, NO internal IDs (`LPI-*`, `SOP-*`, `CS-*`, `EXP-*`, `cloud*`, `neon-*`, `duo-*`, `sol*`, `astra*`), NO model/CLI/vendor names, NO `Co-Authored-By`.
   - Include `verified/HEADLINER_ENTRY.json` matching `Foundation-0/math0#200` schema.
4. Shallow-clone `https://github.com/Foundation-0/math0.git` (`--depth 1`) into each ON-DISK staging clone path, commit ONLY clean source + `README.md` + `verify.py` (ZERO `.olean`, ZERO `__pycache__`, ZERO temp files!), with:
   `git -c user.name="Ahraz Arifuddin" -c user.email="ahraz.arifuddin@gmail.com" commit -m "..."`
   DO NOT PUSH and DO NOT run `gh pr create`! Leave both commits staged locally on disk.
5. Write a concise `<=18`-line summary to your `-o` output file listing for each item: `PASS/FAIL`, exact staging dir path, branch name, commit SHA, PR title, `PR_BODY.md` path, Lean theorem count, axiom set, and SHA-256 of `.lean` and `.py`.
