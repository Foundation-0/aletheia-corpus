Resume and FINISH the pure applied-mechanics and geometric manufacturing strike already in progress in this directory (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_civ_geometry_optifab`).

Current state on disk:
- You already wrote `verify_hasm_equilibrium_geometry.py` (48 KB), where checks E1..E8 and F1..F9 already PASS, and only `F10` failed (`CHECK FAILED: F10 got 1.6166`) right when the previous 15-minute wall-clock timeout hit.
- Do NOT rewrite from scratch. Inspect `verify_hasm_equilibrium_geometry.py` around `F10` (and check A..D above it), diagnose why `F10` got `1.6166` (never weaken a mathematical invariant; derive the exact theorem or fix the arithmetic/formula bug honestly), and make the full verifier pass 100% cleanly!

Required deliverables to complete and verify in this directory:
1. `verify_hasm_equilibrium_geometry.py`: passes 100% with ZERO bare `assert`s (use explicit `if not ...: raise RuntimeError(...)`), ZERO floats in exact checks (`Fraction`/integer/`SymPy`), and **3x R4 byte-identical** stdout across:
   - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_hasm_equilibrium_geometry.py > r4_normal.out`
   - `PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B verify_hasm_equilibrium_geometry.py > r4_optimized.out`
   - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error verify_hasm_equilibrium_geometry.py > r4_warnings.out`
   Confirm `sha256sum r4_normal.out r4_optimized.out r4_warnings.out` produces identical hashes!
2. `HASM_THEOREMS_AND_DESIGN.md`: complete formal writeup of every verified theorem, exact formula, obstruction/negative control, additive-subtractive equilibrium pre-compensation equations, spherical $t$-design rotor/bearing/gyroscopic balance laws, exact scallop-height vs toolpath-length Pareto frontier, and concrete engineering design blueprints (plus an honest SOP-27 Recursive "Why?" Peel to geometric/continuum-mechanics bedrock).
3. `FINDINGS.md` (strictly <= 30 lines): concise summary of every proved theorem, exact formula, falsifier/negative control, R4 stdout SHA-256, and file list.
4. `SHA256SUMS`: generated with `sha256sum` covering `verify_hasm_equilibrium_geometry.py`, `HASM_THEOREMS_AND_DESIGN.md`, `FINDINGS.md`, and `r4_{normal,optimized,warnings}.out`, verified with `sha256sum -c SHA256SUMS` (`OK`).

Prioritize finishing cleanly well within the 20-minute budget (write deliverables incrementally so nothing is stranded). Keep `PYTHONDONTWRITEBYTECODE=1` and zero stray `__pycache__`.
