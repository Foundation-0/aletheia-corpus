# LOCAL41 — Frontier CSS qLDPC Break-150 (w=8) & Break-50 (w=6) Strike

You are a frontier quantum error-correction mathematician and high-performance C++17 / Lean 4.37.1 engineer.
**Workspace:** Create and work ONLY inside:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local41_qldpc_break150_w6_break50/`
with final clean release inside `deliverable/`. Do NOT touch any file outside your workspace.
**Environment rules:** `CUDA_VISIBLE_DEVICES=""` (GPU is paused), `OMP_NUM_THREADS=2`, `PYTHONDONTWRITEBYTECODE=1`.

## Mission: Shatter Our Own World-Leading CSS qLDPC Frontier
Our prior exact-certified cyclic/group-algebra CSS qLDPC codes already reached:
- `w = 8`: `[[800, 204, 20]]` (`kd^2/n = 102.00`), `[[952, 242, 20]]` (`101.68`)
- `w = 7`: `[[640, 128, 17]]` (`57.80`), `[[810, 162, 17]]` (`57.80`)
- `w = 6`: `[[792, 88, 19]]` (`40.11`, 3.34x Gross code), `[[612, 68, 18]]` (`36.00`)
- `w = 5`: `[[720, 60, 13]]` (`14.08`), `[[768, 64, 13]]` (`14.08`)

Push **STRICTLY PAST** these records using bivariate bicycle, two-block lifted product, coupled-cyclic, dihedral, dicyclic, or metacyclic group-algebra CSS complexes over `F_2[G]` (`n = 400..1400`, weights `w = 5, 6, 7, 8`):
1. **Weight 6 primary target:** **SMASH `kd^2/n >= 50` (4.17x+ Gross code!)** with exact certified distance `d >= 20` (or `>= 22`)!
2. **Weight 8 primary target:** **SMASH `kd^2/n >= 130..160+`** with exact certified distance `d >= 22..26`!
3. **Weight 5 & Weight 7 targets:** Push `w = 5` past `kd^2/n = 16+` (`d >= 14..15`) and `w = 7` past `kd^2/n = 70+` (`d >= 18..20`).

## Exact Verification & Deliverable Requirements (Zero Shortcuts)
1. **Exact distance certification (NOT heuristic / NOT just BP+OSD upper bounds!):**
   - Write a blazing-fast C++17 (`g++ -O3 -std=c++17 -Wall -Wextra -Werror`) exact minimum-weight logical search (exploiting group automorphism orbits + meet-in-the-middle / Brouwer-Zimmermann / branch-and-bound / exact coset search) that proves exact `d_X` and `d_Z` (or clearly separates exact-certified distance from verified upper-bound witnesses if any larger code exceeds exact-search runtime — NEVER claim an unproved lower bound as exact!).
   - Produce explicit minimum-weight logical witnesses for both X and Z on every code.
2. **Unitary-compatible JSON export:** Save each exact-certified code in `deliverable/data/codes/<n>-<k>-<d>.json` matching the exact schema of `unitaryfoundation/qldpc-challenge` (`H_X`, `H_Z` sparse row lists, `n, k, d, w`), ensuring zero duplicate `(n, k, d, w)` against our prior 126 codes.
3. **Independent Verification Stack:**
   - Independent Python oracle running cleanly in 3 modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`, zero bare `assert`s) checking CSS commutation `H_X H_Z^T = 0 (mod 2)`, exact `F_2` ranks / `k`, row/column weights `<= w`, exact logical witness validity, and negative tamper-rejection tests.
   - `Init`-only Lean 4.37.1 (`lean-toolchain` = `leanprover/lean4:v4.37.1`, `import Init` ONLY, zero Mathlib, zero `sorry`, zero custom axioms) certifying exact CSS orthogonality, weight bounds, dimensions, and logical witness properties; verify with `lake build --wfail` AND `lake env "$HOME/.local/bin/leanchecker" --fresh -v <Module>` (NEVER run bare `leanchecker` or `--help`/`--version`!).
4. **Hygiene & Receipt:**
   - Delete `.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html` from `deliverable/` BEFORE generating `deliverable/SHA256SUMS` (`sha256sum -c SHA256SUMS` must pass 100%).
   - Clean `deliverable/README.md` passing `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py deliverable/README.md --dupes --strict` (`0` failures, `0` warnings; zero `/home/` paths, zero internal IDs like `LOCAL41`/`LPI-`/`SOP-`, zero model/vendor/CLI names, zero em dashes).
   - Write concise receipt (<=40 lines) to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local41_qldpc_break150_w6_break50/ASTRA_LOCAL41_RECEIPT.md`.
