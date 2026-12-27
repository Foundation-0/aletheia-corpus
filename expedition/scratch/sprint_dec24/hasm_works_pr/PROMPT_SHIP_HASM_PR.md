You are packaging and shipping a newly proved, SHA256-sealed applied-mechanics and geometric manufacturing certificate suite into our public organization repository `aska-physical/works` (`SOP-14` folder-first PR).

Source artifacts (DO NOT weaken or alter any mathematical assertion):
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_civ_geometry_optifab/`
- `verify_hasm_equilibrium_geometry.py` (54 KB, 28 exact + 23 symbolic + 5 float witnesses + 12 negative controls, 0 bare asserts, 3x R4 byte-identical `04f405173dd5b85a6c9d7d45727cdb54110f2b67ebe5b5b25f8469e7ecdb2805`)
- `HASM_THEOREMS_AND_DESIGN.md` (19 KB)
- `FINDINGS.md` (2.6 KB)
- `r4_{normal,optimized,warnings}.out`
- `SHA256SUMS`

Tasks:
1. Clone `aska-physical/works` into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/hasm_works_pr/works` (do NOT touch any existing checkout; verify `gh api repos/aska-physical/works/code-scanning/default-setup --jq .state` and do NOT add duplicate workflows). Inspect existing `certs/processes/` conventions (e.g. `wire-drawing-extrusion-die-angle/`).
2. Create a clean feature branch `feat/hasm-equilibrium-geometry-certs` and place the certificate suite under `certs/processes/hasm-equilibrium-geometry/` with:
   - `verify_hasm_equilibrium_geometry.py` (keep exact logic intact; ensure ZERO host paths `[REDACTED_SECRET:unix_home_path]`, ZERO internal IDs `SOP-*`/`Track S*`/`EXP-Q*`/`CS-*`/`KG-*`/`LPI-*`, ZERO `_vendor/` vendored copies committed — assume standard Python + `sympy` environment, and check with `PYTHONDONTWRITEBYTECODE=1` using `$HOME/.venvs/aletheia-gpu/bin/python3` or system python if `sympy` is installed; verify 3x R4 byte-identical stdout!)
   - `README.md` (written cleanly in Raz's voice per `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`: concrete, zero em-dashes, British/clear prose, exact proved equations & honest limits, zero internal IDs or hype)
   - `THEOREMS_AND_DESIGN.md` (cleaned from `HASM_THEOREMS_AND_DESIGN.md`: strip any internal IDs like `SOP-27` / host paths while preserving 100% of the mathematical proofs, tables, and honest limits; run `apros` gate!)
   - `SHA256SUMS` verified `OK` (`sha256sum -c SHA256SUMS`)
3. Run ALL strict verification gates before pushing:
   - `3x R4` (`-I -B`, `-I -O -B`, `-I -B -W error`) byte-identical stdout on `verify_hasm_equilibrium_geometry.py`
   - `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes --strict` on `README.md`, `THEOREMS_AND_DESIGN.md`, and the PR body file (`0 failures, 0 warnings`)
   - Scan all added files for zero `/home/`, zero secrets, zero `__pycache__`, zero internal IDs (`SOP-`, `LPI-`, `CS-`, `EXP-Q`, `Track S`, `AUDIT-`), zero bare `assert`s.
4. Push branch `feat/hasm-equilibrium-geometry-certs` and open a clean PR on `aska-physical/works` (include the automated footer once at the bottom of the PR body: `*Automated posting by agentic team with human oversight.*` if required by `apros` — verify `verify_apros_gate.py --dupes --strict` PASS on the live PR body read back via `gh pr view --json body --jq .body`!).
5. Write `SHIP_RECEIPT.md` (<= 25 lines) in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/hasm_works_pr/` with PR URL, commit SHA, R4 stdout SHA-256, `SHA256SUMS` status, and live `apros 0/0` receipt.

Keep `PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`, `WEIGHTS=0`.
