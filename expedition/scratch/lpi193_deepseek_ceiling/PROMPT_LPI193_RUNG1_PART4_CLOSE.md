# Rung 1 Closer: Finalize Verification, Commit, and Receipt for `vpvnp-3cnf-hc-projection-bss-wall`

**STRICT SCOPE RULE:** Do NOT read, inspect, or search any files outside `$PWD` (`scratch/pr_stage/pr_math0_vpvnp_3cnf_hc_projection`). Do NOT push to any remote or run `gh`.

Your directory `$PWD/repo/results/vpvnp-3cnf-hc-projection-bss-wall` ALREADY contains the complete Pure-`Init` Lean 4.36.0 package (`VPVNP.lean`, `VPVNP/*.lean`), `scripts/verify_vpvnp_bss.py`, `README.md`, and `.gitignore`.

Execute ONLY these exact steps and finish fast:

1. **Lean 4.36.0 Build + Kernel Replay + Axiom Audit** inside `$PWD/repo/results/vpvnp-3cnf-hc-projection-bss-wall`:
   - Run `lake build --wfail` (must exit 0 with 0 warnings; if any tiny error appears, fix it cleanly).
   - Run `lake env "$HOME/.local/bin/leanchecker" --fresh VPVNP VPVNP.Bounded3CNF VPVNP.HamiltonianProjection VPVNP.Char2Preservation VPVNP.BSSTransferWall VPVNP.BSSExponentWall` (must exit 0).
   - Verify `#print axioms` on the main exported theorems across all 5 modules (zero `sorryAx`, zero custom axioms; record exact axiom lists).
   - Scan `VPVNP.lean` and `VPVNP/*.lean` for `sorry`, `admit`, `axiom `, `native_decide`, `unsafe`, `implemented_by` (must be 0).

2. **3× R4 Exact-Python Oracle Verification** inside `$PWD/repo/results/vpvnp-3cnf-hc-projection-bss-wall`:
   - Run `scripts/verify_vpvnp_bss.py` under all three flags:
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B scripts/verify_vpvnp_bss.py`
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B scripts/verify_vpvnp_bss.py`
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error scripts/verify_vpvnp_bss.py`
   - All 3 must exit 0 with IDENTICAL stdout SHA-256! Record the exact SHA-256 and check count. (If any `assert` or `-W error` issue exists in `verify_vpvnp_bss.py`, replace bare `assert` with explicit `if not ...: raise RuntimeError(...)` and re-run.)

3. **Hygiene + Git Commit** inside `$PWD/repo`:
   - Confirm `.lake/` and `__pycache__/` are NOT tracked (`git status --ignored -s`).
   - Scan `results/vpvnp-3cnf-hc-projection-bss-wall/` (`README.md`, `VPVNP*.lean`, `scripts/*.py`) for internal IDs (`LPI-`, `SOP-`, `EXP-`, `CS-`, `Track S`, `AUDIT-`), host home paths (`/home/`), model/CLI names, or `Co-Authored-By`. If any appear in `README.md` or comments, scrub them cleanly.
   - Confirm branch is `feat/vpvnp-3cnf-hc-p-projection-and-bss-wall`.
   - Stage ONLY `results/vpvnp-3cnf-hc-projection-bss-wall/` and commit with:
     `GIT_AUTHOR_NAME="Ahraz Arifuddin" GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com" GIT_COMMITTER_NAME="Ahraz Arifuddin" GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com" git commit -m "Add Lean 4.36.0 formalization of 3-CNF to HC p-projection, char-2 preservation, and BSS 4/3 exponent wall"`
   - Confirm `git status -sb` is completely clean and `git diff --check origin/main...HEAD` exits 0.

4. **Write Receipt (`<=25` lines)** to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi193_deepseek_ceiling/RECEIPT_RUNG1_VPVNP.md`:
   - Include: commit SHA, branch, module & theorem counts, `lake build --wfail` RC, `leanchecker --fresh` RC, exact `#print axioms` summary, `3× R4` stdout SHA-256 + check summary, hygiene scan status (`RG_EXIT=1`), and exact statement of the main proved theorems (including scope honesty: constructive reduction & BSS exponent wall, NOT a claim of resolving `VP ≠ VNP`!).
