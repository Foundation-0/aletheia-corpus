Finish packaging the independently verified zero-import Lean 4 & exact-Python matrix multiplication rank and sparsity certificate (`LPI-272C_astra`) into `Foundation-0/math0` on the existing git worktree `/tmp/math0_matmul_wt` (branch `feat/matmul-rank-sparsity-zero-import`).

## Current State of `/tmp/math0_matmul_wt`
- `.github/workflows/matmul-rank-sparsity-ci.yml` is ALREADY drafted (verify it pins Lean `4.37.1` / `4.36.0` cleanly and matches other workflows in `.github/workflows/`).
- `studies/matmul-rank-sparsity-zero-import/` may already have some copied files from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi272_opus56_math/matmul/{MatmulRankBounds.lean,verify_matmul_schemes.py}`.

## Your Exact Tasks (Fast, ~90-120s)
1. Ensure `studies/matmul-rank-sparsity-zero-import/` contains:
   - `MatmulRankBounds.lean` (exact copy from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi272_opus56_math/matmul/MatmulRankBounds.lean`)
   - `verify_matmul_schemes.py` (exact copy from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi272_opus56_math/matmul/verify_matmul_schemes.py`)
   - `README.md` (clean public technical README; NO internal IDs like `LPI-*`, `SOP-*`, `Track S*`, `CS-*`, `AUDIT-*`, no host paths like `[REDACTED_SECRET:unix_home_path]`, no em dashes `U+2014` or en dashes `U+2013`, separate list items with blank lines so paragraphs stay under 420 chars; follow `apros` direct technical voice).
2. Inspect `.github/workflows/matmul-rank-sparsity-ci.yml` against another recent zero-import workflow in `.github/workflows/` (e.g. `git ls-files .github/workflows | tail -n 5`) to ensure syntax, triggers, Lean binary setup, `#print axioms` check, and 3-mode Python R4 parity check (`-I -B`, `-I -O -B`, `-I -B -W error`) are spotless.
3. Verify locally inside `/tmp/math0_matmul_wt`:
   - `~/.elan/bin/lean studies/matmul-rank-sparsity-zero-import/MatmulRankBounds.lean` exits `0` with zero `sorry` and zero `axiom` declarations.
   - If Lean 4.36.0 is installed (`~/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean`), test on it too and confirm which Lean version CI installs.
   - Run `verify_matmul_schemes.py` under `-I -B`, `-I -O -B`, and `-I -B -W error` and verify byte-identical stdout and `rc=0`.
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes studies/matmul-rank-sparsity-zero-import/README.md` and fix until `0F/0W`!
4. Write `/tmp/math0_matmul_pr_body.md` (clear, concrete PR description: what is proved in `MatmulRankBounds.lean` (`R(2,2,2)=7`, `R(2,2,1)=4`, `20p <= 6r` over `F_2` and `Z`, certified `<3,3,3>` rank-23 shear+flip `144 -> 140 -> 139`, `22` guarded theorems: `10 []`, `12 [propext]`), exact 3-mode R4 verification counts (`576` binary flip vertices x `28^3` basis triples), honest novelty accounting (`N1` formalization and exact verification of known rank/sparsity structure, no claimed new asymptotic exponent), zero internal IDs, zero em/en dashes, zero AI attribution).
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes /tmp/math0_matmul_pr_body.md` and fix until `0F/0W`!
5. Commit cleanly on `feat/matmul-rank-sparsity-zero-import` using:
   `GIT_AUTHOR_NAME="Ahraz Arifuddin" GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com" GIT_COMMITTER_NAME="Ahraz Arifuddin" GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com" git commit -m "..."`
   DO NOT run `git push` or `gh pr create` — leave the clean local commit and `/tmp/math0_matmul_pr_body.md` ready for the coordinator to push.
6. Print a compact <=15 line summary with commit SHA, Lean RC, R4 hash, and `verify_apros_gate.py` results.
