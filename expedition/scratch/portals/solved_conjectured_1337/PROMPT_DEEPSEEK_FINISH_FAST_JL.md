# LPI-192 Finish, Verify & Stage Fast JL Walsh-Block Boosting (`Foundation-0/math0` PR)

You are finishing, independently verifying, and cleanly staging the Pure-`Init` Lean `4.36.0` package already drafted at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_fast_jl_walsh_boost/pkg/` (alongside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_fast_jl_walsh_boost/analysis/dissect.py`).

Work directly and efficiently so you finish well inside your turn budget:

## 1. Finish Compiling & Kernel-Verifying the Pure-`Init` Lean `4.36.0` Package
1. Inspect `scratch/pr_stage/pr_math0_fast_jl_walsh_boost/pkg/` (`FastJL.lean`, `FastJL/{WalshOrthogonal,ExponentBoost,SubmatrixWall}.lean`, `lakefile.toml`, `lean-toolchain`) and `analysis/dissect.py`.
2. Run `lake build --wfail` inside `pkg/`. If any file (e.g. `SubmatrixWall.lean` or `FastJL.lean`) has minor Lean 4.36.0 elaboration/type errors or warnings, fix them cleanly preserving all theorem statements (`0` `sorry`, `0` custom axioms, `0` `native_decide`, pure `Init` only!).
3. Once `lake clean && lake build --wfail` exits `0` with 0 warnings:
   - Run `#print axioms` on ALL declared theorems across all 4 modules (confirm standard Lean axioms ONLY, 0 `sorry`, 0 custom axioms),
   - Run `$HOME/.local/bin/leanchecker -v FastJL` and `$HOME/.local/bin/leanchecker --fresh` on every module (`FastJL`, `FastJL.WalshOrthogonal`, `FastJL.ExponentBoost`, `FastJL.SubmatrixWall`) — ALL MUST exit `0`!

## 2. Independent Exact-$\mathbb{Z}/\mathbb{Q}$ Verifier (`3× R4`)
Inspect `analysis/dissect.py` and write `pkg/scripts/verify_fast_jl_walsh.py` (ZERO floats, ZERO bare `assert`s, pure `int`/`fractions.Fraction`) verifying:
- Exact Sylvester–Walsh–Hadamard orthogonality $H_k^\top H_k = 2^k I$, signed-permutation isometry invariance, and exact $s \times s$ submatrix Frobenius / Schatten-$4$ trace moments for $N \in \{4, 8, 16, 32, 64\}$ (including extremal Hadamard sub-block witnesses!),
- Exact rational trajectory of the `VᵀDV` boosting recurrence from `results/fast-johnson-lindenstrauss/` (verifying the exact 9-step rational trajectory reaching `19683/65536 > 1/4`, plus any sharpened recurrence / optimal parameter or tightness barrier proved in `ExponentBoost.lean` and `analysis/dissect.py`!),
- Run `3× R4` (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONDONTWRITEBYTECODE=1`) confirming `RC=0`, 0 stderr, byte-identical stdout SHA-256.

## 3. Clean `Foundation-0/math0` PR Staging (DO NOT PUSH!)
1. Clone `https://github.com/Foundation-0/math0.git` (`--depth 1`) into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_fast_jl_walsh_boost/repo`.
2. Create branch `feat/fast-jl-walsh-block-boosting-and-submatrix-walls`.
3. Copy the clean Pure-`Init` Lean package + `scripts/verify_fast_jl_walsh.py` + a clean, accurate pure-math `README.md` into `studies/fast-jl-walsh-block-boosting/` (EXCLUDE `.lake/`, `.olean`, `__pycache__`, `analysis/`!).
4. Re-run `lake build --wfail` inside `repo/studies/fast-jl-walsh-block-boosting/`, delete `.lake/` immediately afterward, re-run `3× R4` on the staged script, and run strict leak scan (`rg`) confirming `RG_EXIT=1` (ZERO `/home/`, `/Users/`, `LPI-`, `SOP-`, `EXP-`, `AUDIT-`, `PREREG-`, model/CLI/vendor names, `Co-Authored-By`, `sorry`).
5. Commit cleanly with author & committer `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>` (DO NOT push or open PR!).

## 4. Write `<= 30`-line Receipt
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/solved_conjectured_1337/RECEIPT_FAST_JL_STRIKE.md` containing:
- Exact boosting recurrence formula + what sharpened (or exact proved tightness barrier!),
- Commit SHA, branch, staged path, module & theorem counts,
- `lake clean && lake build --wfail`, `#print axioms`, `leanchecker -v/--fresh` RC,
- `3× R4` check count & stdout SHA-256, `RG_EXIT=1`,
- Concrete note on porting the core finite-$N$ proposition to `1337isnot1337/solved-conjectures` Issue `#1726`.
