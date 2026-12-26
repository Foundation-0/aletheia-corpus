# LPI-192 Frontier Orthogonal Strike (`SOP-28`): Fast Johnson–Lindenstrauss Walsh-Block `VᵀDV` Boosting — Layer Peel, Constant Sharpening & Pure-`Init` Lean `4.36.0` Formalization

You are executing a frontier mathematical analysis, constant-sharpening investigation, and Pure-`Init` Lean `4.36.0` formalization from `[REDACTED_SECRET:unix_home_path]/Projects/expedition`.

## Context & Portal Source
Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/solved_conjectured_1337/repo/results/fast-johnson-lindenstrauss/` (read the full written proof and any accompanying scripts/notes — DO NOT run `lake build` inside `solved-conjectures`!).
Key facts discovered in audit:
- Written proof ONLY — NO Lean formalization exists anywhere (tracks `1337isnot1337/solved-conjectures` Issue `#1726`).
- Uses Walsh–Hadamard blocks of increasing size + permutations/signs, proving an $s \times s$ submatrix operator norm bound $\le C (s/N)^{1/128}$, then boosting the exponent to `19683/65536 > 1/4` via **nine `VᵀDV` iterations**.

## Objectives
### 1. Exact Mathematical Dissection & SOP-27 Layer Peel
1. Extract the **exact** algebraic boosting recurrence behind the 9 `VᵀDV` iterations (`1/128 → 19683/65536 > 1/4` — trace every exact rational exponent, step factor, and why the proof stops at 9 iterations!).
2. **Constant / Iteration Sharpening Test:**
   - Can the boosting recurrence exponent OR iteration count (`9` layers of `VᵀDV`) OR threshold (`19683/65536`) be **strictly sharpened** by exact algebraic optimization (e.g., optimal split parameter, exact Schatten-$p$ / trace-moment inequality, or sharper base Walsh–Hadamard submatrix spectral norm bound)?
   - Test every candidate sharpening with **exact integer/rational arithmetic** (`fractions.Fraction` / `int`, ZERO floats!) and report honestly BOTH what sharpens and what hits a provable barrier (with minimal counterexample / exact wall)!
3. Check the exact finite-$N$ operator intersection with Walsh–Hadamard orthogonality (`H_n^T H_n = 2^n I`, exact row/column norm conservation, submatrix Frobenius / trace-moment inequalities, and exact cancellation/quotient boundary!).

### 2. Pure-`Init` Lean `4.36.0` Formalization (`scratch/pr_stage/pr_math0_fast_jl_walsh_boost/pkg/`)
Create a standalone **Pure-`Init` Lean `4.36.0`** package (`packages = []`, `warningAsError = true`, `0` `sorry`, `0` custom axioms, `0` `native_decide`) under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_fast_jl_walsh_boost/pkg/` with modules:
- `FastJL/WalshOrthogonal.lean`: exact recursive construction of Sylvester–Walsh–Hadamard matrices $H_k$ over $\mathbb{Z}$ (or $\mathbb{Q}$), exact orthogonality $H_k^\top H_k = 2^k I$, exact signed-permutation isometry invariance (`D^T D = I`, `P^T P = I`), exact Parseval / Frobenius energy conservation of $V^\top D V$ blocks, and exact submatrix trace/Frobenius bounds!
- `FastJL/ExponentBoost.lean`: exact rational formalization of the `VᵀDV` exponent-boosting recurrence from the written proof (proving the exact 9-step rational trajectory reaching `19683/65536 > 1/4`, exact monotonicity, exact fixed point, AND any strictly sharper recurrence / iteration-count theorem discovered in Objective 1 — or proving the exact tightness barrier of the base recurrence!).
- `FastJL/SubmatrixWall.lean`: exact finite-$N$ submatrix operator-norm / trace-power certificates (e.g., explicit $s \times s$ Walsh submatrix extremal witnesses — such as Hadamard sub-blocks achieving exact $\sqrt{s}$ vs flat-spectrum cancellation — certifying sharp finite-$N$ lower and upper walls!).
- Root `FastJL.lean` importing all 3 modules.
Verify inside `pkg/`:
- `lake clean && lake build --wfail` (`RC=0`, 0 warnings),
- `#print axioms` on ALL declared theorems (standard Lean axioms only, `0` `sorry`, `0` custom axioms),
- `$HOME/.local/bin/leanchecker -v FastJL` and `leanchecker --fresh` on all root modules (`RC=0`).

### 3. Independent Exact-$\mathbb{Z}/\mathbb{Q}$ Verifier (`3× R4`)
Write `pkg/scripts/verify_fast_jl_walsh.py` (ZERO floats, ZERO bare `assert`s, exact `int`/`fractions.Fraction`) verifying:
- Exact Sylvester–Walsh–Hadamard orthogonality and exact $s \times s$ submatrix Frobenius / Schatten-$4$ trace moments for $N \in \{4, 8, 16, 32, 64\}$,
- Exact rational trajectory of the `VᵀDV` boosting recurrence (both baseline 9-step → `19683/65536` and any sharpened recurrence / optimal parameter),
- Run `3× R4` (`-I -B`, `-I -O -B`, `-I -B -W error`) confirming `RC=0`, 0 stderr, byte-identical stdout SHA-256.

### 4. Stage Clean `Foundation-0/math0` PR Commit (DO NOT PUSH)
1. Clone `https://github.com/Foundation-0/math0.git` (`--depth 1`) into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_fast_jl_walsh_boost/repo`.
2. Branch: `feat/fast-jl-walsh-block-boosting-and-submatrix-walls`.
3. Copy clean Pure-`Init` Lean package + `scripts/verify_fast_jl_walsh.py` + clean pure-math `README.md` into `studies/fast-jl-walsh-block-boosting/` (EXCLUDE `.lake/`, `.olean`, `__pycache__`!).
4. Re-verify `lake build --wfail` inside the study dir, remove `.lake/` afterward, re-run `3× R4` on the staged script, verify `rg` returns 0 leaks (NO `/home/`, NO internal IDs `LPI-*`/`SOP-*`/`EXP-*`/`AUDIT-*`, NO model/CLI/vendor names, NO `Co-Authored-By`).
5. Commit cleanly with author & committer `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>` (DO NOT push or open PR).

### 5. Write `<= 30`-line Receipt
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/solved_conjectured_1337/RECEIPT_FAST_JL_STRIKE.md` with:
- Exact boosting recurrence formula & whether we sharpened the `9`-layer / `19683/65536` / `1/128` parameters (or exact proved tightness barrier!),
- Commit SHA, branch, staged path, module & theorem counts, `lake build --wfail` + `leanchecker -v/--fresh` RC,
- `3× R4` check count & stdout SHA-256,
- Concrete note on how `FastJL` ports directly to a zero-sorry PR for `1337isnot1337/solved-conjectures` Issue `#1726`.
