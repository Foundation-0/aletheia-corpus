# Wave 1B: Bare-Metal C++20 Benchmark + Exact-Q Verification of Door 3 (Madhava-Nilakantha Matrix Resolvent End-Correction)

## Objective
Build a rigorous, zero-warning, bare-metal ISO C++20 benchmark (`madhava_resolvent_bench.cpp`) and paired 3-mode R4 exact-Q Python verifier (`verify_madhava_bench.py`) for Door 3 of our historical operator study: the **Madhava-Nilakantha Matrix Resolvent End-Correction** for solving `(I + A) X = Y` on symmetric PSD operators and damped curvature/Hessian systems `H_a = (H + a * h_bar * I) / (1 + a)`.

All outputs go in:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi294_doors_deep_strike/wave1b_madhava_cpp/`

First inspect lines 320-415 of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi293_historical_operator_trace/verify_unopened_historical_doors.py` and the Door 3 section of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi293_historical_operator_trace/ASTRA_UNOPENED_DOORS_STUDY.md` to confirm exact formulas and conventions.

## Mathematical Core & Honest Kill-Gate Design
Given symmetric PSD `A` (spectrum in `[0, rho]`) and target resolvent `G = (I + A)^{-1}`:
- Plain Neumann partial sum: `S_N(A) = sum_{k=0}^{N-1} (-A)^k` (diverges for `rho >= 1`!).
- Madhava-Nilakantha matrix end-correction:
  `B = (2I + A)^{-1}`, `T = A B = B A`, `C_j = 2 B * sum_{l=0}^{j-1} (-T)^l`,
  approximant `G_{N,j} = S_N(A) + (-A)^N C_j(A)`.
- Exact spectral error identity:
  `||G - G_{N,j}||_2 = rho^{N+j} / ((1 + rho) * (2 + rho)^j)`.
  Crucially, for `N = 0` (`G_{0,j} = C_j`), `||G - C_j||_2 = rho^j / ((1 + rho) * (2 + rho)^j)` converges **unconditionally** for ALL `rho > 0`, even when `rho >= 1` where plain Neumann diverges!
- **Cayley-Conditioned Negative-Shift / Near-Singular Regime (MUST TEST!):**
  Consider solving `M X = Y` where `M = I + A` is SPD with tiny `lambda_min(M) = eps << 1` and `lambda_max(M) <= 2` (so `A = M - I` has eigenvalues in `[-1 + eps, 1]`).
  Then `I + A = M` is ill-conditioned (`kappa(M) = lambda_max / eps`), whereas `2I + A = I + M` has **O(1) condition number** `(1 + lambda_max) / (1 + eps) <= 3`!
  And `T = A B = (M - I)(M + I)^{-1}` is literally the **Cayley transform** of `M`, with spectral radius `max(|(lambda - 1)/(lambda + 1)|) < 1`!
  Test BOTH dense Cholesky of `2I + A` AND **matrix-free inner-CG** (solving `(2I + A) z = r` in ~5-8 CG steps with O(1) condition number!) AND **FP32 vs FP64 numerical stability** when `eps in {1e-2, 1e-4, 1e-6}`!
- **Damped Hessian Crossover (`H_a = (H + a * h_bar * I) / (1 + a)`):**
  With `A_a = H_a - I`, plain Neumann requires `lambda_max(H_a) < 2`, i.e., `lambda_max(H) - 1 < a * (1 - h_bar)` (check exact normalization against `verify_unopened_historical_doors.py` Door 3!). Compare:
  1. Plain Neumann `S_N`
  2. Madhava-Nilakantha `G_{N,j}` (dense cached Cholesky of `2I+A`, AND inner-CG matrix-free `2I+A`)
  3. **Direct Cholesky of `I + A`** (MANDATORY HONEST BASELINE! Never hide direct Cholesky — if factoring `2I + A` costs `O(d^3/3)`, factoring `I + A` directly costs the same `O(d^3/3)`! Measure exact crossover & honestly identify when `C_j` wins vs loses!)
  4. Conjugate Gradient (CG) on `(I + A) X = Y`
  5. Chebyshev polynomial iteration on `(I + A) X = Y` using `[lambda_min, lambda_max]`.

## Required Deliverables in `wave1b_madhava_cpp/`

### 1. `madhava_resolvent_bench.cpp` (Standalone ISO C++20, Zero External Deps)
- Deterministic fixed-seed xoshiro256**/SplitMix64 generator (zero `std::random_device`, zero non-deterministic UB).
- Must compile with ZERO warnings under BOTH:
  - `g++ -std=c++20 -O3 -march=native -Wall -Wextra -Werror -pedantic madhava_resolvent_bench.cpp -o madhava_bench_opt`
  - `g++ -std=c++20 -O0 -g -fsanitize=address,undefined -Wall -Wextra -Werror -pedantic madhava_resolvent_bench.cpp -o madhava_bench_asan`
- Built-in `--self-test` mode verifying:
  - Cholesky accuracy, CG residual, Chebyshev residual, Cayley transform identity `2 B (I + T)^{-1} = (I + A)^{-1}`, and exact spectral error match `||G - G_{N,j}||_2 == rho^{N+j} / ((1 + rho) * (2 + rho)^j)` to `< 1e-12` across `rho in {0.5, 0.9, 0.99, 1.0, 1.5, 4.0}` and `N in {0, 2, 4}`, `j in {1, 2, 4, 8}`.
- Benchmark suite outputting clean structured JSON (`--json bench_results.json`) covering:
  - Suite A (Exact Spectral Rate): `d in {16, 64, 256}`, `rho in {0.5, 0.9, 0.99, 1.0, 1.5, 4.0}` — verify empirical vs theoretical error formula, FLOPs, and wall-clock `ns` (median of 5 timed runs after warmup).
  - Suite B (Batched RHS `K in {1, 16, 64}` at `d in {64, 256}`): compare Plain Neumann, Madhava-Nilakantha (`C_j` cached Cholesky AND matrix-free inner-CG), Direct Cholesky of `I+A`, CG, and Chebyshev to target relative residual `1e-6` and `1e-10`.
  - Suite C (Damped Hessian `H_a` Crossover): synthetic spiked + power-law PSD Hessians (`d = 128`, `lambda_max(H) in {1.5, 2.5, 6.0}`, damping `a in {0.0, 0.15, 0.5, 1.0}`), comparing Neumann divergence vs Madhava unconditional convergence vs CG vs Chebyshev vs Direct Cholesky.
  - Suite D (Near-Singular / FP32 Cayley Regime): `M = I + A` with `lambda_min(M) = eps in {1e-2, 1e-4, 1e-6}`, `lambda_max(M) = 1.5`: compare FP32 Direct Cholesky of `M` vs FP32 Madhava-Cayley (`2I + A = I + M` has `kappa <= 2.5`!) vs FP32 CG vs FP64 reference! Also test **incremental prefix rescue** (given an already-computed Neumann prefix `S_N`, cost of adding `j=2,4` end-correction terms vs starting over).
- Run BOTH `madhava_bench_opt --self-test` and `madhava_bench_asan --self-test` and confirm identical numeric self-test outputs (zero ASan/UBSan errors!).

### 2. `verify_madhava_bench.py` (3-Mode R4 Exact-Q Python Verifier)
- Zero bare `assert`s (use explicit `if not cond: raise RuntimeError(...)`).
- Uses `fractions.Fraction` exact rational arithmetic to verify:
  1. Exact scalar & matrix identities: `(I + A)(S_N + (-A)^N C_j) = I - (-A)^{N+j} (2I + A)^{-j} = I - (-A)^N (-T)^j` on exact rational PSD & negative-shift Cayley matrices!
  2. Exact Cayley identity `T = (M - I)(M + I)^{-1}` and `2(I + M)^{-1}(I + T)^{-1} = M^{-1}` over `Fraction`!
  3. Exact damped Hessian crossover formula `lambda_max(H) - 1 < a * (1 - h_bar)` (matching Door 3 exact numbers `3/2, 1, 15/16`).
  4. Loads `bench_results.json` from the C++20 binary and verifies every empirical spectral error matches the exact rational formula `rho^{N+j}/((1+rho)*(2+rho)^j)` within floating-point tolerance (`< 1e-10` for FP64).
  5. Built-in `--tamper-test` proving at least 5 distinct adversarial tamper checks fail loudly!
- Verify 3-mode R4 parity:
  - `python3 -I -B verify_madhava_bench.py`
  - `python3 -I -O -B verify_madhava_bench.py`
  - `python3 -I -B -W error verify_madhava_bench.py`
  Confirm bit-identical stdout SHA-256 across all 3 modes!

### 3. `WAVE1B_MADHAVA_BENCH_REPORT.md` (Honest Kill-Gate Report)
- Direct, crisp technical prose (zero internal IDs like `LPI-*`/`SOP-*`/`Track S*`, zero `/home/` paths, zero private repo mentions).
- Full numerical tables from `bench_results.json` (error rates, FLOPs, wall-clock microseconds, iterations, FP32 vs FP64 residual).
- **Explicit Honest Kill-Gate Verdict**:
  - State plainly WHERE Madhava-Nilakantha `C_j` **LOSES** (e.g., if you already have a dense matrix `I+A` in FP64 and pay `O(d^3/3)` for Cholesky, factoring `I+A` directly beats factoring `2I+A` + iterating `C_j`; and for single-RHS SPD solves with large `kappa`, CG/Chebyshev beats unaccelerated Cayley contraction `(kappa-1)/(kappa+1)` vs `(sqrt(kappa)-1)/(sqrt(kappa)+1)`!).
  - State plainly WHERE Madhava-Nilakantha `C_j` **WINS** (exact quantified regimes from your actual benchmark numbers: e.g., rescuing divergent/slow truncated Neumann prefixes `S_N` when `rho >= 1` without discarding `S_N`; unconditionally convergent rational acceleration vs plain Neumann; better-conditioned `2I+A` factorizations in low-precision FP32 near-singular regimes if confirmed by Suite D; cached/perturbed resolvent updates; or exact closed-form rational error control!). If Suite D shows FP32 Cholesky still beats FP32 Madhava-Cayley, report that honestly as a FALSIFIED/BOUNDED claim!
- Audit `WAVE1B_MADHAVA_BENCH_REPORT.md` with:
  `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_blog_writeups/audit_hygiene.py <path>`
  Confirm `ok=True`!

### 4. Receipt
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi294_doors_deep_strike/RECEIPT_WAVE1B_CPP.md` (`<=18` lines) summarizing:
- File paths + SHA-256s (`madhava_resolvent_bench.cpp`, `verify_madhava_bench.py`, `bench_results.json`, `WAVE1B_MADHAVA_BENCH_REPORT.md`)
- Compiler parity (`-O3` + `-O0 -fsanitize=address,undefined` exit codes + self-test PASS)
- 3-mode R4 SHA-256 + tamper test count
- Key benchmark numbers + honest kill-gate verdict (wins vs losses) + `audit_hygiene.py` verdict.
