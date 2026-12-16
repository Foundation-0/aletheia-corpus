Task: Follow up immediately on the TWO dramatic discoveries in `$HOME/Projects/expedition/scratch/erz26_conj46_proof/attack_conj46.py` (`CONJ46_ATTACK_CERT.json`):
1. **Total Positivity Discovery (`B`):** `b.TP2 = True`, `e.TP2 = True`, `d.TP2 = True`, `b.TP3 = True`, `b.TP4 = True` ALL HELD through `n <= 100`!!
2. **Newton-Basis All-n Positivity Discovery (`C`):** `regime-nonneg = 40/40` and `regime-all-n-proven = 40/40` for EVERY `k <= 40` (and `support closes = 38/40`)!!

Meanwhile we ALREADY know `ULC fails at (n=11, k=1)` with deficit `-12`, so `B_11(t)` is NOT real-rooted — meaning any proof of Open Conjecture 4.6 (`b_{n,k}^2 >= b_{n,k-1} b_{n,k+1}` for all `n >= 2, k >= 1`) MUST come from Total Positivity / Planar LGV / Automaton-TP2 / Newton-basis positivity / direct algebraic injection rather than real-rootedness!

## Primary Inputs (Read in <=450-line slices!)
- `$HOME/Projects/expedition/scratch/erz26_conj46_proof/attack_conj46.py`
- `$HOME/Projects/expedition/scratch/erz26_conj46_proof/CONJ46_ATTACK_CERT.json`

## Two-Pronged Breakthrough Attack (Exact Z/Q ONLY — ZERO floats, ZERO bare asserts!)
Build `$HOME/Projects/expedition/scratch/erz26_conj46_proof/prove_tp_and_newton.py` and write a crisp mathematical report `$HOME/Projects/expedition/scratch/erz26_conj46_proof/TP_AND_NEWTON_ANALYSIS.md`:

### Prong 1 — Prove WHY `(b_{n,k})`, `(e_{n,k})`, `(d_{n,k})` are TP (and whether TP closes Conjecture 4.6!)
1. **Exact Production Matrix / Stieltjes-Jacobi / Planar Network Factorization:**
   - First check the EXACT shifted lower-triangular arrays `M_B`, `M_E`, `M_D` (e.g. indexing rows by `n` and columns by `k` with exact diagonal shift `b_{n,k} > 0` for `k <= floor(2(n-1)/3)`, OR transposing / reversing rows/columns, OR looking at the **exact column generating functions** `C_k(x) = sum_n b_{n,k} x^n`!).
   - Recall from our exact closed form:
     - `e_{n,k} = sum_{j>=0} C(k - j, j) * C(n - k - 1 + j, k)`
     - `d_{n,k} = sum_{j>=0} C(k + 1 - j, j) * C(n - k - 2 + j, k)`
     - `b_{n,k} = sum_{j>=0} C(k + 2 - j, j) * C(n - k - 2 + j, k)`
   - **CRITICAL FACTORIZATION CHECK:** Rewrite `b_{n,k}` as a matrix product `(P * F)` where `P_{n, m} = C(n - 1 - m, ...)` or **binomial convolution with Fibonacci polynomials**! Specifically:
     - Compute the column generating function `C_k(x) = sum_{n>=2} b_{n,k} x^n` explicitly as a rational function of `x`!
     - Express the array `B_{n,k}` as a product of **known `TP_infty` matrices** (Pascal matrix, Toeplitz matrices of PF sequences, Fibonacci/Motzkin/Schröder/Riordan matrices!) OR construct an explicit **acyclic planar network (Lindström–Gessel–Viennot)** with **nonnegative edge weights** whose path-count matrix IS `(b_{n,k})` (or `(e_{n,k})`, `(d_{n,k})`)!
     - Wait: check **ALL `5x5` minors (`TP_5`)** and check the **exact production matrix** `J = M^{-1} M_shift` (for the invertible square submatrix / Riordan projection!) to see if `J` is nonnegative / tridiagonal / bidiagonally factorizable!
2. **Does `TP_2` + Automaton / Scalar Recurrence Prove Row Log-Concavity (`b_{n,k}^2 >= b_{n,k-1} b_{n,k+1}`)?**
   - Look at the exact scalar recurrence satisfied by `b_{n,k}` (derived from `(1-x) D(x,t)` or the automaton `A' = A + tC + t^2 F + t`, `C' = A`, `F' = C + F`, `B = A + tC + tF + 1`):
     - Wait: check if the **3-state automaton arrays `(A_{n,k}, C_{n,k}, F_{n,k})`** satisfy **joint `TP_2`** AND whether the **2-variable bivariate generating function / transfer matrix `T(t)`** satisfies **Wang-Yeh / Zhu / Chen-Liang-Wang log-concavity preservation**!
     - Specifically: test if `Delta_B(n,k) = b_{n,k}^2 - b_{n,k-1} b_{n,k+1}` can be written as a **nonnegative linear combination of `2x2` minors of `(b, e, d)` or `(A, C, F)`** (using exact LP / rational cone check over the `2x2` minors of rows `n-3, n-2, n-1, n`!) — IF YES, THAT IMMEDIATELY PROVES CONJECTURE 4.6 FROM `TP_2`!!

### Prong 2 — Crack the Exact Formula Behind Newton-Basis Positivity (`regime-nonneg = 40/40`!)
1. Inspect the 2 cases where `support closes = 38/40` failed (which `k` and which `n`? Simply low-`n` truncation boundary `n < 2k+2` where `b_{n,k}` is not yet a degree-`k` polynomial in `n`!).
2. For `n >= 2k + 2` (the polynomial regime where `b_{n,k} = P_k(n)` is an exact degree-`k` polynomial in `n`), write `Delta_k(n) = P_k(n)^2 - P_{k-1}(n) P_{k+1}(n)` in the **exact Newton binomial basis**:
   `Delta_k(n) = sum_{m=0}^{2k} c_{k,m} * C(n - n_0(k), m)` (find the **minimal shift `n_0(k)`** for which `c_{k,m} >= 0` for ALL `m = 0..2k`, and check if `c_{k,m}` are ALL **INTEGERS** or exact fractions with simple closed forms!).
3. **CRITICAL DOUBLE-SUM IDENTITY CHECK:**
   Since `P_k(n) = sum_{j=0}^{floor((k+2)/2)} C(k+2-j, j) C(n - k - 2 + j, k)`, expand `P_k(n)^2 - P_{k-1}(n) P_{k+1}(n)` using **exact Vandermonde / Chu-Vandermonde product-to-sum linearization**:
   `C(x + a, k) * C(x + b, k) = sum_m C(k, ...) ... C(x, m)`!
   Compute the EXACT explicit formula for `c_{k,m}` in terms of `k, m` (using exact `int`/`Fraction` for `k = 1..20`), check if EVERY `c_{k,m}` is manifestly nonnegative as a sum of products of binomials / Fibonacci numbers, AND check whether the **finite boundary strip** `ceil(3k/2) + 1 <= n < 2k + 2` ALSO satisfies an exact structural dominance inequality!
4. **Honest Law-3/Law-4 Accounting:**
   - If EITHER Prong 1 OR Prong 2 yields a **complete unconditional proof** of Conjecture 4.6 for ALL `n >= 2, k >= 1`, state every lemma verbatim and verify every single step over exact `Z/Q` with `0` failures and `3x -I` bit-exact parity!
   - If one step remains open (e.g. closed form of `c_{k,m} >= 0` or finite boundary strip `ceil(3k/2)+1 <= n < 2k+2`), pinpoint the EXACT single remaining bottleneck lemma with zero hand-waving!

5. Write a compact receipt (`<= 18` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erz26_tp_newton_receipt.txt`:
   `STATUS=PROVED_UNCONDITIONAL | TP_PROVED_LC_REDUCED | PARTIAL_SURVIVING`, `TP_MECHANISM=...`, `TP_MAX_ORDER_TESTED=...`, `LGV_OR_PROD_MATRIX=...`, `TP2_IMPLIES_LC_CONE=...`, `NEWTON_SHIFT_N0=...`, `NEWTON_NONNEG_K=...`, `BOUNDARY_STRIP_STATUS=...`, `PY_CHECKS=...`, `PY_FAILURES=0`, `PY_3X_PARITY=PASS`, `CERT_SHA256=...`, `REMAINING_BOTTLENECK=...`, `VERDICT=PASS`.
