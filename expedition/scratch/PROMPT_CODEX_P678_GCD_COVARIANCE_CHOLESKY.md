Exact-$\mathbb{Z}/\mathbb{Q}$ + Pure-`Init` Lean v4.36.0 Discovery Strike: **`P678` (`alexodas/TruncatedSieveFlux`) Jordan-Totient $L D L^\top$ Cholesky Factorization of the GCD Covariance Kernel $K_{ij} = \frac{\gcd(i,j)^2 - 1}{12 i j}$, Exact Determinant, Exact Möbius Inverse, and Divisor-Atom Quadratic Lower Bounds**.

Output directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p678_gcd_covariance_cholesky/`.

CONTEXT TO INSPECT FIRST (keep reads short <=60L):
1. Check `P678` entry in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md` (`rg -n -C 5 "P678"`).

SCIENTIFIC OBJECTIVE (EXACT $\mathbb{Z}/\mathbb{Q}$ ARITHMETIC ONLY — `int` and `fractions.Fraction`, ZERO floats, ZERO bare `assert`s):
1. **Exact Jordan-Totient $L D L^\top$ Factorization of $G_{ij} = \gcd(i,j)^2 - 1$ and $K_{ij} = \frac{\gcd(i,j)^2 - 1}{12 i j}$:**
   - Define Jordan's second totient $J_2(d) = \sum_{e \mid d} \mu(d/e)\, e^2$ (exact `int`; verify $J_2(1) = 1$ and $J_2(d) = d^2 \prod_{p \mid d}(1 - 1/p^2) \ge 3$ for all $d \ge 2$).
   - Verify the exact divisor-sum identity $\gcd(i,j)^2 = \sum_{d \mid i,\, d \mid j} J_2(d)$, so subtracting $1 = J_2(1)$ deletes the $d=1$ rank-1 mode cleanly:
     $$\gcd(i,j)^2 - 1 = \sum_{\substack{d \ge 2 \\ d \mid i,\ d \mid j}} J_2(d) \quad \Longleftrightarrow \quad G_{[2..N]} = L D L^\top, \qquad K_{[2..N]} = \frac{1}{12} S^{-1} L D L^\top S^{-1}$$
     where $L_{i,d} = \mathbf{1}_{d \mid i}$ (unit lower-triangular for $2 \le i, d \le N$!), $D = \mathrm{diag}(J_2(2), \dots, J_2(N))$, and $S = \mathrm{diag}(2, \dots, N)$.
2. **Exact Closed-Form Determinant, Exact Inverse $K_{[2..N]}^{-1}$, and Exact Quadratic Form:**
   - Verify independently (exact `Fraction` Bareiss/Gauss-Jordan vs closed formula, ZERO shared code) for $N = 2, 3, \dots, 20$:
     - Exact determinant: $\det(G_{[2..N]}) = \prod_{d=2}^N J_2(d)$ and $\det(K_{[2..N]}) = \frac{1}{12^{N-1} (N!)^2} \prod_{d=2}^N J_2(d) > 0$!
     - Exact nullspace on $\{1, \dots, N\}$: row/col $i=1$ is identically $0$, so $\mathrm{rank}(K_{[1..N]}) = N - 1$ and $K_{[2..N]}$ is strictly positive definite!
     - **Exact Möbius Inverse $L^{-1}_{d,i} = \mu(d/i)\,\mathbf{1}_{i \mid d}$** — wait: CAREFULLY CHECK whether $L_{i,d} = \mathbf{1}_{d \mid i}$ restricted to $\{2, \dots, N\}$ STILL has inverse $(L^{-1})_{d,i} = \mu(d/i)\,\mathbf{1}_{i \mid d}$ (YES! Because $i \ge 2$ and $i \mid d$ only sums over divisors $e$ with $i \mid e \mid d$, which are ALL $\ge i \ge 2$! The missing $e=1$ index NEVER enters the interval $[i, d]$!). Verify $L L^{-1} = I_{N-1}$ AND $K_{[2..N]}^{-1} = 12\, S (L^{-1})^\top D^{-1} L^{-1} S$ entrywise for $N = 2..18$!
     - Check exact formula for $(K_{[2..N]}^{-1})_{a,b} = 12 a b \sum_{\substack{m \le N \\ a \mid m,\ b \mid m}} \frac{\mu(m/a)\mu(m/b)}{J_2(m)}$ — and check whether it matches the exact inverse of the full $\{1..N\}$ matrix vs truncated $\{2..N\}$!
   - **Exact Divisor-Atom Quadratic Lower Bounds & Truncated Sieve Flux (`P678` Connection):**
     - For ANY rational vector $x = (x_2, \dots, x_N)$, verify the exact sum-of-squares identity
       $$x^\top K_{[2..N]} x = \frac{1}{12} \sum_{d=2}^N J_2(d) \left(\sum_{\substack{2 \le i \le N \\ d \mid i}} \frac{x_i}{i}\right)^2 \ge 0$$
       and derive the sharp **exact Schur-complement / single-coordinate variance lower bound**: for any unit vector $e_r$ (or sieve weight vector $x$ with $x_r = 1$ and arbitrary $x_j$ for $j \neq r$), $\min_{x_r = 1} x^\top K_{[2..N]} x = \frac{1}{(K_{[2..N]}^{-1})_{r,r}} = \frac{1}{12 r^2 \sum_{k=1}^{\lfloor N/r \rfloor} \frac{\mu(k)^2}{J_2(k r)}}$!!
     - **Check this exact formula!** For $r$ prime (or arbitrary $r \ge 2$), the **exact minimum variance / Schur complement** after conditioning on all other frequencies $j \neq r$ has an explicit closed-form reciprocal sum over squarefree multiples $k r \le N$ weighted by $1 / J_2(k r)$! And test what happens as $N \to \infty$ (monotone decreasing in $N$, bounded strictly below by $\frac{1}{12 r^2 \sum_{k \ge 1} \mu(k)^2 / J_2(k r)} > 0$ — proving **uniformly bounded-away-from-zero spectral/Schur floor** for every fixed frequency $r \ge 2$!).
   - **Honest Scope Check / Neighbor Falsifier (`U-1..U-5`):**
     - Test the **general $s$-th power kernel** $G^{(s)}_{ij} = \gcd(i,j)^s - 1$ for $s \in \{1, 2, 3\}$ (using Jordan totients $J_s(d)$: $J_1 = \varphi$, $J_2$, $J_3$): all three satisfy $G^{(s)}_{[2..N]} = L D^{(s)} L^\top$ with the SAME unit lower-triangular $L$ and SAME Möbius inverse $L^{-1}$!
     - Test a **negative/signed perturbation** $G_{ij} = \gcd(i,j)^2 - c$ for $c > 1$ (e.g., $c = 2$ or $c = 4$): verify exact threshold $c_*$ (via Schur complement / determinant sign!) where positive-definiteness BREAKS (honest sharpness wall: $c = 1 = J_2(1)$ is the exact rank-1 atom threshold; for $c > 1$, subtracting $(c-1)\mathbf{1}\mathbf{1}^\top$ eventually drives an eigenvalue negative!). Find the exact rational critical threshold $c_*(N) = 1 + \frac{1}{\mathbf{1}^\top G_{[2..N]}^{-1} \mathbf{1}}$ for $N = 2..12$!
3. **Pure-`Init` Lean v4.36.0 Formalization (`GcdCovarianceCholesky.lean`):**
   - Inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p678_gcd_covariance_cholesky/lean/` (`lean-toolchain` = `leanprover/lean4:v4.36.0`, `lakefile.toml`, pure `Init`, ZERO Mathlib, ZERO `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`partial`), prove **14–18 self-contained theorems** (`#print axioms []` for ALL theorems):
     - Generic abstract $L D L^\top$ sum-of-squares PSD theorem & strict positivity when $D_d > 0$ and $L$ is unit lower-triangular,
     - Exact Möbius-divisor inversion identity on $\{2, \dots, N\}$ (`L * L_inv = I` proved for concrete $N$ and/or general finite divisor posets),
     - Exact Jordan-totient $J_2(d)$ decomposition of $\gcd(i,j)^2 - 1 = \sum_{d \ge 2, d|i, d|j} J_2(d)$ (exact concrete matrix equality + generic sum-of-squares nonnegativity),
     - Exact closed-form Smith–Jordan determinant identity $\det(G_{[2..N]}) = \prod_{d=2}^N J_2(d)$ and exact scaled kernel determinant for $N = 2, 3, 4, 5, 6$,
     - Exact Schur-complement single-coordinate lower bound $(x^\top K x) \cdot (K^{-1})_{r,r} \ge x_r^2$ (exact Cauchy–Schwarz in denominator-cleared integer/rational form!),
     - Exact sharpness counterexample for $c > c_*(N)$ proving $G^{(c)}$ acquires a strictly negative quadratic form $v^\top G^{(c)} v < 0$!
   - Build & verify under `flock /tmp/lean_build.lock`: `lake build` (RC=0) + `lake env "$HOME/.local/bin/leanchecker" --fresh GcdCovarianceCholesky` (RC=0) + `#print axioms []` for ALL theorems.
4. **Python Verifier & Hygiene:**
   - Write `verify_p678_gcd_cholesky.py` (exact `int`/`Fraction`, 0 floats, 0 bare `assert`s), emitting `P678_GCD_CHOLESKY_CERT.json`.
   - Run `3× -I` (`-I -B`, `-I -O -B`, `-I -B -W error`), confirming identical SHA-256 and `all_checks_passed: true`.
   - Run `$HOME/.local/bin/aletheia audit-check --safety-scan` on `verify_p678_gcd_cholesky.py`, `lean/GcdCovarianceCholesky.lean`, and `FINDINGS.md` (all MUST PASS).
   - Write compact `FINDINGS.md` (`<=30` lines) + concise `<=10`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p678_gcd_cholesky_receipt.txt`.
