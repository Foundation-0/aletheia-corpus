# Exact Certificate & AVX-512F Verification Engine: `Foundation-0/bernoulli-euler-maclaurin-zeta-certs`

Build, verify, and publish a brand-new, self-contained **public Apache-2.0** repository:
- GitHub repo: **`Foundation-0/bernoulli-euler-maclaurin-zeta-certs`** (create publicly under `Foundation-0` with `gh repo create Foundation-0/bernoulli-euler-maclaurin-zeta-certs --public --description "Exact rational certificates and AVX-512F verification kernels for Bernoulli numbers, von Staudt-Clausen, Faulhaber sums, and Euler-Maclaurin zeta identities"`).
- Local workspace: `[REDACTED_SECRET:unix_home_path]/Projects/bernoulli-euler-maclaurin-zeta-certs`

## Core Mathematical Certificate Domains (Exact `int`/`fractions.Fraction` Oracle — ZERO Floats in Proofs!)
1. **Exact Bernoulli Numbers, Faulhaber Power Sums & Kummer Congruences:**
   - Exact independent dual-oracle computation of Bernoulli numbers $B_0, B_1, \dots, B_{60}$ (using both recursive binomial identity $\sum_{k=0}^m \binom{m+1}{k} B_k = 0$ and Akiyama–Tanigawa triangle, cross-checked to exact `Fraction` equality — including $B_{2k+1} = 0$ for all $k \ge 1$ and strict sign alternation $(-1)^{k+1} B_{2k} > 0$)!
   - Exact **von Staudt–Clausen theorem** verification for all even $2k \le 60$: $B_{2k} + \sum_{(p-1)\mid 2k,\; p\text{ prime}} \frac{1}{p} \in \mathbb{Z}$, proving exact denominator $\operatorname{den}(B_{2k}) = \prod_{(p-1)\mid 2k} p$ is ALWAYS squarefree and divisible by $6$!
   - Exact **Faulhaber power-sum formula** $\sum_{j=1}^n j^p = \frac{1}{p+1}\sum_{k=0}^p \binom{p+1}{k} B_k^+ n^{p+1-k}$ verified across $p = 0..20$ and exact **Kummer congruences** $\frac{B_m}{m} \equiv \frac{B_n}{n} \pmod p$ for regular primes and $m \equiv n \pmod{p-1}$, PLUS **exact irregular-prime witness $p = 37$ dividing the numerator of $B_{32}$** (`-7709321041217 = -37 * 208360028141`)!
2. **Exact Euler–Maclaurin Identities, Negative/Even Zeta Ratios & Divergent-Asymptotic Obstruction:**
   - Exact rational even-zeta ratios $\zeta(2k)/\pi^{2k} = (-1)^{k+1} \frac{2^{2k-1} B_{2k}}{(2k)!}$ for $k = 1..30$ and exact analytic-continuation values $\zeta(-n) = -B_{n+1}/(n+1)$ (including $\zeta(0) = -1/2$, $\zeta(-1) = -1/12$, $\zeta(-2k) = 0$, $\zeta(-3) = 1/120$).
   - Exact polynomial Euler–Maclaurin remainder identity (zero remainder when degree $d < 2m$) AND **exact divergent asymptotic series obstruction** on $f(x) = 1/x^2$ / harmonic sums: prove via exact rational remainders that beyond the optimal truncation order $m^*(N)$, adding MORE Bernoulli correction terms strictly INCREASES the error because $|B_{2m}|/(2m)! \sim 2/(2\pi)^{2m}$ grows factorially against $f^{(2m-1)}(N) \propto (2m-1)!/N^{2m}$!
3. **Exact `binary32` / `binary64` Catastrophic Cancellation Witness:**
   - Prove exact floating-point precision breakdown when evaluating $B_{2k}$ via direct alternating binomial sums vs exact `Fraction` (sign flips and total loss of all digits by $n \approx 26$ in `binary32` and $n \approx 36$ in `binary64`!).
4. **Strict C11 + ASan/UBSan + Scalar / AVX2 / AVX-512F Native Verification Engine:**
   - Implement exact modular Bernoulli / Faulhaber / von Staudt–Clausen residue & polynomial evaluation kernels in strict C11 with Scalar (`-fno-tree-vectorize`), AVX2, and AVX-512F paths.
   - Prove **0 differing bits** across Scalar, AVX2, and AVX-512F over thousands of modular prime/power-sum rows, kill `100%` of injected Python and native mutations, and benchmark 7-trial CPU-time medians (`OMP_NUM_THREADS=1`).

## Mandatory Build, Audit & Publishing Hygiene
- `Makefile` with `make check` running: exact Python certificate generator + verifier in all 3 strict modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`), `SHA256SUMS` byte-exact regeneration check, strict C11 + ASan + UBSan build & bit-exact SIMD + mutation suite, and 7-trial benchmark.
- Clean `README.md` (natural British technical prose, **0 internal IDs**, **0 host paths**, **0 model/vendor/CLI names**, `WEIGHTS=0`, Apache-2.0 `LICENSE`).
- Push clean `main` to `Foundation-0/bernoulli-euler-maclaurin-zeta-certs`, verify in a fresh anonymous `/tmp` clone (`make check` with `OMP_NUM_THREADS=1`), remove `/tmp` clone, and pass `aletheia audit-check` cleanly (`0` bare assertions, `0` warnings, `0` `__pycache__`, `0` leaks).
- Write a `<=20`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W12U_BERNOULLI_EULER_MACLAURIN_ZETA_CERTS_DEC11.md` with repo URL, remote SHA, exact theorem/counterexample counts, mutation kill counts, SIMD speedups, and `audit-check` verdict.
