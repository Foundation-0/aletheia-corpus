# Exact Certificate & AVX-512F Verification Engine: `Foundation-0/analytic-number-theory-chebyshev-mertens-certs`

Build, verify, and publish a brand-new, self-contained **public Apache-2.0** repository for pure analytic number theory:
- GitHub repo: **`Foundation-0/analytic-number-theory-chebyshev-mertens-certs`** (create publicly under `Foundation-0` with `gh repo create Foundation-0/analytic-number-theory-chebyshev-mertens-certs --public --description "Exact integer and rational certificates with AVX-512F verification kernels for Legendre p-adic valuations, Erdos central-binomial Chebyshev bounds, Bertrand's postulate, and Mangoldt inversion"`).
- Local workspace: `[REDACTED_SECRET:unix_home_path]/Projects/analytic-number-theory-chebyshev-mertens-certs`

## Core Pure Number Theory Certificate Domains (Exact `int`/`fractions.Fraction` Oracle — ZERO Floats in Proofs!)
1. **Exact Legendre $p$-adic Valuation, Central Binomial $\binom{2n}{n}$ Bounds & Erdős Elementary Proof of Bertrand's Postulate:**
   - Exact Legendre formula $v_p(n!) = \sum_{k \ge 1} \lfloor n / p^k \rfloor = \frac{n - s_p(n)}{p - 1}$ and exact Kummer carry-counting theorem $v_p(\binom{2n}{n}) = \text{number of base-}p\text{ carries when adding } n + n$ verified across exact prime/integer grids!
   - Exact Erdős elementary inequalities with ZERO calculus:
     - $4^n / (2n + 1) \le \binom{2n}{n} < 4^n$ for all $n \ge 1$;
     - Every prime $p$ with $n < p \le 2n$ divides $\binom{2n}{n}$ with exact exponent $1$, while every prime $p$ with $\frac{2}{3} n < p \le n$ has **EXACT exponent $0$** (`v_p(C(2n,n)) = 0` — Erdős's famous prime-free middle gap!!);
     - Exact upper bound on primorial $\prod_{p \le x} p < 4^x$ via inductive $\binom{2m+1}{m} < 4^m$, yielding exact integer Chebyshev prime-counting envelopes $c_1 n < \pi(n) \ln n < c_2 n$ (cleared via integer powers $e^{c_1}$ / $2$-powers!) AND exact **Bertrand's Postulate verification** (at least one prime in $(n, 2n]$ for every $n$, plus exact **Ramanujan prime** counts $R_k$ where $\pi(x) - \pi(x/2) \ge k$!).
2. **Exact von Mangoldt–Möbius Identities, Mertens Sum Obstructions & Prime-Gap Records:**
   - Exact discrete multiplicative convolution identities $\sum_{d \mid n} \Lambda_{\mathrm{int}}(d) = \text{exact }\log\text{ factorization weight}$ (represented in exact integer prime-exponent tuples / exact rational product $\prod_{d \mid n} \exp(\Lambda(d)) = n$ with ZERO floats!!): $\prod_{d \mid n} L(d) = n$ where $L(p^k) = p$ and $L(m) = 1$ otherwise!
   - Exact **Mertens Reciprocal-Prime Partial-Sum Growth** $H_P(N) = \sum_{p \le N} 1/p \in \mathbb{Q}$ and exact Euler product partial comparison $\prod_{p \le N} (1 - 1/p)^{-1} > \sum_{m=1}^N 1/m$, proving divergence of $\sum 1/p$ purely rationally!
   - Exact **Naive Mertens Conjecture Falsification Witness & Chebyshev Bias Sign-Change Structure**: exact rational computation of Mertens function $M(x) = \sum_{n \le x} \mu(n)$ and Liouville summatory function $L(x) = \sum_{n \le x} \lambda(n)$, including exact **Pólya Conjecture Counterexample Witness** / Chebyshev race mod 4 (`3 mod 4` vs `1 mod 4` lead flips at `x = 26,861`, exact first reversal where `pi(x; 4, 1) > pi(x; 4, 3)`!!).
3. **Exact `binary32` Harmonic Prime-Sum Stagnation Witness & Strict C11 + ASan/UBSan + Scalar / AVX2 / AVX-512F Engine:**
   - Demonstrate exact `binary32` stagnation of $\sum_{p \le N} 1/p$ once $p$ exceeds $2^{24}$ / large partial sums vs exact rational accumulation.
   - Implement exact integer Legendre $v_p$, Kummer carry-count, prime-power Mangoldt factor $\prod_{d \mid n} L(d) = n$, and mod-4 Chebyshev prime-race tally verification kernels in strict C11 with Scalar (`-fno-tree-vectorize`), AVX2, and AVX-512F paths.
   - Prove **0 differing bits** across Scalar, AVX2, and AVX-512F over tens of thousands of integers, kill `100%` of injected Python and native mutations, and benchmark 7-trial CPU-time medians (`OMP_NUM_THREADS=1`).

## Mandatory Build, Audit & Publishing Hygiene
- `Makefile` with `make check` running: exact Python certificate generator + verifier in all 3 strict modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`), `SHA256SUMS` byte-exact regeneration check, strict C11 + ASan + UBSan build & bit-exact SIMD + mutation suite, and 7-trial benchmark.
- Clean `README.md` (natural British technical prose, **0 internal IDs**, **0 host paths**, **0 model/vendor/CLI names**, `WEIGHTS=0`, Apache-2.0 `LICENSE`).
- Push clean `main` to `Foundation-0/analytic-number-theory-chebyshev-mertens-certs`, verify in a fresh anonymous `/tmp` clone (`make check` with `OMP_NUM_THREADS=1`), remove `/tmp` clone, and pass `aletheia audit-check` cleanly (`0` bare assertions, `0` warnings, `0` `__pycache__`, `0` leaks).
- Write a `<=20`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W13I_ANALYTIC_NUMBER_THEORY_CHEBYSHEV_MERTENS_CERTS_DEC11.md` with repo URL, remote SHA, exact theorem/counterexample counts, mutation kill counts, SIMD speedups, and `audit-check` verdict.
