# Exact Certificate & AVX-512F Verification Engine: `Foundation-0/stirling-bell-poset-incidence-certs`

Build, verify, and publish a brand-new, self-contained **public Apache-2.0** repository for exact Stirling numbers, Bell/Touchard congruences, Rota incidence-algebra Möbius inversion on partition lattices $\Pi_n$, and log-concavity certificates:
- GitHub repo: **`Foundation-0/stirling-bell-poset-incidence-certs`** (create publicly under `Foundation-0` with `gh repo create Foundation-0/stirling-bell-poset-incidence-certs --public --description "Exact integer certificates and AVX-512F verification kernels for Stirling matrix inversion, Bell-Touchard prime congruences, partition-lattice Rota Mobius functions, and log-concavity"`).
- Local workspace: `[REDACTED_SECRET:unix_home_path]/Projects/stirling-bell-poset-incidence-certs`

## Core Pure Combinatorics & Order Theory Certificate Domains (Exact `int`/`fractions.Fraction` Oracle — ZERO Floats in Proofs!)
1. **Exact Stirling Matrix Inversion, Falling-Factorial Expansion & Strict Log-Concavity:**
   - Exact integer construction of signed Stirling numbers of the first kind $s(n,k)$, unsigned cycle numbers $c(n,k) = |s(n,k)|$, and Stirling numbers of the second kind $S(n,k)$ ($0 \le n \le 25$), certifying exact **Lower-Triangular Inverse Orthogonality**:
     $$\sum_{j=k}^n s(n,j) S(j,k) = \delta_{nk}, \qquad \sum_{j=k}^n S(n,j) s(j,k) = \delta_{nk}$$
   - Exact **Harper / Lieb Strict Log-Concavity Theorem**: prove $S(n,k)^2 > S(n,k-1) S(n,k+1)$ and $c(n,k)^2 > c(n,k-1) c(n,k+1)$ for all $1 \le k \le n-1$ ($n \le 25$), contrasted with explicit **Non-Log-Concave & Non-Unimodal Counterexamples** showing general positive sequences with identical row sums violate Newton's inequality!
   - Exact **Falling/Rising Factorial Basis Identities**: $x^n = \sum_{k=0}^n S(n,k) x^{\underline{k}}$ and $x^{\underline{n}} = \sum_{k=0}^n s(n,k) x^k$ verified over exact integer evaluations!
2. **Exact Bell Numbers, Touchard Prime Congruences & Rota Partition-Lattice $\Pi_n$ Möbius Inversion:**
   - Exact Bell numbers $B_n = \sum_{k=0}^n S(n,k)$ ($n \le 25$) and exact **Touchard Congruence Theorem**:
     $$B_{n + p} \equiv B_n + B_{n+1} \pmod p$$
     certified for all primes $p \in \{2, 3, 5, 7, 11, 13\}$ and $n \le 12$, PLUS explicit **Composite Modulus Counterexample** proving Touchard's congruence FAILS at composite $m = 4, 6, 9$ (e.g., $B_{1+4} = B_5 = 52 \equiv 0 \pmod 4$ vs $B_1 + B_2 = 1 + 2 = 3 \not\equiv 0 \pmod 4$!!)!
   - Exact **Rota Incidence Algebra on the Partition Lattice $\Pi_n$** ($n = 1..6$): explicitly build the poset zeta matrix $\zeta_{\Pi_n}$, compute its exact integer inverse $\mu_{\Pi_n} = \zeta_{\Pi_n}^{-1}$, verify $\zeta \mu = \mu \zeta = I$ and the exact closed-form Schützenberger–Rota Möbius value $\mu_{\Pi_n}(\hat{0}, \hat{1}) = (-1)^{n-1} (n-1)!$, and contrast with the Boolean lattice $B_n$ where $\mu_{B_n}(\hat{0}, \hat{1}) = (-1)^n$!
3. **Exact `binary64` Alternating-Sum Catastrophic Cancellation Witness at $n = 20$ & Strict C11 + ASan/UBSan + Scalar / AVX2 / AVX-512F Engine:**
   - Demonstrate exact **`binary64` precision failure in Stirling inversion $\sum_j s(20,j) S(j,1) = 0$**: intermediate terms $|s(20,j) S(j,1)| > 10^{19} \gg 2^{53}$, so IEEE `binary64` evaluates the exact zero off-diagonal identity to a huge nonzero garbage integer (`> 10^3`) while exact integer arithmetic recovers exact `0`!
   - Implement exact 64-bit modular (`mod p`) Stirling triangular matrix-multiply (`s * S == I mod p`), Touchard prime-congruence checking, and Harper log-concavity verification kernels in strict C11 with Scalar (`-fno-tree-vectorize`), AVX2, and AVX-512F paths.
   - Prove **0 differing bits** across Scalar, AVX2, and AVX-512F over thousands of modular Stirling/Bell/poset rows, kill `100%` of injected Python and native mutations, and benchmark 7-trial CPU-time medians (`OMP_NUM_THREADS=1`).

## Mandatory Build, Audit & Publishing Hygiene
- `Makefile` with `make check` running: exact Python certificate generator + verifier in all 3 strict modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`), `SHA256SUMS` byte-exact regeneration check, strict C11 + ASan + UBSan build & bit-exact SIMD + mutation suite, and 7-trial benchmark.
- Clean `README.md` (natural British technical prose, **0 internal IDs**, **0 host paths**, **0 model/vendor/CLI names**, `WEIGHTS=0`, Apache-2.0 `LICENSE`).
- Push clean `main` to `Foundation-0/stirling-bell-poset-incidence-certs`, verify in a fresh anonymous `/tmp` clone (`make check` with `OMP_NUM_THREADS=1`), remove `/tmp` clone, and pass `aletheia audit-check` cleanly (`0` bare assertions, `0` warnings, `0` `__pycache__`, `0` leaks).
- Write a `<=20`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W14E_STIRLING_BELL_POSET_INCIDENCE_CERTS_DEC12.md` with repo URL, remote SHA, exact theorem/counterexample counts, mutation kill counts, SIMD speedups, and `audit-check` verdict.
