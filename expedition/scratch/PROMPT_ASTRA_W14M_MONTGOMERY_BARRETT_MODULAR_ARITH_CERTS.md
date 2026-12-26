# Exact Certificate & AVX-512F Verification Engine: `Foundation-0/montgomery-barrett-modular-arith-certs`

Build, verify, and publish a brand-new, self-contained **public Apache-2.0** repository for exact Montgomery `REDC` and Barrett modular multiplication certificates, sharp conditional-subtraction tightness witnesses, and bit-exact SIMD modular arithmetic kernels:
- GitHub repo: **`Foundation-0/montgomery-barrett-modular-arith-certs`** (create publicly under `Foundation-0` with `gh repo create Foundation-0/montgomery-barrett-modular-arith-certs --public --description "Exact integer certificates and AVX-512F verification kernels for Montgomery REDC, Barrett modular reduction two-subtraction sharpness, even-modulus obstructions, and NTT-prime arithmetic"`).
- Local workspace: `[REDACTED_SECRET:unix_home_path]/Projects/montgomery-barrett-modular-arith-certs`

## Core Pure Computational Number Theory Certificate Domains (Exact `int`/`fractions.Fraction` Oracle — ZERO Floats in Proofs!)
1. **Exact Montgomery `REDC` Reduction Theorem, Single-Subtraction Bound & Even-Modulus Obstruction:**
   - For odd modulus $N$ with $1 < N < R = 2^k$ ($\gcd(N, R) = 1$) and precomputed $N' \equiv -N^{-1} \pmod R$:
     - For ANY $0 \le T < R N$, define $m = (T \bmod R) N' \bmod R$ and $t = (T + m N) / R$: prove exact **Integer Divisibility** ($R \mid (T + m N)$ ALWAYS), exact **Modular Congruence** ($t \equiv T R^{-1} \pmod N$), and exact **Strict $< 2N$ Range Bound** ($0 \le t < 2 N$, so AT MOST ONE conditional subtraction `t -= N` yields the exact canonical residue in $[0, N)$!)!
     - Certify across canonical cryptographic & NTT primes (`q = 3329` ML-KEM/Kyber, `q = 8380417` ML-DSA/Dilithium, `q = 998244353` NTT, `q = 2^31 - 1` Mersenne, `q = 2^61 - 1`!), plus exact **Montgomery Domain Homomorphism** $\operatorname{REDC}(\tilde{a}\tilde{b}) = \widetilde{ab}$ where $\tilde{x} = x R \bmod N$!
     - Exact **Even-Modulus & Over-Range Obstructions**: prove why even $N$ has NO inverse mod $2^k$ (destroying `REDC`), AND construct an explicit over-range witness $T = R N$ where $t \ge 2 N$ breaks single-subtraction reduction!
2. **Exact Barrett Modular Reduction & Sharp Two-Subtraction Tightness Witness:**
   - For ANY modulus $N \ge 2$ (even or odd!) with radix $B = 2^w$, $k$-limb representation $B^{k-1} \le N < B^k$, precomputed $\mu = \lfloor B^{2k} / N \rfloor$, and any $0 \le x < B^{2k}$:
     - With $q = \lfloor x \mu / B^{2k} \rfloor$ and $r = x - q N$, prove exact **Sharp Barrett Range Bound** $0 \le r < 3 N$ (at most TWO conditional subtractions yield canonical $x \bmod N$)!
     - Exact **Single-Subtraction Insufficiency Witness (Sharpness of `3N`)**: explicitly construct concrete $(N, B, k, x)$ where $r = x - q N \ge 2 N$ STRICTLY (`2N <= r < 3N`), proving that naive implementations doing only ONE `if (r >= N) r -= N` silently return an UNREDUCED corrupt result $\ge N$!!
   - Exact **Binary64 Floating-Point Modular-Multiply Silent Corruption Witness**: exhibit concrete 32-bit NTT primes (`q = 998244353`) and operands $a, b < q$ where $a \cdot b > 2^{53}$ so `binary64` `(double)a * b - floor(...) * q` returns a WRONG residue off by $\pm 1..16$, while exact integer Montgomery/Barrett returns the exact residue!
3. **Exact Strict C11 + ASan/UBSan + Scalar / AVX2 / AVX-512F Engine:**
   - Implement exact 32-bit-modulus (`uint64_t` widening) Montgomery `REDC` batch multiply and Barrett batch modular reduction kernels (across `3329`, `8380417`, `998244353`, `2147483647`) in strict C11 with Scalar (`-fno-tree-vectorize`), AVX2, and AVX-512F paths.
   - Prove **0 differing bits** across Scalar, AVX2, and AVX-512F against the exact Python integer oracle over thousands of modular products (including worst-case boundary pairs `(N-1, N-1)` and exact 2-subtraction Barrett triggers!), kill `100%` of injected Python and native mutations, and benchmark 7-trial CPU-time medians (`OMP_NUM_THREADS=1`).

## Mandatory Build, Audit & Publishing Hygiene
- `Makefile` with `make check` running: exact Python certificate generator + verifier in all 3 strict modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`), `SHA256SUMS` byte-exact regeneration check, strict C11 + ASan + UBSan build & bit-exact SIMD + mutation suite, and 7-trial benchmark.
- Clean `README.md` (natural British technical prose, **0 internal IDs**, **0 host paths**, **0 model/vendor/CLI names**, `WEIGHTS=0`, Apache-2.0 `LICENSE`).
- Push clean `main` to `Foundation-0/montgomery-barrett-modular-arith-certs`, verify in a fresh anonymous `/tmp` clone (`make check` with `OMP_NUM_THREADS=1`), remove `/tmp` clone, and pass `aletheia audit-check` cleanly (`0` bare assertions, `0` warnings, `0` `__pycache__`, `0` leaks).
- Write a `<=20`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W14M_MONTGOMERY_BARRETT_MODULAR_ARITH_CERTS_DEC12.md` with repo URL, remote SHA, exact theorem/counterexample counts, mutation kill counts, SIMD speedups, and `audit-check` verdict.
