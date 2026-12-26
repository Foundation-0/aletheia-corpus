# Brand-New Public Repository Task: `Foundation-0/number-theoretic-sieve-certs`

You are creating a brand-new, self-contained, production-grade public repository at:
`[REDACTED_SECRET:unix_home_path]/Projects/astra-w7f-number-theoretic-sieve-certs`
(target GitHub repo: `Foundation-0/number-theoretic-sieve-certs`, license: **Apache-2.0**).

## Scientific & Engineering Objective
Build an exact-integer/rational (`int`, `fractions.Fraction`) + native C11/SIMD certified verification and kernel suite for **Analytic/Elementary Number Theory, Dirichlet Convolution & Möbius Inversion, Pratt & Pocklington Primality Certificates, and Carmichael/Pseudoprime Obstructions**:

1. **Exact-$\mathbb{Z}/\mathbb{Q}$ Dirichlet Convolution, Möbius Inversion & Cyclotomic Polynomial Certificates:**
   - Certify exact Dirichlet ring identities over $\mathbb{Z}$ across divisor lattices up to $N = 10{,}000$:
     - $\mu * 1 = \varepsilon$, $\varphi * 1 = \mathrm{id}$, $\mu * \mathrm{id} = \varphi$, $\sigma_0 * \mu = 1$, $\sigma_1 * \mu = \mathrm{id}$, and multiplicativity on coprime pairs.
     - Exact integer **von Mangoldt** factorization identity $\prod_{d \mid n} \exp_{\mathbb{Z}}(\Lambda(d)) = n$ (expressed purely over $\mathbb{Z}$ via prime-power base factors $\prod_{d\mid n} \operatorname{rad\_pp}(d) = n$!) and exact **Cyclotomic Polynomial** identity $x^n - 1 = \prod_{d \mid n} \Phi_d(x)$ with exact Möbius-inverted integer coefficients (including the first non-$\{-1,0,1\}$ coefficient at $\Phi_{105}(x)$, coefficient $-2$ at $x^7$!).
2. **Exact Pratt & Pocklington–Lehmer Primality Certificates:**
   - Certify recursive **Pratt Primality Witness Trees** ($g^{p-1} \equiv 1 \pmod p$ and $g^{(p-1)/q} \not\equiv 1 \pmod p$ for every prime $q \mid (p-1)$, with recursive Pratt sub-certificates for every $q$) across multi-word 64-bit and 128-bit primes!
   - Certify **Pocklington–Lehmer Partial-Factorization Certificates** ($p - 1 = F \cdot R$ with $F > \sqrt{p}$ via exact integer inequality $F^2 > p$, $\gcd(a^{(p-1)/q} - 1, p) = 1$) alongside an explicit **Insufficient-$F$ Obstruction** where $F \le \sqrt{p}$ fails to rule out composite factors!
3. **Exact Carmichael, Strong Pseudoprime & Floating-Point Overflow Obstructions:**
   - Certify explicit **Carmichael Numbers** ($561, 1105, 1729, 2465, 2821, 6601, 8911$) passing Fermat's test for EVERY coprime base via Korselt's exact square-free / $(p-1)\mid(n-1)$ criterion yet failing strong-pseudoprime / witness checks!
   - Certify explicit **Strong Pseudoprime Obstructions**: $2047 = 23 \times 89$ (base-2 strong pseudoprime), $1{,}373{,}653$ (bases $\{2,3\}$), $25{,}326{,}001$ (bases $\{2,3,5\}$), and $3{,}215{,}031{,}751$ (bases $\{2,3,5,7\}$, rejected by base $11$!), contrasted against deterministic 64-bit Jaeschke/Sinclair 7-base & 12-base Miller–Rabin certification.
   - Certify explicit **`binary64` Modular Multiplication Precision-Loss Obstruction**: `(a * b) % m` computed in IEEE `binary64` loses low bits above $2^{26.5}$, misclassifying known composites as prime or rejecting genuine Pratt witnesses!
4. **Bit-Exact C11/SIMD Segmented Prime/Möbius/Totient Sieve & 64-bit `__uint128_t` Miller–Rabin Kernel (`Scalar` == `AVX2` == `AVX-512F`):**
   - Implement a pure C11 SIMD-dispatched (`scalar`, `AVX2`, `AVX-512F`) exact bitset prime sieve + Möbius/totient table verifier & deterministic 64-bit modular-exponentiation Miller–Rabin batch kernel.
   - Verify **0-bit exact agreement** across every supported ISA path and the independent Python `int` oracle across prime-counting $\pi(N)$, Mertens function $M(N) = \sum_{k \le N} \mu(k)$, and totient summatory $\Phi(N) = \sum_{k \le N} \varphi(k)$, with throughput/speedup benchmarks.

## Strict Quality, Verification & Hygiene Requirements
- **Zero-shared-code exact verification:** Independent Python oracle (`int`, `fractions.Fraction`, `math.isqrt` — zero NumPy/PyTorch required) + independent C11 native verifier/kernel compiled with strict flags (`-std=c11 -O3 -Wall -Wextra -Werror`) and sanitizer check.
- **R4 Strict Parity:** Every Python script/test must pass cleanly under:
  1. `python3 -I -B`
  2. `python3 -I -O -B`
  3. `python3 -I -B -W error`
  with **zero bare `assert` statements** anywhere in library or test code.
- **Adversarial Verification:**
  - Dedicated mutation suite (`>=100` targeted mutations — 100% kill rate) + corrupt-record suite (`>=500` adversarial corruptions — 100% rejection rate).
  - Include honest negative/obstruction witnesses (Carmichael Fermat pass, strong pseudoprime base-2..7 pass, Pocklington $F^2 \le p$ forgery, forged non-primitive root in Pratt tree, `binary64` modmul overflow).
- **Zero External Leaks / Hygiene:**
  - `WEIGHTS=0`, no `__pycache__`, **ZERO internal IDs** (`Track S*`, `Wave *`, `EXP-Q*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `#75xx`), **ZERO host paths** (`[REDACTED_SECRET:unix_home_path]`), **ZERO secrets**, **ZERO model/vendor names** in README, comments, docs, or commits.
  - Natural, crisp, direct technical prose in `README.md` with clear scope, honest limitations, exact result tables, and reproducible commands.
- **Self-Contained Tooling:**
  - Full `LICENSE` (Apache-2.0), `Makefile`, `README.md`, `src/`, `csrc/`, `tests/`, `data/`, `SHA256SUMS` covering all tracked files, passing `$HOME/.local/bin/aletheia audit-check <repo> --json` if available, clean git repo initialized on branch `main`.
- **Resource Discipline:** Single-threaded (`OMP_NUM_THREADS=1`), peak RSS well under `2 GiB`.

## Final Deliverable Receipt
Write a concise receipt (`<=30` lines: commit SHA, exact record/test/mutation counts, Dirichlet/cyclotomic/Pratt/Pocklington/Carmichael/pseudoprime/drift highlights, C11 speedup, RSS, `audit-check` status) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W7F_NUMBER_THEORETIC_SIEVE_CERTS_DEC11.md`
