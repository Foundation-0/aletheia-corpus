# Brand-New Public Repository Task: `Foundation-0/error-correcting-bch-rs-certs`

You are creating a brand-new, self-contained, production-grade public repository at:
`[REDACTED_SECRET:unix_home_path]/Projects/astra-w7k-error-correcting-bch-rs-certs`
(target GitHub repo: `Foundation-0/error-correcting-bch-rs-certs`, license: **Apache-2.0**).

## Scientific & Engineering Objective
Build an exact finite-field (`int`, exact $\mathbb{F}_{2^m}$ & $\mathbb{F}_p$ algebra) + native C11/SIMD certified verification and kernel suite for **Algebraic Error-Correcting Codes: Reed–Solomon MDS Codes, Berlekamp–Massey & Forney Decoding, Extended Binary Golay $[24,12,8]$, Perfect Hamming Codes & Bounded-Distance Obstructions**:

1. **Exact-$\mathbb{F}_{2^8}$ Reed–Solomon MDS & Key-Equation Decoding Certificates:**
   - Construct exact $\mathbb{F}_{2^8} = \mathbb{F}_2[x]/(x^8 + x^4 + x^3 + x + 1)$ arithmetic (primitive root order `255`, exhaustive inverse & multiplicative-group verification) and certify **Reed–Solomon $[n, k, d = n-k+1]$** codes achieving exact **Singleton Bound Equality** ($G H^\top \equiv 0$, every $k \times k$ Vandermonde/Cauchy submatrix nonsingular).
   - Certify exact **Berlekamp–Massey / Sugiyama-Euclidean Key-Equation** ($\Lambda(x) S(x) \equiv \Omega(x) \pmod{x^{2t}}$), **Chien Search** error locations, and **Forney Formula** error magnitudes achieving **100% exact recovery** of arbitrary $t = \lfloor(d-1)/2\rfloor$ symbol errors AND combined $e + 2\nu \le d - 1$ erasures + errors!
2. **Exact-$\mathbb{F}_2$ Extended Binary Golay $[24,12,8]$, Perfect Hamming & BCH Bound Certificates:**
   - Certify the exact **Extended Binary Golay $[24, 12, 8]$** code: exact self-duality ($G G^\top \equiv 0 \pmod 2$), exact exhaustive weight enumerator over all $2^{12} = 4{,}096$ codewords ($1 + 759 x^8 + 2576 x^{12} + 759 x^{16} + x^{24}$, proving $d_{\min} = 8$ exhaustively!), and exact 3-error syndrome decoding + 4-error detection!
   - Certify **Perfect Hamming $[7,4,3]$ and $[15,11,3]$ Sphere-Packing Equality** ($|C| \cdot (1 + n) = 2^n$) and **BCH Designed-Distance Bound** ($\delta$ consecutive roots $\implies d_{\min} \ge \delta$).
3. **Obstruction & Decoding-Radius Failure Contrasts:**
   - Construct explicit adversarial failure witnesses: (a) **Bounded-Distance Miscorrection Obstruction** ($t+1$ errors in RS or 4 errors in Golay $[23,12,7]$ landing inside another codeword's ball and decoding to a *different* valid codeword with zero residual syndrome!), (b) **Singleton & Hamming Bound Forgery Obstructions** ($d > n - k + 1$ or non-perfect volume violation), (c) **Non-Primitive Generator Polynomial Obstruction** ($x^8 + x^4 + x^3 + x^2 + 1$ vs reducible/non-primitive polynomial collapsing multiplicative order below `255`!), and (d) forged $\Lambda(x)/\Omega(x)$ failing key equation.
4. **Bit-Exact C11/SIMD $\mathbb{F}_{2^8}$ Nibble-Split Vectorized Reed–Solomon Encoder & Syndrome Evaluator (`Scalar` == `AVX2` == `AVX-512F`):**
   - Implement a pure C11 SIMD-dispatched (`scalar`, `AVX2` `vpshufb`, `AVX-512F` portable/nibble-LUT) exact $\mathbb{F}_{2^8}$ Galois multiply-accumulate Reed–Solomon systematic encoder and syndrome evaluator.
   - Verify **0-bit exact agreement** across every supported ISA path and the independent Python `int` oracle across varied block counts and parity lengths, with throughput/speedup benchmarks.

## Strict Quality, Verification & Hygiene Requirements
- **Zero-shared-code exact verification:** Independent Python oracle (`int`, `fractions.Fraction`, `math.isqrt` — zero NumPy/PyTorch required) + independent C11 native verifier/kernel compiled with strict flags (`-std=c11 -O3 -Wall -Wextra -Werror`) and sanitizer check.
- **R4 Strict Parity:** Every Python script/test must pass cleanly under:
  1. `python3 -I -B`
  2. `python3 -I -O -B`
  3. `python3 -I -B -W error`
  with **zero bare `assert` statements** anywhere in library or test code.
- **Adversarial Verification:**
  - Dedicated mutation suite (`>=100` targeted mutations — 100% kill rate) + corrupt-record suite (`>=500` adversarial corruptions — 100% rejection rate).
  - Include honest negative/obstruction witnesses for every failure class above.
- **Zero External Leaks / Hygiene:**
  - `WEIGHTS=0`, no `__pycache__`, **ZERO internal IDs** (`Track S*`, `Wave *`, `EXP-Q*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `#75xx`), **ZERO host paths** (`[REDACTED_SECRET:unix_home_path]`), **ZERO secrets**, **ZERO model/vendor names** in README, comments, docs, or commits.
  - Natural, crisp, direct technical prose in `README.md` with clear scope, honest limitations, exact result tables, and reproducible commands.
- **Self-Contained Tooling:**
  - Full `LICENSE` (Apache-2.0), `Makefile`, `README.md`, `src/`, `csrc/`, `tests/`, `data/`, `SHA256SUMS` covering all tracked files, passing `$HOME/.local/bin/aletheia audit-check <repo> --json` if available, clean git repo initialized on branch `main`.
- **Resource Discipline:** Single-threaded (`OMP_NUM_THREADS=1`), peak RSS well under `2 GiB`.

## Final Deliverable Receipt
Write a concise receipt (`<=30` lines: commit SHA, exact record/test/mutation counts, RS/Berlekamp-Massey/Golay-4096/miscorrection highlights, C11 speedup, RSS, `audit-check` status) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W7K_ERROR_CORRECTING_BCH_RS_CERTS_DEC11.md`
