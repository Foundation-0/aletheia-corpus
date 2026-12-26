# Brand-New Public Repository Task: `Foundation-0/analytic-combinatorics-certs`

You are creating a brand-new, self-contained, production-grade public repository at:
`[REDACTED_SECRET:unix_home_path]/Projects/astra-w6m-analytic-combinatorics-certs`
(target GitHub repo: `Foundation-0/analytic-combinatorics-certs`, license: **MIT**).

## Scientific & Engineering Objective
Build an exact-integer/rational (`int`, `fractions.Fraction`) + native C11/SIMD certified verification and kernel suite for **exact generating-function identities, integer partitions, Euler's pentagonal number theorem, Ramanujan partition congruences, Stirling/Bell/Catalan/Narayana/Schröder recurrences, and Lagrange inversion**:
1. **Exact-$\mathbb{Z}$ Euler Pentagonal Number Theorem, Jacobi Triple Product & Ramanujan Partition Congruences:**
   - Certify exact formal power series identity $\left(\sum_{n=0}^N p(n) q^n\right) \left(\sum_{k} (-1)^k q^{k(3k-1)/2}\right) \equiv 1 \pmod{q^{N+1}}$ through $N = 1,000$ (verifying every single coefficient $1, 0, 0, \dots, 0$ in exact `int`!).
   - Certify **all three Ramanujan partition congruences** with exact integer quotients:
     1. $p(5n + 4) \equiv 0 \pmod 5$ for all $0 \le n \le 199$ (`200/200` exact!),
     2. $p(7n + 5) \equiv 0 \pmod 7$ for all $0 \le n \le 142$ (`143/143` exact!),
     3. $p(11n + 6) \equiv 0 \pmod{11}$ for all $0 \le n \le 90$ (`91/91` exact!),
     plus honest **non-congruence boundary witnesses** (e.g., $p(5n+r) \not\equiv 0 \pmod 5$ for $r \in \{0,1,2,3\}$ and $p(13n+r)$ having no uniform mod-13 congruence!).
   - Certify exact **Glaisher / Euler odd-distinct bijection identity** ($p_{\mathrm{odd}}(n) = p_{\mathrm{distinct}}(n)$ through $n = 250$!) and truncated **Jacobi Triple Product** & **Euler–Gauss triangular-number identity** $(\prod (1-q^k))^3 = \sum_{m \ge 0} (-1)^m (2m+1) q^{m(m+1)/2}$ through $q^{300}$.
2. **Exact-$\mathbb{Z}/\mathbb{Q}$ Catalan, Motzkin, Schröder, Narayana, Stirling & Bell Inversion Certificates:**
   - Certify exact Hankel determinant identities for Catalan numbers ($\det[C_{i+j}]_{0 \le i,j \le k} = 1$ and $\det[C_{i+j+1}]_{0 \le i,j \le k} = 1$ for $k = 0..12$ via exact Bareiss integer determinant!), exact Touchard/Catalan convolution & Lagrange inversion ($[x^n] C(x)^r = \frac{r}{2n+r}\binom{2n+r}{n}$).
   - Certify exact Stirling numbers of the 1st and 2nd kind ($S_1 S_2 = I$ exact inverse lower-triangular matrices through $n = 25$!), exact Dobiński/Touchard Bell recurrence, exact derangement & Lah involution identities, and exact rational **transfer-matrix generating functions** (exact domino tilings of $2 \times n$ and $3 \times 2n$ strips: $a_n = 4 a_{n-1} - a_{n-2}$!).
3. **Floating-Point Failure Contrasts (Catalan Hankel Conditioning & Partition Overflow):**
   - Demonstrate explicit `binary64` breakdown on Catalan Hankel determinants (exponentially ill-conditioned Hankel matrices where `float64` determinant at $k = 10..12$ deviates wildly from exact `1`!) and on exact Ramanujan divisibility checks past $n \ge 50$ where `float64` rounds away mod-5/7/11 residues, contrasted against exact-$\mathbb{Z}$ certificates.
4. **Bit-Exact C11/SIMD Exact Modular/Bigint Partition Recurrence & Polynomial Convolution Kernel (`Scalar` == `AVX2` == `AVX-512F`):**
   - Implement an exact multi-limb / multi-prime CRT (`uint64_t` / `__uint128_t`) pentagonal partition table generator and truncated power-series convolution/multiplication kernel in C11 (`-O3 -std=c11 -Wall -Wextra -Werror`) with runtime/compile-time ISA paths (`Scalar`, `AVX2`, `AVX-512F`).
   - Verify **0-bit exact agreement** across every supported ISA path and the independent Python `int` oracle (verifying exact `p(0..1000)` mod multiple large primes + exact full-integer low-degree convolutions), and benchmark speedup vs Python & scalar C11 plus peak RSS.

## Strict Quality, Verification & Hygiene Requirements
- **Zero-shared-code exact verification:** Independent Python oracle (`int`, `fractions.Fraction`, `math.isqrt` — zero NumPy/SymPy required) + independent C11 verifier/kernel.
- **R4 Strict Parity:** Every Python script/test must pass cleanly under:
  1. `python3 -I -B`
  2. `python3 -I -O -B`
  3. `python3 -I -B -W error`
  with **zero bare `assert` statements** anywhere in library or test code.
- **Adversarial Verification:**
  - Dedicated mutation suite (`>=100` targeted mutations — 100% kill rate) + corrupt-record suite (`>=500` adversarial corruptions — 100% rejection rate).
  - Include honest negative/obstruction witnesses (non-congruent residue class witness for mod 5/7/11/13, tampered Hankel entry destroying $\det = 1$, forged Stirling inverse pair, invalid Lagrange-inversion power series).
- **Zero External Leaks / Hygiene:**
  - `WEIGHTS=0`, no `__pycache__`, **ZERO internal IDs** (`Track S*`, `Wave *`, `EXP-Q*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `#75xx`), **ZERO host paths** (`[REDACTED_SECRET:unix_home_path]`), **ZERO secrets**, **ZERO model/vendor names** in README, comments, docs, or commits.
  - Natural, crisp, direct technical prose in `README.md` with clear scope, honest limitations, exact result tables, and reproducible commands.
- **Self-Contained Tooling:**
  - Full `LICENSE` (MIT 2026), `Makefile`, `README.md`, `src/`, `csrc/`, `tests/`, `data/`, `SHA256SUMS` covering all tracked files, passing `$HOME/.local/bin/aletheia audit-check <repo> --json` if available, clean git repo initialized on branch `main`.
- **Resource Discipline:** Single-threaded (`OMP_NUM_THREADS=1`), peak RSS well under `2 GiB`.

## Final Deliverable Receipt
Write a concise receipt (`<=30` lines: commit SHA, exact record/test/mutation counts, pentagonal/Ramanujan-5-7-11/Hankel/Stirling/drift highlights, C11 speedup, RSS, `audit-check` status) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W6M_ANALYTIC_COMBINATORICS_CERTS_DEC11.md`
