# Brand-New Public Repository Task: `Foundation-0/algebraic-number-rings-certs`

You are creating a brand-new, self-contained, production-grade public repository at:
`[REDACTED_SECRET:unix_home_path]/Projects/astra-w6h-algebraic-number-rings-certs`
(target GitHub repo: `Foundation-0/algebraic-number-rings-certs`, license: **MIT**).

## Scientific & Engineering Objective
Build an exact-integer/rational (`int`, `fractions.Fraction`) + native C11/SIMD certified verification and kernel suite for **algebraic number rings, ideal class groups via reduced binary quadratic forms, hard fundamental Pell units, cyclotomic irreducibility, and Kummer's irregular prime $p = 37$ obstruction**:
1. **Exact-$\mathbb{Z}$ Binary Quadratic Forms, Gauss Reduction & Ideal Class Group Certificates:**
   - Certify exact reduced positive-definite binary quadratic forms $f(x, y) = a x^2 + b x y + c y^2$ ($b^2 - 4ac = \Delta < 0$, $|b| \le a \le c$, $b \ge 0$ if $|b| = a$ or $a = c$) with exhaustive completeness up to Minkowski bound $a \le \lfloor \sqrt{|\Delta|/3} \rfloor$.
   - Certify all **9 Heegner class-number-1 discriminants** ($\Delta \in \{-3, -4, -7, -8, -11, -19, -43, -67, -163\}$: unique reduced form!) AND rich **non-trivial class group structures** via exact Gauss/Dirichlet composition tables ($f_1 \circ f_2 = f_3$ verified via exact unimodular $SL_2(\mathbb{Z})$ equivalence matrices $M \in SL_2(\mathbb{Z})$!):
     - Cyclic groups: $\Delta = -20$ ($h=2$, $\mathbb{Z}[\sqrt{-5}]$), $\Delta = -23$ ($h=3$), $\Delta = -39$ ($h=4$), $\Delta = -47$ ($h=5$), $\Delta = -71$ ($h=7$),
     - **Non-cyclic elementary abelian class groups:** $\Delta = -84$ ($h=4 \cong C_2 \times C_2$), $\Delta = -120$ ($h=4 \cong C_2 \times C_2$), $\Delta = -420$ ($h=8 \cong C_2 \times C_2 \times C_2$!).
   - Certify exact **unique-factorization failure in $\mathbb{Z}[\sqrt{-5}]$** ($6 = 2 \cdot 3 = (1+\sqrt{-5})(1-\sqrt{-5})$, certifying irreducibility of all four factors via exact norm-equation non-existence $x^2 + 5y^2 \in \{2, 3\}$ impossible!).
2. **Exact-$\mathbb{Z}$ Hard Fundamental Pell Units & Continued-Fraction Period Certificates:**
   - Certify exact fundamental solutions $(x_1, y_1)$ to $x^2 - D y^2 = \pm 1$ via full periodic continued fraction $[\,a_0; \overline{a_1, \dots, a_L}\,]$ and convergent recurrence ($p_k q_{k-1} - p_{k-1} q_k = (-1)^{k-1}$), including famous notoriously large fundamental units **$D = 61$** ($x_1 = 1{,}766{,}319{,}049$, $y_1 = 226{,}153{,}980$ for $+1$; $29{,}718^2 - 61 \cdot 3{,}805^2 = -1$!), **$D = 109$** ($x_1 = 158{,}070{,}671{,}986{,}249$), **$D = 157$**, and **$D = 313$** (minimality certified by exact continued-fraction cycle exhaustiveness!).
   - **Floating-Point Failure Contrasts:** Demonstrate explicit `binary64` catastrophic breakdown on $D = 61, 109, 157$ (`x^2 - D y^2` evaluates to `0` or huge garbage in `float64` due to 53-bit significand exhaustion!) and false non-unit solutions accepted by `float64`, contrasted against exact-$\mathbb{Z}$ arbitrary-precision / 128-bit certificates.
3. **Exact-$\mathbb{Q}$ Cyclotomic Polynomials & Kummer's Irregular Prime $p = 37$ Obstruction Certificate:**
   - Certify exact integer cyclotomic polynomials $\Phi_n(x)$ via exact polynomial factorization $x^n - 1 = \prod_{d \mid n} \Phi_d(x)$ through $n = 105$ (highlighting the **first non-$\{-1,0,+1\}$ coefficient** at $\Phi_{105}(x)$ where the $x^7$ and $x^{41}$ coefficients equal **$-2$**!).
   - Compute exact rational Bernoulli numbers $B_0, B_2, \dots, B_{60}$ via exact Akiyama–Tanigawa / recurrence over `fractions.Fraction` and certify **Kummer's regularity criterion**: all odd primes $3 \le p \le 31$ are regular ($p \nmid \operatorname{num}(B_{2k})$ for all $2 \le 2k \le p-3$), while **$p = 37$ is the smallest irregular prime** ($37 \mid \operatorname{num}(B_{32}) = -7{,}709{,}321{,}041{,}217$, with exact quotient verified!), plus $p = 59$ ($59 \mid \operatorname{num}(B_{44})$)!
4. **Bit-Exact C11/SIMD Binary Quadratic Form Reduction & Batch Class-Number Counter Kernel (`Scalar` == `AVX2` == `AVX-512F`):**
   - Implement an exact `int64`/`__int128` binary quadratic form reduction, discriminant/reduced-form enumeration, and norm-representation screening kernel in C11 (`-O3 -std=c11 -Wall -Wextra -Werror`) with runtime/compile-time ISA paths (`Scalar`, `AVX2`, `AVX-512F`).
   - Verify **0-bit exact agreement** across every supported ISA path and the independent Python `int` oracle across large discriminant sweeps (e.g., all fundamental discriminants $|\Delta| \le 10,000$), and benchmark speedup vs Python & scalar C11 plus peak RSS.

## Strict Quality, Verification & Hygiene Requirements
- **Zero-shared-code exact verification:** Independent Python oracle (`int`, `fractions.Fraction`, `math.isqrt` — zero NumPy/SymPy required) + independent C11 verifier/kernel.
- **R4 Strict Parity:** Every Python script/test must pass cleanly under:
  1. `python3 -I -B`
  2. `python3 -I -O -B`
  3. `python3 -I -B -W error`
  with **zero bare `assert` statements** anywhere in library or test code.
- **Adversarial Verification:**
  - Dedicated mutation suite (`>=100` targeted mutations — 100% kill rate) + corrupt-record suite (`>=500` adversarial corruptions — 100% rejection rate).
  - Include honest negative/obstruction witnesses (non-reduced form forgery, non-$SL_2(\mathbb{Z})$ equivalence $\det M = -1$ or $2$, non-minimal Pell solution $u_1^2$ masquerading as fundamental unit, invalid negative Pell claim for $D = 3$ or $D = 7$ where $x^2 - D y^2 = -1$ is obstructed mod $4$ / mod $3$, false regularity claim for $p = 37$).
- **Zero External Leaks / Hygiene:**
  - `WEIGHTS=0`, no `__pycache__`, **ZERO internal IDs** (`Track S*`, `Wave *`, `EXP-Q*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `#75xx`), **ZERO host paths** (`[REDACTED_SECRET:unix_home_path]`), **ZERO secrets**, **ZERO model/vendor names** in README, comments, docs, or commits.
  - Natural, crisp, direct technical prose in `README.md` with clear scope, honest limitations, exact result tables, and reproducible commands.
- **Self-Contained Tooling:**
  - Full `LICENSE` (MIT 2026), `Makefile`, `README.md`, `src/`, `csrc/`, `tests/`, `data/`, `SHA256SUMS` covering all tracked files, passing `$HOME/.local/bin/aletheia audit-check <repo> --json` if available, clean git repo initialized on branch `main`.
- **Resource Discipline:** Single-threaded (`OMP_NUM_THREADS=1`), peak RSS well under `2 GiB`.

## Final Deliverable Receipt
Write a concise receipt (`<=30` lines: commit SHA, exact record/test/mutation counts, Heegner/class-group/Pell-61-109/Phi105/Kummer-37 highlights, C11 speedup, RSS, `audit-check` status) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W6H_ALGEBRAIC_NUMBER_RINGS_CERTS_DEC11.md`
