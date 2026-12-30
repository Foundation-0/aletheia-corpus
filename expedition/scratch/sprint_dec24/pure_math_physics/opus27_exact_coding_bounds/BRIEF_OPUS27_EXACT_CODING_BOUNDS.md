ALETHEIA-SCOPE: pure-lean

# Frontier Pure-Mathematics Strike: Exact-Rational Semidefinite Integer Upper Bounds for Open Combinatorial Coding Theory Records (Brouwer Tables / Johnson, Hamming & Permutation Schemes)

## Mission

Discover and **computer-verify with zero-float pure-stdlib Python (`int`/`fractions.Fraction`)** one or more genuine **`N1` strict discrete integer upper-bound improvements** over the sharpest published & online tables (Brouwer's tables, Schrijver 2005, Gijswijt–Schrijver–Tanaka 2006, Gijswijt–Mittelmann–Schrijver 2012, Litjens–Polak–Schrijver 2017, Polak 2018–2025, and any 2025–2026 arXiv / Zenodo / GitHub postings!) in classical extremal coding theory:

- **Target Class 1 (Binary / Nonbinary Hamming Codes):** $A(n, d)$ (binary), $A_3(n, d)$ (ternary), $A_4(n, d)$ (quaternary), or **Johnson-scheme fixed-support binary codes** $A(n, d, k)$ (codewords in $\{0,1\}^n$ with exact Hamming support size $k$ and pairwise Hamming distance $\ge d$).
- **Target Class 2 (Permutation Codes / Symmetric Group $S_n$):** $M(n, d)$ (maximum subset of $S_n$ with pairwise Hamming distance $\ge d$, e.g. $n = 7, 8, 9, 10$ where large open gaps remain and representation-theoretic / Terwilliger-algebra / quadruple semidefinite hierarchies are far less exhausted than binary codes!).
- **Target Class 3 (Lee-Metric Codes or Spherical / Equiangular / Flag-Algebra Extremal Combinatorics):** Only if your live prior-art survey identifies an even cleaner, tighter open integer or sharp rational gap.

**Why Discrete Integer Upper Bounds Are Bulletproof:**
If the sharpest known rigorous upper bound for a code size is an integer $U$ (say $A_3(n, d) \le U$ or $A(n, d, k) \le U$ or $M(n, d) \le U$), and your exact-rational dual semidefinite certificate proves $A \le p/q < U$ (strictly below $U$ — e.g. $U - 0.001$), then because code sizes are integers, you unconditionally prove **$A \le U - 1$**! Every single verified reduction of an open integer ceiling in Brouwer's / Smith's / Polak's tables is an indisputable, publishable discrete mathematical record!

## Workspace & Strict Computing Discipline

- **Working directory:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus27_exact_coding_bounds/`
- **Required final report:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus27_exact_coding_bounds/OPUS27_CODING_BOUNDS_REPORT.md`
- **Strictly CPU-only.** Keep RAM strictly bounded (`<= 4 GiB` peak total, `OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1`, max 2 concurrent worker processes — NEVER spawn heavy parallel solver floods!).
- **Clean Separation of Search vs Exact Certification:**
  - You may use floating-point linear/semidefinite solvers (`scipy`, `cvxpy`, `clarabel`, `scs`, or a lightweight custom interior-point solver in a scratch virtualenv under `/tmp/code_sdp_work/` — clean up or keep strictly outside the final verifier!) to **discover** tight dual feasible certificates.
  - The final verifier (`verify_coding_bounds.py`) MUST run with **standard system `python3 -I -B` using ONLY Python standard library (`int`, `fractions.Fraction`, `math.isqrt`, `json`, `hashlib`)**, with **ZERO floats, ZERO true divisions `/`, ZERO bare `assert`s, and ZERO third-party imports**!

## Mandatory Phase 1: Live Prior-Art Survey FIRST (Zero Stale Records!)

Before spending compute optimizing any parameter tuple $(n, d)$ or $(n, d, k)$, perform a rigorous **live literature check (date: 2026-12-30)** across:
1. Andries Brouwer's online tables (`win.tue.nl/~aeb/codes/` — `binary-1.html`, `Andw.html`, `ternary-1.html`, `quaternary-1.html`) and Daniel Horsley / Sven Polak / Bart Litjens / Dion Gijswijt / Alexander Schrijver / Hans Mittelmann papers.
2. Recent 2024–2026 arXiv (`math.CO`, `cs.IT`), Zenodo, and GitHub postings on semidefinite programming bounds for binary, fixed-support Johnson, ternary, quaternary, and permutation codes (e.g., 4-tuple / 5-tuple Terwilliger / split-Terwilliger / symmetry-reduced flag / harmonic-analysis hierarchies, including public mathematics repositories or Zenodo preprints if any exist!).
3. Write `PRIOR_ART_CODING_BOUNDS.md` documenting EVERY checked upper bound, its exact source/date/DOI, and the exact open integer gaps `(L, U)` where an extra hierarchy constraint (e.g., quadruple/4-tuple PSD blocks, clique/triangular/pentagonal facet cuts, or tighter symmetry-reduced SDP relaxation) can push the fractional bound strictly below $U$!

## Mandatory Phase 2: Exact-Rational Semidefinite Certification

For every target tuple where you achieve a strict improvement $p/q < U$ (proving code size $\le \lfloor p/q \rfloor \le U - 1$), PLUS at least 2–3 famous tight reference checks (`N0` sanity checks reproducing exact known values like $A(n,d)$ or $A(n,d,k)$ where the optimal code size is known exactly!):

1. **Exact Dual Certificate Formulation (100% Self-Contained Proof):**
   - Formulate the dual bound so that ANY code $C$ of size $|C|$ satisfies a completely elementary, self-contained algebraic identity:
     $$\sum_{B} \operatorname{Tr}(Q_B M_B(C)) + \sum_r \lambda_r g_r(C) = \frac{p}{q} - |C| \quad \text{(or equivalent dual quadratic-form inequality)}$$
     where every dual matrix $Q_B \succeq 0$ is certified positive semidefinite over $\mathbb{Q}$ (via exact rational $LDL^\top$ or exact integer Cholesky + Gershgorin/remainder check in pure `int`/`Fraction`), every linear inequality multiplier $\lambda_r \ge 0$ is exact rational nonnegative, and every incidence/moment matrix $M_B(C)$ is provably PSD for EVERY valid code $C$ with minimum distance $\ge d$!
   - **CRITICAL:** Prove from first principles in `OPUS27_CODING_BOUNDS_REPORT.md` why every moment matrix $M_B(C) \succeq 0$ and every linear inequality $g_r(C) \ge 0$ holds for EVERY valid code $C$ — checking every symmetry orbit, multiplicity, distance feasibility condition, and normalization factor with zero hand-waving!
2. **Pure-Stdlib Zero-Float Verifier (`verify_coding_bounds.py`) & Mutation Suite (`mutate_coding_bounds.py`):**
   - Verify EVERY certificate JSON in `certificates/` from raw rational numerators/denominators using `int`/`Fraction` only.
   - Include an AST source check rejecting float literals, true division `/`, bare `assert`s, and non-stdlib imports.
   - Build a thorough `mutate_coding_bounds.py` attacking every certificate (tightening the claimed bound by $10^{-6}$ / $10^{-12}$, perturbing dual entries, dropping a symmetry orbit, flipping signs, violating distance constraints, corrupting PSD blocks, breaking JSON types) and confirm **100% kill rate, 0 survivors**!
   - Run **3× R4 parity** (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) on `verify_coding_bounds.py`, confirm byte-identical stdout (`verification.txt`), record exact SHA-256 and wall times, and seal ALL deliverables in `SHA256SUMS` (`sha256sum -c SHA256SUMS` RC=0).
3. **Strict Honesty (Law 4):**
   - Tag an entry **`N1`** ONLY if it strictly reduces the integer upper bound below EVERY published and online source located in your 2026-12-30 literature check (NEVER claim `N2` without external confirmation).
   - If a target fails to cross the integer floor (e.g., improves the fractional SDP value from `U + 0.42` to `U + 0.11`, which does not change $\lfloor \cdot \rfloor = U$), report that starkly and honestly as an **`N0` fractional tightening / negative result** — NEVER inflate a fractional SDP gain into an integer record!
   - Zero `/home/` paths, zero internal workflow IDs, and zero assistant/tool/vendor names in `OPUS27_CODING_BOUNDS_REPORT.md`, `PRIOR_ART_CODING_BOUNDS.md`, `verify_coding_bounds.py`, or `mutate_coding_bounds.py`.
