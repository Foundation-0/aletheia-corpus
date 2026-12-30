ALETHEIA-SCOPE: pure-lean

# Continuation Strike: Exact-Rational Certified World Record on K_G(3) / Two-Qubit Werner Visibility v_c

**Pure Mathematics & Quantum Nonlocality Certification Strike (CPU only; strictly self-contained zero-float exact rational verification).**

## Existing Workspace State (DO NOT redo Phase 0 or early Phase 1!)
All prior exploration and literature files are already on disk:
- Working directory: `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus23_kg3_werner_threshold` (contains `PROGRESS.md`).
- Saved optimization scripts, `.npz` curves, and logs: `/tmp/kg3_work/` (inspect newest files `ls -lt /tmp/kg3_work/ | head -n 30` FIRST!).
- Saved literature PDFs/HTMLs: `/tmp/kg3_src/`.
- Python virtualenv with numpy/scipy for numerical search: `/tmp/kg3_venv/bin/python`.
- Standing world record established in Phase 0:
  $$0.69198527604950 < v_c < 0.691999 \iff 1.44508879 < K_G(3) < 1.445117453523$$
  (N. Abdul-Hadi, `open-physics` rev `d198d84`, and `2612.08251` eq. (5)).
- Already achieved numerically in Phase 1: primal mixture of smooth boundary curves with
  $$c_n = \frac{2n+1}{4\pi^2 n(n+1)} \oint\oint P_n(x \cdot y)\, dx \cdot dy, \qquad v_c \ge r_m c_1 - \sum_{3 \le n \le N} |c_n| \quad (N = 2m - 3, \; r_m = \text{largest root of } P_m)$$
  giving `c_1 - sum|c_n| = 0.6919863457` at `N=801` (already `> 1.07e-6` above the standing record `0.69198527604950`!) and ongoing `N=4095` refinement (`U1.npz`, `U2.npz`, `alias.py`).

## STRICT INCREMENTAL EXECUTION CADENCE (Mandatory — deliver complete certified artifacts well before deadline!)
- **Minutes 0-5 (Audit existing `/tmp/kg3_work/`):**
  Inspect the latest `U1.npz`, `U2.npz`, `V1.npz`, `alias.py`, and `rk.py` outputs. Pick the cleanest, strongest candidate mixture ALREADY beating `0.69198527604950` with generous margin (target `v_c >= 0.6919860+`, i.e., `K_G(3) <= 1.4451159`, or better if readily available without risking deadline!). **Do NOT keep burning 25 minutes on marginal 8th-digit numerical tweaks!**
- **Minutes 5-20 (Rigorous Exact-Rational Certification & Zero-Float Verifier):**
  Turn the winning curve mixture into an **airtight, 100% rigorous, zero-float exact rational proof** of $v_c \ge v_{\text{cert}} > 0.69198527604950$ (and hence $K_G(3) = 1/v_c \le 1/v_{\text{cert}} < 1.445117453523$):
  1. **Every analytic step MUST be proved with zero hand-waving and zero floating-point gaps:**
     - Exact derivation of the boundary-integral identity for two antipodal curves on $S^2$ (proving why any spherical-harmonic expansion $\sum_{n \text{ odd}} c_n P_n(x \cdot y)$ arises from a valid local hidden-variable / probability-measure signed-hemisphere mixture, checking non-negativity of all mixture coefficients, and verifying unit-norm normalization).
     - Exact proof of the truncated certificate inequality $v_c \ge r_m c_1 - \sum_{3 \le n \le N} |c_n|$ (proving EVERY step: why the tail $n > N$ is handled rigorously by $r_m$ / polynomial positivity / exact aliasing or analytic truncation remainder bound — zero unproved truncation assumptions!).
     - Exact rational enclosure of $r_m$ (certified via exact rational Sturm / sign-change + derivative or polynomial-evaluation bounds on $P_m(q) = 0$ using exact `fractions.Fraction` / `int` ONLY!).
     - Exact rational enclosure of every curve integral $c_n$ (using exact rational curve coordinates/Fourier coefficients + exact rational Gauss/trapezoidal quadrature WITH an explicit, proved, exact-rational quadrature/aliasing error bound via analytic strip / $C^k$ derivative upper bound, OR exact algebraic evaluation of trigonometric-polynomial integrals in exact `Fraction`!).
     - **CRITICAL:** If the algebraic/Fourier evaluation or exact rational arithmetic over $N=4095$ is too slow in pure Python stdlib `Fraction`, choose the smallest $N$ and curve-pair count (e.g. $N \in [251, 1001]$ or clean exact-rational trigonometric polynomials / exact rational dyadic intervals) that **BOTH** strictly beats `0.69198527604950` **AND** verifies cleanly in `< 60 seconds` in pure stdlib Python `verify_kg3_werner.py`!
  2. **Write `verify_kg3_werner.py` (standalone, zero floats, pure stdlib ONLY):**
     - Uses ONLY Python standard library (`fractions.Fraction`, `math.isqrt`, `json`, `gzip`, `hashlib`, `sys`, `pathlib`) — ZERO `float`, ZERO `numpy`/`scipy`, ZERO bare `assert` statements (use explicit `if not ...: raise ValueError(...)`).
     - Must pass `3x R4` parity (`-I -B`, `-I -O -B`, `-I -B -W error`, byte-identical stdout, empty stderr).
     - Include an arithmetic-purity check confirming every division site returns an exact `Fraction` / `int`.
- **Minutes 20-32 (Negative-Control Mutation Suite + Prior Art + Final Report):**
  1. Write `audit_kg3_mutations.py` with at least 100 targeted negative-control mutations (corrupting curve coefficients, mixture probabilities, $r_m$ root bracket, quadrature/aliasing error margin, $c_n$ enclosures, normalization, sign flips, and threshold comparisons) — confirm `100%` kill rate (`0` survivors).
  2. Write `PRIOR_ART_KG3.md` documenting exact citations, commit SHAs, and numeric bounds from `/tmp/kg3_src/`.
  3. Generate `SHA256SUMS` covering all final deliverables in the working directory (copy any needed final certificate JSON.gz into the working directory — nothing final left in `/tmp`!).
  4. Write `OPUS23_KG3_WERNER_REPORT.md` containing:
     - Exact headline rational lower bound on $v_c$ and exact rational upper bound on $K_G(3) = 1/v_c$ (with exact decimal expansion and exact margin over `0.69198527604950` / `1.445117453523`).
     - Complete, self-contained mathematical proofs of all lemmas (boundary integral, tail/Legendre-root bound, quadrature/aliasing error bound, rational root enclosure).
     - `3x R4` parity SHA-256 digest and mutation-kill summary.
     - Honest scope note if any secondary target (such as improving the lower bound $K_G(3) > 1.44508879$) was left untouched.

## Hard Constraints
- Keep peak RAM `< 6 GiB` and CPU worker count `<= 4` (`OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=2`).
- Never leave final deliverables only in `/tmp`; everything required for independent re-verification MUST live in `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus23_kg3_werner_threshold`.
