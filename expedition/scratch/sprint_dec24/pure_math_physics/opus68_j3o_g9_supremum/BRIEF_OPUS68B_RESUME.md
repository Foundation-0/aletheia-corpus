# CLAUDE-OPUS-68B — Resume & Close the Exact Proof of $\sup \|G_9\|^2$ on $J_3(\mathbb{O})$

## Context & Warm Start
Run 1 (`106` turns) achieved a major symbolic breakthrough before hitting the 3600s wall-clock ceiling — ALL of Run 1's exact symbolic formulas, derivations, tool scripts, outputs, and final thinking notes have been losslessly preserved in:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus68_j3o_g9_supremum/SALVAGE_RUN1.md`
- Original specification: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus68_j3o_g9_supremum/BRIEF_OPUS68_J3O_G9_SUPREMUM.md`
- Read-only primary sources: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus68_j3o_g9_supremum/sources/` (`MANUSCRIPT.md`, `verify_j3o_g9_mubs.py`)

Specifically, Run 1 already discovered:
1. On the canonical $F_4$-reduced slice, there is NO $\operatorname{Re}\det$ term and every slot row of $G_9$ factors cleanly through $\delta_1 = (c_1-c_2)(c_1-c_3)$ and its cyclic permutations.
2. Exact formulas for $T, T'$ and the reduced quadratic/quartic majorant (`symm.py` at the tail of `SALVAGE_RUN1.md`) already satisfy `F <= 0` numerically with slack (`cx=1.4`, `qx=1.3` still `<= 0`!), leaving the final phase-linking inequality / SOS / exact rational certificate to close the proof cleanly!

## Mandatory Normalization Audit (Critical Catch from Cross-Check Audit)
A recent cross-check audit uncovered a `2x` / `4x` normalization discrepancy in `sources/verify_j3o_g9_mubs.py` for **$G_8$** (`G8x64` was actually `128 * standard G8`, not `64 * standard G8`).
**BEFORE finalizing any theorem constant for $G_9$:**
- Verify from raw first principles (exact octonionic Jordan multiplication $X \circ Y = \frac{1}{2}(XY + YX)$ in $J_3(\mathbb{O})$) the **EXACT rational normalization of $G_9(A,B,C)$** used in `sources/verify_j3o_g9_mubs.py` versus textbook Glennie $G_9(A,B,C)$!
- State BOTH the exact algebraic polynomial formula for $G_9(A,B,C)$ (with explicit rational coefficients) AND verify whether `v = (50053 + 95489*sqrt(2329))/6718464` is in the exact textbook Glennie normalization or a scaled normalization (give the exact conversion factor if any!). Zero ambiguity allowed!

## Primary Mission (Close the Proof & Seal Verification Suite)
1. Read `BRIEF_OPUS68_J3O_G9_SUPREMUM.md` and `SALVAGE_RUN1.md` (especially the exact symbolic decomposition and the final `symm.py` majorant).
2. **Close the exact proof** of $\sup \|G_9(A,B,C)\|^2$ on spin-1 unit triples ($\operatorname{tr} X = 0, \operatorname{tr} X^2 = 2$) in $J_3(\mathbb{O})$ — proving either:
   - Exact sharp global supremum $\sup \|G_9\|^2 = v = \frac{50053 + 95489\sqrt{2329}}{6718464}$ (with explicit exact algebraic/SOS/rational certificate closing every step, including rank-deficient / boundary / degenerate eigenvalue strata!), OR
   - If a counterexample exceeds $v$, exhibit the exact rational/algebraic witness attaining $> v$ and prove the true supremum or tight certified upper bound!
3. Also determine the **exact stabilizer / $F_4$-orbit uniqueness** and **Hessian spectrum / inertia** at the maximizer (exact rational/algebraic eigenvalues), AND determine whether $G_9$ vanishes/collapses on any structural sub-locus (connect cleanly to $G_8$!).
4. **Build the complete zero-shared-code verification package directly in your CWD** (incrementally — do NOT wait until minute 55!):
   - `verify_j3o_g9_supremum.py` — 100% exact arithmetic (`int`, `fractions.Fraction`, `sympy` optional/verified; zero floating-point proof steps!), verifying:
     * First-principles octonionic $J_3(\mathbb{O})$ definition of $G_9$ and its exact normalization,
     * Exact symbolic slice factorization & orthogonality identities,
     * Exact SOS / Bareiss LDL^T / interval-rational certificates closing the global inequality on every stratum,
     * Exact attainment witness (`||G_9||^2 == v`) and Hessian/orbit checks,
     * Zero-shared-code independent oracle cross-checking the main verifier!
   - `mutate_j3o_g9_supremum.py` — comprehensive adversarial mutation audit (`>= 40` in-memory mutants covering normalization tampering, sign flips, omitted strata, forged SOS/LDL^T pivots, shifted bound constant $v$, boundary perturbations; **`100%` killed, `0` survivors, `0` misattributed**).
   - `run_r4.py` — enforces 3x R4 parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`), AST lint (0 bare `assert`s across all `.py` files), and writes `R4_RECEIPT.json`.
   - `MANUSCRIPT.md` — rigorous, publication-grade self-contained mathematical proof (clean public prose, zero internal sprint IDs or host paths, explicit Law-4 `N2_provisional` / `N1_provisional` novelty and scope tags).
   - `SHA256SUMS.txt` — covering all clean public deliverables (`MANUSCRIPT.md`, `verify_j3o_g9_supremum.py`, `mutate_j3o_g9_supremum.py`, `run_r4.py`, `R4_RECEIPT.json`, and `OPUS68_J3O_G9_SUPREMUM_REPORT.md` or `SUMMARY.md`; do NOT include `SALVAGE_RUN1.md`, `BRIEF_*.md`, or `*.log` in `SHA256SUMS.txt`!).
   - `OPUS68_J3O_G9_SUPREMUM_REPORT.md` — crisp structured summary of the exact theorem, exact normalization verification, proof architecture, verification counts, mutation kill rate, 3x R4 receipt, and exact SHA-256 table.

## Hard Time-Management Rule (Anti-Timeout Discipline)
- **By minute 35 at the latest**, you MUST already have working, verified `verify_j3o_g9_supremum.py`, `mutate_j3o_g9_supremum.py`, `run_r4.py`, `MANUSCRIPT.md`, `R4_RECEIPT.json`, `SHA256SUMS.txt`, and `OPUS68_J3O_G9_SUPREMUM_REPORT.md` written to disk!
- If any final sub-lemma is still open at minute 40, **seal the strongest completely proved exact theorem + certified upper bound + exact remaining gap cleanly on disk** rather than risking a timeout with zero deliverables.
- Use `PYTHONDONTWRITEBYTECODE=1` and `python3 -I -B` (zero `__pycache__`), stay 100% offline, and do NOT modify anything inside `sources/`.
