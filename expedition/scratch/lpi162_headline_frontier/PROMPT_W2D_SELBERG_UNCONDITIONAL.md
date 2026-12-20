You are **Wave-2 Strike D** (`LPI-162` — **100% UNCONDITIONAL, ZERO DEPENDENCY ON `abc-lean`**):
Formalize and fresh-verify the **Unconditional Selberg Realization Non-Integrality Theorem (`SelbergNonIntegrality.lean`)** AND write the mandatory **`SOP27_WHY_PEEL_LPI162.md`** peeling the `arXiv:2612.25674v1` (Li–Zhang $GL_2$ unramified-twist converse theorem) vs `2612.03876v1` (`SelbergZerosFull.lean`) rigidity separation!

Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi162_headline_frontier/strikes/selberg_unconditional/` (create it).
Complete in <= 420 seconds.

## References (Read ONLY the relevant sections fast!)
1. Read the Unconditional Selberg Realization (#2) section of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi162_headline_frontier/hunt/REPORT_HEADLINE_HUNT.md`.
2. Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi161_strike2_and_portals/SUMMARY_SOP27_AUDIT_LPI161.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi162_headline_frontier/portals/SUMMARY_PORTALS_ARXIV_LPI162.md`.
3. Inspect the relevant lines of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi161_strike2_and_portals/selberg_audit/SelbergZerosFull.lean` (if downloaded there) to match Henriksson's exact `P_t(X)` / tail fixed-point construction.

## Part 1 — Unconditional Lean 4 Theorem (`SelbergNonIntegrality.lean`)
Prove **UNCONDITIONALLY** (ZERO `abc-lean` imports! Use ONLY Mathlib via the pre-built Mathlib `LEAN_PATH` from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo` OR `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/peel_311_astra/lean`):
1. **Strict Tail Non-Integrality (`infinitely_many_nonintegral_prime_coeffs`):**
   Formalize the exact mechanism from Astra's #2 blueprint: any fixed-point Euler product of the Henriksson/Gu radial-Fourier form whose local degree-25 factors $P_{t_p}(X) = 1 - t_p X + t_p X^{24} - X^{25}$ satisfy the strict tail bound $|t_p| < 1$ (or $0 < |t_p| < 1$ infinitely often forced by the $\zeta(25s)$ pole / non-trivial perturbation tail) MUST have **infinitely many non-integral prime coefficients $t_p \notin \mathbb{Z}$** — and conversely, if $t_p \in \mathbb{Z}$ for all sufficiently large primes with $|t_p| < 1$, then $t_p = 0$ eventually, collapsing $P_{t_p}(X) = 1 - X^{25}$ and destroying the continuous radial perturbation!
2. Also formalize the **Exact Unit-Circle Root Margin of $P_t(X) = 1 - tX + tX^{24} - X^{25}$** (or clean exact rational / Lean algebraic factorization $(1-X^{25}) - tX(1-X^{23})$ and the integral-collapse dichotomy $t \in \mathbb{Z} \cap (-1, 1) \implies t = 0$, plus the sharp non-vanishing tail obstruction!).
3. Compile with `lean` + verify `leanchecker --fresh` with `0 sorry`, `0 admit`, `0` custom `axiom`s!
4. Write a zero-bare-assert exact-rational Python verifier `verify_selberg_nonintegrality.py` and run full `3x R4` (`-I -B`, `-I -O -B`, `-I -B -W error`).

## Part 2 — Mandatory `SOP27_WHY_PEEL_LPI162.md` (Clears Auto-SOP27 Trigger!)
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi162_headline_frontier/SOP27_WHY_PEEL_LPI162.md` applying the 4-Test False-Bedrock Sieve (`T1–T4`) + Future-Back Inversion to:
1. **Why the first portal scout tagged `arXiv:2612.25674v1` (Li–Zhang $GL_2$ unramified-twist converse theorem) `NO_TRANSFER` (`T2/T3` false-bedrock peel!):**
   - Braid `SelbergZerosFull.lean` (`2612.03876v1`, single untwisted FE $\not\implies$ GRH, continuous $t_p \in (-1,1)$ non-integral deformations exist!) with `Li–Zhang 2612.25674v1` (all unramified Hecke twists $\chi$ over any number field $F$ with $\mathrm{rank}(O_F^\times) \ge 1$ force discrete isobaric automorphy $\Pi$!) and our `SelbergNonIntegrality.lean` (integral local coefficients collapse Henriksson's continuous tail!).
   - State honestly (Law 5) what IS an exact structural duality (Single-FE continuous non-integral Selberg space vs Unramified-Twist discrete automorphic rigidity) vs what is NOT an operator identity (no fake bridge from `2612.25674v1` or `2612.25651v1` to `abc-lean`!).
2. **Honest `T4` Verdict on `arXiv:2612.25651v1` (Creutz–Wilkinson):** Confirm whether its Brauer–Manin involution $\gamma_T(\iota(t)) = \gamma_T(t) + \mathrm{Cor}_{k(U)/k}(\gamma_T(U))$ is genuinely orthogonal (`NO_TRANSFER` to `abc`, standalone arithmetic-geometry target).

## Required Deliverables
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi162_headline_frontier/strikes/selberg_unconditional/SelbergNonIntegrality.lean`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi162_headline_frontier/strikes/selberg_unconditional/verify_selberg_nonintegrality.py` (`3x R4` `0/0/0`)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi162_headline_frontier/SOP27_WHY_PEEL_LPI162.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi162_headline_frontier/strikes/selberg_unconditional/SUMMARY_SELBERG_UNCONDITIONAL.md` (**STRICTLY <= 25 lines**: exact theorem signatures, `leanchecker --fresh` + `3x R4` receipts, SHA-256s, 1-line Selberg × Li–Zhang rigidity synthesis).
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi162_headline_frontier/strikes/selberg_unconditional/receipt.txt` (5 lines).
