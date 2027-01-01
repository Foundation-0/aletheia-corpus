# Frontier Theorem Mission (`gpt-6.3-astra --thinking ultra`): Exact Analytic Closure of Two-Pass Non-Normal Contraction, Wick-Bernoulli Odd-nu Duality & Higher-d Cascades
CWD: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_openai_math_ns/astra_twopass_analytic_theorem`
DO NOT run `lake build`. Pure stdlib exact `int`/`Fraction` Python!

## Context (READ TARGETED SLICES FIRST)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/vibe_swarm_mistral_dec31_def_physics_blitz/DEF_CERT_STABILITY_STUDY.md` (specifically the open analytic sufficiency flag on M1 two-pass `M = U^-1 D U D`)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_openai_math_ns/definition_convergence/OPERATOR_CONVERGENCE_ATLAS.md` or `DEFINITION_DEC31_CONVERGENCE_ATLAS.md` (check exact Wick-Bernoulli prefactor `16` vs `4`!)

## Four Concrete Frontier Theorem Goals (PROVE OR FALSIFY WITH MINIMAL COUNTEREXAMPLE!)
1. **THEOREM 1 (Exact Analytic N&S Criterion for Uniform-Diagonal Two-Pass Contraction `M = U^-1 D U D`):**
   For arbitrary invertible real `2x2` matrix `U = [[a, b], [c, d]]` (`Delta = ad - bc != 0`) and ALL diagonal contractions `D = diag(r, t)` with `0 < r, t <= 1`:
   - Earlier work grid-certified (67,988 points) that `sup_{0 < r, t <= 1} ||U^-1 D U D||_2^2 = max(1, c_1, c_2)` where `c_1, c_2` are the degenerate corner limits (`(r, t) -> (1, 0)` and `(0, 1)`), leaving the **global analytic sufficiency proof** open!
   - Either **PROVE analytically** (via exact algebraic factorization of `I - M^T M >= 0`, Sylvester minor `det(I - M^T M) >= 0`, Schur complement, or exact polynomial SOS / rational positivity identity over `(r, t) in (0, 1]^2`) that `max(c_1, c_2) <= 1` IS globally necessary AND sufficient for `||U^-1 D U D||_2 <= 1` for EVERY `(r, t) in (0, 1]^2` — OR **FIND an explicit exact rational counterexample `(U, r, t)`** where `max(c_1, c_2) <= 1` yet `||U^-1 D U D||_2 > 1`!
   - Also determine the exact analytic N&S criterion for `sup_{0 < r, t <= 1} rho(U^-1 D U D) <= 1`!
2. **THEOREM 2 (Exact Single-Pass vs Two-Pass Wick-Bernoulli Factorization & Erratum Check on `definition_convergence`):**
   - Derive from scratch the exact `sinh` / Wick-Bernoulli `K(-1; u) = u^2 / sinh^2(u)` threshold for BOTH:
     (a) Single-pass `R = U^-1 D U` (`U = [[1, s], [0, 1]]`, `D = diag(e^{-nu l_1}, e^{-nu l_2})`), checking the EXACT prefactor (`4` vs `16`!) against `(r=3/5, t=5/13) -> |s|=24/7`!
     (b) Two-pass `M = U^-1 D U D`, deriving its exact closed-form threshold in `sinh` and `K(-1; .)` including the exact `e^{(l_2 - l_1) nu}` factor and odd powers of `nu`!
   - Check `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_openai_math_ns/definition_convergence/DEFINITION_DEC31_CONVERGENCE_ATLAS.md` and `verify_definition_dec31_convergence.py` line-by-line to state with 100% surgical precision whether `[REDACTED_SECRET:private_org_ref]#67` needs an erratum patch (and give the exact line diff if so!).
3. **THEOREM 3 (Exact Necessary & Sufficient Bandpass Dwell-Time Characterization):**
   For `M_k = (U^-1 D^k U) D^k` (`r = v^a, t = v^b`, `0 < v < 1`, `a > b > 0`, shear `U = [[1, s], [0, 1]]`):
   - Prove the exact algebraic characterization of the **Bandpass Dwell Paradox** (contractive for small `k`, expansive on a finite interior window `k_min <= k <= k_max`, contractive again for `k > k_max`) in terms of the exact continuous function `f(x) = ||M(x)||_2^2` (or `det(I - M^T M)`), finding the exact maximum over `x > 0` and exact sharp critical shear `s_*(a/b)`!
4. **THEOREM 4 (Exact `d = 3` Non-Normal Cascade & Alternating-Transport Bound):**
   Extend Theorem 1 / Theorem 3 to `d = 3` nilpotent shear `U = exp(s N)` (or `I + s N + (s^2/2) N^2`) and general `3x3` upper-triangular shears: find whether `d = 3` strictly lowers the critical shear threshold vs `d = 2` (exact rational ratio!) and whether multi-band dwell windows exist or are algebraically forbidden!

## Deliverables (in CWD, spotless & PR-ready)
- `TWOPASS_ANALYTIC_THEOREMS.md` (complete self-contained rigorous proofs / minimal counterexamples + exact erratum verdict for `definition#67` + `NO_FORCED_LINK` boundaries)
- `verify_twopass_analytic_theorems.py` (exact `int`/`Fraction`, zero bare `assert`s, zero floats in exact claims, matched nulls, 3-mode byte-identical, `0 B` stderr, `PYCACHE=0`)
- `SOP27_WHY_PEEL_TWOPASS_ANALYTIC.md` (with mandatory T1–T4 false-bedrock sieve)
- `SHA256SUMS.txt` (`sha256sum -c` PASS) and `TWOPASS_ANALYTIC_RECEIPT.md` (`<= 25L`).
Keep all files free of internal campaign IDs, model/CLI names, and `/home/` host paths.
