You are a world-class mathematician and Lean 4 formalization specialist working ONLY in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi272_opus56_math/delsarte`.

OBJECTIVE (TWO PRONGS - WRITE & VERIFY EARLY, DO NOT TIMEOUT):
We want a standalone, zero-import pure-Init Lean 4 certificate library AND an exact rational Python frontier solver for Delsarte spherical-code / kissing-number linear programming bounds and open low-dimensional kissing-number tightening (`d = 5, 6, 7`).

PRONG 1 - STANDALONE PURE-INIT LEAN 4 (`DelsarteKissingBounds.lean`):
Write `DelsarteKissingBounds.lean` with ZERO imports (`0` Mathlib, pure Lean `Init` compiled via `~/.elan/bin/lean DelsarteKissingBounds.lean`):
1. Define exact rational Gegenbauer polynomials `P_k^{(d)}(t)` (using `Int` numerator/denominator pairs or exact integer-scaled polynomials `Q_k^{(d)}(t) = c_k * P_k^{(d)}(t)` with explicit positive denominators so all arithmetic stays exact in `Int`/`Nat` with ZERO floats!).
2. Prove the exact **Delsarte Positive-Definiteness Reduction / Linear Programming Master Lemma** for finite spherical codes: given a finite matrix `G` of inner products (`G_{ii} = 1`, `G_{ij} <= 1/2` for `i != j`) and a polynomial `f(t) = f_0 + sum_{k=1}^m f_k P_k^{(d)}(t)` with `f_0 > 0`, `f_k >= 0` (for `k >= 1`), and `f(t) <= 0` for all `t in [-1, 1/2]`, prove algebraically that if each matrix `[P_k^{(d)}(G_{ij})]` has nonnegative total sum `sum_{i,j} P_k^{(d)}(G_{ij}) >= 0`, then:
   `N * f_0 <= f(1)` (or in integer-cleared form `N * num(f_0) * den(f(1)) <= num(f(1)) * den(f_0)`), giving the exact upper bound `N <= floor(f(1) / f_0)`!
3. Prove the exact **nonnegativity on `[-1, 1/2]`** via explicit Sum-of-Squares / factored polynomial identities (NO approximate floating-point intervals! Exact polynomial algebraic identities like `-f(t) = (t - 1/2) * ...` or `(1 - 2t) * (t + 1) * S(t)^2 >= 0` over `Int`/`Rat`!) for BOTH famous sharp milestones:
   - **`d = 8`: `K(8) <= 240`** (exact degree-6 Odlyzko-Sloane / Levenshtein polynomial `f_8(t) = (t+1)(t+1/2)^2 t^2 (t-1/2)`, verifying `f_8(1)/f_0 = 240`, all Gegenbauer coefficients `c_k >= 0` explicitly, and `f_8(t) <= 0` on `[-1, 1/2]` by exact factored sign proof!).
   - **`d = 24`: `K(24) <= 196560`** (exact degree-10 Odlyzko-Sloane / Levenshtein polynomial `f_24(t) = (t+1)(t+1/2)^2 (t+1/4)^2 t^2 (t-1/4)^2 (t-1/2)`, verifying `f_24(1)/f_0 = 196560`, all Gegenbauer coefficients `c_k >= 0` explicitly, and `f_24(t) <= 0` on `[-1, 1/2]` by exact factored sign proof!).
   - Also certify the classical Delsarte LP rational polynomial upper bounds for **`d = 3` (`<= 13`), `d = 4` (`<= 25`), `d = 5` (`<= 46`), `d = 6` (`<= 82`), `d = 7` (`<= 140`)** (or tighter exact rational degree-`D` Delsarte LP polynomials with explicit exact SOS/factorization certificates on `[-1, 1/2]`)!
4. Guard EVERY main theorem with `#guard_msgs in #print axioms <thm>` (aiming for `[]` or `[propext]` ONLY, ZERO `sorry`, ZERO `axiom` declarations, ZERO `Classical.choice`!).

PRONG 2 - EXACT PYTHON VERIFIER & OPEN FRONTIER PROBE (`verify_delsarte_kissing.py`):
Write a clean, exact `fractions.Fraction` / `int` script (ZERO floats in any check or certificate, ZERO bare `assert` statements - use explicit `if not cond: raise SystemExit(...)`, must pass 3-mode R4 parity: `-I -B`, `-I -O -B`, `-I -B -W error` byte-identically):
1. Independently compute exact rational Gegenbauer expansions of `f_8`, `f_24`, and optimal rational Delsarte polynomials for `d = 3..10` (plus verify `E_8` 240-vector root system inner products `{-1, -1/2, 0, 1/2, 1}` achieve equality `N = 240` with exact complementary slackness at every root of `f_8`!).
2. **Open Frontier Probe on `d = 5, 6, 7` (honest N1/N2 investigation):**
   - Test exact rational **2-point Delsarte LP** vs **antipodal/zero-sum + angular-gap / forbidden-interval cuts** (e.g., if a configuration in `d = 5` has `N = 44` or `45` points, what exact rational constraints on pair inner-product multiplicities and spherical-cap packing densities are forced by exact rational Delsarte dual polynomials + Musin's extension `f(t) <= 0` on `[-1, -t_0]` relaxed to `t_0` with exact cap-count compensation?).
   - Explicitly test whether **Musin-style exact rational polynomials** (`f(t)` allowed positive on `[-1, -t_0]` with explicit exact rational upper bound on the number of points in the antipodal cap `x . y < -t_0`) tighten `d = 5` below `46` (`45` or `44`?) or `d = 6` below `82` (`<= 80` or `<= 78`?) using pure exact `Fraction` certificates! Report honestly what exact bound you certify (and whether it matches classical Odlyzko-Sloane / Musin / Bachoc-Vallentin or beats any existing 2-point / Musin bound).

PRONG 3 - HONEST REPORT (`REPORT_LPI272G_DELSARTE.md`):
Write a concise report (<= 45 lines, ZERO em dashes U+2014, ZERO en dashes U+2013) listing:
- Exact Lean 4 verification receipt (`~/.elan/bin/lean DelsarteKissingBounds.lean`, theorem count, axiom audit).
- Exact 3-mode R4 Python receipt (stdout SHA-256, checks passed, exact certified upper bounds for `d = 3..8, 24` and Musin antipodal-cap tightening results for `d = 5, 6, 7`).
- Honest novelty classification (`N0` classical Odlyzko-Sloane/Levenshtein/Musin/Bachoc-Vallentin prior art vs `N1` standalone zero-import Lean 4 exact certificates + exact rational Musin/Delsarte probes vs `N2` if and only if a genuinely new world-record bound is certified).

EXECUTION DISCIPLINE:
- Write `verify_delsarte_kissing.py` first (~2 min) to compute exact rational coefficients and verify all polynomial identities before encoding them into Lean.
- Compile `DelsarteKissingBounds.lean` incrementally via `~/.elan/bin/lean DelsarteKissingBounds.lean` so you finish comfortably under 900s.
- Keep everything strictly inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi272_opus56_math/delsarte`.
