# Wave 3B (Independent Cross-Family Audit): SOP-27 Why-Peel + Exact-Q Quantitative Falsifier on the 6 Unopened Historical Doors

## Objective
Perform an **independent cross-family recursive SOP-27 Why-Peel + T1-T4 False-Bedrock Sieve** AND build an **exact-Q quantitative falsifier** (`verify_6doors_why_peel.py`) explaining WHY 1,000-year-old scroll/abacus operators repeatedly emerge as exact algebraic boundary laws of 21st-century spectral, conic, finite-field, and resolvent problems — and quantifying EXACTLY how much of that emergence is **genuine structural inevitability** vs **low-degree small-height coincidence**!

Read first:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi293_historical_operator_trace/ASTRA_UNOPENED_DOORS_STUDY.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi293_historical_operator_trace/ALG_SIEVE_RESULTS.json`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi293_historical_operator_trace/MATCHER_RESULTS_FULL_59x18.json` (summary/top hits only)

## Deliverables in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi294_doors_deep_strike/`

### 1. `verify_6doors_why_peel.py` (3-Mode R4 Exact-Q Quantitative Falsifier)
Zero bare `assert`s (`if not cond: raise RuntimeError(...)`). Pure Python standard library (`fractions.Fraction`, `math`, `itertools`, `json`). Must produce bit-identical stdout across `-I -B`, `-I -O -B`, `-I -B -W error`, and include `--tamper-test` (`>= 5` distinct failing tampers!).

Implement and verify **FOUR quantitative exact-arithmetic experiments** testing the core hypothesis ("Historical Arithmetic-Scarcity -> Low-Codimension Boundary / Small-Conductor Selection"):
1. **Experiment A — Cubic Galois / Discriminant Null Background (T1 Quantitative Sieve):**
   Enumerate ALL primitive monic cubics `x^3 + a*x^2 + b*x + c` over integers with bounded height `|a|, |b|, |c| <= 4` (729 polynomials; filter irreducible over `Q` via rational root test!).
   Compute exact integer discriminant `Delta = a^2*b^2 - 4*b^3 - 4*a^3*c - 27*c^2 + 18*a*b*c`, test whether `Delta` is a perfect square (`C_3` abelian Galois group vs `S_3` generic non-abelian!), and compute the exact fraction:
   - What exact fraction of bounded-height irreducible cubics are `C_3` (abelian, square discriminant) vs `S_3`?
   - What exact fraction are ramified at a SINGLE prime `p` (`Delta = p^2` or `p^4`, like al-Buzjani / `C_7` at `p = 7` with `Delta = 49`, or al-Biruni's nonagon `x^3 - 3x + 1` at `p = 3` with `Delta = 81`)?
   - What exact fraction have a repeated root (`Delta = 0`, tangency cusp like Khayyam / Sharaf al-Din al-Tusi / 3D Gram envelope boundary)?
   This gives the **EXACT finite-population baseline** proving whether our `hist_alg_sieve` hits (`C_7 = al-Buzjani`, `al-Kashi` separation, cusp hits) are rare arithmetic needles or common low-degree collisions!
2. **Experiment B — Discriminant Squarefree Conductor Separation Test (Tier-3 Sieve Upgrade):**
   On all `poly` objects in `ALGEBRAIC_OBJECTS_PURE_MATH.json`, compute exact integer discriminant `Delta` (via exact Sylvester resultant over `int`!) and its squarefree prime support / conductor.
   Verify quantitatively:
   - Does adding exact `(Galois_type, ramified_prime_set)` cleanly separate `al-Kashi` (`sin 1 deg` trisection) from `al-Buzjani` (`C_7` heptagon) AND from random `C_3` cubics, while keeping `buzjani_heptagon_cubic == c7_spectral_minimal_cubic` locked with probability `< 10^{-3}` under bounded-height null?
   - What happens on cusp cubics (`Delta = 0`): do ALL double-root cubics collapse into ONE equivalence class (`T1` warning!), proving that cusp collisions require an EXTRA invariant (namely the **cross-ratio / single-to-double root shift invariant** `r_single - r_double` normalized by scale, or the exact **margin ratio** `M(x_*) / leading`) to separate genuine ancestry from generic double-root inevitability?!
3. **Experiment C — Divided-Power vs Monomial Rank Collapse Over `F_p` (Door 4 Extension):**
   Generalize Door 4 (Shen Kuo) across primes `p in {2, 3, 5, 7, 11}` and degree bounds `D in {p-1, p, 2*p-1, 2*p}`:
   Verify exact rank over `F_p` of:
   - Monomial evaluation matrix `[n^k mod p]` (saturates permanently at `min(D+1, p)` because `n^p - n = 0`!),
   - Divided-power / Shen Kuo binomial matrix `[C(n, k) mod p]` (NEVER saturates: reaches full rank `D+1` up to `n < p^2` by reading base-`p` Lucas digits `n_0, n_1`!),
   - AND exact verification of Lucas's theorem carry-operator orthogonality: `Delta^p C(n, k) = C(n, k-p)` over `Z` AND over `F_p`, proving why `b = p` kills monomial finite differences (`Delta^p (n^p) = p! = 0 mod p`) while leaving Shen Kuo's binomial finite differences non-zero (`Delta^p C(n, p) = 1 mod p`)!
4. **Experiment D — Cayley Resolvent Contraction vs Spectral Condition Number (Door 3 Structural Law):**
   Verify over exact `Fraction` that for `M = I + A` with eigenvalues `lambda > 0`, the Madhava-Nilakantha operator `T = A (2I + A)^{-1} = (M - I)(M + I)^{-1}` is the **exact Cayley involution** mapping `(0, infinity)` bijectively onto `(-1, 1)` with exact error decay `| (lambda - 1)/(lambda + 1) |^j`, and verify exact comparison against plain Neumann `|lambda - 1|^j` (divergent for `lambda >= 2`) and optimal Chebyshev contraction `((sqrt(kappa)-1)/(sqrt(kappa)+1))^j` (proving algebraically over `Q` where Chebyshev strictly dominates unaccelerated Cayley whenever `kappa > 1`!).

### 2. `ASTRA_LPI294_6DOORS_WHY_PEEL.md` (5-Layer SOP-27 Why-Peel + T1-T4 Sieve)
Public-ready, crisp technical prose (ZERO internal IDs like `LPI-*`/`SOP-*`/`Track S*`, ZERO `/home/` paths, ZERO private repo references!):
- Peel 5+ layers on:
  1. Coarse 24-bit hand tags (`0` Holm hits) vs exact algebraic DNA (`7/308` stratified Holm hits) — information-theoretic & algebraic explanation.
  2. Why Doors 1, 3, 4, 6 opened vs why Doors 2 & 5 cleanly obstructed/separated — exact algebraic classification table.
  3. The **"Arithmetic-Scarcity -> Low-Codimension Boundary Selection" Principle** (plus Future-Back Inversion): why pre-modern scroll/abacus calculation constraints force classical operators onto exact abelian/cyclotomic conductors, symmetric boundary cusps, and integer-valued divided-power lattices that remain universal boundary strata of modern high-dimensional spaces.
  4. **Mandatory T1-T4 False-Bedrock Sieve** backed by exact numbers from Experiments A-D:
     - **T1 (Low-Degree Inevitability):** Report the exact bounded-height cubic fractions from Experiment A (`C_3` vs `S_3`, single-prime ramified, `Delta = 0` cusp collapse) — explicitly warning where `Delta = 0` double-root hits are generic unless sharpened!
     - **T2 (Representation / Basis Fragility):** Monomials collapse mod `p` while binomials don't; `hist_op_matcher` tags collapse while exact invariants survive; scaling/translation changes coefficients while preserving projective invariants.
     - **T3 (Hard Classical Walls):** Non-abelian `S_4/S_6` Galois obstructions (Door 2), incompatible group actions (Door 5), non-commutative/skew matrix obstructions, high-dimensional cone interiors (`DNN \ CP`), and Chebyshev square-root speedup beating unaccelerated Cayley resolvents for large `kappa` (Experiment D).
     - **T4 (Actionable Tier-3 Sieve Upgrade):** Exact integer-arithmetic invariants to add to `hist_alg_sieve` v2 (exact discriminant prime conductor + cusp scale-free root ratio + `F_p` divided-power/Lucas valuation profile!).
- Audit `ASTRA_LPI294_6DOORS_WHY_PEEL.md` with:
  `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_blog_writeups/audit_hygiene.py [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi294_doors_deep_strike/ASTRA_LPI294_6DOORS_WHY_PEEL.md`
  Confirm `ok=True`!

### 3. Receipt
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi294_doors_deep_strike/RECEIPT_WAVE3B_ASTRA.md` (`<=18` lines) with file paths, SHA-256s, 3-mode R4 bit-identical SHA-256, tamper count, exact Experiment A-D numbers, and `audit_hygiene.py` verdict.
