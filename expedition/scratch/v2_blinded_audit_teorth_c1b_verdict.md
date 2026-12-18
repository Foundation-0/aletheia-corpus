# Referee report: C_{1b} bounds (teorth_c1b, commit 4b53d42)

**Scope.** I read every source and README file: `README.md`, `lower/{README.md, check.py, oracle.py}`, `upper/{README.md, verify.py, scan.c, ntt.cpp}`. I ran nothing. Two inputs were not inspected:
- `lower.zip` is the certificate data (149 guard rows, B matrices, grid, receipt). It is downloaded at replay time (`lower/README.md:14`) and is not in the repo.
- The upper `.xz` files are opaque.

So I checked the logic and the code paths. I did not reproduce any of the reported numbers: S<1, the lifts, the 62,882 positive margins, or the upper peak.

## Lower bound (C_{1b} > 0.380683413)

**Cubic and Bernstein lemma: correct.**
- **Controls.** Every control in `check.py:72-92` matches the Hermite form P(0), P(0)+P'(0)/3, P(1)−P'(1)/3, P(1). I checked each one against Lagrange derivative stencils:
  - interior: (−2l−3a+6b−r)/6 and (−l+6a+15b−2r)/18;
  - left boundary: (−11a+18b−9c+2d)/6;
  - right boundary: the mirror image.
  
  `oracle.py:188-204` uses different derivative formulas and its self-test checks exactness on cubics (`oracle.py:451-456`).
- **Positive-part bound.** Bernstein basis functions are nonnegative, sum to 1, and each integrates to 1/4. Jensen then gives ∫₀¹P₊ ≤ ¼Σ(bᵢ)₊ and ∫|P| ≤ ¼Σ|bᵢ|. This is valid.
- **Remainder.** The remainder is f⁽⁴⁾/24·h⁴·∏(u−uᵢ). Shifted, the node offsets are z∈[1,2] (interior), [0,1] (first cell) and [2,3] (last cell), all inside [0,3]. On [0,3], |z(z−1)(z−2)(z−3)| = |(z²−3z+1)²−1| ≤ 1. The fourth-derivative bound B_K = Σ|c_t|t⁴ is correct, because the quadratic part has zero fourth derivative.
- **Sample error.** The true largest absolute coefficient sum of a control is 36/18 = 2, not 4. This only makes the code more conservative.
- **Constants needed versus used.**
  - T = ∫₀²X₊ needs 4E + B/(12n⁴). `check.py:193` uses 8E + B/(8n⁴); `oracle.py:285` uses 8E + B/(12n⁴).
  - F = ½∫|W| needs E + B/(48n⁴). `check.py:194` uses 2E + B/(32n⁴).
  
  Both are valid upper bounds.
- **Steps.** The subadditivity steps are added as constants to all four controls. This is valid because the basis is a partition of unity and the steps are constant on open cells (d | n, `check.py:98,166-180`). The interpolation itself uses only smooth samples.

**Reduction: re-derived wherever the repo contains enough to do so.**
- D_o(2−x) = D_o(x), d ≤ x/2, and ∫₀¹d ≤ μ−¼ (using ∫₀²E = ½). All three check out.
- Re-part of the Fourier identity: Re Ĉ = s² − |f̂−s|², with U_t = Re(f̂−s). V_t = ∫D_oψ_t agrees with Im(f̂−s) up to sign, and sign is irrelevant because only V² and the reflection-normalised V3 goal enter.
- sup over E∈[d, μ−d] gives XE + X'E' ≤ (μ/2)(X+X'+G) − dG, and ∫WH ≤ F because |H| ≤ ½. Together these give I ≤ μT + F − ∫Gd when Z=0, which is the guard case (`check.py:185`).
- Tangent rows: w(U−u)² ≥ 0. Chord rows: the slack identity −pU²+βU = plr + ql − br + slack(U) holds for all U, so retargeting is exact (`check.py:158,417-421`; `oracle.py:109-112`).
- Moment atom: ρ* = ⌈−γ/2⌉ ≥ −γ/2 and φ* = 4 give Y* = m (`check.py:224`).

**Charged lift: correct.**
- The chain is: triangle inequality → ‖BV‖² ≤ S·A → Cauchy–Schwarz with weight (G+e) → ∫Σpr²/(G+e)·d ≤ (1−S)/ε·∫(G₀+4e−6)d < 1−S → √(SA) + √((1−S)B) ≤ √(A+B).
- The units in `check.py:255-266` (sq/(D(BASE·D²)²) against g/den) are consistent.
- `safety` is truncated downward (`check.py:254`).
- The (G₀ + 4e−6) budget: 4e−6·(c₀−¼) ≤ 2e−6·c₀, matching `check.py:345`.
- The cell index map i ↦ n−1−i for the argument 1−x is right (`check.py:252`).
- M is a valid bound on ∫e·d using d ≤ min(x/2, μ/2) per cell (`check.py:268-275`).

**Rational, Taylor and rotation arithmetic: sound.**
- Truncated Taylor coefficients give |ζ̃ − BASE·e^{iu}| ≤ √2. Floor rounding adds at most √2. So each step costs at most ≈2.9 + 2E/BASE ≤ 10/BASE while E ≤ 1, and `check.py:61` enforces 20n/BASE ≤ 10⁻¹⁸.
- No floats reach any acceptance test. `oracle.py:35` rejects floats in the JSON.
- `fixed()` throws on any non-integer.
- `require` is a plain function, not `assert`, so `-O` does not disable it.

**Box cover: sound.**
- Axis contiguity, containment of each chunk, volume equality and pairwise-disjoint interiors together give a closed cover. A relatively open subset of the box with measure zero is empty.
- Cuts must be strictly interior and both children are closed.
- Each margin is an integer, so `floor(required)` at `check.py:422` is exact rather than optimistic.
- Concavity per axis puts the minimum at an endpoint, since p ≥ 0 is enforced at `check.py:156`.
- The oracle independently cancels signed corners (`oracle.py:46-88`).
- U_t² ≤ ½ + 1/(4t) < 9/16 for t ≥ 23, so the closed edges [−¾, ¾] are safe.

**Uniform c' > c.** There are finitely many leaves, every margin is strictly positive, b > 0, and the margins are affine in c. So some c' > c also works, and the strict bound follows.

## Upper bound (C_{1b} < 0.380854886788634912): correct
- **Range and mass.** 0 ≤ Hᵢ ≤ D: the inputs are uint64 with an h ≤ D check (`scan.c:34`, `ntt.cpp:48`, `verify.py:34`). 2ΣHᵢ = ND is checked in `scan.c:39` and `ntt.cpp:51`. This gives ∫f = ∫g = 1.
- **Overlap formula.** Overlap at x = 2k/N is 2T(k)/(ND²), with SCALE = (N/2)·D² (`verify.py:14`).
- **Piecewise linearity.** For x = 2(k+u)/N, the overlap is (1−u)C_k + u·C_{k+1}, with C(±2) = 0. Out-of-range terms are dropped, which matches g = 0 outside [−1,1]. So the grid maximum is the supremum.
- **Shift convention.** H_i(D−H_{i+k}) matches g(t+x). Both signs of k are scanned (2N−1 shifts), so the convention does not affect the supremum.
- **GMP scan.** `scan.c:36-37,59` gives coeff[N−1+k] = ΣH_i(D−H_{i+k}). Each coefficient is at most N·2¹⁰⁵ < 2¹²⁸ because N < 2²³, so the base-2¹²⁸ digits are exact.
- **NTT scan.**
  - 2²⁴ ≥ 2N−1, so there is no wraparound.
  - The five moduli are checked prime by trial division.
  - Each root is checked to have order exactly 2²⁴.
  - CRT range: m·q > cap.
  - The prefix and suffix sums are correct (`ntt.cpp:187-194`).
- **Final checks.** The peak and runner-up are re-summed directly in both programs. The result is checked unique. The ceiling satisfies Fraction < CEILING (`verify.py:132`).
- **Arithmetic I re-checked.** The decrease equals (PARENT−FINAL)/4 over SCALE/4, and the last digits of the denominator match 3506176·2¹⁰⁶.

## Code vs proof
- **Indexing.** No off-by-one found: stencils at cells 0 and 2n−1, offsets of length 2n, `g[k=2n−1−j]`, the W/Z reversal, and `values[i]` against `sq[n−1−i]` all line up.
- **Missing factors.** No missing ½ or ¼. The factors 72n and 144n in the guard, and 4n in the trapezoid branch, follow from ¼ per Bernstein basis function, 1/18 scaling, ½ in T or F, and cell width 1/n.
- **Floats.** No float leakage in either half.
- **Checker agreement.** Both lower checkers enforce every hypothesis I identified: c ≤ 0, w, p, lw, rw ≥ 0, R = 0, Z = 0 and v = 0 in guards, and d | n.

## Critical gaps
None found.

## Minor fixes
1. `lower/README.md:73` and `lower/oracle.py:212`: the comment that each control's absolute coefficient sum is "at most four" is loose; the true maximum is 2 (36/18, from `check.py:79-80`). This is harmless but should be stated exactly.
2. `lower/README.md:23,34,42`: several steps are only cited, not derived:
   - the tangent/secant/conditional/subadditivity rules, including E(ky) ≤ kE(y);
   - the reflection/exchange normalisations (U₃.₁₄ ≥ 0, m ≥ 0, V₃.₁₄ ≥ 0 applied in sequence);
   - the odd1/odd2/V3/low/high branch logic.
   
   These rest on Astra2026 §2–4 and NW2026L, which are not in the repo. Give exact lemma numbers or add an appendix. Apart from the steps re-derived above, the lower verdict depends on these citations.
3. `lower/check.py:390-393`: if a receipt chunk lies outside every base cell, the code relies on PEP 479 turning `StopIteration` into `RuntimeError`. Replace this with an explicit `require`.
4. `lower/check.py:422` and `lower/oracle.py:383`: flooring the required threshold is sound only because the margin is an integer. Add a comment or assertion saying so.
5. `lower/check.py:59-60`: the comment's per-step constants are off (rounding error is at most √2 per step, not 2/BASE). The enforced bound of 10/BASE per step still holds; fix the comment.
6. `lower/README.md:14`: the 149 guard rows and the B matrices sit in an external archive. It is SHA-pinned, but it should be vendored or mirrored so the audit can be reproduced. The numeric checks (S<1, lifts, 62,882 positive margins) are unreproduced here.

VERDICT_C1B_LOWER: PASS_WITH_MINOR_FIX
VERDICT_C1B_UPPER: PASS
CRITICAL_GAPS_COUNT: 0
MINOR_FIXES_COUNT: 6

1. (minor) `lower/README.md:73`, `lower/oracle.py:212`: the stated coefficient sum of 4 should be 2.
2. (minor) `lower/README.md:23,34,42`: the inherited reduction lemmas need exact citations or a self-contained appendix.
3. (minor) `lower/check.py:390-393`: replace the implicit `StopIteration` with an explicit containment `require`.
4. (minor) `lower/check.py:422`, `lower/oracle.py:383`: document that the floor is exact because margins are integers.
5. (minor) `lower/check.py:59-60`: correct the rotation-error comment (√2 rounding per step).
6. (minor) `lower/README.md:14`: vendor or mirror `lower.zip` so the data-dependent claims can be reproduced.
