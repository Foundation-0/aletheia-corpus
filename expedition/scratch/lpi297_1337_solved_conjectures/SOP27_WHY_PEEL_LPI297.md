# SOP-27 Why-Peel | LPI-297

Covers `DELTA_REPORT.md` and `ALG_SIEVE_FIELD_TEST_REPORT.md`. The tests are those used in LPI-276: **T1** prototype or bug split, **T2** change of basis or representation, **T3** dual, quotient or inversion, **T4** explicit certificate, or else an open boundary.

## Peel A. #616: why 1/(5+10⁻⁸)?

1. **Why is the bound below 1/5?** If τ>t and r+2 ≤ (5+10⁻⁸)t, the proof finds four edges with empty intersection and too small a union, which contradicts the local condition.
2. **Why do those edges exist?** Near coefficient 1/5, many edges nearly contain one of three structured sets. A split symmetry then forces the bad quadruple. Our PR #188 meets the same place as an LP: pentagon and six-edge patterns survive at r=5t.
3. **Why does the LP not see this?** It records intersection sizes for a few edges. Upstream compares representatives across the whole family, which is global information.
4. **Why only 10⁻⁸?** The argument is a stability argument, so the saving is what remains after its error terms. The first version gave 10⁻²⁸. Making the errors linear in t gave 10⁻⁸ with the same underlying idea.
5. **Why not 3/16?** Nothing in the argument refers to the 3/16 construction. It excludes a neighbourhood of 1/5 and does not describe the optimum.

| Test | Verdict |
|---|---|
| T1 | **The number 10⁻⁸ is an artifact.** It moved by 10²⁰ between versions. The strict inequality below 1/5 is real |
| T2 | Survives: LP and set-family forms agree that 1/5 is where local counting stops |
| T3 | LP duality gives no more: the r=5t points remain feasible. Exclusion needs the global step |
| T4 | **Certified:** coefficient strictly below 1/5 (Lean, standard axioms). **Open:** everything in [3/16, 1/(5+10⁻⁸)] |

Neither 1/5 nor 1/(5+10⁻⁸) is bedrock. It is not a discharging transition either: only 16/500000001 of the gap closed.

## Peel B. #361: why did sparse Freiman 3k−3 stall the interior?

1. **Why was Lean conditional?** `Erdos361OddTarget.lean` took `FreimanSparseLemma` as a hypothesis because Mathlib lacks it.
2. **Why does the proof need it?** After Roth's theorem removes unpopular elements, the rest must generate t unless all are even. That needs |A+A| ≥ 3|A|−3 when A is sparse in its interval with gcd 1.
3. **Why was it thought hard?** The usual proof reduces modulo the largest element and applies Kneser's theorem, also absent from Mathlib.
4. **Why is it available after all?** The same upstream repository proves Kneser for ℤ/l in `PlagneExactOrder.lean`. The two files had never been joined. `FreimanSparse.lean` joins them: reduce mod l, take the stabilizer H of B+B, and use Cauchy–Davenport on the one coset that B+H misses.
5. **So what is the real boundary?** For q≥3, Lev's multiple-addition theorem in Lean. For every q, an explicit threshold, because the argument passes through Roth's theorem or compactness.

| Test | Verdict |
|---|---|
| T1 | **The stall was an artifact**, a missing import rather than a mathematical obstruction |
| T2 | Survives: the integer sumset problem becomes a stabilizer problem in ℤ/l |
| T3 | Reflection x→t−x gives half-density bounds only. It does not replace the sumset step |
| T4 | **Certified:** odd-target theorem, unconditional, `leanchecker` 0. **Open:** Lean for q≥3, thresholds, and Q3 for even n between 114 and that unknown threshold |

The gcd condition is essential: {0,2,4,6,8} violates 3k−3 and is a tamper test in the verifier.

## Peel C. Do the finite matches share one bedrock?

1. **Why do they look alike?** Each reduces to a small symmetric integer matrix with repeated eigenvalues.
2. **Why repeated eigenvalues?** The reason differs by case:
   * C₅ and C₇: reflection symmetry pairs the characters ω and ω⁻¹.
   * H₄ and F: both are trace-zero involutions up to scale.
   * FCC/BCC: both Grams lie in span{I,J}, and duality inverts eigenvalues.
   * Bell–Skandera: no repetition is involved. The input is real-rootedness.
3. **Why do Horn and the pentagon Gram follow from C₅?** Because A²+A−I=J, so span{I,A,J} is closed under multiplication.
4. **Why does C₇ behave differently?** A² leaves the span: rank{I,A,J,A²} is 3 for C₅ and 4 for C₇. C₅ is strongly regular and C₇ is not, so one linear solve finds every C₅ relative but C₇ needs polynomial factors.
5. **What is left in common?** Only that symmetric matrices diagonalize. That is true of every example and so explains none of them.

| Test | Verdict |
|---|---|
| T1 | Identities are real. C₅, C₇ and H₄ were *selected* small instances, so they give no discovery rate |
| T2 | "H₄ = 3I+F" fails entrywise. The true statement is H₄P=2PF with det P=8 |
| T3 | Survives for C_n (quotient by the constant vector) and FCC/BCC (inversion to 4I) |
| T4 | **A single "Gram-spectral bedrock" is false bedrock.** Certified instead are four separate facts: the C₅ algebra, the C₇ factorization, the involution similarity and the dual Gram pair. Bell–Skandera is a fifth, about positivity |

## Peel D. Why did `alg-sieve` v1 catch C₅ and miss the C₇ cubic?

1. **What happened?** C₅ against our C₅ scored 88. C₇ adjacency against our C₇ adjacency **also scored 88**. The miss was C₇ adjacency against our stored *cubic*: score 8, class `none`, both adjusted p-values 1.
2. **So is it C₅ against C₇?** No. It is matrix-to-same-matrix against matrix-to-factor. I expect C₅ against x²+x−1 would miss too, but did not run it.
3. **Why does a factor miss?** Degrees are 7 and 3. The comparison slots assume like-for-like degree and repetition, and v1 has no exact gcd or quotient step.
4. **Why does that matter here?** Reflection symmetry makes the characteristic polynomial (x−2)m(x)², while a human stores m(x), the minimal polynomial of 2cos(2π/7). The natural object is the reduced factor.
5. **Why were Horn and the pentagon not explained either?** They passed the nulls, but v1 labelled them only `D` and `none`. It has no solver for B=aA+bI+cJ, so it flagged a relation it could not state.

| Test | Verdict |
|---|---|
| T1 | **Tool artifact.** The miss is a missing gcd step and says nothing about the mathematics |
| T2 | The relation survives: adjacency and cubic describe one operator |
| T3 | Quotient by constants, then by reflection, takes degree 7 to degree 3 |
| T4 | **Certified** by exact division: χ(C₇)=(x−2)(x³+x²−2x−1)². The v1 class `none` is false bedrock. Acceptance test: return the cubic with multiplicity 2 |

**Related v1 limits.** Dukes row 10 (degree 9, largest coefficient 1,309,315) exits with an `__int128` remainder overflow. T1: arithmetic width, unrelated to the factor miss. The 12 pooled-only Laderman hits are the opposite failure, credit for shared *missing* data. A `none` or a hit from v1 therefore needs an exact witness before it is used.

## Bottom line

| Claim | Status |
|---|---|
| 10⁻⁸ is meaningful | False bedrock (T1) |
| Freiman 3k−3 blocks odd-target #361 | False bedrock (T1), now removed |
| One Gram-spectral bedrock unites the hits | False bedrock (T4) |
| v1 `none` on the C₇ cubic | False bedrock (T1) |
| #616 coefficient <1/5, odd-target #361, the finite identities | Certified |
| #616 optimum, #361 thresholds, Lean for q≥3 | Open |
