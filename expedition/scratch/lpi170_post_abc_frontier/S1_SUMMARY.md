# S1 | Internal engine and rational abc
Lean 4.36.0 compiled both files. All 10 individual leanchecker -v replays exited 0 (2 S1 and 8 cached imports).
All 23 public theorems print exactly [propext, Classical.choice, Quot.sound]. No extras. **Proper-subset test fails for all 23.**
Both sources have zero forbidden tokens. The height and exponential definitions already depend on the full set.

S1Rational.abc_explicit gives c ≤ exp(2^(2^e)) rad(abc)^(1+1/(t+1)) for positive coprime a+b=c.
e = min(⌊23t/2⌋+82, ⌊91t/8⌋+84). S1Rational.strict beats #199 by ≥2 inner units, asymptotically t/8+O(1).
S1Rational.rational_height uses depth ⌈2874(t+2)/512⌉−3. The tower retains three levels.
InternalEngine.jet_depth_required forces m ≥ 2^(t+2) for this count and slope. raw_threshold_floor costs ≥ 2^(2^(2l+1)) for m=2^l.
shifted_count_obstruction and shifted_depth give j>59d and 16(l+3)>59(t+2) under the shared scaling and slope.
InternalEngine.parameters sets b=5(⌊log₂ k⌋+1)+11, tail=rb and logJetOrder=100kr(rb+5) for H≤k and 3r≤k.
short_vector uses the singleton alternative. At fixed arity tangentExponent grows as O(q log(q+1)).
For n+1 terms, C=binom(n,2), A=C(n+3)+n, B=(n+1)²[A(1+(C+1)q)+n+3], N=truncatedCount S.
sUnit_height gives h≤M=max((C+1/q)N,CN+A max(1,2^κ degreeDiscrError(F,κ)/B)), κ≥2^tangentExponent(n,q).
integer_height specializes to primitive integers with N replaced by log R for a positive radical multiple.
power_sum_index bounds a zero m by (M+h(a⁻¹))/h(b) for fixed support, h(b)>0 and no vanishing proper subsum.
This uses Vojta’s tangent machinery. General Vojta and general Skolem bounds remain unchanged.
Novelty N0 pending external comparison. N1 candidates are the quantitative deltas and restricted obstruction. No N2 claim.
PR target is Foundation-0/math0 studies/abc-improved/lean/AbcImproved after #199, starting with the rational refinement.
Keep InternalEngineBeyondAbc separate because the upstream and modified Witt declarations collide.
