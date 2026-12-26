# LPI-153 SUMMARY — Universal Law LCA Audit (Mistral 5 Flash)

**LCA file:line:** `New/Lift/Height/DigitPoints.lean:1` (also `New/Lift/FullNorm/Interpolation.lean:1`)
Both import `New/Lift/FullNorm/Rules.lean:1`; all 488 files below Rules.lean are shared (0 Zeta-only, 0 B-only).
Divergence: `New/Zeta/LocalGain.lean:1` (Hwy A) vs `New/WittVanishing/DigitHeight/ProjectionsAndTails.lean:1` (Hwy B).
They do NOT fork at `AdelicModel`/`CatZeroCone` — those are ~10 levels deeper.

**Do Zeta and Vojta share `HasFullNorm.inner_digitPoint_info` (`New/Lift/DigitPoint/Basic.lean:279`)?**
Access: YES (both closures). Usage: NO — only `New/Zeta/HeightUpperBound/Charts.lean:167` and `MainTerm.lean:251` reference it; zero WittVanishing/Vojta references.

**INTRINSIC UNIVERSAL CURVATURE-RIGIDITY LAW:**
Let C be a CAT(0) cone (apex 0, scaling t·x, inner product by law of cosines, midpoint sum x∔y with superadditivity ⟨z,x⟩+⟨z,y⟩ ≤ ⟨z,x∔y⟩).
Let dμ/μ be multiplicative Haar measure on (0,∞). Digit profiles a=(aᵢ(μ)) have ⟨a,b⟩_μ = ∑ᵢ∫aᵢbᵢ dμ/μ.
Arithmetic embedding: ζ(a,V) ∈ C for random integer vector V uniform mod large primes.
Full norm: ‖ζ(a,V)‖_C = ‖a‖_μ. Absorption: y absorbs V at weights b.
**MASTER INEQUALITY:  ⟨a, b⟩_{dμ/μ}  ≤  ⟨ζ(a,V), y⟩_C**
(Curvature rigidity forces arithmetic dμ/μ-inner products to respect CAT(0) geometry.)

**BRANCH-INPUT TABLE (what the law does NOT give for free):**
| Branch | Law gives | Must add |
|---|---|---|
| Castelnuovo-Severi/RH | D·D ≤ 2d₁d₂ as CAT(0) instance | Multiplicative convolution, Frobenius shift μ↦μ/p |
| Vojta/abc | Height bound h ≤ εh + C shape | Discrete Gibbs counting, Siegel lemma, jet combinatorics |
| Artin L-functions | Cone + profile embedding | Character orthogonality, functional equation |
| Witt/p-adic | CAT(0) filtration geometry | Witt jet structure, Teichmüller, carry composition |
| Mordell/Faltings | CAT(0) volume constraint | Roth/Siegel diophantine input |

**PEER-REVIEW VERDICT:** Bulletproof IF claimed as "unified geometric skeleton + branch-specific flesh."
NOT bulletproof if claimed as "one law proves all 287 theorems without additional input."
