/- Reading edition
Bounds the explicit constants and auxiliary functions of the argument by iterated
exponential towers in a large parameter R. It uses a predicate for tower-dominated
functions that is closed under iteration and composition.
-/

import P.AdditionalResults.I.IteratedExponentialTowerCalculus
import P.Siegel.T.ThetaFrameworkMainInputsPart2

set_option autoImplicit false

namespace GrowthBounds.G
open Siegel2.N ArithmeticCore.AbelianHeights2 ArithmeticCore.AbelianHeights2.BoundedDifferenceChartEquations

theorem le_div_of_le {j R a b : ℕ} (h : Le j R a) : Le j R (a / b) := Le.of_le2 (Nat.div_le_self _ _) h

def AuxiliaryBounds (c : ℕ) (f : ℕ → ℕ) : Prop := ∀ n R, ScaleAtLeast65536 R → n ≤ R → f n ≤ slotDegree c R

theorem AuxiliaryBounds.ultrafilterProd {c : ℕ} {f : ℕ → ℕ} (h : AuxiliaryBounds c f) (k : ℕ) : AuxiliaryBounds (k * c) f^[k] := fun n R hR hn => by
  induction k with
  | zero => rw [zero_mul]; exact hn
  | succ k ih =>
    rw [Function.iterate_succ_apply', add_mul, one_mul, add_comm, ← tower_comp]
    exact h _ _ (hR.slotDegree _) ih

theorem AuxiliaryBounds.up {c : ℕ} {f : ℕ → ℕ} (h : AuxiliaryBounds c f) {n k R : ℕ} (hR : ScaleAtLeast65536 R) (hn : n ≤ E k R) (hc : c ≤ E k R) :
    f n ≤ E (k + 1) R := (h n _ (hR.E k) hn).trans (tower_mono_height hc _)

theorem towerBounded_heightBound_step : AuxiliaryBounds 99 PolynomialHeightBounds.base_proof := fun n R hR hn => by
  have e : ∀ x, StatementData.expTower 3 x = 2 ^ 2 ^ 2 ^ x := fun _ => rfl
  refine (?_ : Le 99 R _) hR
  rw [PolynomialHeightBounds.base_proof, e]
  repeat' first | exact Le.pairSub (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.factorial3 | apply Le.max | apply Le.sub2 | apply le_div_of_le) | exact Le.discriminant_estimates_le_bound

theorem towerBounded_heightBound_size : AuxiliaryBounds (99 * (99 * (99 * 99))) PolynomialHeightBounds.size := by
  rw [PolynomialHeightBounds.size]
  exact ((towerBounded_heightBound_step.ultrafilterProd 99).ultrafilterProd 99).ultrafilterProd 99

theorem AuxiliaryBounds.bound_step {c : ℕ} {f : ℕ → ℕ} (h : AuxiliaryBounds c f) : AuxiliaryBounds (99 + c) (Bound3.boundStep f) := fun n R hR hn => by
  have h1 := h n R hR hn
  have h2 := hn.trans (exponent_le_slotDegree c R)
  rw [← tower_comp]
  refine (?_ : Le 99 (slotDegree c R) _) (hR.slotDegree c)
  rw [Bound3.boundStep]
  repeat' first | exact Le.pairSub (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.factorial3 | apply Le.max | apply Le.sub2 | apply le_div_of_le) | exact Le.discriminant_estimates_le_bound

variable {R g M n : ℕ}

theorem eight_mul_le_E_one (hR : ScaleAtLeast65536 R) (hg : g ≤ R) : 8 * reduce2 g ≤ E 1 R := le_E_one_of_Le hR (by
  unfold reduce2
  repeat' first | exact Le.pairSub (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.factorial3 | apply Le.max | apply Le.sub2 | apply le_div_of_le) | exact Le.discriminant_estimates_le_bound)

theorem parity_product_le_E_one (hR : ScaleAtLeast65536 R) (hg : g ≤ R) (hr : reduce2 g ≤ R) (hn : n ≤ R) : admissibleThetaLevel g n * galoisThetaLevel g ≤ E 1 R := le_E_one_of_Le hR (by
  unfold admissibleThetaLevel galoisThetaLevel levelConstant2 generatedScoreLowerBound thetaGenerationLevel gaussianMomentCost gaussianSumCost
  repeat' first | exact Le.pairSub (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.factorial3 | apply Le.max | apply Le.sub2 | apply le_div_of_le) | exact Le.discriminant_estimates_le_bound)

theorem scaledTraceProjection_le_E_one (hR : ScaleAtLeast65536 R) (hg : g ≤ R) (hn : n ≤ R) : exists_scaled_trace_projection g n ≤ E 1 R := le_E_one_of_Le hR (by
  unfold exists_scaled_trace_projection
  repeat' first | exact Le.pairSub (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.factorial3 | apply Le.max | apply Le.sub2 | apply le_div_of_le) | exact Le.discriminant_estimates_le_bound)

theorem auxConstant_le_E_one (hR : ScaleAtLeast65536 R) (hg : g ≤ R) : relationLevel g ≤ E 1 R := le_E_one_of_Le hR (by
  unfold relationLevel dual_height_jump thetaLevelThreshold thetaErrorDenominator reductionDenominatorBound symmetricIndexCount
  repeat' first | exact Le.pairSub (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.factorial3 | apply Le.max | apply Le.sub2 | apply le_div_of_le) | exact Le.discriminant_estimates_le_bound)

theorem triple_form_self_le {k H e C δ : ℕ} (hR : ScaleAtLeast65536 R) (hg : g ≤ R) (hM : M ≤ R) (hk : k ≤ R) (hH : H ≤ R) (he : e ≤ R)
    (hC : C ≤ R) (hδ : δ ≤ R) : radicalInstanceSize g M k H e C δ ≤ E 2 R := by
  have h0 : normalizedDimensionGain g ≤ E 1 R := le_E_one_of_Le hR (by
    unfold normalizedDimensionGain
    repeat' first | exact Le.pairSub (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.factorial3 | apply Le.max | apply Le.sub2 | apply le_div_of_le) | exact Le.discriminant_estimates_le_bound)
  have h1 : monomialCountBound3 g M (normalizedDimensionGain g + 2) k C ≤ E 1 R := le_E_one_of_Le hR (by
    unfold monomialCountBound3 actionSignatureCount normalizedDimensionGain
    repeat' first | exact Le.pairSub (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.factorial3 | apply Le.max | apply Le.sub2 | apply le_div_of_le) | exact Le.discriminant_estimates_le_bound)
  have h2 := le_E_of_le 1 hk
  have h3 := le_E_of_le 1 hH
  have h4 := le_E_of_le 1 he
  have h5 := le_E_of_le 1 hC
  have hDeltaAtOne := le_E_of_le 1 hδ
  refine le_E_succ_of_Le (k := 1) hR ?_
  unfold radicalInstanceSize relationSizeBound2 coefficientHeightBound relationDegreeBound3
  repeat' first | exact Le.pairSub (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.factorial3 | apply Le.max | apply Le.sub2 | apply le_div_of_le) | exact Le.discriminant_estimates_le_bound

theorem rel_binomial_map_le_norm_defect (hR : ScaleAtLeast65536 R) (hg : g ≤ R) (hM : M ≤ R) : rel g M ≤ E 4 R := by
  have k : ∀ {g k H e C δ : ℕ}, Le 99 R g → Le 99 R k → Le 99 R H → Le 99 R e → Le 99 R C → Le 99 R δ →
      radicalInstanceSize g M k H e C δ ≤ E 3 R := fun a b c d e f => E_comp 2 1 R ▸ triple_form_self_le (hR.E 1) (le_E_one_of_Le hR a) (le_E_of_le 1 hM)
        (le_E_one_of_Le hR b) (le_E_one_of_Le hR c) (le_E_one_of_Le hR d) (le_E_one_of_Le hR e) (le_E_one_of_Le hR f)
  have h1 : radicalInstanceSize g M 1 (2 ^ g) 0 (max 1 (vanishingOrderSlopeBound g M)) 1 ≤ E 3 R := by
    unfold vanishingOrderSlopeBound reductionDenominatorBound
    apply k
    repeat' first | exact Le.pairSub (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.factorial3 | apply Le.max | apply Le.sub2 | apply le_div_of_le) | exact Le.discriminant_estimates_le_bound
  have h2 : radicalInstanceSize g M (determinantWeight g) (determinantHeightConst g) (determinantExponent g) (max 1 (vanishingOrderSlopeBound g M)) (M ^ (2 * normalizedDimensionGain g)) ≤
      E 3 R := by
    unfold vanishingOrderSlopeBound reductionDenominatorBound determinantHeightConst determinantExponent determinantWeight normalizedDimensionGain
    apply k
    repeat' first | exact Le.pairSub (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.factorial3 | apply Le.max | apply Le.sub2 | apply le_div_of_le) | exact Le.discriminant_estimates_le_bound
  have h3 : radicalInstanceSize g M (g + 2) (jacobianHeightConst g) (jacobianExponent g) (max 1 (vanishingOrderSlopeBound g M)) (M ^ g) ≤ E 3 R := by
    unfold vanishingOrderSlopeBound reductionDenominatorBound jacobianHeightConst jacobianExponent normalizedDimensionGain
    apply k
    repeat' first | exact Le.pairSub (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.factorial3 | apply Le.max | apply Le.sub2 | apply le_div_of_le) | exact Le.discriminant_estimates_le_bound
  have h4 : radicalInstanceSize (g + 1) M 1 (2 ^ (g + 1)) 0 (max 1 (vanishingOrderSlopeBound (g + 1) M)) 1 ≤ E 3 R := by
    unfold vanishingOrderSlopeBound reductionDenominatorBound
    apply k
    repeat' first | exact Le.pairSub (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.factorial3 | apply Le.max | apply Le.sub2 | apply le_div_of_le) | exact Le.discriminant_estimates_le_bound
  have h5 := le_E_of_le 3 hM
  refine le_E_succ_of_Le (k := 3) hR ?_
  unfold rel cumulativeBound2
  repeat' first | exact Le.pairSub (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.factorial3 | apply Le.max | apply Le.sub2 | apply le_div_of_le) | exact Le.discriminant_estimates_le_bound

section
open PeriodLatticeRealization
variable {c : ℕ} {G : ℕ → ℕ}

theorem reductionConstant_le_E_one (hR : ScaleAtLeast65536 R) (hg : g ≤ R) : reductionConstant g ≤ E 1 R ∧ projectionBoundConstant g (reductionConstant g) ≤ E 1 R := by
  refine ⟨le_E_one_of_Le hR ?_, le_E_one_of_Le hR ?_⟩
  · unfold reductionConstant
    repeat' first | exact Le.pairSub (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.factorial3 | apply Le.max | apply Le.sub2 | apply le_div_of_le) | exact Le.discriminant_estimates_le_bound
  · unfold projectionBoundConstant relationDegree2 reductionConstant
    repeat' first | exact Le.pairSub (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.factorial3 | apply Le.max | apply Le.sub2 | apply le_div_of_le) | exact Le.discriminant_estimates_le_bound

theorem basicSubs_le_E_three (h : AuxiliaryBounds c G) (hR : ScaleAtLeast65536 R) (hg : g ≤ R) (hc : c ≤ E 1 R) : basicSubs G g ≤ E 3 R := by
  obtain ⟨h1, h2⟩ := reductionConstant_le_E_one hR hg
  have h3 := le_E_of_le 1 hg
  refine (h.bound_step.ultrafilterProd _).up (k := 2) hR (le_E_succ_of_Le (k := 1) hR ?_) (le_E_succ_of_Le (k := 1) hR ?_) <;>
    unfold PeriodLatticeRealization.size replicate2 jetCountBound
  all_goals repeat' first | exact Le.pairSub (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.factorial3 | apply Le.max | apply Le.sub2 | apply le_div_of_le) | exact Le.discriminant_estimates_le_bound

theorem auxFunction_le_E_four (h : AuxiliaryBounds c G) (hR : ScaleAtLeast65536 R) (hg : g ≤ R) (hc : c ≤ E 1 R) : heightLevel G g ≤ E 4 R := by
  have h1 := up (k := 3) (reductionConstant_le_E_one hR hg).1
  have h2 := up (k := 3) (reductionConstant_le_E_one hR hg).2
  have h3 := le_E_of_le 3 hg
  have h4 := basicSubs_le_E_three h hR hg hc
  refine le_E_succ_of_Le (k := 3) hR ?_
  unfold heightLevel degree3
  rw [← basicSubs]
  unfold replicate2 jetCountBound
  repeat' first | exact Le.pairSub (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.factorial3 | apply Le.max | apply Le.sub2 | apply le_div_of_le) | exact Le.discriminant_estimates_le_bound

theorem context_capacity_le (h : AuxiliaryBounds c G) (hR : ScaleAtLeast65536 R) (hg : g ≤ R) (hM : M ≤ R) (hc : c ≤ E 1 R) :
    heightCoefficient G g M ≤ E 6 R ∧ heightExponent2 G g ≤ E 6 R := by
  have h0 := basicSubs_le_E_three h hR hg hc
  have h1 : ∑ n ∈ Finset.range (basicSubs G g), G n ≤ E 5 R := le_E_succ_of_Le (k := 4) hR (Le.sum2
    (Le.pairSub (by rw [Finset.card_range]; exact up h0))
    fun n hn => Le.pairSub (h.up hR ((Finset.mem_range.1 hn).le.trans h0) (up hc)))
  have h2 : combinedCoordinateBound g M (4 * (g + 1).factorial) ≤ E 5 R := up (j := 1) (le_E_one_of_Le hR (by
    unfold combinedCoordinateBound symplecticClassCountBound coordinateFactorialTerm thetaValueBound coordinateHeightExponent fourPowerFactor
    repeat' first | exact Le.pairSub (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.factorial3 | apply Le.max | apply Le.sub2 | apply le_div_of_le) | exact Le.discriminant_estimates_le_bound))
  have h3 := up (k := 5) h0
  refine ⟨le_E_succ_of_Le (k := 5) hR ?_, le_E_succ_of_Le (k := 5) hR ?_⟩
  · unfold heightCoefficient HeightConstants.logHeightComparisonConstant HeightConstants.dependenceHeightBound HeightConstants.relationMonomialCountBound HeightConstants.algebraic_dependence_degree
    repeat' first | exact Le.pairSub (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.factorial3 | apply Le.max | apply Le.sub2 | apply le_div_of_le) | exact Le.discriminant_estimates_le_bound
  · unfold heightExponent2
    repeat' first | exact Le.pairSub (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.factorial3 | apply Le.max | apply Le.sub2 | apply le_div_of_le) | exact Le.discriminant_estimates_le_bound

end

theorem error_bound_of_large (hR : ScaleAtLeast65536 R) : 99 * (99 * (99 * 99)) ≤ E 1 R :=
  le_E_one_of_Le hR (Le.mul Le.discriminant_estimates_le_bound (Le.mul Le.discriminant_estimates_le_bound (Le.mul Le.discriminant_estimates_le_bound Le.discriminant_estimates_le_bound)))

theorem low_le (hR : ScaleAtLeast65536 R) (hg : g ≤ R) (hM : M ≤ R) : slotDegree 3 (g + 8) ≤ E 1 R ∧ M ^ (2 * g) ≤ E 1 R := by
  rw [show slotDegree 3 (g + 8) = 2 ^ 2 ^ 2 ^ (g + 8) from rfl]
  refine ⟨le_E_one_of_Le hR ?_, le_E_one_of_Le hR ?_⟩
  all_goals repeat' first | exact Le.pairSub (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.factorial3 | apply Le.max | apply Le.sub2 | apply le_div_of_le) | exact Le.discriminant_estimates_le_bound

end GrowthBounds.G
