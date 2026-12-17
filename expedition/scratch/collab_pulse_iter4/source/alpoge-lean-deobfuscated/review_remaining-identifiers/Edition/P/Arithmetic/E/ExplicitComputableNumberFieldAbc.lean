/- Reading edition
Combines computability of logarithms, root weight bounds and iterated size estimates to
construct explicit computable constants satisfying the sharp number field abc inequality.
-/

import P.Arithmetic.E.ExplicitTransferCostAndSize
import P.Arithmetic.F.FromIntegerVanishingToAbcBounds
import P.Arithmetic.C.ComputableRecursiveAbcBounds

namespace ArithmeticCore.UniformSelection.Height4
open ArithmeticCore.E.LocalCertificateExistence ArithmeticCore.V.PeriodRepresentation Loc Loc.SizeFiltration Loc.Sized2 Loc.QuantitativeLocalizedForms IsSplitGadget HasSmallRelation3 HasSmallRelation3.SmallDeterminantLatticeExists Approximation3 Applications6

section
variable {α : Type} [Primcodable α] {f g h : α → ℕ}

theorem computable_nat_log_two2 (hf : Computable f) : Computable fun a => Nat.log 2 (f a) := by
  have pow : Primrec₂ fun (_ k : ℕ) => 2 ^ k :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp₂ (Primrec₂.const 2) Primrec₂.right
  refine ((Primrec.nat_findGreatest (p := fun n k => 2 ^ k ≤ n) Primrec.id
    (Primrec.nat_le.comp₂ pow Primrec₂.left)).to_comp.of_eq fun n => ?_).comp hf
  exact Nat.findGreatest_eq_iff.2 ⟨Nat.log_le_self 2 n, fun h => Nat.pow_log_le_self 2 fun e => h (by simp [e]),
    fun j hj _ => (Nat.lt_pow_of_log_lt one_lt_two hj).not_ge⟩

theorem computable_simple_root_weight_bound (hf : Computable f) (hg : Computable g) (hh : Computable h) :
    Computable fun a => coefficientBound4 (f a) (g a) (h a) := by
  have key : ∀ G c k : ℕ, Nat.rec (motive := fun _ => ℕ) c (fun _ IH => 2 * c + (G + 1) * IH) k = coefficientBound4 G c k := by
    intro G c k
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg (fun x => 2 * c + (G + 1) * x) ih
  have step : Computable fun q : α × ℕ × ℕ => 2 * g q.1 + (f q.1 + 1) * q.2.2 :=
    computable_nat_add (computable_nat_mul (computable_nat_const 2) (hg.comp Computable.fst))
      (computable_nat_mul (computable_nat_add (hf.comp Computable.fst) (computable_nat_const 1)) (Computable.snd.comp Computable.snd))
  exact (Computable.nat_rec (h := fun a p => 2 * g a + (f a + 1) * p.2) hh hg step.to₂).of_eq fun _ => key _ _ _

end

theorem computable_explicit_size_bounds : Computable (frobeniusLiftExponent iteratedQuadraticStep) ∧ Computable₂ (integerTransferSize iteratedQuadraticStep) ∧ Computable rationalTransferSize ∧
    Computable explicitTransferSize ∧ Computable (schemeToModelInputSize explicitTransferCost) := by
  have step : ∀ {F F' : ℕ → ℕ} {P : Prop}, (∀ g, F g = F' g) → Computable F' → (Computable F → P) → P :=
    fun e h k => k (h.of_eq fun g => (e g).symm)
  refine step (powerMatrixEntryBound.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (powerMatrixInvariantBound.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (invariantInputSize.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (denominatorFactorSize.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (localizationDenominatorSize.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (inverseValuePolySize.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (coordinatePolySize.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (coordinateMonomialSize.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (localizedFormSize.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (certificateSizeBound2.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (rootEvaluationExponent.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (uniformSplittingExponent.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (finitePlaceValueExponent.eq_1 uniformSplittingExponent) ?_ fun _ => ?_
  rotate_left
  refine step (archimedeanValueExponent.eq_1 uniformSplittingExponent) ?_ fun _ => ?_
  rotate_left
  refine step (frameSchemeInputSize.eq_1 explicitTransferCost2) ?_ fun _ => ?_
  rotate_left
  refine step (certificateSpecializationSize.eq_1 explicitTransferCost2 certificateSizeBound2) ?_ fun _ => ?_
  rotate_left
  refine step (combinedLocalInputSize.eq_1 explicitTransferCost2 (finitePlaceValueExponent uniformSplittingExponent) (archimedeanValueExponent uniformSplittingExponent) certificateSizeBound2) ?_ fun _ => ?_
  rotate_left
  refine step (explicitSizeBound.eq_1 explicitTransferCost2 (finitePlaceValueExponent uniformSplittingExponent) (archimedeanValueExponent uniformSplittingExponent) certificateSizeBound2) ?_ fun _ => ?_
  rotate_left
  refine step (quadraticDegreeParameter.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (towerDegreeParameter.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (frobeniusLiftExponent.eq_1 iteratedQuadraticStep) ?_ fun _ => ?_
  rotate_left
  refine step (exponentSum5.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (diagonalGadgetBound.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (rationalTransferSize.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (uniformChartDegreeBound.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (chartWeightParameter.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (modelHeightConstant2.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (chartDegreeAllowance.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (chartLevel.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (reductionBound3.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (stageExponentBound.eq_1 explicitTransferCost) ?_ fun _ => ?_
  rotate_left
  refine step (modelTransferBound.eq_1 explicitTransferCost) ?_ fun _ => ?_
  rotate_left
  refine step (stageCountBound.eq_1 explicitTransferCost) ?_ fun _ => ?_
  rotate_left
  refine step (schemeToModelInputSize.eq_1 explicitTransferCost) ?_ fun _ => ?_
  rotate_left
  refine ⟨?_, Computable₂.mk ?_, ?_, ?_, ?_⟩
  all_goals
    try delta integerTransferSize integerPointInputSize combinedBound4 refactorParamBound factorialShift latticeSizeBound pullbackExponent clearedExponent2 taylorSpanBound clearedDegree taylorSpanWeight
    try delta explicitTransferSize denominatorClearingExponent uniformInterpolationBound archimedeanFrameConstant k2 gadgetDegreeBound DegreeOneLift.bound chartSizeExponent auxiliarySchemeSize
    repeat' first
      | with_reducible assumption
      | with_reducible exact comp_same_of_exactWeight
      | with_reducible exact Computable.fst
      | with_reducible exact Computable.snd
      | with_reducible exact computable_nat_const _
      | with_reducible apply computable_nat_add
      | with_reducible apply computable_nat_mul
      | with_reducible apply computable_nat_pow
      | with_reducible apply computable_factorial4
      | with_reducible apply computable_nat_log_two2
      | with_reducible apply computable_simple_root_weight_bound
      | with_reducible apply computable_iterate2 computable_quadraticStep
      | with_reducible refine Computable.comp (by with_reducible assumption) ?_
      | delta explicitTransferCost schemeTransferCost explicitTransferCost2 iteratedQuadraticStep

theorem computable_scaled_threshold {size : ℕ → ℕ} {dyadicThreshold : ℕ → ℕ → ℕ} (hs : Computable size) (ht : Computable₂ dyadicThreshold) :
    Computable₂ (rescaledThreshold size dyadicThreshold) :=
  Computable₂.mk (computable_nat_mul (computable_nat_add (ht.comp (hs.comp Computable.fst) Computable.snd) (computable_nat_const 1)) (hs.comp Computable.fst))

theorem computable_comp_nat {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) : Computable (f ∘ g) := hf.comp hg

theorem computable_scaled_unary_bound {B : ℕ → ℕ} {size : ℕ → ℕ → ℕ} (hB : Computable B) (hs : Computable₂ size) :
    Computable₂ fun g m => (B (size g m) + 1) * size g m := Computable₂.mk (computable_nat_mul (computable_nat_add (hB.comp hs) (computable_nat_const 1)) hs)

end ArithmeticCore.UniformSelection.Height4

namespace ArithmeticCore.UniformSelection
open Height4

def explicitAbcBound : ℕ → ℕ → ℕ := transferredAbcBound E.importedConstantZero explicitTransferCost explicitTransferSize

theorem explicit_abc_bound_spec (d n : ℕ) : StatementData.SharpInequalityAt2 d (1 / (n + 1)) (explicitAbcBound d n) := sharp_inequality_of_transfer_bounds explicit_transfer_bounds d n

theorem computable_explicit_abc_bound : Computable₂ explicitAbcBound := by
  obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := computable_explicit_size_bounds
  delta explicitAbcBound transferredAbcBound transferredIterationBound transferredDyadicThreshold
  exact computable_abc_bound (computable_comp_nat (computable_comp_nat (computable_comp_nat h₀ h₂) h₃) h₄)
    (computable_scaled_threshold h₄ (computable_scaled_threshold h₃ (computable_scaled_threshold h₂ (computable_scaled_unary_bound
      (E.AdmissibleBounds.vanishing_threshold_computability.2 E.UniformDimensionBounds.importedComparisonConstantDiagonal E.importedAuxiliaryConstant E.UniformDimensionBounds.computable_of_id_and_square E.AdmissibleBounds.vanishing_threshold_computability.1) h₁))))

theorem computable_number_field_abc : StatementData.ComputableNumberFieldAbc := ⟨explicitAbcBound, computable_explicit_abc_bound, explicit_abc_bound_spec⟩

end ArithmeticCore.UniformSelection
