/- Reading edition
Combines closure rules for exponential tower bounds with estimates for auxiliary functions
to bound the number field abc cutoff by a tower of height 100(d + 1).
-/

import P.Arithmetic.E.ExplicitComputableNumberFieldAbc
import P.AdditionalResults.D.DegreeDependentNumberFieldAbcTower

namespace ArithmeticCore.UniformSelection.CutoffBound
open StatementData ArithmeticCore.E.TowerArith ArithmeticCore.E.LocalCertificateExistence ArithmeticCore.V.PeriodRepresentation

theorem iterated_quadratic_step_add_one_le_pow (S N : ℕ) : iteratedQuadraticStep S N + 1 ≤ (N + 1) ^ 2 ^ S := by
  induction S generalizing N with
  | zero => simp [iteratedQuadraticStep]
  | succ S ih =>
    rw [pow_succ' 2, pow_mul]
    exact (ih (quadraticStep N)).trans (Nat.pow_le_pow_left (by rw [quadraticStep]; nlinarith) _)

theorem simple_root_weight_bound_le_geometric (G c n : ℕ) : coefficientBound4 G c n ≤ 2 * c * (G + 2) ^ n := by
  induction n with
  | zero => simp only [coefficientBound4, pow_zero]; omega
  | succ n ih =>
    rw [coefficientBound4, pow_succ]
    nlinarith [Nat.mul_le_mul_left (G + 1) ih, Nat.le_mul_of_pos_right (2 * c) (show 0 < (G + 2) ^ n by positivity)]

theorem tower_succ_eq_tower_two_pow2 (h y : ℕ) : expTower (h + 1) y = expTower h (2 ^ y) := by
  induction h with
  | zero => rfl
  | succ h ih => rw [expTower, ih, expTower]

theorem tower_add_le_tower_add_height (h y c : ℕ) : expTower h (y + c) ≤ expTower (h + c) y := by
  induction c generalizing h with
  | zero => exact le_rfl
  | succ c ih =>
    rw [← add_assoc, ← add_assoc, add_right_comm h]
    exact ((tower_mono10 h Nat.lt_two_pow_self).trans (tower_succ_eq_tower_two_pow2 h _).ge).trans (ih _)

def RelativeGrowthBound {α : Type} (s : α → ℕ) (j c : ℕ) (f : α → ℕ) : Prop :=
  ∀ h y x, 20 ≤ y → ImportedBelow h y 0 (s x) → ImportedBelow (h + j) y c (f x)

namespace RelativeGrowthBound
variable {α : Type} {s f g : α → ℕ} {j j' c c' J C : ℕ}

theorem mono (h : RelativeGrowthBound s j c f) (hj : j ≤ j') (hc : c ≤ c') : RelativeGrowthBound s j' c' f := fun k y x hy hx => by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
  induction i with
  | zero => exact (h k y x hy hx).mono hc
  | succ i ih => exact (ih (Nat.le_add_right _ _)).up
theorem of_le2 (h : RelativeGrowthBound s j c f) (hg : ∀ x, g x ≤ f x) : RelativeGrowthBound s j c g := fun k y x hy hx =>
  (h k y x hy hx).of_le2 (hg x)
theorem self : RelativeGrowthBound s 0 0 s := fun _ _ _ _ hx => hx
theorem const (n : ℕ) : RelativeGrowthBound s 0 n fun _ => n := fun _ _ _ _ _ =>
  tower_bound_of_le_two_pow ((Nat.le_add_left _ _).trans Nat.lt_two_pow_self.le)
theorem add (hf : RelativeGrowthBound s j c f) (hg : RelativeGrowthBound s j' c' g) : RelativeGrowthBound s (max j j') (max c c' + 2) fun x => f x + g x :=
  fun k y x hy hx => (hf.mono (le_max_left _ _) le_rfl k y x hy hx).add (hg.mono (le_max_right _ _) le_rfl k y x hy hx)
theorem mul (hf : RelativeGrowthBound s j c f) (hg : RelativeGrowthBound s j' c' g) : RelativeGrowthBound s (max j j') (max c c' + 2) fun x => f x * g x :=
  fun k y x hy hx => (hf.mono (le_max_left _ _) le_rfl k y x hy hx).mul (hg.mono (le_max_right _ _) le_rfl k y x hy hx)
theorem pow_const2 {e : ℕ} (hf : RelativeGrowthBound s j c f) : RelativeGrowthBound s j (c + e) fun x => f x ^ e :=
  fun k y x hy hx => (hf k y x hy hx).pow e
theorem pow (hf : RelativeGrowthBound s j c f) (hg : RelativeGrowthBound s j' c' g) :
    RelativeGrowthBound s (max (j - 1) j' + 1) (max c c' + 2) fun x => f x ^ g x := fun k y x hy hx =>
  ImportedBelow.pow_of_lower_tower_bound (hf.mono (j' := max (j - 1) j' + 1) (by omega) le_rfl k y x hy hx)
    (hg.mono (le_max_right _ _) le_rfl k y x hy hx)
theorem factorial2 (hf : RelativeGrowthBound s j c f) : RelativeGrowthBound s (j + 1) (c + 2) fun x => (f x).factorial :=
  ((hf.pow hf).of_le2 fun _ => Nat.factorial_le_pow _).mono (by omega) (by omega)
theorem sub2 (hf : RelativeGrowthBound s j c f) : RelativeGrowthBound s j c fun x => f x - g x := hf.of_le2 fun _ => Nat.sub_le _ _
theorem comp {β : Type} {t F : β → ℕ} {u : α → β} (hF : RelativeGrowthBound t J C F) (hu : RelativeGrowthBound s j c fun x => t (u x)) :
    RelativeGrowthBound s (j + J) (c + C) fun x => F (u x) := fun k y x hy hx => by
  rw [← add_assoc]
  exact (hF _ _ _ (le_add_right hy) (hu k y x hy hx).absorb_shift).restore_shift
theorem sum2 {F : ℕ → ℕ} (hF : RelativeGrowthBound (fun b => b) j c F) :
    RelativeGrowthBound (fun b => b) j (max 3 c + 2) fun b => ∑ i ∈ Finset.range (b + 1), F i := fun k y b hy hb => by
  refine ((((self (s := fun b => b)).add (const 1)).mono j.zero_le le_rfl k y b hy hb).mul
    (b := 2 ^ 2 ^ expTower (k + j) (y + c)) le_rfl).of_le2 ?_
  exact (Finset.sum_le_card_nsmul _ _ _ fun i hi =>
    hF k y i hy (hb.of_le2 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))).trans (by rw [Finset.card_range, smul_eq_mul])
theorem absorb_constant (hf : RelativeGrowthBound s j c f) (hc : c ≤ 10 ^ 6) : RelativeGrowthBound s (j + 1) 0 f := fun k y x hy hx => by
  obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le hy
  have : 20 + z + c ≤ 2 ^ (20 + z) := by
    have : z < 2 ^ z := Nat.lt_two_pow_self
    rw [pow_add]
    omega
  exact (hf k _ x hy hx).trans ((tower_mono10 (k + j + 2) this).trans (tower_succ_eq_tower_two_pow2 (k + j + 2) _).ge)
theorem map_mem2 {F : ℕ → ℕ} (hF : RelativeGrowthBound (fun b => b) J C F) (hf : RelativeGrowthBound s j c f) :
    RelativeGrowthBound s (j + J) (c + C) fun x => F (f x) := hF.comp hf
theorem log_two (hf : RelativeGrowthBound s j c f) : RelativeGrowthBound s (j - 1) c fun x => Nat.log 2 (f x) := fun k y x hy hx =>
  (Nat.log_mono_right (hf.mono (j' := j - 1 + 1) (by omega) le_rfl k y x hy hx)).trans_eq (Nat.log_pow one_lt_two _)
theorem elim (hf : RelativeGrowthBound s j c f) (hg : RelativeGrowthBound s j' c' g) :
    RelativeGrowthBound s (max j' (j + 2)) (max c c' + 10) fun x => iteratedQuadraticStep (f x) (g x) :=
  (((hg.add (const 1)).pow ((const 2).pow hf)).of_le2 fun _ => (Nat.le_succ _).trans (iterated_quadratic_step_add_one_le_pow _ _)).mono (by omega) (by omega)
theorem coefficient_bound {u : α → ℕ} (hf : RelativeGrowthBound s j c f) (hg : RelativeGrowthBound s j' c' g) (hu : RelativeGrowthBound s J C u) :
    RelativeGrowthBound s (max (max j j') (J + 1)) (max (max c c') C + 10) fun x => coefficientBound4 (f x) (g x) (u x) :=
  ((((const 2).mul hg).mul ((hf.add (const 2)).pow hu)).of_le2 fun _ => simple_root_weight_bound_le_geometric _ _ _).mono (by omega) (by omega)
end RelativeGrowthBound

section
open PolyNorms PolyNorms.RelationOrModelAssembly Height4

theorem auxiliary_function_tower_bounds : RelativeGrowthBound (fun b => b) 0 60 heightExponent ∧ RelativeGrowthBound (fun b => b) 0 60 HeightBounds8.coordinateHeightFactor2 ∧
    RelativeGrowthBound (fun b => b) 0 60 QuantitativeMatrixDescent.relationHeightExponent ∧ RelativeGrowthBound (fun b => b) 0 60 primitiveElementSizeBound ∧
    RelativeGrowthBound (fun b => b) 1 60 FactorizationLift.rootDegreeBound ∧ RelativeGrowthBound (fun b => b) 1 60 JacobianRelations.partialsBound ∧
    RelativeGrowthBound (fun b => b) 0 60 PrimitiveRep.primitiveRepBound ∧ RelativeGrowthBound (fun b => b) 1 60 DerivationBounds.combinedDerivationBound ∧
    RelativeGrowthBound (fun b => b) 1 60 fourMulFactorialCube ∧ RelativeGrowthBound (fun b => b) 1 60 frameLabelCardBound ∧ RelativeGrowthBound (fun b => b) 1 60 modelTranslationInputSize := by
  delta heightExponent HeightBounds8.coordinateHeightFactor2 QuantitativeMatrixDescent.relationHeightExponent QuantitativeMatrixDescent.scaledIntegralSizeBound QuantitativeMatrixDescent.generatorSizeExponent
    QuantitativeMatrixDescent.integralSizeExponent QuantitativeMatrixDescent.constantCoeffExponent primitiveElementSizeBound FactorizationLift.rootDegreeBound JacobianRelations.partialsBound
    JacobianRelations.relationBound2 JacobianRelations.coeffSizeBound JacobianRelations.coeffSizeBoundAux
    JacobianRelations.fibreCountBound PrimitiveRep.primitiveRepBound PrimitiveRep.numeratorSizeBound
    PrimitiveRep.traceSizeBound DerivationBounds.combinedDerivationBound DerivationBounds.derivDetBound DerivationBounds.polyEvalBound DerivationBounds.derivQuotientBound
    DerivationBounds.derivIntegralBound fourMulFactorialCube modelTranslationInputSize frameLabelCardBound frameLabelCardBound2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    apply RelativeGrowthBound.mono
    case h =>
      repeat' with_reducible first
        | assumption | exact RelativeGrowthBound.self | exact RelativeGrowthBound.const _ | apply RelativeGrowthBound.add | apply RelativeGrowthBound.mul
        | apply RelativeGrowthBound.pow_const2 | apply RelativeGrowthBound.pow | apply RelativeGrowthBound.factorial2 | apply RelativeGrowthBound.sub2
    all_goals decide

open RelativeGrowthBound in
theorem minimum_size_tower_bound : RelativeGrowthBound (fun b => b) 20 2000 uniformSizeBound := by
  obtain ⟨-, -, -, hP, hI, hE, hC, hF, hS, hN, -⟩ := auxiliary_function_tower_bounds
  have field : RelativeGrowthBound (fun b => b) 1 200 (FactorizationLift.liftedSizeBound primitiveElementSizeBound) :=
    ((hP.sum2.comp hI).add hI).mono (by decide) (by decide)
  have values : RelativeGrowthBound (fun b => b) 2 130 orbitQuotientSize :=
    (hF.comp ((((const 2).mul self).add (const 1)).add hS)).mono (by decide) (by decide)
  have u₁ := (values.add ((const 2).mul self)).add (const 2)
  have hCompAdd := (hF.comp u₁).add u₁
  have family : RelativeGrowthBound (fun b => b) 4 300 (SlotSmallness.slotSizeBound DerivationBounds.combinedDerivationBound orbitQuotientSize) :=
    ((hF.comp hCompAdd).add hCompAdd).mono (by decide) (by decide)
  have v₀ := (const (s := fun b : ℕ => b) 2).mul ((self.mul self).add self)
  have v₁ := (self.add v₀).add (self.mul v₀)
  have v₂ := (hC.comp v₁).add v₁
  have v₃ := (self (s := fun b : ℕ => b)).add (const 1)
  have rep : RelativeGrowthBound (fun b => b) 0 200 (presentationBound PrimitiveRep.primitiveRepBound) :=
    (v₃.mul (v₃.mul (v₂.add (self.mul (hC.comp v₂))))).mono (by decide) (by decide)
  have parts : RelativeGrowthBound (fun b => b) 4 310 (relationOrModelInputSize (FactorizationLift.liftedSizeBound primitiveElementSizeBound)
      JacobianRelations.partialsBound PrimitiveRep.primitiveRepBound) :=
    ((((field.add hE).add rep).add values).add family).mono (by decide) (by decide)
  delta uniformSizeBound
  generalize relationOrModelInputSize (FactorizationLift.liftedSizeBound primitiveElementSizeBound) JacobianRelations.partialsBound
    PrimitiveRep.primitiveRepBound = G at parts ⊢
  have step : RelativeGrowthBound (fun b => b) 4 312 (addGrowthBound G) := self.add parts
  exact ((step.comp ((step.comp (step.comp (step.comp step))).add hN)).add (parts.add self).factorial2).mono
    (by decide) (by decide)

open RelativeGrowthBound in
theorem recursive_cutoff_tower_bound {G : ℕ → ℕ} {T : ℕ → ℕ → ℕ} (hG : RelativeGrowthBound (fun b => b) 20 3000 G)
    (hT : RelativeGrowthBound (fun p : ℕ × ℕ => p.1 + p.2) 15 3000 fun p => T p.1 p.2) (s : ℕ) :
    RelativeGrowthBound (fun b => b) (96 * s + 21) 0 (descentBound2 G T s) := by
  induction s with
  | zero => exact hG.absorb_constant (by norm_num)
  | succ s ih =>
    have r : RelativeGrowthBound (fun b => b) _ _ fun b => descentBound2 G T s (G^[4] b) :=
      ih.comp (hG.comp (hG.comp (hG.comp hG)))
    have t := hT.comp (u := fun b => (G b, 2 * descentBound2 G T s (G^[4] b))) (hG.add ((const 2).mul r))
    exact (((t.add ((const 4).mul r)).add ((const 2).mul (hG.comp hG))).absorb_constant (by norm_num)).mono (by omega) le_rfl
end

open Height4 Loc Loc.SizeFiltration Loc.Sized2 Loc.QuantitativeLocalizedForms IsSplitGadget HasSmallRelation3 HasSmallRelation3.SmallDeterminantLatticeExists Approximation3 Applications6 in
theorem elimination_function_tower_bounds : RelativeGrowthBound (fun b => b) 2 50 (frobeniusLiftExponent iteratedQuadraticStep) ∧
    (RelativeGrowthBound (fun p : ℕ × ℕ => p.1 + p.2) 3 120 fun p => integerTransferSize iteratedQuadraticStep p.1 p.2) ∧ RelativeGrowthBound (fun b => b) 0 55 rationalTransferSize ∧
    RelativeGrowthBound (fun b => b) 2 255 explicitTransferSize ∧ RelativeGrowthBound (fun b => b) 2 2150 (schemeToModelInputSize explicitTransferCost) := by
  have step : ∀ (j c : ℕ) {F F' : ℕ → ℕ} {P : Prop}, (∀ g, F g = F' g) → RelativeGrowthBound (fun b => b) j c F' →
      (RelativeGrowthBound (fun b => b) j c F → P) → P := fun _ _ _ _ _ e h k => k (h.of_le2 fun g => (e g).le)
  have f : RelativeGrowthBound (fun p : ℕ × ℕ => p.1 + p.2) 0 0 fun p => p.1 := RelativeGrowthBound.self.of_le2 fun _ => Nat.le_add_right _ _
  have g : RelativeGrowthBound (fun p : ℕ × ℕ => p.1 + p.2) 0 0 fun p => p.2 := RelativeGrowthBound.self.of_le2 fun _ => Nat.le_add_left _ _
  refine step 0 10 (powerMatrixEntryBound.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 20 (powerMatrixInvariantBound.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 40 (invariantInputSize.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 70 (denominatorFactorSize.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 75 (localizationDenominatorSize.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 70 (inverseValuePolySize.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 90 (coordinatePolySize.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 100 (coordinateMonomialSize.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 135 (localizedFormSize.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 1 160 (certificateSizeBound2.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 1 30 (rootEvaluationExponent.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 1 50 (uniformSplittingExponent.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 1 60 (finitePlaceValueExponent.eq_1 uniformSplittingExponent) ?_ fun _ => ?_
  rotate_left
  refine step 1 65 (archimedeanValueExponent.eq_1 uniformSplittingExponent) ?_ fun _ => ?_
  rotate_left
  refine step 1 50 (frameSchemeInputSize.eq_1 explicitTransferCost2) ?_ fun _ => ?_
  rotate_left
  refine step 2 225 (certificateSpecializationSize.eq_1 explicitTransferCost2 certificateSizeBound2) ?_ fun _ => ?_
  rotate_left
  refine step 2 235 (combinedLocalInputSize.eq_1 explicitTransferCost2 (finitePlaceValueExponent uniformSplittingExponent) (archimedeanValueExponent uniformSplittingExponent) certificateSizeBound2) ?_ fun _ => ?_
  rotate_left
  refine step 2 255 (explicitSizeBound.eq_1 explicitTransferCost2 (finitePlaceValueExponent uniformSplittingExponent) (archimedeanValueExponent uniformSplittingExponent) certificateSizeBound2) ?_ fun _ => ?_
  rotate_left
  refine step 0 10 (quadraticDegreeParameter.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 25 (towerDegreeParameter.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 2 50 (frobeniusLiftExponent.eq_1 iteratedQuadraticStep) ?_ fun _ => ?_
  rotate_left
  refine step 0 45 (exponentSum5.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 40 (diagonalGadgetBound.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 55 (rationalTransferSize.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 15 (uniformChartDegreeBound.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 2020 (chartWeightParameter.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 20 (modelHeightConstant2.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 2030 (chartDegreeAllowance.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 2050 (chartLevel.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 1 2065 (reductionBound3.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 2 2100 (stageExponentBound.eq_1 explicitTransferCost) ?_ fun _ => ?_
  rotate_left
  refine step 2 2115 (modelTransferBound.eq_1 explicitTransferCost) ?_ fun _ => ?_
  rotate_left
  refine step 2 2115 (stageCountBound.eq_1 explicitTransferCost) ?_ fun _ => ?_
  rotate_left
  refine step 2 2150 (schemeToModelInputSize.eq_1 explicitTransferCost) ?_ fun _ => ?_
  rotate_left
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals
    try delta integerTransferSize integerPointInputSize combinedBound4 refactorParamBound factorialShift latticeSizeBound pullbackExponent clearedExponent2 taylorSpanBound clearedDegree taylorSpanWeight
    try delta explicitTransferSize denominatorClearingExponent uniformInterpolationBound archimedeanFrameConstant k2 gadgetDegreeBound DegreeOneLift.bound chartSizeExponent auxiliarySchemeSize
    apply RelativeGrowthBound.mono
    case h =>
      repeat' with_reducible first
        | assumption | exact RelativeGrowthBound.self | exact RelativeGrowthBound.const _ | apply RelativeGrowthBound.add | apply RelativeGrowthBound.mul
        | apply RelativeGrowthBound.pow_const2 | apply RelativeGrowthBound.pow | apply RelativeGrowthBound.factorial2 | apply RelativeGrowthBound.log_two | apply RelativeGrowthBound.elim
        | apply RelativeGrowthBound.coefficient_bound | (apply RelativeGrowthBound.map_mem2; assumption) | delta explicitTransferCost schemeTransferCost explicitTransferCost2
    all_goals decide

open RelativeGrowthBound in
theorem uniform_count_transform_tower_bound {z : ℕ → ℕ} {T : ℕ → ℕ → ℕ} {j c J C : ℕ} (hz : RelativeGrowthBound (fun b => b) j c z)
    (hT : RelativeGrowthBound (fun p : ℕ × ℕ => p.1 + p.2) J C fun p => T p.1 p.2) :
    RelativeGrowthBound (fun p : ℕ × ℕ => p.1 + p.2) (j + J) (c + C + 6) fun p => Height4.rescaledThreshold z T p.1 p.2 := by
  have f := hz.comp (self.of_le2 fun p : ℕ × ℕ => Nat.le_add_right p.1 p.2)
  have t := hT.comp (u := fun p : ℕ × ℕ => (z p.1, p.2)) (f.add (self.of_le2 fun p => Nat.le_add_left p.2 p.1))
  exact ((t.add (const 1)).mul f).mono (by omega) (by omega)

open RelativeGrowthBound Height4 in
theorem cutoff_le_degree_tower (d n : ℕ) : explicitAbcBound d n ≤ expTower (100 * (d + 1)) (d + n) := by
  obtain ⟨hSetup, hH, hD, -, -, -, -, -, -, -, hF⟩ := auxiliary_function_tower_bounds
  obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := elimination_function_tower_bounds
  have hB : RelativeGrowthBound (fun b => b) 6 130 E.importedConstantZero := fun _ _ _ hy hx => integer_vanishing_tower_bound hy hx
  have hK : RelativeGrowthBound (fun b => b) 6 2510 (transferredIterationBound explicitTransferCost explicitTransferSize) := by
    delta transferredIterationBound Function.comp
    exact h₀.map_mem2 (h₂.map_mem2 (h₃.map_mem2 h₄))
  have hG := (((((hD.add hSetup).add hH).add minimum_size_tower_bound).add (hK.comp hF)).add
    ((const 100).mul (pow_const2 (e := 5) (self.add (const 1))))).sum2
  have hT := (const 2).mul (uniform_count_transform_tower_bound hF (uniform_count_transform_tower_bound h₄ (uniform_count_transform_tower_bound h₃ (uniform_count_transform_tower_bound h₂
    (T := fun g m => (E.importedConstantZero (integerTransferSize iteratedQuadraticStep g m) + 1) * integerTransferSize iteratedQuadraticStep g m) (((hB.map_mem2 h₁).add (const 1)).mul h₁)))))
  have h := recursive_cutoff_tower_bound (T := fun b m => 2 * rescaledThreshold modelTranslationInputSize (transferredDyadicThreshold E.importedConstantZero explicitTransferCost explicitTransferSize) b m)
    (hG.mono (by decide) (by decide)) (hT.mono (by decide) (by decide)) d 0 (d + n + 20) (d + 2 * n + 5) (by omega)
    (tower_bound_of_le_two_pow (a := d + 2 * n + 5) (by
      have : d + n < 2 ^ (d + n) := Nat.lt_two_pow_self
      rw [add_zero, pow_add]
      omega))
  have e : 100 * (d + 1) = 0 + (96 * d + 21) + 2 + (4 * d + 77) := by ring
  rw [e]
  exact (le_trans h (tower_mono10 (0 + (96 * d + 21) + 2) (by omega))).trans (tower_add_le_tower_add_height _ _ _)

end ArithmeticCore.UniformSelection.CutoffBound

theorem ArithmeticCore.UniformSelection.number_field_abc_degree_tower : StatementData.NumberFieldAbcDegreeTower := fun d n F _ _ hF x h0 h1 =>
  (explicit_abc_bound_spec d n F hF x h0 h1).trans (add_le_add le_rfl (Nat.cast_le.2 (CutoffBound.cutoff_le_degree_tower d n)))
