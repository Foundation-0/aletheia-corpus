/- Reading edition
Combines a discriminant bound from generating sets, uniform counts of bounded-height
elements in bounded degree, and invariance of normalized height under field embeddings.
-/

module
public import P.Arithmetic.P.PlaneModelHeightAndPointReductions
public import P.Arithmetic.U.UniformNorthcottCardinalityBound
public import P.Arithmetic.S.SmallGeneratingSubsetsOfNumberFields
public import P.Arithmetic.A.AvoidingLinearFormsOnIntegerGrids
public import P.Arithmetic.P.PrimitiveElementByEmbeddingSeparation
public import P.Arithmetic.P.PrimitiveElementFromFiniteGenerators
public import P.Arithmetic.F.FieldAndPowerBasisDiscriminants
public import P.Arithmetic.P.PowerDiscriminantHeightEstimate
public import P.Arithmetic.D.DiscriminantBoundsFromGeneratorHeights
public import P.Arithmetic.I.InfinitePlaceSumUnderExtension
public import P.Arithmetic.F.FinitePlaceHeightSumUnderExtension
public import P.Arithmetic.P.ProjectiveHeightExtensionByPlaces
public import P.Arithmetic.F.FrameBoundsFromSplittingFields

@[expose] public section

noncomputable section
namespace ArithmeticCore.HankelDeterminantsAndCurves.PlaneModels
open NumberField Module IntermediateField StatementData Height

namespace NumberFieldHeightFacts

theorem log_height_one_eq_finrank_mul_ht2 {F : Type} [Field F] [NumberField F] (x : F) :
    logHeight₁ x = finrank ℚ F * ht x := by
  have hpos : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold ht
  field_simp

theorem radical_integrality : ArithmeticCore.UniformDegreeBound2.DiscriminantBoundedByGeneratorHeight :=
  ArithmeticCore.UniformDegreeBound2.generator_discriminant_reduction ArithmeticCore.UniformDegreeBound2.bounded_generating_subset
    (ArithmeticCore.UniformDegreeBound2.primitive_element_of_generators ArithmeticCore.UniformDegreeBound2.bounded_linear_form_avoidance
      ArithmeticCore.UniformDegreeBound2.primitive_of_separates_embeddings)
    ArithmeticCore.UniformDegreeBound2.abs_field_discr_le_abs_power_discr ArithmeticCore.UniformDegreeBound2.log_power_discr_le_height

theorem log_discr_le_of_generators_height_le (d : ℕ) : ∃ c : ℝ, ∀ (F : Type) [Field F] [NumberField F] (T : Set F) (H : ℝ),
    finrank ℚ F ≤ d → adjoin ℚ T = ⊤ → 0 ≤ H → (∀ x ∈ T, ht x ≤ H) →
      Real.log |(discr F : ℝ)| ≤ c * (1 + H) := by
  choose C hC using radical_integrality
  refine ⟨∑ e ∈ Finset.range (d + 1), |C e| * e, fun F _ _ T H hd hT hH hx => ?_⟩
  have hpos : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hbound := hC (finrank ℚ F) F rfl T (finrank ℚ F * (1 + H)) (by nlinarith) (fun t htT => by
    rw [log_height_one_eq_finrank_mul_ht2]
    have := hx t htT
    nlinarith) hT
  have hle : |C (finrank ℚ F)| * (finrank ℚ F : ℝ) ≤ ∑ e ∈ Finset.range (d + 1), |C e| * e :=
    Finset.single_le_sum (f := fun e : ℕ => |C e| * (e : ℝ)) (fun i _ => by positivity)
      (Finset.mem_range.2 (by omega))
  calc Real.log |(discr F : ℝ)| ≤ C (finrank ℚ F) * (finrank ℚ F * (1 + H)) := hbound
    _ ≤ |C (finrank ℚ F)| * finrank ℚ F * (1 + H) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) (by linarith)
    _ ≤ _ := mul_le_mul_of_nonneg_right hle (by linarith)

theorem exists_uniform_encard_height_le (d : ℕ) (H : ℝ) : ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    {x : F | ht x ≤ H}.encard ≤ B := by
  choose B hB using fun e : ℕ => ArithmeticCore.UniformDegreeBound2.northcott_finite e (e * H)
  refine ⟨∑ e ∈ Finset.range (d + 1), B e, fun F _ _ hd => ?_⟩
  have hpos : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hHeightSetEq : {x : F | ht x ≤ H} = {t : F | logHeight₁ t ≤ (finrank ℚ F : ℝ) * H} := by
    ext x
    simp only [Set.mem_ofPred_eq, log_height_one_eq_finrank_mul_ht2]
    constructor <;> intro h <;> nlinarith
  rw [hHeightSetEq]
  calc _ ≤ (B (finrank ℚ F) : ℕ∞) := hB _ F rfl
    _ ≤ _ := by
        exact_mod_cast Finset.single_le_sum (f := B) (fun i _ => Nat.zero_le _)
          (Finset.mem_range.2 (by omega))

theorem ht_map4 (F₀ F : Type) [Field F₀] [NumberField F₀] [Field F] [NumberField F] (f : F₀ →+* F) (x : F₀) :
    ht (f x) = ht x := by
  let := f.toAlgebra
  have : Module.Finite F₀ F := Module.Finite.of_restrictScalars_finite ℚ F₀ F
  have hmul : finrank ℚ F₀ * finrank F₀ F = finrank ℚ F := Module.finrank_mul_finrank ℚ F₀ F
  have h := ArithmeticCore.ReciprocalDifferenceHeights.Frame.EffectiveMixedShimuraModelForm.frameBoundsFromSplitEstimates.log_height_one_algebra_map
    (ArithmeticCore.ReciprocalDifferenceHeights.Frame.EffectiveMixedShimuraModelForm.height_extension_of_place_sums ArithmeticCore.ReciprocalDifferenceHeights.Frame.EffectiveMixedShimuraModelForm.infinite_place_sum_extension
      ArithmeticCore.ReciprocalDifferenceHeights.Frame.EffectiveMixedShimuraModelForm.finite_place_sum_extension) F₀ F x
  have h0 : (0 : ℝ) < finrank F₀ F := by exact_mod_cast Module.finrank_pos
  have h1 : (0 : ℝ) < finrank ℚ F₀ := by exact_mod_cast Module.finrank_pos
  unfold ht
  change logHeight₁ (algebraMap F₀ F x) / _ = _
  rw [h, ← hmul]
  push_cast
  field_simp

end NumberFieldHeightFacts

theorem number_field_height_facts : NumberFieldHeightFacts :=
  ⟨NumberFieldHeightFacts.log_discr_le_of_generators_height_le, NumberFieldHeightFacts.exists_uniform_encard_height_le, NumberFieldHeightFacts.ht_map4⟩

end ArithmeticCore.HankelDeterminantsAndCurves.PlaneModels
