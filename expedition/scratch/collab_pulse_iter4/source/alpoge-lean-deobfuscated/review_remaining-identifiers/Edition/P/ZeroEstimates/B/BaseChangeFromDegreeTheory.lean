/- Reading edition
Shows that if every model admits a degree theory then scalar extension input exists, by
choosing a rational basis coming from an integral basis.
-/

module
public import P.ZeroEstimates.D.DescentOfScalarExtensionModel
public import P.ZeroEstimates.S.ScalarExtensionMatrixCompatibility
public import P.ZeroEstimates.N.NormValuationFormula
public import P.ZeroEstimates.R.ReductionCompatibilityBundle

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory

theorem base_change_of_degree_theory (hDegreeTheory : ∀ A : ArithmeticModel, Nonempty (DegreeTheory A)) : scalarExtensionExists := by
  intro L _ _ _ A ω
  let b : Module.Basis (Fin (Module.finrank ℚ L)) ℚ L :=
    Module.Basis.localizationLocalization ℚ (nonZeroDivisors ℤ) L ω
  have hb : ∀ j, b j = (ω j : L) := fun j =>
    Module.Basis.localizationLocalization_apply ℚ (nonZeroDivisors ℤ) L ω j
  obtain ⟨instanceData⟩ := ScalarExtensionData2.nonempty_of_card_le2 L b A
  obtain ⟨deg⟩ := hDegreeTheory A
  refine ⟨b, hb, instanceData, fun S hS => instanceData.generated_e S hS, fun U hU => instanceData.generated_ext U hU,
    fun S ε hε => instanceData.exists_generated_dist_lt2 S ε hε, fun ℓ _ _ _ S a ha => instanceData.valuation_eq_padicVal_norm_mul_dim ω hb deg ℓ S a ha,
    fun P _ ι => instanceData.reduceSub_compatibilities ω hb P ι⟩

end ZeroEstimates.Field
