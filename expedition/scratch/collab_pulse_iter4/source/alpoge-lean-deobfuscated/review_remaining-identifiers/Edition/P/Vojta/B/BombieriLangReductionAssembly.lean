/- Reading edition
Combines specialization obstructions, divisorial regularity, valuation covers and model
refinement to derive the stated Bombieri–Lang conclusion from the supplied hypotheses.
-/

module
public import P.Vojta.G.GeneralTypeDegeneracyStatements

@[expose] public section

namespace ArithmeticCore.V.SchemeSetting2

open StatementData

theorem model_forms_not_dense_of_conductor (hConductor3 : UnboundedSpecializationConductor) (hTrdeg11 : TrdegOverRational)
    (hRatDerivBasis : RationalDerivationBasis) (hPluriEval2 : PluriFormEvaluation) (hLog : PairLogFormCriterion)
    (hNoSpecReduction : NoSpecializationReduction) (hNoHomNotDense : NoHomImpliesNotDense) : ModelFormsNotDense := by
  intro k _ _ V n hn Y hY F _ _ _
  obtain ⟨A, hA, hE⟩ := hNoSpecReduction hConductor3 hTrdeg11 hRatDerivBasis hPluriEval2 hLog k V.functionField2 n Y hn hY F
  exact hNoHomNotDense k V F A hA hE

theorem divisorial_regularity_of_height_one (hRegNormal : RegularImpliesNormal) (hGroupAux : HeightOneReduction)
    (hDiv : HeightOneDivisorial) (hLocalGen : LocalFormGenerator) (hFormsRegular : FormsRegularUniv)
    (hDivisorialRegularity : DivisorialRegularityReduction) : DivisorialRegularity :=
  hDivisorialRegularity (hGroupAux hRegNormal) hDiv hLocalGen hFormsRegular

theorem is_regular_on_mono {k K : Type} [Field k] [Field K] [Algebra k K] {n m : ℕ} {S T : Set K}
    (hST : S ⊆ T) {ω : PluriForm2 k K n m} (hω : IsRegularOn2 k n m S ω) :
    IsRegularOn2 k n m T ω := by
  obtain ⟨t, c, z, hc, hz, rfl⟩ := hω
  exact ⟨t, c, z, fun a => hST (hc a), fun a e i => hST (hz a e i), rfl⟩

theorem bombieri_lang_of_model_refinement (hValuationCover : ValuationCoverByAlgebras) (hMod : ModelExists)
    (hRefinesCover : ModelRefinesCover) (hCombinedBounds : DivisorialRegularity) (hModelNotDense : ModelFormsNotDense) :
    ImportedBombieriLang := by
  intro k _ _ V n hn hModelForm F _ _ _
  obtain ⟨hT, m, ω, hOmegaSpec6, hω⟩ := hModelForm
  obtain ⟨J, A, hA, hcov⟩ := hValuationCover k V.functionField2 n hT (hMod k V)
  obtain ⟨Y, hY⟩ := hRefinesCover k V.functionField2 (hMod k V) J A (fun j => (hA j).1) hcov
  refine hModelNotDense k V n hn Y ⟨hT, m, ω, hOmegaSpec6, fun i b q => ?_⟩ F
  obtain ⟨j, p, hp⟩ := hY b q
  exact is_regular_on_mono hp (hCombinedBounds k _ n m (A j) (hA j) hT (ω i) (hω i) p)

theorem valuative_forms_not_dense_of_model (hMod : ModelExists) (hModelLift : ModelRegularForms)
    (hModelNotDense : ModelFormsNotDense) : ValuativeFormsNotDense := by
  intro k _ _ V n hn hModelForm F _ _ _
  obtain ⟨hT, m, ω, hOmegaSpec6, hω⟩ := hModelForm
  obtain ⟨Y, hY⟩ := hModelLift k V.functionField2 n m (n + 1) ω (hMod k V) hω
  exact hModelNotDense k V n hn Y ⟨hT, m, ω, hOmegaSpec6, hY⟩ F

theorem bombieri_lang_of_reductions (hConductor3 : UnboundedSpecializationConductor) (hValuationCover : ValuationCoverByAlgebras)
    (hTrdeg11 : TrdegOverRational) (hCoefficientBounds2 : RationalDerivationBasis) (hPluriEval2 : PluriFormEvaluation)
    (hLog : PairLogFormCriterion) (hNoSpecReduction : NoSpecializationReduction) (hNoHomNotDense : NoHomImpliesNotDense)
    (hMod : ModelExists) (hRefinesCover : ModelRefinesCover) (hRegNormal : RegularImpliesNormal)
    (hGroupAux : HeightOneReduction) (hDiv : HeightOneDivisorial) (hLocalGen : LocalFormGenerator)
    (hRepresentation11 : FormsRegularUniv) (hCombinedBounds : DivisorialRegularityReduction) : ImportedBombieriLang :=
  bombieri_lang_of_model_refinement hValuationCover hMod hRefinesCover
    (divisorial_regularity_of_height_one hRegNormal hGroupAux hDiv hLocalGen hRepresentation11 hCombinedBounds)
    (model_forms_not_dense_of_conductor hConductor3 hTrdeg11 hCoefficientBounds2 hPluriEval2 hLog hNoSpecReduction hNoHomNotDense)

end ArithmeticCore.V.SchemeSetting2
