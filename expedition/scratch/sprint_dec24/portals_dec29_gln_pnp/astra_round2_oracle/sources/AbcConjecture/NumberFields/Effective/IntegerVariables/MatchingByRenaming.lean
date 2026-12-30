import AbcConjecture.NumberFields.Effective.IntegerVariables.Statement
import AbcConjecture.NumberFields.Effective.IntegerVariables.Basic
import AbcConjecture.Foundations.Heights.LiftSum.OneIndex

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Var
open AbcFoundations AbcFoundations.Heights AbcNumberFields.E

private theorem tuple_ne_iff {σ : Type} (g : GG) (Z Z' : σ → IVar) (ω : NameSampleSpace) :
    (variableMap₂ g (fun ω α => Z α ω) ω ≠ fun α => Z' α ω) ↔ ∃ α, mvF g Z α ω ≠ Z' α ω := by
  rw [Ne, funext_iff, not_forall]
  rfl

private theorem off_moveFamily_of_tuple {σ : Type} [Fintype σ] (g : GG) (Z Z' : σ → IVar) (π : ℝ)
    (h : UniformNameMeasure.real {ω | variableMap₂ g (fun ω α => Z α ω) ω ≠ fun α => Z' α ω} ≤ π) : Off (mvF g Z) Z' π := by
  unfold Off pr
  have e : {ω | ∃ α, mvF g Z α ω ≠ Z' α ω} = {ω | variableMap₂ g (fun ω α => Z α ω) ω ≠ fun α => Z' α ω} :=
    Set.ext fun ω => (tuple_ne_iff g Z Z' ω).symm
  rw [e]
  exact h

theorem matchOn : MatchOn := by
  intro σ _ Z Z' I π hZ hZ' hπ
  have d : DependsOn (fun ω α => Z α ω) (I : Set Name) := fun ω ω' e => funext fun α => hZ α e
  have d' : DependsOn (fun ω α => Z' α ω) (I : Set Name) := fun ω ω' e => funext fun α => hZ' α e
  have m := loc_measurable (⟨I, d⟩ : Loc fun ω α => Z α ω)
  have m' := loc_measurable (⟨I, d'⟩ : Loc fun ω α => Z' α ω)
  haveI : IsProbabilityMeasure (law Z) := isProbabilityMeasure_map_of_measurable m
  haveI : IsProbabilityMeasure (law Z') := isProbabilityMeasure_map_of_measurable m'
  obtain ⟨g, hg, hoff⟩ := JetTheory.conj_near d d' (ε := π) fun A => by
    have := abs_sub_le_totalVariation (law Z) (law Z') A
    unfold law at this
    rw [map_measureReal_apply m MeasurableSet.of_discrete,
      map_measureReal_apply m' MeasurableSet.of_discrete] at this
    exact (le_abs_self _).trans (this.trans hπ)
  exact ⟨g, hg, off_moveFamily_of_tuple g Z Z' π hoff⟩

theorem matchLaw : MatchLaw := by
  intro σ _ Z Z' π hZ hZ' hπ
  obtain ⟨g, hg⟩ := exists_smul_near_totalVariation (JetTheory.Loc.pi hZ) (JetTheory.Loc.pi hZ')
  exact ⟨g, off_moveFamily_of_tuple g Z Z' π (hg.trans hπ)⟩

theorem confExistsMv : ConfigurationExistsRenaming := by
  intro σ _ Z Z' z π π' hZ hZ'
  have m := loc_measurable (JetTheory.Loc.pi hZ.1)
  have m' := loc_measurable (JetTheory.Loc.pi hZ'.1)
  haveI : IsProbabilityMeasure (law Z) := isProbabilityMeasure_map_of_measurable m
  haveI : IsProbabilityMeasure (law Z') := isProbabilityMeasure_map_of_measurable m'
  have ht : tv (law Z) (law Z') ≤ π + π' := by
    refine (totalVariation_triangle (law Z) (Measure.pi fun α => boxLaw (z α)) (law Z')).trans ?_
    rw [totalVariation_comm (Measure.pi fun α => boxLaw (z α)) (law Z')]
    exact add_le_add hZ.2 hZ'.2
  exact matchLaw Z Z' (π + π') hZ.1 hZ'.1 ht

theorem sizedExistsMv : SizedExistsMv := by
  intro X x π hX hx
  have l0 := LiftSum.loc_sized x
  have m0 := loc_measurable l0
  have mX := loc_measurable hX.1
  haveI : IsProbabilityMeasure (UniformNameMeasure.map (JetTheory.sized x 0)) := isProbabilityMeasure_map_of_measurable m0
  haveI : IsProbabilityMeasure (UniformNameMeasure.map X) := isProbabilityMeasure_map_of_measurable mX
  obtain ⟨g, hg⟩ := exists_smul_near_totalVariation l0 hX.1
  refine ⟨g, ?_⟩
  have ht : tv (UniformNameMeasure.map (JetTheory.sized x 0)) (UniformNameMeasure.map X) ≤ π := by
    refine (totalVariation_triangle _ (boxLaw x) _).trans ?_
    rw [totalVariation_comm (boxLaw x) (UniformNameMeasure.map X)]
    linarith [LiftSum.totalVariation_sized_boxLaw_nonpos hx, hX.2]
  exact hg.trans ht

end AbcNumberFields.E.Var
