import AbcConjecture.NumberFields.Effective.IntegerVariables.Statement

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace AbcNumberFields.E.Var
open AbcFoundations AbcFoundations.Heights AbcFoundations.Heights.ShearDivision AbcNumberFields.E

theorem existsHat : ExistsHat := by
  intro σ _ _ q _ Z π hl hR
  obtain ⟨E, hU, hp⟩ := AbcFoundations.Heights.ShearDivision.exists_hat_index (q := q) hl
  exact ⟨E, hU, hp.trans hR⟩

theorem existsHatOn : ExistsHatOn := by
  intro σ _ _ q _ Z I K π hZ hR
  obtain ⟨E₀, J, hd, hE₀, hJ⟩ := AbcFoundations.JetTheory.exists_fresh (σ → ZMod q) (I ∪ K)
  have hE₀J : DependsOn E₀ ((I ∪ J : Finset Name) : Set Name) :=
    (AbcFoundations.JetTheory.FiniteVariables.dependsOn_of_is hJ).mono (by simp)
  have hZc : DependsOn (fun ω α => (Z α ω : ZMod q)) ((I ∪ J : Finset Name) : Set Name) := by
    intro ω ω' e
    funext α
    exact congrArg (fun z : ℤ => (z : ZMod q)) (hZ α fun i hi => e i (by simp [hi]))
  have l : ∀ α, Loc (Z α) := fun α => ⟨I, hZ α⟩
  have lr : Loc fun ω α => Z α ω % (q : ℤ) := (AbcFoundations.JetTheory.Loc.pi l).comp fun x α => x α % (q : ℤ)
  have lv : Loc fun ω α => ((E₀ ω α).val : ℤ) := hE₀.1.comp fun x α => ((x α).val : ℤ)
  obtain ⟨g, hg, hgp⟩ := AbcFoundations.JetTheory.conj_near hE₀J hZc
    (ε := tv (UniformNameMeasure.map fun ω α => Z α ω % (q : ℤ)) (Measure.pi fun _ => resLaw q)) fun A => by
      rw [← unif_map_val hE₀, totalVariation_comm]
      have h := (abs_sub_le_iff.1 (abs_sub_le_totalVariation (UniformNameMeasure.map fun ω α => ((E₀ ω α).val : ℤ))
        (UniformNameMeasure.map fun ω α => Z α ω % (q : ℤ)) {c | (fun α => (c α : ZMod q)) ∈ A})).1
      rw [map_measureReal_apply (loc_measurable lv) MeasurableSet.of_discrete,
        map_measureReal_apply (loc_measurable lr) MeasurableSet.of_discrete] at h
      simpa [pr] using h
  have hv := AbcFoundations.JetTheory.FiniteVariables.dependsOn_varMove hg hE₀J
  refine ⟨fun α ω => variableMap₂ g E₀ ω α, J,
    Finset.disjoint_left.2 fun a ha haJ => Finset.disjoint_left.1 hd (Finset.mem_union_right _ ha) haJ,
    fun α ω ω' e => congrFun (hv fun i hi => e i (by simpa using hi)) α,
    hE₀.variableMap₃ g, (residue_prob_mono fun ω hω => Function.ne_iff.2 hω).trans (hgp.trans hR)⟩

end AbcNumberFields.E.Var
