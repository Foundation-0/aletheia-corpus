import AbcConjecture.NumberFields.Effective.IntegerVariables.Statement

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Var
open AbcFoundations AbcFoundations.Heights AbcNumberFields.E

theorem isProbabilityMeasure_map_of_measurable {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {g : α → β} (hg : Measurable g) :
    IsProbabilityMeasure (μ.map g) :=
  ⟨by rw [Measure.map_apply hg MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

theorem isProbabilityMeasure_law {σ : Type} [Fintype σ] {Z : σ → IVar} (l : ∀ α, Loc (Z α)) :
    IsProbabilityMeasure (law Z) :=
  isProbabilityMeasure_map_of_measurable (tuple_measurable l)

theorem confComp : ConfigurationRestrict := by
  intro σ τ _ _ Z z π h e
  refine ⟨fun b => h.1 (e b), ?_⟩
  have hl := tuple_measurable h.1
  have h1 : law (Z ∘ e) = (law Z).map (fun x b => x (e b)) := by
    unfold law
    rw [Measure.map_map Measurable.of_discrete hl]
    rfl
  have h2 : (Measure.pi fun b => boxLaw ((z ∘ e) b)) =
      (Measure.pi fun α => boxLaw (z α)).map (fun x b => x (e b)) :=
    (pi_map_comp (fun α => boxLaw (z α)) e).symm
  rw [h1, h2]
  have := isProbabilityMeasure_law h.1
  exact (totalVariation_map_le _ _ _).trans h.2

theorem confSized : ConfigurationSized := by
  intro σ _ Z z π h α
  refine ⟨h.1 α, ?_⟩
  have hl := tuple_measurable h.1
  have h1 : UniformNameMeasure.map (Z α) = (law Z).map (fun x => x α) := by
    unfold law
    rw [Measure.map_map Measurable.of_discrete hl]
    rfl
  have h2 : boxLaw (z α) = (Measure.pi fun α => boxLaw (z α)).map (fun x => x α) :=
    ((measurePreserving_eval (fun α => boxLaw (z α)) α).map_eq).symm
  rw [h1, h2]
  have := isProbabilityMeasure_law h.1
  exact (totalVariation_map_le _ _ _).trans h.2

theorem confMv : ConfigurationRename := by
  intro σ _ Z z π h g
  refine ⟨fun α => (h.1 α).variableMap₅ g, ?_⟩
  have e : law (mvF g Z) = law Z := by
    have h' := Measure.map_map (μ := UniformNameMeasure) (tuple_measurable h.1) (measurable_g g⁻¹)
    rw [prob_map_group_eq] at h'
    exact h'.symm
  rw [e]
  exact h.2

theorem confOfOff : ConfigurationOfOffProbability := by
  intro σ _ Z Z' z π π' h l' hoff
  refine ⟨l', ?_⟩
  have := isProbabilityMeasure_law h.1
  have := isProbabilityMeasure_law l'
  have h1 : tv (law Z') (law Z) ≤ π' := by
    refine (totalVariation_le_prob_ne (JetTheory.Loc.pi l') (JetTheory.Loc.pi h.1)).trans (le_trans ?_ hoff)
    refine measureReal_mono (fun ω hω => ?_)
    by_contra hc
    simp only [Set.mem_setOf_eq, not_exists, not_not] at hc
    exact hω (funext fun α => (hc α).symm)
  have h2 := totalVariation_triangle (law Z') (law Z) (Measure.pi fun α => boxLaw (z α))
  linarith [h.2]

end AbcNumberFields.E.Var
