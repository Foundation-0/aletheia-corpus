import AbcConjecture.NumberFields.Effective.IntegerVariables.Statement
import AbcConjecture.Foundations.Heights.ProductLaws.BoxLaw
import AbcConjecture.Foundations.JetTheory.Lifts.MinimizerSplitting.IndependentCopies

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Var
open AbcFoundations AbcFoundations.Heights AbcNumberFields.E

open Classical in
theorem map_eq_pi_boxLaw_of_unif {τ : Type} [Fintype τ] {w : τ → ℝ} {E : NameSampleSpace → ∀ β, ProductLaws.box (w β)}
    (hE : AbcFoundations.JetTheory.Unif E) :
    UniformNameMeasure.map (fun ω β => (E ω β : ℤ)) = Measure.pi fun β => boxLaw (w β) := by
  have hm : Measurable fun ω β => (E ω β : ℤ) := loc_measurable (hE.1.comp fun x β => (x β : ℤ))
  refine Measure.ext_of_singleton fun x => ?_
  rw [Measure.map_apply hm MeasurableSet.of_discrete, Measure.pi_singleton]
  simp only [ProductLaws.boxLaw_singleton]
  by_cases hx : ∀ β, x β ∈ ProductLaws.box (w β)
  · have e : (fun ω β => (E ω β : ℤ)) ⁻¹' {x} = {ω | E ω = fun β => ⟨x β, hx β⟩} := by
      ext ω
      simp [funext_iff, Subtype.ext_iff]
    have h : UniformNameMeasure.real {ω | E ω = fun β => ⟨x β, hx β⟩} = _ := hE.2 _
    rw [e, ← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (ENNReal.prod_ne_top fun β _ => by
      simp [hx β, Finset.ne_empty_of_mem (hx β)]), ← measureReal_def, h]
    simp [hx, ENNReal.toReal_prod]
  · obtain ⟨β, hβ⟩ := not_forall.1 hx
    have e : (fun ω β => (E ω β : ℤ)) ⁻¹' {x} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω => hβ (congrFun hω β ▸ (E ω β).2)
    rw [e, measure_empty, Finset.prod_eq_zero (Finset.mem_univ β) (by simp [hβ])]

open Classical in
theorem freshExists : FreshExists := by
  intro τ _ I w
  have : Nonempty (∀ β, ProductLaws.box (w β)) := ⟨fun β => ⟨0, ProductLaws.zero_mem_box _⟩⟩
  obtain ⟨E, J, hd, hE, hdep⟩ := AbcFoundations.JetTheory.MinimizerSplitting.exists_fresh_dep (∀ β, ProductLaws.box (w β)) I
  refine ⟨fun β ω => (E ω β : ℤ), J, hd, fun β => ?_, map_eq_pi_boxLaw_of_unif hE⟩
  intro ω ω' h
  exact congrArg (fun e => ((e β : ProductLaws.box (w β)) : ℤ)) (hdep h)

end AbcNumberFields.E.Var
