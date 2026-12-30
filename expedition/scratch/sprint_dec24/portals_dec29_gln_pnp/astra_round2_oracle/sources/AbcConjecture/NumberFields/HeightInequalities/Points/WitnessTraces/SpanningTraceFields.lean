import AbcConjecture.NumberFields.HeightInequalities.Points.WitnessTraces.SheetStatements
import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.SheetBaseChange

noncomputable section
namespace AbcNumberFields.Extra.Points.TraceWitnessOf
open AbcNumberFields.V.Four AbcNumberFields.V.Four.RationalWitnessSheet
open Fintype (card)

theorem traceSelectOf : TraceSelectOf := by
  intro hdual F γ σ E _ _ _ _ _ _ _ _ _ s r 𝒮 c y z t₀ ϑ₀ Ω hz hΩ hspanΩ hspan
  classical
  obtain ⟨β, hβ⟩ := hdual F E γ (Algebra.adjoin F (y : Set E)) Ω hΩ hspanΩ
  set c' : γ → E := algebraMap F E ∘ c
  let tf : Ω × Fin (card σ) → γ → E := fun p k => algebraMap F E (Algebra.trace F E ((p.1 : E) * z p.2 k))
  let f : Ω × Fin (card σ) → σ → E := fun p i => 𝒮.logSlope c' t₀ ϑ₀ (Sum.elim (tf p) 0) (.inl i)
  have hslope : ∀ b, (fun i => 𝒮.logSlope c' t₀ ϑ₀ (Sum.elim (z b) 0) (.inl i)) ∈
      Submodule.span E (Set.range f) := by
    intro b
    have hzb : z b = ∑ ω : Ω, β ω • tf (ω, b) := by
      rw [hβ (z b) fun k => Algebra.subset_adjoin (hz b k)]
      exact (Finset.sum_coe_sort Ω fun ω => β ω • fun k => algebraMap F E (Algebra.trace F E (ω * z b k))).symm
    have hsum : (fun i => 𝒮.logSlope c' t₀ ϑ₀ (Sum.elim (z b) 0) (.inl i)) = ∑ ω : Ω, β ω • f (ω, b) := by
      funext i
      rw [hzb, logSlope_elim_sum]
      simp [f, Finset.sum_apply]
    rw [hsum]
    exact Submodule.sum_mem _ fun ω _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(ω, b), rfl⟩)
  obtain ⟨sel', hsel'⟩ := exists_select (S := E) (m := card σ) (by simp) f
  refine ⟨fun b => (sel' b).map fun p => ((p.1 : E), p.2), ?_, ?_⟩
  · intro b p hp
    obtain ⟨q, -, rfl⟩ := Option.map_eq_some_iff.1 hp
    exact q.1.2
  · rw [spanning_iff] at hspan ⊢
    intro v
    refine SetLike.le_def.1 (sup_le_sup_left ?_ _) (hspan v)
    refine (Submodule.span_le.2 ?_).trans (hsel'.symm.trans ?_).le
    · rintro _ ⟨b, rfl⟩
      exact hslope b
    · congr 2
      funext b i
      dsimp only
      cases sel' b with
      | none =>
        simp only [Option.map_none, Option.elim_none, map_zero, Pi.zero_apply]
        exact (logSlope_zero 𝒮 c' t₀ ϑ₀ _).symm
      | some p => rfl

end AbcNumberFields.Extra.Points.TraceWitnessOf
