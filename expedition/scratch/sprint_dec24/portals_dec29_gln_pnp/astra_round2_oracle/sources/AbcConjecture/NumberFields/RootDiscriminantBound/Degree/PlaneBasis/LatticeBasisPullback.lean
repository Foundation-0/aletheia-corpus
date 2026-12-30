import AbcConjecture.NumberFields.AllDegrees.GeometryOfNumbers.LatticeBasisChange

noncomputable section
namespace AbcNumberFields.DegreeFree
open NumberField NumberField.mixedEmbedding Module
open scoped Classical nonZeroDivisors

variable {F : Type} [Field F] [NumberField F]

theorem exists_basis_map_eq_of_span_eq {M E : Type} [AddCommGroup M] [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (ψ : M →+ E) (hψ : Function.Injective ψ) (v : Basis (Fin n) ℤ M) (hv : LinearIndependent ℝ (ψ ∘ v))
    (b' : Fin n → E) (hspan : Submodule.span ℤ (Set.range b') = Submodule.span ℤ (Set.range (ψ ∘ v))) :
    ∃ e : Basis (Fin n) ℤ M, ∀ j, ψ (e j) = b' j := by
  have hR : Submodule.span ℝ (Set.range b') = Submodule.span ℝ (Set.range (ψ ∘ v)) := by
    rw [← Submodule.span_span_of_tower ℤ ℝ (Set.range b'), hspan, Submodule.span_span_of_tower]
  have hb : LinearIndependent ℝ b' := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, hR, ← Set.finrank]
    exact (linearIndependent_iff_card_eq_finrank_span.1 hv)
  have hU : IsUnitriangular (1 : Matrix (Fin n) (Fin n) ℤ) :=
    ⟨fun i => Matrix.one_apply_eq i, fun i j hij => Matrix.one_apply_ne hij.ne⟩
  obtain ⟨e, he⟩ := exists_basis_map_eq_unitriangular ψ hψ v b' hb hspan 1 hU
  refine ⟨e, fun j => ?_⟩
  rw [he j]
  simp [Matrix.one_apply]

end AbcNumberFields.DegreeFree
