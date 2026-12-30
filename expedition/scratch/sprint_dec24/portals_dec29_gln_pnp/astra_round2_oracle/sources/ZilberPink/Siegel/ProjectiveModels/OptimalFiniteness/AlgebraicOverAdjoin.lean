import Mathlib

namespace SiegelZilberPink.AlgebraicOverAdjoin

theorem countable_closure_finset (s : Finset ℂ) : Countable (Subfield.closure (s : Set ℂ)) := by
  rw [← Cardinal.mk_le_aleph0_iff]
  exact (Subfield.cardinalMk_closure_le_max _).trans (max_le Cardinal.mk_le_aleph0 le_rfl)

theorem countable_algebraicClosure (E : Subfield ℂ) [Countable E] :
    Countable (algebraicClosure E ℂ).toSubfield := by
  have h : Cardinal.mk (algebraicClosure E ℂ) ≤ Cardinal.aleph0 :=
    (Algebra.IsAlgebraic.cardinalMk_le_max E (algebraicClosure E ℂ)).trans
      (max_le Cardinal.mk_le_aleph0 le_rfl)
  exact Cardinal.mk_le_aleph0_iff.mp h

theorem isAlgClosed_algebraicClosure (E : Subfield ℂ) :
    IsAlgClosed (algebraicClosure E ℂ).toSubfield :=
  (algebraicClosure.isAlgClosure E ℂ).isAlgClosed

theorem isAlgebraic_mono {E E' : Subfield ℂ} (h : E ≤ E') {a : ℂ} (ha : IsAlgebraic E a) :
    IsAlgebraic E' a := by
  obtain ⟨p, hp, hpa⟩ := ha
  refine ⟨p.map (Subfield.inclusion h), (Polynomial.map_ne_zero_iff (RingHom.injective _)).mpr hp, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  exact hpa

theorem mem_algebraicClosure_of_not_algebraicIndependent_cons {E K : Subfield ℂ} {w : ℕ}
    (t : Fin w → ℂ) (hKE : ∀ k ∈ K, IsAlgebraic E k) (htE : ∀ i, t i ∈ E)
    (ht : AlgebraicIndependent K t) (a : ℂ)
    (h : ¬ AlgebraicIndependent K (Fin.cons a t : Fin (w + 1) → ℂ)) :
    a ∈ algebraicClosure E ℂ := by
  have hcomp : (fun o : Option (Fin w) => o.elim a t) ∘ finSuccEquiv w = Fin.cons a t := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp
  rw [← hcomp, algebraicIndependent_equiv, AlgebraicIndependent.option_iff_transcendental ht] at h
  have halg : IsAlgebraic (Algebra.adjoin K (Set.range t)) a := not_not.mp h
  set M := algebraicClosure E ℂ
  have hAM : ∀ x ∈ Algebra.adjoin K (Set.range t), x ∈ M := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact mem_algebraicClosure_iff.mpr (isAlgebraic_algebraMap (⟨t i, htE i⟩ : E))
    | algebraMap k => exact mem_algebraicClosure_iff.mpr (hKE k.1 k.2)
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  let f : Algebra.adjoin K (Set.range t) →+* M :=
    { toFun := fun x => ⟨x.1, hAM x.1 x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hf : Function.Injective f := by
    intro x y hxy
    exact Subtype.ext (congrArg (fun z : M => (z : ℂ)) hxy)
  obtain ⟨p, hp, hpa⟩ := halg
  have hM : IsAlgebraic M a := by
    refine ⟨p.map f, (Polynomial.map_ne_zero_iff hf).mpr hp, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact hpa
  exact mem_algebraicClosure_iff.mpr (hM.restrictScalars E)

end SiegelZilberPink.AlgebraicOverAdjoin
