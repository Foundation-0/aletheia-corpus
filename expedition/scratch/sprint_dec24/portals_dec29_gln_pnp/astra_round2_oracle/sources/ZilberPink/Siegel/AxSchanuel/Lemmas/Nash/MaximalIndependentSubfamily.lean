import Mathlib
import ZilberPink.Siegel.AxSchanuel.Statements.Part03

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace SiegelZilberPink.AxSchanuelOnArc

private lemma indOn_of_surjective {E κ κ' : Type} {D : Set E} {b : E → κ → ℂ} {b' : E → κ' → ℂ}
    (τ : κ' → κ) (hτ : Function.Surjective τ) (hb : ∀ w o, b' w o = b w (τ o))
    (h : IndOn D b') : IndOn D b := by
  intro P hP
  have hσ : Function.Injective (Function.surjInv hτ) := Function.injective_surjInv hτ
  apply MvPolynomial.rename_injective _ hσ
  rw [map_zero]
  apply h
  intro w hw
  rw [MvPolynomial.eval_rename]
  have hc : b' w ∘ Function.surjInv hτ = b w := by
    funext x
    simp [hb, Function.surjInv_eq hτ]
  rw [hc]
  exact hP w hw

private lemma algOn_of_injective {E κ κ' : Type} {D : Set E} {b : E → κ → ℂ} {b' : E → κ' → ℂ}
    {φ : E → ℂ} (σ : κ → κ') (hσ : Function.Injective σ) (hb : ∀ w i, b w i = b' w (σ i))
    (h : AlgOn D b φ) : AlgOn D b' φ := by
  obtain ⟨P, hP0, hP⟩ := h
  refine ⟨P.map (MvPolynomial.rename σ).toRingHom, ?_, fun w hw => ?_⟩
  · exact (Polynomial.map_ne_zero_iff (MvPolynomial.rename_injective σ hσ)).2 hP0
  · have hc : (MvPolynomial.eval (b' w)).comp (MvPolynomial.rename σ).toRingHom =
        MvPolynomial.eval (b w) := by
      ext p <;> simp [hb]
    have := hP w hw
    simp only [evP, Polynomial.map_map] at this ⊢
    rwa [← hc] at this

private lemma indOn_option {E κ : Type} {D : Set E} {b : E → κ → ℂ} {φ : E → ℂ}
    (hφ : ¬ AlgOn D b φ) :
    IndOn D (fun w (o : Option κ) => Option.elim o (φ w) (b w)) := by
  intro P hP
  by_contra hne
  apply hφ
  refine ⟨MvPolynomial.optionEquivLeft ℂ κ P, ?_, fun w hw => ?_⟩
  · exact fun h0 => hne ((MvPolynomial.optionEquivLeft ℂ κ).injective (by rw [h0, map_zero]))
  · rw [evP, ← MvPolynomial.optionEquivLeft_elim_eval]
    exact hP w hw

private lemma algOn_self {E κ : Type} (D : Set E) (b : E → κ → ℂ) (i : κ) :
    AlgOn D b fun w => b w i :=
  ⟨Polynomial.X - Polynomial.C (MvPolynomial.X i), Polynomial.X_sub_C_ne_zero _,
    fun w _ => by simp [evP]⟩

private lemma extend {E ι d : Type} [Fintype ι] (D : Set E) (f : E → ι → ℂ) (a : E → d → ℂ)
    (ha : IndOn D a) : ∃ s : Finset ι,
      IndOn D (fun w => Sum.elim (a w) fun i : s => f w i.1) ∧
        ∀ j, AlgOn D (fun w => Sum.elim (a w) fun i : s => f w i.1) fun w => f w j := by
  classical
  let S := Finset.univ.powerset.filter
    fun s : Finset ι => IndOn D (fun w => Sum.elim (a w) fun i : s => f w i.1)
  have h0 : (∅ : Finset ι) ∈ S := by
    refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.empty_subset _), ?_⟩
    refine indOn_of_surjective (b' := a) (fun x => Sum.inl x) (fun o => ?_) (fun _ _ => rfl) ha
    rcases o with x | ⟨i, hi⟩
    · exact ⟨x, rfl⟩
    · exact absurd hi (Finset.notMem_empty i)
  obtain ⟨s, hsS, hmax⟩ := Finset.exists_max_image S Finset.card ⟨∅, h0⟩
  have hs := (Finset.mem_filter.1 hsS).2
  refine ⟨s, hs, fun j => ?_⟩
  by_cases hj : j ∈ s
  · exact algOn_self D (fun w => Sum.elim (a w) fun i : s => f w i.1) (Sum.inr ⟨j, hj⟩)
  by_contra hφ
  let τ : Option (d ⊕ s) → d ⊕ (insert j s : Finset ι) := fun o =>
    Option.elim o (Sum.inr ⟨j, Finset.mem_insert_self j s⟩)
      (Sum.elim Sum.inl fun i => Sum.inr ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
  have hτ : Function.Surjective τ := by
    rintro (x | ⟨i, hi⟩)
    · exact ⟨some (Sum.inl x), rfl⟩
    · by_cases hij : i = j
      · subst hij
        exact ⟨none, rfl⟩
      · exact ⟨some (Sum.inr ⟨i, (Finset.mem_insert.1 hi).resolve_left hij⟩), rfl⟩
  have hins : insert j s ∈ S := by
    refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ _), ?_⟩
    refine indOn_of_surjective τ hτ (fun w o => ?_) (indOn_option hφ)
    rcases o with _ | x | i <;> rfl
  have := hmax _ hins
  rw [Finset.card_insert_of_notMem hj] at this
  omega

theorem exists_maximal_algebraicIndependent_subfamily : N3a := by
  intro E ι _ D f
  refine ⟨fun hD => ?_, fun d a ha => extend D f a ha⟩
  obtain ⟨w0, hw0⟩ := hD
  have ha : IndOn D (fun (_ : E) (x : Empty) => x.elim) := by
    intro P hP
    apply (MvPolynomial.aeval_injective_iff_of_isEmpty (R := ℂ)
      (f := fun x : Empty => x.elim)).2 (algebraMap ℂ ℂ).injective
    rw [map_zero]
    exact hP w0 hw0
  obtain ⟨s, hind, halg⟩ := extend D f _ ha
  refine ⟨s, indOn_of_surjective (Sum.elim (fun x : Empty => x.elim) id)
    (fun i => ⟨Sum.inr i, rfl⟩) (fun w o => ?_) hind,
    fun j => algOn_of_injective (b := fun w => Sum.elim (fun x : Empty => x.elim) _) (Sum.elim
      (fun x : Empty => x.elim) id) ?_ (fun w o => ?_) (halg j)⟩
  · rcases o with x | i
    · exact x.elim
    · rfl
  · rintro (x | x) (y | y) h
    · exact x.elim
    · exact x.elim
    · exact y.elim
    · exact congrArg Sum.inr h
  · rcases o with x | i
    · exact x.elim
    · rfl

end SiegelZilberPink.AxSchanuelOnArc
