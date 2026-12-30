import PCurvature.Hull.Statement

namespace PCurvatureTheory.Hull.Infinity
open Module
variable {F κ Λ : Type} [Field F] [Fintype κ] {φ : F →+* ℂ} {Z Z' : Submodule F (κ → F)} {r r' d d' : ℝ}

theorem near_mono {S S' : Set (κ → ℂ)} {s} (h : Near φ S Z r d) (near : ∀ x ∈ S', ∃ y ∈ S, ‖x - y‖ ≤ s) (z : Z ≤ Z') (hr : s + r ≤ r') (hd : d ≤ d') :
    Near φ S' Z' r' d' := by
  obtain ⟨E, e, h⟩ := h
  refine ⟨E, e.trans hd, fun x m => ?_⟩
  obtain ⟨y, m, l⟩ := near x m
  obtain ⟨v, m, k⟩ := h y m
  exact ⟨v, sup_le_sup_right (Submodule.span_mono (Set.image_mono z)) E m, by grw [norm_sub_le_norm_sub_add_norm_sub x y, l, k, hr]⟩

theorem near_iUnion [Fintype Λ] {S : Λ → Set (κ → ℂ)} (h : ∀ l, Near φ (S l) Z r d) : Near φ (⋃ l, S l) Z r (Fintype.card Λ * d) := by
  classical
  choose E e h using h
  have sum (s : Finset Λ) : finrank ℂ (s.sup E : Submodule ℂ _) ≤ s.card * d := by
    induction s using Finset.induction with
    | empty => simp
    | insert l s new ih =>
      rw [Finset.sup_insert, Finset.card_insert_of_notMem new]
      grw [Submodule.finrank_add_le_finrank_add_finrank]; push_cast; linarith [e l]
  refine ⟨_, sum .univ, fun x m => ?_⟩
  obtain ⟨l, m⟩ := Set.mem_iUnion.1 m
  exact (h l x m).imp fun v k => ⟨sup_le_sup_left (Finset.le_sup (f := E) (Finset.mem_univ l)) _ k.1, k.2⟩

end PCurvatureTheory.Hull.Infinity
