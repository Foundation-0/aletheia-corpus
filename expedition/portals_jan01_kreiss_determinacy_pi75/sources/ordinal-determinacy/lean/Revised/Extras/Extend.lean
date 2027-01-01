import Comparison.Determinacy
import Boundary.Ordinary

/-! Extend an internal strategy on a smaller alphabet using its initial
move as a default on histories outside the smaller alphabet. -/
namespace UniversalDet.Revised.Extras
noncomputable section
open ZFSet Forcing Iteration TA Search.Code Search.Code.Small Companion Weak
variable {D X B C J A R : Z} {b : Seat}

/-- Both the graph on all histories and its agreement on the original
alphabet are explicit. The default move is in the smaller alphabet. -/
theorem extend_strategy (m : ModelsZF D) (hx : X ∈ D) (hj : J ∈ D)
    (sub : J ⊆ X) (t : Strategy (Letter J)) (ht : strategyZ t ∈ D) :
    ∃ s : Strategy (Letter X), strategyZ s ∈ D ∧
      (∀ l, (s l).val ∈ J) ∧
      ∀ l r, posZ l = posZ r → (s l).val = (t r).val := by
  classical
  let read (l : List (Letter X)) : List (Letter J) :=
    if h : posZ l ∈ Positions D J then (as_list h).choose else []
  let s : Strategy (Letter X) := fun l => incl sub (t (read l))
  have same (l : List (Letter X)) (r : List (Letter J)) (e : posZ l = posZ r) :
      (s l).val = (t r).val := by
    have k : posZ l ∈ Positions D J := e.symm ▸ position m hj r
    have u : read l = r := by
      unfold read
      rw [dite_eq_left k]
      exact posZ_injective ((as_list k).choose_spec.trans e)
    change (t (read l)).val = _
    rw [u]
  let F := prod (Positions D X \ Positions D J) ({(t []).val} : Z)
  have f : F ∈ D := m.product (m.difference (positions_in m hx) (positions_in m hj))
    (m.sing (m.trans _ hj (t []).property))
  have eq : strategyZ s = strategyZ t ∪ F := by
    ext z
    rw [mem_union]
    constructor
    · intro a
      obtain ⟨l,rfl⟩ := mem_range.mp a
      by_cases k : posZ l ∈ Positions D J
      · obtain ⟨r,e⟩ := as_list k
        left
        rw [← e]
        exact (strategyZ_at t _ _).mpr (same _ _ e.symm).symm
      right
      exact pair_mem_prod.mpr ⟨mem_sdiff.mpr ⟨position m hx l,k⟩,
        mem_singleton.mpr (by change (t (read l)).val = _; unfold read; rw [dite_eq_right k])⟩
    rintro (a|a)
    · obtain ⟨r,rfl⟩ := mem_range.mp a
      rw [← same_pos sub r]
      exact (strategyZ_at s _ _).mpr (same _ _ (same_pos sub r))
    obtain ⟨p,hp,y,hy,rfl⟩ := mem_prod.mp a
    obtain ⟨a,k⟩ := mem_sdiff.mp hp
    obtain ⟨l,rfl⟩ := as_list a
    apply (strategyZ_at s _ _).mpr
    change (t (read l)).val = y
    unfold read
    rw [dite_eq_right k]
    exact (mem_singleton.mp hy).symm
  exact ⟨s,eq.symm ▸ m.un ht f,fun l => (t (read l)).property,same⟩

end
end UniversalDet.Revised.Extras
