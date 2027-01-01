import Erdos1183.CleanAtlas

/-!
The prior ordinary-table observation for a fixed full list. Read
only the collected names of its active rows. Earlier ordinary
queries cost at most four times the maximal dyadic length per row.
-/
namespace Erdos1183.Near.Schedule
open Finset Law
open scoped Classical
noncomputable section

variable {α β τ M F γ : Type*} {κ : ℕ → ℕ → Type*} {U : Finset Slot}
  {g : Slot} {P : List Slot} {h : List τ} {j : τ}

theorem project_value {x x' : Store α κ U} {π : α → β} {b : Keys β κ}
    (he : project π b P x = project π b P x') (hg : g ∈ P)
    {i : κ g.1 g.2} (hi : i ∈ b (π x.1) g) :
    unwrap x.2 g.1 g.2 i = unwrap x'.2 g.1 g.2 i := by
  have hs : π x.1 = π x'.1 := congrArg Prod.fst he
  by_cases hu : g ∈ U
  · have hv := congrFun (congrFun (congrArg Prod.snd he) ⟨g,hu⟩) i
    simpa [project,unwrap,hg,hi,← hs,hu] using hv
  simp [unwrap,hu]

namespace Design

variable (D : Design τ κ M F γ)

def imageAt (g : Slot) (j : τ) : Finset (κ g.1 g.2) :=
  if hj : D.active j then univ.image ((D.form j hj).key g.1 g.2) else ∅

def queries (h : List τ) : Keys β κ :=
  fun _ g => h.toFinset.biUnion (D.imageAt g)

theorem queried {l : List τ} (ho : Occurs h l j) (hj : D.active j)
    (g : Slot) (d : Fin (D.size j)) (b : β) :
    (D.form j hj).key g.1 g.2 d ∈ D.queries h b g := by
  refine mem_biUnion.mpr ⟨j,List.mem_toFinset.mpr ho.member,?_⟩
  rw [imageAt,dite_eq_left hj]
  exact mem_image_of_mem _ (mem_univ _)

theorem count {t : ℕ} (ht : ∀ j hj, (D.form j hj).t = t)
    (h : List τ) (b : β) (g : Slot) :
    (D.queries h b g).card ≤ h.length*(4*2^t) := by
  refine card_biUnion_le.trans ?_
  refine (sum_le_sum (g := fun _ => 4*2^t) ?_).trans ?_
  · intro j _
    rw [imageAt]
    split
    · next hj =>
      have hv := (D.form j hj).scale.length_hi
      have hi := (D.form j hj).lower.trans_eq (ht j hj)
      have hu : D.size j ≤ 4 * 2^(D.form j hj).i := by exact_mod_cast hv
      refine card_image_le.trans ?_
      rw [card_univ,Fintype.card_fin]
      exact hu.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hi))
    exact Nat.zero_le _
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (List.toFinset_card_le h)

end Design
end
end Erdos1183.Near.Schedule
