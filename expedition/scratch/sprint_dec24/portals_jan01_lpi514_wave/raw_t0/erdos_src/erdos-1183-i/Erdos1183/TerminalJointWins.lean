import Erdos1183.AngleSparse

/-! Word-side joint tests and geometric alternatives for the three
uses of simultaneous rows. The small geometric set depends only
on the letters and the row data, never on their acceptance. -/

namespace Erdos1183.Terminal.Giant

open Finset Angle
open scoped Classical
noncomputable section

variable {γ : Type*} {key : ℤ → γ} {S : Finset ℕ} {primary p q : RunRow}
variable {n X X₁ X₂ C δ w j : ℕ}

def JointWins (S : Finset ℕ) (key : ℤ → γ) (primary p q : RunRow) (n X C δ w : ℕ) :=
  (success S n [primary,p,q]).card ≤ X ∨
    n+1 ≤ C*(sparse key p q n δ δ w).card

def OverlapWins (S : Finset ℕ) (key : ℤ → γ) (primary p : RunRow) (n X C δ w : ℕ) :=
  (success S n [primary,p]).card ≤ X ∨
    n+1 ≤ C*(thin key primary p n (primary.gaps+1-δ) (p.gaps+1-δ) w).card

def Many (key : ℤ → γ) (p q : RunRow) (w j : ℕ) :=
  w ≤ (letters key p j ∪ letters key q j).card

def Ranked (key : ℤ → γ) (p : RunRow) (δ j : ℕ) :=
  p.gaps+1 ≤ (letters key p j).card + δ

theorem Ranked.sites (h : Ranked key p δ j) :
    (p.sites j).card ≤ (letters key p j).card + δ := by
  have hh : (p.sites j).card ≤ p.gaps+1 := by
    unfold RunRow.sites row
    exact card_image_le.trans (card_range _).le
  exact hh.trans h

theorem save_or_raise {T D : Finset ℕ} {P : ℕ → Prop}
    (hx : X₁ + X₂ ≤ X)
    (hr : ∀ j ∈ T, ¬ P j → j ∈ D)
    (hm : (T.filter P).card ≤ X₁)
    (ht : C*D.card < n+1 → (T ∩ D).card ≤ X₂) :
    T.card ≤ X ∨ n+1 ≤ C*D.card := by
  rcases le_or_gt (n+1) (C*D.card) with h | h
  · exact Or.inr h
  left
  have hi : T ⊆ T.filter P ∪ (T ∩ D) := by
    intro j hj
    by_cases hp : P j
    · exact mem_union_left _ (mem_filter.mpr ⟨hj,hp⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨hj,hr _ hj hp⟩)
  exact (card_le_card hi).trans ((card_union_le _ _).trans ((Nat.add_le_add hm (ht h)).trans hx))

theorem JointWins.of_counts (hx : X₁+X₂ ≤ X)
    (hr : ∀ j ∈ success S n [primary,p,q], Ranked key p δ j ∧ Ranked key q δ j)
    (hm : ((success S n [primary,p,q]).filter (Many key p q w)).card ≤ X₁)
    (ht : C*(sparse key p q n δ δ w).card < n+1 →
      (success S n [primary,p,q] ∩ sparse key p q n δ δ w).card ≤ X₂) :
    JointWins S key primary p q n X C δ w := by
  apply save_or_raise hx _ hm ht
  intro j hj hn
  have h := hr _ hj
  exact mem_filter.mpr ⟨(mem_filter.mp hj).1,h.1.sites,h.2.sites,lt_of_not_ge hn⟩

theorem OverlapWins.of_counts (hx : X₁+X₂ ≤ X)
    (hr : ∀ j ∈ success S n [primary,p], Ranked key primary δ j ∧ Ranked key p δ j)
    (hm : ((success S n [primary,p]).filter (Many key primary p w)).card ≤ X₁)
    (ht : C*(thin key primary p n (primary.gaps+1-δ) (p.gaps+1-δ) w).card < n+1 →
      (success S n [primary,p] ∩
        thin key primary p n (primary.gaps+1-δ) (p.gaps+1-δ) w).card ≤ X₂) :
    OverlapWins S key primary p n X C δ w := by
  apply save_or_raise hx _ hm ht
  intro j hj hn
  have h := hr _ hj
  exact mem_filter.mpr ⟨(mem_filter.mp hj).1,Nat.sub_le_iff_le_add.mpr h.1,
    Nat.sub_le_iff_le_add.mpr h.2,lt_of_not_ge hn⟩

end
end Erdos1183.Terminal.Giant
