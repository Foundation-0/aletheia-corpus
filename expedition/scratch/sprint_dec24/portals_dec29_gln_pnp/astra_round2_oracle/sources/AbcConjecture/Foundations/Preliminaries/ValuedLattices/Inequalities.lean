module

public import AbcConjecture.Foundations.HadamardValuedLattices.ValuedLatticeLemmas

@[expose] public section

noncomputable section
namespace AbcFoundations

namespace ValLat
variable {L : Type*} [Lattice L] [ValLat L]

theorem val_le_val {a b : L} (h : a ≤ b) : val a ≤ val b := ValLat.strict.monotone h

theorem d1_eq_add_sub (a b : L) : d1 a b = val a + val b - 2 * val (a ⊓ b) := by
  have := ValLat.modular a b
  rw [d1]; linarith

theorem zero_le_d1 (a b : L) : 0 ≤ d1 a b :=
  sub_nonneg.2 (val_le_val (inf_le_left.trans le_sup_left))

theorem abs_val_sub_le_d1 (a b : L) : |val a - val b| ≤ d1 a b := by
  have h₁ := val_le_val (inf_le_left : a ⊓ b ≤ a)
  have h₂ := val_le_val (inf_le_right : a ⊓ b ≤ b)
  rw [d1_eq_add_sub, abs_le]
  constructor <;> linarith

theorem d1_sup_add_d1_inf_le (a b c : L) : d1 (a ⊔ c) (b ⊔ c) + d1 (a ⊓ c) (b ⊓ c) ≤ d1 a b := by
  have h₁ : val ((a ⊓ b) ⊔ c) ≤ val ((a ⊔ c) ⊓ (b ⊔ c)) :=
    val_le_val (le_inf (sup_le_sup_right inf_le_left c) (sup_le_sup_right inf_le_right c))
  have h₂ : val ((a ⊓ c) ⊔ (b ⊓ c)) ≤ val ((a ⊔ b) ⊓ c) :=
    val_le_val (sup_le (inf_le_inf_right c le_sup_left) (inf_le_inf_right c le_sup_right))
  have h₃ := ValLat.modular (a ⊔ b) c
  have h₄ := ValLat.modular (a ⊓ b) c
  rw [d1, d1, d1, ← sup_sup_distrib_right, ← inf_inf_distrib_right]
  linarith

theorem d1_sup_sup_add_d1_inf_inf_le (a b a' b' : L) :
    d1 (a ⊔ a') (b ⊔ b') + d1 (a ⊓ a') (b ⊓ b') ≤ d1 a b + d1 a' b' := by
  have h₁ := d1_sup_add_d1_inf_le a b a'
  have h₂ := d1_sup_add_d1_inf_le a' b' b
  rw [sup_comm a' b, sup_comm b' b, inf_comm a' b, inf_comm b' b] at h₂
  have h₃ := d1_triangle (a ⊔ a') (b ⊔ a') (b ⊔ b')
  have h₄ := d1_triangle (a ⊓ a') (b ⊓ a') (b ⊓ b')
  linarith

theorem abs_val_inf_sub_le_d1 (u a b : L) : |val (u ⊓ a) - val (u ⊓ b)| ≤ d1 a b := by
  have h₁ := d1_sup_add_d1_inf_le a b u
  have h₂ := zero_le_d1 (a ⊔ u) (b ⊔ u)
  have h₃ := abs_val_sub_le_d1 (a ⊓ u) (b ⊓ u)
  rw [inf_comm u a, inf_comm u b]
  linarith

theorem val_inf_supermodular (u a b : L) :
    val (u ⊓ a) + val (u ⊓ b) ≤ val (u ⊓ (a ⊔ b)) + val (u ⊓ (a ⊓ b)) := by
  have h₁ := ValLat.modular (u ⊓ a) (u ⊓ b)
  have h₂ : val ((u ⊓ a) ⊔ (u ⊓ b)) ≤ val (u ⊓ (a ⊔ b)) := val_le_val le_inf_sup
  rw [← inf_inf_distrib_left] at h₁
  linarith

theorem val_inf_sub_le (u : L) {a b : L} (h : a ≤ b) : val (u ⊓ b) - val (u ⊓ a) ≤ val b - val a := by
  have h₁ := abs_val_inf_sub_le_d1 u a b
  rw [d1_of_le h, abs_sub_comm] at h₁
  exact (le_abs_self _).trans h₁

end ValLat

namespace RkLat
variable {L : Type*} [RkLat L]

theorem eq_bot_of_val_le {a : L} (h : val a ≤ 0) : a = ⊥ :=
  (ValLat.eq_of_le_of_val_le bot_le (h.trans_eq RkLat.val_bot.symm)).symm

theorem eq_top_of_le_val {a : L} (h : mass L ≤ val a) : a = ⊤ := ValLat.eq_of_le_of_val_le le_top h

end RkLat
end AbcFoundations
