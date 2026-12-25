import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic

/-!
# Residue-class selection used in the change of modulus (`pairs.md`)

If more than half of the classes modulo `p` are allowed, every class is a sum of two
allowed classes.  This is the step "more than half the classes are allowed, so every
residue is a sum of two allowed classes" of `results/grekos-typical-order/pairs.md`.
-/

namespace GrekosTypicalOrder

open Finset

/-- More than half of the classes: every class is a sum of two allowed ones. -/
theorem exists_add_of_card_gt_half {p : ℕ} [NeZero p] (S : Finset (ZMod p))
    (hS : p < 2 * S.card) (r : ZMod p) : ∃ a ∈ S, ∃ b ∈ S, a + b = r := by
  classical
  have hcard : (S.image (fun x => r - x)).card = S.card :=
    card_image_of_injective _ (sub_right_injective)
  have hle : (S ∪ S.image (fun x => r - x)).card ≤ p := by
    simpa [ZMod.card] using card_le_univ (S ∪ S.image (fun x => r - x))
  have hinter : (S ∩ S.image (fun x => r - x)).Nonempty := by
    rw [← card_pos]
    have := card_union_add_card_inter S (S.image (fun x => r - x))
    omega
  obtain ⟨a, ha⟩ := hinter
  rw [mem_inter, mem_image] at ha
  obtain ⟨haS, b, hbS, hb⟩ := ha
  exact ⟨a, haS, b, hbS, by rw [← hb]; ring⟩

end GrekosTypicalOrder
