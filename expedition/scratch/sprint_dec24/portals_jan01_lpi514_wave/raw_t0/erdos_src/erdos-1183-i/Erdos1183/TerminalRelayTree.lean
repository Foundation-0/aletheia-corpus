import Erdos1183.TerminalRelay
import Erdos1183.TreeCarry
import Erdos1183.TreeMeasured

/-! The measured crossing payment in the tree's native convention. -/

namespace Erdos1183.Terminal.Giant
open Finset
open scoped Classical

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
variable {Q : Tree.Node α} {wt : α → ℕ} {R : ℕ → ℕ → Prop}
variable {P B c x : ℕ}

def Echo (Q : Tree.Node α) (wt : α → ℕ) (R : ℕ → ℕ → Prop) (_ : Finset α) (x : ℕ) :=
  ∃ W ∈ Tree.traces Q.carry, ∃ y, Q.Copy wt W y ∧ R x y

omit [Fintype α] [PartialOrder α] in
theorem placed_copy (hx : Q.base ≤ x ∧ x ≤ Q.base+weight (Q.subwt wt) univ)
    (V : Finset ↥Q.carry) :
    Q.Copy wt (Tree.extend V) (x+weight (Q.carrywt wt) V) := by
  rw [Q.subwt_full] at hx
  have he : weight wt (Tree.extend V) = weight (Q.carrywt wt) V := Tree.extend_weight wt _
  refine ⟨x-Q.base,?_,?_⟩
  · unfold Tree.Node.length
    omega
  · unfold Tree.Node.start
    omega

theorem Relay.measured (h : Relay (Q.subwt wt) (Q.carrywt wt) Q.base P B c R) :
    Q.Measured wt c ((B:ℝ)*P) (Echo Q wt R) := by
  obtain ⟨F,G,Y,hF,hG,hlo,hhi,hc,hY⟩ := h
  have hpos : 0 < (ideals ↥Q.carry).card :=
    card_pos.mpr ⟨∅,mem_ideals.mpr (fun _ _ _ h => (notMem_empty _ h).elim)⟩
  obtain ⟨W,hW⟩ := card_pos.mp (pos_of_mul_pos_right (hpos.trans_le hhi) (Nat.zero_le P))
  refine Tree.Node.Measured.of_class (F := F) (d := Y.card) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) hF ?_ (by exact_mod_cast hc) (by exact_mod_cast hlo)
  intro V hV
  let f := fun x : ℕ => x+weight (Q.carrywt wt) V
  have hi : Function.Injective f := fun _ _ h => Nat.add_right_cancel h
  refine ⟨Y.image f,(card_image_of_injective _ hi).ge,?_⟩
  intro x hx
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  obtain ⟨hr,hm⟩ := hY z hz
  exact ⟨placed_copy hr V,Tree.extend W,Tree.extend_ideal (mem_ideals.mp (hG hW)),
    _,placed_copy hr W,hm V hV W hW⟩

end Erdos1183.Terminal.Giant
