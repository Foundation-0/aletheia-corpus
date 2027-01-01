import Erdos1183.TreeStamp
import Erdos1183.TreeCorePanel

/-! Convert a qualified source into its exact fraction of the uniform
incoming ideal mass. The price parameter can be either stopping length
or the smaller nonstopping rate times length. -/

namespace Erdos1183.Tree.Remote
open Finset Segment Erdos1183.Angle Terminal Terminal.Giant Incoming Slot
open scoped Classical BigOperators

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
    {P R : Node α} {wt : α → ℕ} {M : ℤ} {V : Channel M}
    {H A Q h b u k Y G d z r C F : ℕ} {U : Tile} {a c q : ℝ}
    {Z : Finset ℕ} {f : Focus V Y H (A+1)}

theorem using_mass {W : Finset (Finset ↥R.carry)} (hs : W ⊆ ideals ↥R.carry)
    (ht : ∀ I ∈ W, R.Throughout wt Z (extend I))
    (hp : 0 ≤ c) (hq : c*2^(r+1) ≤ a*q) (hc : R.copies ≤ 2^(k+1))
    (hw : 2^(k-r) ≤ W.card) :
    R.Backed c a q (R.Throughout wt Z) := by
  refine ⟨W.image extend,?_,?_,?_⟩
  · intro J hj
    obtain ⟨I,hi,rfl⟩ := mem_image.mp hj
    exact extend_ideal (mem_ideals.mp (hs hi))
  · intro J hj
    obtain ⟨I,hi,rfl⟩ := mem_image.mp hj
    exact ht _ hi
  · have hin : Function.Injective (@extend α _ R.carry) := by
      intro I J he
      simpa using congrArg (restrict R.carry) he
    rw [card_image_of_injective _ hin]
    have hl : R.copies ≤ 2^(r+1)*W.card := by
      apply hc.trans
      apply le_trans _ (Nat.mul_le_mul_left _ hw)
      rw [← pow_add]
      exact Dyadic.two_mono (by omega)
    calc
      c * R.copies ≤ c*(2^(r+1)*W.card) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hl) hp
      _ = c*2^(r+1)*W.card := by ring
      _ ≤ a*q*W.card := mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg _)
      _ = a*W.card*q := by ring

theorem Connection.backed (s : Connection R wt Q h b (k-r) k V Y)
    (B : Bridge P R wt U (Threshold.cutoff V) A)
    (hw : ∀ x, 0 < wt x) (hg : (R.shifts wt).card ≤ G) (hb : 0 < b)
    (hr : Room R k Q h H (A+1))
    (hp : 0 ≤ c) (hq : c*2^(r+1) ≤ a*q) (hc : R.copies ≤ 2^(k+1)) :
    R.Backed c a q (R.Throughout wt (marked P wt Q G f)) := by
  apply using_mass _ _ hp hq hc s.first.licensed.1
  · exact fun I hi => mem_ideals.mpr (mem_source.mp hi).1
  · exact fun _ hi _ hz => s.marked_all B f hw hg hb hr hi hz


def token (C F r d : ℕ) := budget C F * 2^(r+d) * 2^(r+1)

theorem token_ok (h : price R wt C F r d)
    (ha : (token C F r d:ℝ) ≤ a) (hq : (R.length wt:ℝ) ≤ q) :
    (R.score:ℝ)*2^(r+1) ≤ a*q := by
  have hh : R.score*2^(r+1) ≤ token C F r d * R.length wt := by
    apply (Nat.mul_le_mul_right _ h).trans
    unfold token
    apply le_of_eq
    ring
  apply le_trans _ (mul_le_mul ha hq (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans ha))
  exact_mod_cast hh

end Erdos1183.Tree.Remote

