import Erdos1183.TreeCoverRange

/-! Use every slot that cannot afford the crude polynomial charge as
a near slot. Their number is controlled by the injective schedule
rank, independently of the ambient horizon. -/

namespace Erdos1183.Tree.Remote
open Finset Growth Growth.Design Word Erdos1183.Tree.Dyadic
open scoped Classical BigOperators
noncomputable section

variable {α β κ Ω ι : Type} [PartialOrder α] [DecidableEq α] [Fintype α]
    {R : Board α β κ Ω ι} {s : Stage α} {e₀ : ℕ → ℕ}
    {L m e H B i n : ℕ} {loss : ℕ → ℕ}

def limit (B n : ℕ) := 2*(lg (lg n)+exponent B+32)

theorem powerful (h : limit B n ≤ rank i) : n ^ exponent B ≤ mag i := by
  have h₁ : lg i ≤ rank i := (Nat.le_add_right _ _).trans (rank_pair i).1
  have h₂ : lg (lg n)+1 + exponent B + 6 ≤ scaleLog i := by
    unfold limit at h
    unfold scaleLog
    omega
  have h₃ : (lg n+1)*exponent B*64 ≤ stretch i := by
    rw [show (64:ℕ) = 2^6 by decide]
    exact (((show Bits (lg n+1) (lg (lg n)+1) from lg_hi (lg n)).mul
      (Bits.nat _)).mul (Bits.refl _)).mono h₂
  exact ((show Bits n (lg n+1) from (lg_hi _).le).pow _).mono
    ((Nat.le_div_iff_mul_le (by decide : 0 < 64)).mpr h₃)

variable (v : Kit H)

def middle (m e B n : ℕ) := (v.book.hidden m e).filter fun i => mag i < n^exponent B

theorem middle_card (m e B n : ℕ) : (middle v m e B n).card ≤ limit B n := by
  rw [← card_range (limit B n)]
  apply card_le_card_of_injOn rank
  · intro i hi
    exact mem_range.mpr (lt_of_not_ge fun h => not_lt_of_ge (powerful h) (mem_filter.mp hi).2)
  · intro i hi j hj he
    have hm (t : ℕ) (ht : t ∈ middle v m e B n) : Mark t :=
      ((v.hidden_iff t).mp (Layout.mem_hidden.mp (mem_filter.mp ht).1).2.2).2
    exact (hm i hi).2.symm.trans ((congrArg point he).trans (hm j hj).2)

theorem under_place (hi : v.book.P i ≠ 1) : mag i ≤ v.book.D i := by
  have hh := ((v.hidden_iff _).mp hi).1
  have hp := (v.place (by have := (v.large i hh).index;omega : 0 < i)).1
  exact (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    ((Nat.div_le_self (stretch i) 64).trans ((stretch_cost i).trans
      ((v.small i hh).trans (Nat.div_le_self _ 4))))).trans hp

def screened (m e B n : ℕ) (loss : ℕ → ℕ) := bookMenu v m e (middle v m e B n) loss

theorem exterior (hp : R.Pending e₀ L s) :
    Distant (screened v m e R.B (s.P.length R.wt) loss) s.P R.wt := by
  let n := s.P.length R.wt
  have h₁ (i : ↥(v.book.hidden m e)) (hi : i.val ∉ middle v m e R.B n) :
      n^exponent R.B ≤ mag i.val :=
    le_of_not_gt fun h => hi (mem_filter.mpr ⟨i.property,h⟩)
  have h₂ (i : ↥(v.book.hidden m e)) (hi : i.val ∉ middle v m e R.B n) :
      n ≤ mag i.val :=
    (Nat.le_self_pow (by unfold exponent;omega : exponent R.B ≠ 0) _).trans (h₁ i hi)
  refine ⟨fun i hi => (h₂ i hi).trans (under_place v (Layout.mem_hidden.mp i.property).2.2),
    fun i hi => hp.reached.few.trans (h₂ i hi),?_⟩
  intro i hi
  change s.P.score*(s.P.copies:ℝ) ≤ credit i.val*(n:ℝ)
  exact_mod_cast Nat.mul_le_mul ((hp.healthy.trans (h₁ i hi)).trans (credit_le _)) hp.reached.few

end
end Erdos1183.Tree.Remote


