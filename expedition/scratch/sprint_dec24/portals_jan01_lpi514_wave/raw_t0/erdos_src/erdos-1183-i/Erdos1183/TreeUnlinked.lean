import Erdos1183.TreeChannel
import Erdos1183.TreeLocalBase

/-! Link the entire dominant block to the previously settled panel
fees. A single slow match anywhere in any selected copy suffices. -/

namespace Erdos1183.Tree.Compare
open Finset Terminal Terminal.Giant Terminal.Run Remote Incoming Growth Growth.Design Word
open scoped Classical BigOperators
noncomputable section

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
    {Q : Node α} {wt : α → ℕ} {P : Recipe}
    {H m e M Z b q : ℕ} {v : Kit H}
    {W : Finset (Finset ↥Q.carry)} {ok : ℕ → Prop}

theorem width_charge (h : P.Valid) : reach P+P.N ≤ P.F^5*P.N := by
  have h₁ : P.N ≤ reach P := Nat.le_mul_of_pos_left _ (Nat.pow_pos P.positive)
  have h₂ : 2*reach P ≤ P.F^5*P.N :=
    (Nat.mul_le_mul_right _ (le_trans (by decide : 2 ≤ 256) h.bits)).trans_eq
      (by unfold reach;ring)
  omega

theorem unlinked (T : v.book.Ready m e M Z)
    (hc : Clear (global v m e) Q wt q) (hm : P.F^200 ≤ M) (hu : Reach e M)
    (D : Incoming.Block (Q.carrywt wt) W ok b)
    (h : P.Valid) (hn : Q.length wt = P.N) (hw : ∀ x, 0 < wt x)
    (hf : (Q.shifts wt).card ≤ P.F) (hs : weight D.incoming univ ≤ reach P)
    (hp : Q.copies ≤ P.F*W.card) (hr : Q.score ≤ P.F^4*Q.length wt) :
    Unlinked T.frame (broadY v m e) D.incoming (Q.base+weight (Q.carrywt wt) D.C)
      P.N (bases Q wt) := by
  intro K hK a ha x hx y hy i hslow
  rw [← hn] at hx hy hslow
  have hv : P.F^5 ≤ mag i :=
    (P.power (by decide)).trans (hm.trans (hu.later (Layout.mem_hidden.mp i.property).2.1))
  have ht : (Q.shifts wt).card ≤ mag i :=
    hf.trans ((Nat.le_self_pow (by decide : 5 ≠ 0) _).trans hv)
  have h₁ := bases_foot (lower_in D K hK) hx
  have h₂ := bases_foot ha hy
  have hz : W ⊆ ideals ↥Q.carry := fun I hi => mem_ideals.mpr (mem_box.mp (D.within hi)).1
  apply hc i
  refine spread_tender hw ht h₁ h₂ (slow_slot T i hslow) hz ?_ hp hr ?_
  · intro I hi z hcopy
    have hl : weight D.incoming univ+Q.length wt ≤ mag i*Q.length wt := by
      rw [hn]
      exact (Nat.add_le_add_right hs _).trans
        ((width_charge h).trans (Nat.mul_le_mul_right _ hv))
    exact (near_block D hi hcopy hx K).trans (by exact_mod_cast hl)
  · change ((P.F^4*P.F:ℕ):ℝ) ≤ (credit i:ℝ)
    rw [← pow_succ]
    exact_mod_cast hv.trans (credit_le _)

end
end Erdos1183.Tree.Compare
