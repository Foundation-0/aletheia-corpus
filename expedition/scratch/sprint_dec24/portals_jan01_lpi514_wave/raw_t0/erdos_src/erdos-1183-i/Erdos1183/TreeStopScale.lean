import Erdos1183.TreeSheetStop
import Erdos1183.TreeNoRemote

/-! Rank and slope margins follow from the chosen one-band recipe.
Only one additional loss inequality is used for the retained-source
selection and the remote tests. -/

namespace Erdos1183.Tree.Compare.BandPlan
open Finset Terminal Terminal.Run Remote Incoming
open scoped Classical BigOperators
noncomputable section

variable {α : Type} [PartialOrder α] [DecidableEq α] [Fintype α]
    {P : Recipe} {H B c m g p j k t r : ℕ}
    {Q : Node α} {wt : α → ℕ}

def loss (u : BandPlan H B c P) := lossAt P.Q u.g P.t P.p

theorem order (u : BandPlan H B c P) : u.g+2 ≤ P.g := by
  have hh : 2^u.g ≤ P.q := (Nat.le_add_left _ _).trans u.room
  have hq := u.valid.active
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
  rw [pow_add,show 2^u.g*2^2 = 2^u.g*2*2 by ring]
  exact (Nat.mul_le_mul (Nat.mul_le_mul hh (Nat.le_mul_of_pos_right _ hq))
    (Nat.le_mul_of_pos_right _ hq)).trans u.valid.pool

theorem price_bits (u : BandPlan H B c P) : bits (u.g+2) P.p+2 ≤ P.w := by
  have h := u.order
  have hp : P.p+1 ≤ P.big+1 := by unfold Recipe.big;omega
  have hh := Nat.mul_le_mul (Nat.succ_le_succ h)
    (Nat.mul_le_mul (Nat.mul_le_mul_left 16 h) hp)
  have hT := u.valid.pos.trans_le u.valid.depth
  have hk : 0 < initialWidth P.Q P.t := Nat.mul_pos (Nat.mul_pos u.valid.pos u.valid.pos) hT
  have h₂ := Nat.le_mul_of_pos_left (initialWidth P.Q P.t+initialWidth P.Q P.t)
    (Nat.succ_pos P.g)
  simp only [Nat.succ_eq_add_one] at hh h₂
  apply le_trans _ u.valid.size
  unfold bits Recipe.extra runCost totalCost localCost
  omega

theorem slope (u : BandPlan H B c P) :
    2*((u.g+2+1)*(32*(u.g+2))*(20*P.Q*(u.g+2))) ≤ P.t := by
  have hl := u.order
  apply le_trans _ u.valid.slope
  exact Nat.mul_le_mul_left 2
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.add_le_add_right hl 1) (Nat.mul_le_mul_left 32 hl))
      (Nat.mul_le_mul_left (20*P.Q) hl))

theorem cost (u : BandPlan H B c P) (hs : (Q.shifts wt).card ≤ 2^u.g) :
    Incoming.Cost (Q.carrywt wt) P.Q P.h P.b (u.g+2) P.t := by
  have hx := incoming_levels (P := Q) (wt := wt) (g := u.g) hs
  exact ⟨u.valid.small,u.valid.depth,u.valid.need,hx,u.slope⟩

theorem expense_saved (g p r : ℕ) : 16*Incoming.expense g p ≤ cubeLoss r (bits (g+2) p) := by
  have hh : g+2 ≤ bits (g+2) p := Nat.le_add_right _ _
  have h₁ : 6*Incoming.expense g p ≤ slack r (bits (g+2) p) := by
    unfold Incoming.expense slack
    omega
  have h₂ : 2 ≤ slack r (bits (g+2) p)+1 := by unfold slack;omega
  have h₃ := Nat.mul_le_mul_right (slack r (bits (g+2) p)) h₂
  unfold cubeLoss
  omega

theorem expense_small (u : BandPlan H B c P) (ht : 0 < t) (hm : u.loss ≤ m/t) :
    Incoming.expense u.g P.p ≤ Dyadic.units m (stopRate t) := by
  have h₁ : 16*Incoming.expense u.g P.p ≤ u.loss := expense_saved _ _ _
  refine Dyadic.units_many (d := stopRate t) (Nat.mul_pos (by decide) ht) ?_
  change Incoming.expense u.g P.p*(16*t) ≤ m
  rw [← mul_assoc,mul_comm _ 16]
  exact (Nat.le_div_iff_mul_le ht).mp (h₁.trans hm)

end
end Erdos1183.Tree.Compare.BandPlan




