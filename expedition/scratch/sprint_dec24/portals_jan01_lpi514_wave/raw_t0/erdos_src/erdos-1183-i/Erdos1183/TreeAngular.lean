import Erdos1183.TreeCapBridge
import Erdos1183.TerminalRecipeSite

/-! The active recipe may use any angular witness selected by the
layout. Its measured charge is covered by the fixed slot plus a
local residual, with one factor F available for all bands. -/

namespace Erdos1183.Tree.Compare.BandPlan
open Finset Terminal.Run Terminal.Giant Growth Growth.Design Word
open scoped Classical BigOperators
noncomputable section

variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]
    {Q : Node α} {wt : α → ℕ} {P : Recipe}
    {m H B c i : ℕ} {v : Kit H} {u : BandPlan H B c P}

theorem static_prices (h : P.F^200 ≤ Remote.mag i) :
    P.F^52 ≤ Sweep.cash i ∧ P.F^55 ≤ Sweep.denom i := by
  rw [Recipe.F,← pow_mul,Remote.mag] at h
  have hs := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp h
  rw [Recipe.F,← pow_mul,← pow_mul,Sweep.cash,Sweep.denom]
  exact ⟨Nat.pow_le_pow_right (by decide) (by omega),Nat.pow_le_pow_right (by decide) (by omega)⟩

theorem dynamic_margin (h : P.Valid) : 4*(1+2*(↑(P.F^3:ℕ):ℤ)) ≤ (↑(P.F^200:ℕ):ℤ) := by
  have hh : 12*P.F^3 ≤ P.F^4 := by
    rw [pow_succ' P.F 3]
    exact Nat.mul_le_mul_right _ (le_trans (by decide) h.bits)
  have hm : 4*(1+2*P.F^3) ≤ P.F^200 := by
    have := Nat.pow_pos P.positive (n := 3)
    exact le_trans (by omega) (hh.trans (P.power (by decide)))
  exact_mod_cast hm

theorem scale (h : P.Valid) : Rate.scale P.N ≤ P.F := by
  have hl : Nat.log 2 P.N+1 ≤ P.F :=
    (Nat.succ_le_succ (Nat.log_mono_right (Nat.le_mul_of_pos_left _ h.pos))).trans h.log
  exact max_le h.twice ((Nat.sqrt_le_self _).trans ((Nat.le_succ _).trans hl))

abbrev Cell (u : BandPlan H B c P) (v : Kit H) (m : ℕ) :=
  ↥(v.book.hidden (min m u.top) u.e)

namespace Early
variable (he : u.Early)

def slot (he : u.Early) (i : u.Cell v m) : Sweep.Slots v m c := by
  have hi := Layout.mem_hidden.mp i.property
  exact ⟨i.val,Layout.mem_hidden.mpr ⟨hi.1.trans_le (min_le_left _ _),
    (max_le u.hidden he.large).trans hi.2.1,hi.2.2⟩⟩

theorem inj : Function.Injective (he.slot (v := v) (m := m)) := by
  intro i j hij
  have hh := congrArg (fun x : Sweep.Slots v m c => x.val) hij
  exact Subtype.ext hh

def cost (he : u.Early) (Q : Node α) (wt : α → ℕ) (i : u.Cell v m) :=
  (Sweep.book v (he.slot i)).price Q wt

def tax (he : u.Early) (Q : Node α) (wt : α → ℕ) (i : u.Cell v m) :=
  he.cost Q wt i / P.F + ((Q.length wt/P.F^4:ℕ):ℝ)

theorem tax_nn (Q : Node α) (wt : α → ℕ) (i : u.Cell v m) :
    0 ≤ he.tax Q wt i :=
  add_nonneg (div_nonneg (Sweep.Meter.positive ..) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

theorem crossing (hn : P.N = Q.length wt) (hg : (Q.shifts wt).card ≤ P.F) :
    P.Crossing Q wt (u.valid.ready v m u.top u.reach).frame (he.tax Q wt) := by
  intro i b hi hm
  have hv : P.F^200 ≤ Remote.mag i := u.reach.later (Layout.mem_hidden.mp i.property).2.1
  have hj := visible_margin hv
  have hfits : Sweep.Fits ((u.valid.ready v m u.top u.reach).frame.data i)
      (P.F^3) (Sweep.book v (he.slot i)) := by
    refine ⟨rfl,?_,dynamic_margin u.valid,hj⟩
    intro d z w hs
    exact Sweep.static_seen _ i ((P.power (by decide : 48 ≤ 200)).trans hv) hs
  exact hfits.pay hi.le hm P.positive (hn ▸ scale u.valid) hg
    ((Nat.le_self_pow (by decide : 3 ≠ 0) _).trans hj) (static_prices hv).1 (static_prices hv).2

end Early
end
end Erdos1183.Tree.Compare.BandPlan

