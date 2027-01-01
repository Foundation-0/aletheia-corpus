import Erdos1183.TreeSheet
import Erdos1183.TreeMeterMenu

/-! At the parent of an actual crossing the slot is later than the
local exact cutoff. This proves both types of optional bounds using
the local band plan itself. -/

namespace Erdos1183.Tree.Compare
open Finset Terminal Terminal.Run Growth Growth.Design Word
open scoped Classical BigOperators
noncomputable section

variable {α β κ Ω ι : Type} [PartialOrder α] [DecidableEq α] [Fintype α]
    {R : Board α β κ Ω ι} {s : Tree.Stage α} {e₀ : ℕ → ℕ} {f : ℕ → ℕ → ℝ}
    {P : Recipe} {m L H B c i Q : ℕ} {v : Kit H}

theorem reserve_short (c i : ℕ) :
    Remote.reserve c i ≤ 2^(i+lg c+8) := by
  have hc : Bits c (lg c+1) := (lg_hi c).le
  have h := ((show Bits 16 4 by unfold Bits;decide).mul hc).mul (Bits.refl i).succ
  exact h.succ.succ.mono (by omega)

theorem visible_margin (h : P.F^200 ≤ Remote.mag i) : P.F^3 ≤ Sweep.small i := by
  rw [Recipe.F,← pow_mul,Remote.mag] at h
  have hs := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp h
  rw [Recipe.F,← pow_mul,Sweep.small]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem static_room (h : P.Valid) (hm : P.F^200 ≤ Remote.mag i) :
    P.F ≤ Remote.roomCap i := by
  rw [Remote.roomCap,Nat.le_div_iff_mul_le (by decide : 0 < 8)]
  refine le_trans ?_ ((P.power (by decide : 2 ≤ 200)).trans hm)
  rw [sq]
  exact Nat.mul_le_mul_left _ (le_trans (by decide) h.bits)

namespace BandPlan

structure Early (u : BandPlan H B c P) : Prop where
  large : Sweep.first ≤ u.e
  late : u.e+lg c+8 ≤ lg (lg P.N)

theorem cap_le (u : BandPlan H B c P) : u.cap ≤ P.F := by
  have hh := u.room.trans u.valid.q
  exact (Nat.le_mul_of_pos_left u.cap (by decide : 0 < (2:ℕ))).trans
    ((Nat.le_succ _).trans ((Nat.le_add_right _ _).trans hh))

theorem early_slot {u : BandPlan H B c P} (hc : 0 < c)
    (he : Early u) (hi : v.book.P i ≠ 1)
    (h : Board.Overlap c L (Terminal.Giant.Threshold.cutoff (Remote.openChannel v hi)) P.N) :
    P.F^200 ≤ Remote.mag i := by
  have hp := Remote.band_place v hi
  have hh := (Remote.overlap_range hc hp.1 hp.2 h).2
  have hv : lg P.N ≤ 2^(i+lg c+8) :=
    (Nat.le_add_right _ _).trans (hh.trans (reserve_short _ _))
  have hu := lg_le (hv.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)))
  exact u.reach.later (by have := he.late;omega)

end BandPlan

def Frugal (R : Board α β κ Ω ι) (H : ℕ) (e₀ : ℕ → ℕ) (L : ℕ) :=
  ∀ s, R.Pending e₀ L s → ∃ (P : Recipe) (u : BandPlan H R.B R.F.c P),
    P.N = s.P.length R.wt ∧ u.Early ∧ Cap ↥s.P.active u.cap

theorem Frugal.remote (hf : Frugal R H e₀ L) :
    Remote.CapAt (Remote.global v m R.F.c) R e₀ L := by
  intro s hp i ho x hx
  obtain ⟨P,u,hn,he,hc⟩ := hf s hp
  rw [← hn] at ho
  have hh := BandPlan.early_slot R.F.positive.2.2.1 he
    (Layout.mem_hidden.mp i.property).2.2 ho
  exact (hc x hx).trans (u.cap_le.trans (static_room u.valid hh))

theorem Frugal.angular (hf : Frugal R H e₀ L) : Sweep.CapAt v m R e₀ L := by
  intro s hp i ho x hx
  obtain ⟨P,u,hn,he,hc⟩ := hf s hp
  rw [← hn] at ho
  have hh := BandPlan.early_slot R.F.positive.2.2.1 he
    (Layout.mem_hidden.mp i.property).2.2 ho
  exact (hc x hx).trans (u.cap_le.trans
    ((Nat.le_self_pow (by decide : 3 ≠ 0) _).trans (visible_margin hh)))

end
end Erdos1183.Tree.Compare

