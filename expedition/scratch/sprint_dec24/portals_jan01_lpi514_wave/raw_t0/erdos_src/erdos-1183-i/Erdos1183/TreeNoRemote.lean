import Erdos1183.TreeClaims

/-! A genuinely unpaid heavy stop has a positive fraction of retained
targets at steps at most Q times the active length. This leaves only
the bounded-step concentration argument. -/

namespace Erdos1183.Tree.Remote
open Finset Growth Growth.Design Word Terminal Terminal.Neighbourhood Incoming
open scoped Classical BigOperators

variable {α β κ Ω ι : Type} [PartialOrder α] [DecidableEq α] [Fintype α]
    {R : Board α β κ Ω ι} {s : Stage α} {e₀ x' : ℕ → ℕ} {x : ℕ → ℕ → ℝ}
    {P : Node α} {wt : α → ℕ} {S : Finset ℕ}
    {L H B m e a l C w k r d Q h b g K j T : ℕ} {p : Kit H}

structure Tested (p : Kit H) (P : Node α) (wt : α → ℕ)
    (B m e g K k r C : ℕ) where
  S : Finset ℕ
  a : ℕ
  l : ℕ
  w : ℕ
  sub : P.places wt ⊆ S
  fit : ∀ y ∈ S, y < p.book.D (m-1)
  width : WidthLE ↥P.active w
  horizon : Horizon p m e a l (P.length wt)
  floor : Floor (P.length wt) C (fibreCost K 1) g r e
  many : 10*(r+limit B (P.length wt)+2) ≤ k
  checks : Claims p S (weight wt P.active) B m e a l w K k r C

def lossAt (Q g T j : ℕ) := cubeLoss (localCost Q (g+2) T) (bits (g+2) j)

theorem time_margin (hg : R.Reached s) (hl : ¬ R.F.Light s.P R.wt)
    (hk : 10*(r+limit R.B (s.P.length R.wt)+2) ≤ logCopies s.P) :
    2*(r+logCopies s.P+3) ≤ lg (s.P.length R.wt) := by
  have hc : 144 ≤ R.F.c := R.F.chain.1.trans (R.F.chain.2.1.trans R.F.chain.2.2.1)
  have hh := (Nat.mul_le_mul_left _ hc).trans (stop_count hg hl).2
  unfold lg
  omega


theorem short_share (hg : R.Gate e₀ L x) (hp : R.Pending e₀ L s)
    (hl : ¬ R.F.Light s.P R.wt)
    (hz : fees (global p m R.F.c) R.wt Q s ≤ R.cross s) (he : R.F.c ≤ e)
    (hprice : (quoteCost C (fibreCost K 1):ℝ) ≤ R.rate+1)
    (hshifts : (s.P.shifts R.wt).card ≤ 2^g)
    (u : Batch (s.P.carrywt R.wt) Q h b (g+2) j
      (retained (logCopies s.P) g j) (logCopies s.P))
    (hC : Cost (s.P.carrywt R.wt) Q h b (g+2) T)
    (hr : 2*b + lossAt Q g T j ≤ logCopies s.P)
    (t : Tested p s.P R.wt R.B m e g K (logCopies s.P) (lossAt Q g T j) C) :
    (ideals ↥s.P.carry).card ≤
      4*(short (s.P.carrywt R.wt) Q h b (retained (logCopies s.P) g j) (s.P.length R.wt)).card := by
  rcases u.split (s.P.length R.wt) with hs|hs
  · exact hs
  exfalso
  have hk := time_margin hp.reached hl t.many
  have hk' : logCopies s.P ≤ lg (s.P.length R.wt) := by omega
  have hh : h ≤ lg (s.P.length R.wt) := by have := hC.range;omega
  have hq : Q ≤ lg (s.P.length R.wt) :=
    (Nat.le_mul_of_pos_right _ u.qpos).trans (u.compat.trans hh)
  have hc : Clear (screened p m e R.B (s.P.length R.wt) losses) s.P R.wt Q :=
    universal_clear p hg hp hz le_rfl he
  have hb : s.P.copies ≤ 2^(logCopies s.P+1) := by rw [Node.copy_count];exact u.upper.le
  have hb' : LocalBill (screened p m e R.B (s.P.length R.wt) losses) s.P R.wt Q h
      (logCopies s.P) (lossAt Q g T j) C (fibreCost K 1) :=
    t.floor.local_bill p R.pos hshifts hk' u.qpos hq hh (by intro;unfold losses;omega)
  rw [← Node.copy_count] at hs
  exact hp.unpaid (hg.linear hprice (u.remote_bound hC hr (retained_room ..) hs
    (t.checks.measure t.fit t.horizon t.floor hk t.many R.pos t.width t.sub)
    (hc.cleared hb' R.pos u.peaks hb (resolved p hg hp hz le_rfl he))))

end Erdos1183.Tree.Remote

