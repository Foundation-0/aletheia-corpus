import Erdos1183.StockEvents
import Erdos1183.WorldInspection
import Erdos1183.StockPick
import Erdos1183.StockTags

/-! A ledger prices the simultaneous test at the original sign
reveal for this band, even when its inventory is much later. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Law Near.Schedule
namespace Stock
open Erdos1183.Row
variable {α : Type} [Fintype α] {R : α → Record} {μ : Law α} {G : Finset Ray} {A B D U e w h q Q g : ℕ} {c : ℝ}
    {M : Finset ℕ} {r : Ray}
variable {C : ℕ} {o : ℕ} {b : P.phase.Alphabet S (P.day n) 0}
    (hc : P.Conditions C)
    (hb : P.Batch (P.day n) S (Lid.bands P (P.day n)))
    (hl : P.Ledger S (n+1) (P.beginSign (n+1)) (P.day (n+1)) (P.day (n+1)) R μ)
    (hi : i ∈ Lid.bands P (P.day n)) (h₀ : Rates i)

def overflow (P : World) (S : Finset ℕ) (J i m h : ℕ) (b : P.phase.Alphabet S J 0)
    (t : Tag) (R : α → Record) :=
  {x | 2^(threshold i h+1) ≤
    ((batch P S J i m t.1 t.2.1 b).filter
      fun r => x ∈ success P i (nextEpoch J) (kept m t) t.2.2.1 R r).card}

include hc hb hl hi h₀ in
theorem bill {t : Tag} (ht : t ∈ tags i m h) (b : P.phase.Alphabet S (P.day n) 0) :
    μ.P (overflow P S (P.day n) i m h b t R) ≤ Real.exp (-((2*moment (P.day n):ℕ):ℝ)) := by
  obtain ⟨hk,hm,hu,he⟩ := kept_spec ht
  rcases (batch P S (P.day n) i m t.1 t.2.1 b).eq_empty_or_nonempty with hZ|hZ
  · have hz : overflow P S (P.day n) i m h b t R = ∅ := by
      ext x
      simp [overflow,hZ]
    rw [hz,show μ.P ∅ = 0 from by simp [Law.P,Law.E,ind,cut]]
    exact (Real.exp_pos _).le
  let v := slice hb.fixed hk hZ t.2.2.1
  have hbp := (Lid.mem_bands.mp hi).2.1
  have hup := hb.opened _ hi
  have hn : reveal P.B i < n+1 :=
    Nat.lt_succ_of_le (P.day_mono.le_iff_le.mp (signs_later hbp hup))
  obtain ⟨ha⟩ := hl _ hn
  have hs : Scan.Span P i (assign (epoch P.B i)) (P.beginSign (reveal P.B i))
      (P.day (reveal P.B i)) (P.beginSign (n+1)) :=
    ⟨hbp,(starts hbp).mpr le_rfl,(P.ahead _ hbp).trans (epoch_le hbp),signed_by hbp,
      assign_mono (active_day hbp hup)⟩
  have hj : P.day n ≤ horizon i :=
    (Nat.le_add_right _ _).trans ((Lid.mem_bands.mp hi).2.2.trans
      (hc.ready.calendar.begins_safe hbp))
  refine rare v hm he hs ha ?_ h₀ (hup.le.trans hb.short) hj hu
  have ht' := v.prepared.scale _ (epoch_le hbp) m v.length.1 v.length.2
  have hw := Scan.small (hc.fees i hbp) ht' (hb.near _ hi)
  have hq : ((kept m t).card:ℝ) ≤ m := by
    exact_mod_cast ((card_le_card hm).trans_eq (card_range m))
  have hx : (m:ℝ) ≤ 4*2^i := by exact_mod_cast v.length.2
  let c := Fees.balance (sign P.B i) (P.beginSign (n+1)) (P.day (n+1)) (P.day (n+1))
  have hy : c*(4*2^i) ≤ 1 := (hc.soft _ (P.day_pos (reveal P.B i))).2.band
    (assigned_here ..) ((horizon_ge i).trans (Nat.le_succ _))
  rw [add_mul,mul_comm (Scan.premium _ _)]
  exact add_le_add ((mul_le_mul_of_nonneg_left (hq.trans hx) (Fees.total_nn ..)).trans hy)
    ((mul_le_mul_of_nonneg_right hq (Scan.premium_nn ..)).trans hw)
end Stock
end World
end
end Erdos1183
