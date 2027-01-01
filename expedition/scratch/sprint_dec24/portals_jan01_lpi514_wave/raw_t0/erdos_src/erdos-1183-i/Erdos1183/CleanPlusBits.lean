import Erdos1183.CleanPlusLoad
import Erdos1183.TreeClockSetup
import Erdos1183.GrowthBook

/-! A fixed raw prefix and every tested slot up to the first
place past the physical window fit in the required reciprocal. -/

namespace Erdos1183.World.Scan
open Finset Filter Growth Growth.Time Growth.Design Word
open Erdos1183.Tree Erdos1183.Tree.Dyadic Erdos1183.Tree.Compare.Clock
open scoped Classical
noncomputable section

variable {B H a i j r D R N L m n t C x τ : ℕ} {F : Profile B}
    {A : Setup F} {v : Kit H} {S : Finset ℕ}

theorem raw_cost (D R : ℕ) :
    ∀ᶠ i in atTop, (1 + cost (i+1)*(i+1) + D)*R ≤ 2^i := by
  have hh : Tendsto (fun i : ℕ => i/2) atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_ge_atTop (2*k)] with i hi
    omega
  have hs : Tendsto (fun i : ℕ => i+1) atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_ge_atTop k] with i hi
    omega
  filter_upwards [hh.eventually (pow_small (2*(D+2)*R) 1),
    hs.eventually (cost_log_small 2 1)] with i h₁ h₂
  rw [pow_one] at h₁
  have hm : (D+2)*R*(i+1) ≤ 2^(i/2) := by
    calc
      _ ≤ (D+2)*R*(2*(i/2+1)) := Nat.mul_le_mul_left _ (by omega)
      _ = 2*(D+2)*R*(i/2+1) := by ring
      _ ≤ _ := h₁
  have hp : 1 ≤ cost (i+1)*(i+1) :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.succ_pos _)
  calc
    _ ≤ (D+2)*(cost (i+1)*(i+1))*R := by
      refine Nat.mul_le_mul_right _ ?_
      linarith only [hp,Nat.mul_le_mul_left D hp]
    _ = cost (i+1)*((D+2)*R*(i+1)) := by ring
    _ ≤ cost (i+1)*2^(i/2) := Nat.mul_le_mul_left _ hm
    _ ≤ _ := by
      rw [cost,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

theorem raw_bits (v : Kit H) (a : ℕ) (hR : 0 < R) : ∀ᶠ n in atTop,
    Layout.signLoad v.book a (idx n+1) ≤ 2^units (lg n) R := by
  let D := ∏ j ∈ range a, v.book.R j
  have hi : Tendsto idx atTop atTop := lg_large.comp lg_large
  filter_upwards [hi.eventually (raw_cost D R),lg_large.eventually (eventually_ge_atTop 1)]
    with n hc hn
  have hv : Bits (∏ j ∈ range (idx n+1), v.book.P j)
      (cost (idx n+1)*(idx n+1)) := by
    have h := Bits.uniform (S := range (idx n+1)) (f := v.book.P)
      (fun j hj => (v.radix_cost j).mono (cost_mono (mem_range.mp hj).le))
    rwa [card_range] at h
  have hd := (((Bits.refl 1).mul hv).mul (Bits.nat D))
  exact hd.mono (((Nat.le_div_iff_mul_le hR).mpr (hc.trans (lg_lo hn))).trans (Nat.le_succ _))

theorem first_bits (U : Layout) (a r : ℕ) :
    2 * (∏ j ∈ range r, U.P j) ≤ Layout.signLoad U a r :=
  Nat.le_mul_of_pos_right _ (Finset.prod_pos fun j _ => U.raw_pos j)

end
end Erdos1183.World.Scan
