import Erdos1183.GrowthKit
import Erdos1183.GrowthTame

/-! The range of displacement tests can be set at the least height
and used through every later slot. -/
namespace Erdos1183.Growth
open Finset Filter
open scoped Classical
noncomputable section

variable {a b c d e h i j k l m n p q r s t u x y : ℕ}

open Erdos1183.Near.Schedule

namespace Design

theorem rel_rank (hxy : x ≤ y) : rank x + lg y ≤ rank y + lg x + 1 := by
  have hs := lg_mono hxy
  by_cases h : lg x = lg y
  · have := rank_mono hxy
    omega
  have h₁ := knot_mono (show lg x+1 ≤ lg y by omega)
  have h₂ := (rank_pair x).2
  have h₃ := (rank_pair y).1
  omega

theorem rel_scale (hxy : x ≤ y) : scaleLog x ≤ scaleLog y + 1 := by
  have := lg_mono hxy
  have := rel_rank hxy
  unfold scaleLog
  omega

theorem rel_stretch (hxy : x ≤ y) : stretch x ≤ 2*stretch y := by
  rw [stretch,stretch,← pow_succ']
  exact Nat.pow_le_pow_right (by decide) (rel_scale hxy)

def Reach (i M : ℕ) := Bits M (stretch i/128)

theorem Reach.later (h : Reach x m) (hx : x ≤ y) : Bits m (leash y) :=
  Bits.mono h (by unfold leash; have := rel_stretch hx; omega)

theorem reach_large (c d : ℕ) : ∀ᶠ i in atTop, Reach i (2^(c*(i+1)^d)) := by
  filter_upwards [stretch_large (128*c) d] with i h
  rw [mul_assoc] at h
  exact (Bits.refl _).mono (by omega : c*(i+1)^d ≤ stretch i/128)

theorem stretch_cost (i : ℕ) : stretch i ≤ cost i :=
  Nat.pow_le_pow_right (by decide) (show scaleLog i ≤ costLog i by unfold scaleLog costLog;omega)
end Design
end
end Erdos1183.Growth
