/- Reading edition
Bounds the number of scales produced after p binary recursion steps by 2ᵖ and controls
each resulting scale relative to the initial value.
-/

import P.NumberFields.S.SlopeEstimateDependencyReductionsPart3
import P.NumberFields.V.ValueContextScaleAndParameterBoundsPart3

namespace ArithmeticCore.NumberFields.SlopeEstimates

private theorem log_floor_exp_half_bounds {z : ℝ} (hz : 0 ≤ z) :
    z / 2 ≤ z - Real.log (LiftParameters.floorExpHalf z) ∧
      z - Real.log (LiftParameters.floorExpHalf z) ≤ z / 2 + Real.log 2 := by
  have hm : LiftParameters.floorExpHalf z = ⌊Real.exp (z / 2)⌋₊ := rfl
  have hy0 : 0 < Real.exp (z / 2) := Real.exp_pos _
  have hy1 : 1 ≤ Real.exp (z / 2) := Real.one_le_exp (by positivity)
  have hm1 : (1 : ℝ) ≤ LiftParameters.floorExpHalf z := by
    rw [hm]
    exact_mod_cast Nat.le_floor (by simpa using hy1)
  have hFloorLeExp : (LiftParameters.floorExpHalf z : ℝ) ≤ Real.exp (z / 2) := by
    rw [hm]
    exact Nat.floor_le hy0.le
  have hExpLtFloor : Real.exp (z / 2) < LiftParameters.floorExpHalf z + 1 := by
    rw [hm]
    exact Nat.lt_floor_add_one _
  have hLogExp : Real.log (Real.exp (z / 2)) = z / 2 := Real.log_exp _
  constructor
  · have := Real.log_le_log (by linarith) hFloorLeExp
    linarith
  · have h2 : Real.exp (z / 2) / 2 ≤ LiftParameters.floorExpHalf z := by linarith
    have := Real.log_le_log (by positivity) h2
    rw [Real.log_div hy0.ne' two_ne_zero] at this
    linarith

private theorem card_preliminary_le (x : ℝ) :
    ∀ (p : ℕ) (z : ℝ), (LiftParameters.preliminary_hypotheses x p z).card ≤ 2 ^ p
  | 0, z => by simp [LiftParameters.preliminary_hypotheses]
  | p + 1, z => by
    simp only [LiftParameters.preliminary_hypotheses]
    rw [pow_succ, mul_two]
    exact (Finset.card_union_le _ _).trans
      (add_le_add (card_preliminary_le x p _) (card_preliminary_le x p _))

private theorem preliminary_scaled_bounds {x : ℝ} (hx : 1 ≤ x) (p : ℕ) :
    ∀ z : ℝ, 0 ≤ z → ∀ z' ∈ LiftParameters.preliminary_hypotheses x p z,
      z ≤ 2 ^ p * z' ∧ 2 ^ p * z' ≤ z + 6 * x * (2 ^ p - 1) := by
  induction p with
  | zero =>
    intro z _ z' hz'
    simp only [LiftParameters.preliminary_hypotheses, Finset.mem_singleton] at hz'
    subst hz'
    simp
  | succ p ih =>
    intro z hz z' hz'
    have step : ∀ w : ℝ, z / 2 ≤ w → w ≤ z / 2 + 3 * x → z' ∈ LiftParameters.preliminary_hypotheses x p w →
        z ≤ 2 ^ (p + 1) * z' ∧ 2 ^ (p + 1) * z' ≤ z + 6 * x * (2 ^ (p + 1) - 1) := by
      intro w hw₁ hw₂ hw
      obtain ⟨h₁, h₂⟩ := ih w (by linarith) z' hw
      rw [pow_succ', mul_assoc]
      constructor <;> linarith
    simp only [LiftParameters.preliminary_hypotheses, Finset.mem_union] at hz'
    obtain ⟨h₁, h₂⟩ := log_floor_exp_half_bounds hz
    rcases hz' with hz' | hz'
    · exact step _ (by linarith) le_rfl hz'
    · exact step _ h₁ (by linarith [Real.log_two_lt_d9]) hz'

theorem preliminary_bounds_holds : RecursiveScaleBounds := by
  intro x p z hx hz
  refine ⟨card_preliminary_le x p z, fun z' hz' => ?_⟩
  obtain ⟨h₁, h₂⟩ := preliminary_scaled_bounds hx p z hz z' hz'
  have hp : (0 : ℝ) < 2 ^ p := by positivity
  constructor
  · rw [div_le_iff₀ hp]
    linarith
  · calc z' = 2 ^ p * z' / 2 ^ p := by field_simp
      _ ≤ (z + 6 * x * 2 ^ p) / 2 ^ p := by gcongr; linarith
      _ = z / 2 ^ p + 6 * x := by field_simp

end ArithmeticCore.NumberFields.SlopeEstimates
