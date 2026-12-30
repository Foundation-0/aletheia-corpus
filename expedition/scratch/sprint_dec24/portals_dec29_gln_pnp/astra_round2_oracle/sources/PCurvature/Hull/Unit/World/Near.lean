import PCurvature.Hull.Unit.World.Defs

namespace PCurvatureTheory.Hull.AnyUnit
open Filter Topology
open scoped Nat

theorem exists_near (𝒱 : Ultrafilter ℕ) (h : (𝒱 : Filter ℕ) ≤ atTop) : ∃ _ : AnyUnit, 𝒰 = 𝒱 ∧ Tendsto (fun n : ℕ => (n : ℝ) / N n) atTop (𝓝 1) := by
  obtain ⟨k, t, le⟩ : ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧ ∀ n, k n * (k n)! ≤ n :=
    ⟨fun n => Nat.findGreatest (fun k => k * k ! ≤ n) n, tendsto_atTop.2 fun k => by
      filter_upwards [eventually_ge_atTop k, eventually_ge_atTop (k * k !)] with n a b using Nat.le_findGreatest a b,
      fun n => Nat.findGreatest_spec (P := fun k => k * k ! ≤ n) n.zero_le (by simp)⟩
  have lt n : n < (k n)! * (n / (k n)! + 1) := Nat.lt_mul_div_succ _ (Nat.factorial_pos _)
  refine ⟨⟨𝒱, h, _, fun n => (lt n).pos, fun {d} p => (t.eventually_ge_atTop d).mono fun n l => (Nat.dvd_factorial p l).mul_right _⟩, rfl, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ((tendsto_natCast_div_add_atTop (1 : ℝ)).comp t) tendsto_const_nhds (fun n => ?_)
    fun n => div_le_one_of_le₀ (Nat.cast_le.2 (lt n).le) (Nat.cast_nonneg _)
  refine (div_le_div_iff₀ (by positivity) (Nat.cast_pos.2 (lt n).pos)).2 ?_
  have : k n * ((k n)! * (n / (k n)! + 1)) ≤ n * (k n + 1) := by nlinarith [le n, Nat.mul_le_mul_left (k n) (Nat.mul_div_le n (k n)!)]
  rw [← Nat.cast_add_one, ← Nat.cast_mul, ← Nat.cast_mul]; exact Nat.cast_le.2 this

end PCurvatureTheory.Hull.AnyUnit
