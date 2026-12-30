import PCurvature.Units.GaussDworkTraceFormula.DworkAutomaton
import PCurvature.Units.GaussDworkTraceFormula.SplittingFunction

namespace PCurvatureTheory.Diag
open Gauss PowerSeries Filter
variable {p : ℕ} [Fact p.Prime] {π : ℂ_[p]}

theorem Gauss.exists_radius {r : ℝ} (h : r < 1) : ∃ ρ : ℂ_[p], ρ ≠ 0 ∧ ‖ρ‖ < 1 ∧ r < ‖ρ‖ := by
  have p0 : (p : ℂ_[p]) ≠ 0 := NeZero.ne _
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 p0) h
  have m0 : m ≠ 0 := by rintro rfl; simpa using hm.trans norm_prime_lt
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (p : ℂ_[p]) (Nat.pos_of_ne_zero m0)
  exact ⟨ρ, ne_zero_pow m0 (hρ ▸ p0), lt_of_pow_lt_pow_left₀ m zero_le_one (by simpa [← norm_pow, hρ] using norm_prime_lt),
    lt_of_pow_lt_pow_left₀ m (norm_nonneg _) (by rwa [← norm_pow, hρ])⟩

theorem geo_decay {f : ℕ → ℂ_[p]} {C r : ℝ} (h0 : 0 < r) (h1 : r < 1) (h : ∀ n, ‖f n‖ ≤ C * r ^ n) : Geo f := by
  obtain ⟨ρ, ρ0, ρ1, hr⟩ := exists_radius (p := p) h1
  refine geo_dwork ρ0 ρ1 (.one (norm_nonneg _)) false (map_one _) (by simp) le_rfl f (Pi.single 0 1) ?_
    ⟨1, fun j => by cases j <;> simp⟩ fun n N a _ => by simp [Pi.single_apply, coeff_X_pow, NeZero.ne]
  refine (((summable_geometric_of_lt_one (by positivity) ((div_lt_one (h0.trans hr)).2 hr)).mul_left C).of_norm_bounded fun n => ?_).tendsto_atTop_zero
  grw [norm_div, h n, norm_pow, div_pow, mul_div_assoc]

theorem geo_exp (hπ : π ^ (p - 1) = -p) : Geo fun n : ℕ => π ^ n / (n.factorial : ℂ_[p]) := by
  obtain ⟨θ, ⟨r, r1, hθ⟩, h⟩ := exists_theta hπ
  obtain ⟨ρ, ρ0, ρ1, hr⟩ := exists_radius (p := p) r1
  refine geo_dwork ρ0 ρ1 (hθ.mono hr.le) false (by simpa using congrArg constantCoeff h)
    (fun n _ => value_theta hπ (Over.tower ⟨r, r1, hθ⟩ n) (tower_mul h n)) le_rfl (Pi.single 0 1) (Pi.single 0 1)
    ((tendsto_add_atTop_iff_nat 1).1 (by simp)) ⟨1, fun j => by cases j <;> simp⟩ fun n N a hN => ?_
  have := coeff_mul_expand (tower p θ n) (expo π) (NeZero.ne (p ^ n)) 0 (d := N) (by omega)
  rw [tsum_eq_single 0 (by simp +contextual)]
  simpa [tower_mul h, Pi.single_apply, coeff_X_pow_mul', coeff_exponentialSeries, NeZero.ne, -coeff_zero_eq_constantCoeff] using this

theorem geo_moment (hπ : π ^ (p - 1) = -p) : Geo fun n : ℕ => (n.factorial : ℂ_[p]) / (-π) ^ n := by
  obtain ⟨θ, ⟨r, r1, hθ⟩, h⟩ := exists_theta hπ
  obtain ⟨ρ, ρ0, ρ1, hr⟩ := exists_radius (p := p) r1
  have o := Over.tower (q := p) ⟨r, r1, hθ⟩
  refine geo_dwork (f := moment π) ρ0 ρ1 (hθ.mono hr.le) true (by simpa using congrArg constantCoeff h)
    (fun n _ => value_theta hπ (o n) (tower_mul h n)) NeZero.one_le (Pi.single 0 1) (moment π) ((tendsto_add_atTop_iff_nat 1).1 (by simp))
    ⟨_, fun j => by rw [norm_mul, norm_pow]; exact (summable_moment hπ (norm_nonneg ρ) ρ1).le_tsum j fun _ _ => by positivity⟩ fun n N a hN => ?_
  simp [Pi.single_apply, (hasSum_moment hπ (o n) (tower_mul h n) N a hN).tsum_eq, NeZero.ne]

end PCurvatureTheory.Diag
