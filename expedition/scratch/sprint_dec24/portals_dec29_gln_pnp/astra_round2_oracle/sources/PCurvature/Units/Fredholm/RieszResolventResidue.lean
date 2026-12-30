import PCurvature.Units.Fredholm.SerreFredholmDeterminant
import Mathlib.Analysis.SpecificLimits.Normed

namespace PCurvatureTheory.Diag.Fredholm
open Filter Topology Finset IsUltrametricDist
variable {K I : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

theorem exists_order {d : ℕ → K} (hd : Tendsto (‖d ·‖) cofinite (𝓝 0)) (d0 : d 0 = 1) :
    ∃ r, ∃ μ ≠ 0, ∀ j, HasSum (fun i => d i * ((i + j).choose r : K)) μ := by
  classical
  have s (n : ℕ → ℕ) := summable_mul hd (fun _ => le_rfl) fun i => norm_natCast_le_one K (n i)
  have ex : ∃ r, ∑' i, d i * (i.choose r : K) ≠ 0 := by
    obtain ⟨r, hr, top⟩ := Set.exists_max_image _ id (eventually_cofinite.1 (hd.eventually_le_const one_half_pos)) ⟨0, by norm_num [d0]⟩
    refine ⟨r, fun h => hr ?_⟩
    rw [(s _).tsum_eq_add_tsum_ite r, Nat.choose_self, Nat.cast_one, mul_one] at h
    rw [eq_neg_of_add_eq_zero_left h, norm_neg]
    refine norm_tsum_le_of_forall_le fun i => ?_
    rcases lt_trichotomy i r with e | e | e
    · simp [Nat.choose_eq_zero_of_lt e]
    · simp [e]
    · simpa [e.ne'] using norm_mul_le_of_le (not_not.1 (mt (top i) e.not_ge)) (norm_natCast_le_one K (i.choose r))
  have (j r) (hr : r ≤ Nat.find ex) : HasSum (fun i => d i * ((i + j).choose r : K)) (∑' i, d i * (i.choose r : K)) := by
    induction j generalizing r with
    | zero => exact (s _).hasSum
    | succ j ih =>
      rcases r with _ | r
      · simpa using ih 0 hr
      · simpa [not_not.1 (Nat.find_min ex hr), ← add_assoc, Nat.choose_succ_succ', mul_add] using (ih r (by omega)).add (ih _ hr)
  exact ⟨_, _, Nat.find_spec ex, fun j => this j _ le_rfl⟩

theorem exists_limit [CharZero K] {A : I → I → K} {c : I → ℝ} (hc : Tendsto c cofinite (𝓝 0)) (hA : ∀ i j, ‖A i j‖ ≤ c j) (ℓ : Col K I) :
    ∃ ℓ' : Col K I, ∀ (v : I → K) (z : K), Tendsto v cofinite (𝓝 0) →
      (∀ᶠ e in atTop, ∑' i, v i * (act A)^[e] ℓ i = z) → ∑' i, v i * ℓ' i = z := by
  obtain ⟨T, hT⟩ := exists_op hc hA
  have pow (e : ℕ) (u : Col K I) : ⇑((T ^ e) u) = (act A)^[e] u := by
    rw [Module.End.pow_apply]; exact Function.Semiconj.iterate_right (f := fun u : Col K I => ⇑u) hT e u
  obtain ⟨D, D0, -, hD⟩ := exists_det hc hA
  obtain ⟨C, hd, hw⟩ := hD _ one_half_pos
  have := hd.nonneg
  obtain ⟨r, μ, μ0, hμ⟩ := exists_order (d := (PowerSeries.coeff · D))
    (squeeze_zero (by simp) hd (summable_geometric_two.mul_left C).tendsto_cofinite_zero) (by simpa)
  let u := T ℓ - ℓ
  obtain ⟨W, hW⟩ : Summable fun m : ℕ => (m.choose r : K) • ∑ z ∈ antidiagonal m, PowerSeries.coeff z.1 D • (T ^ z.2) u := by
    refine .of_norm_bounded (summable_geometric_two.mul_left (C * ‖u‖)) fun m => ?_
    rw [norm_smul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (norm_natCast_le_one K _)).trans (lp.norm_le_of_forall_le (by positivity) fun i => ?_)
    simpa only [PowerSeries.coeff_mul, PowerSeries.coeff_mk, lp.coeFn_sum, lp.coeFn_smul, pow, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      using hw u _ (Col.le u) i m
  refine ⟨ℓ + μ⁻¹ • W, fun v z hv hz => ?_⟩
  obtain ⟨Λ, hΛ⟩ := exists_dot hv
  simp only [← pow, ← hΛ, eventually_atTop] at hz ⊢
  obtain ⟨E, hE⟩ := hz
  have diff (e : ℕ) : Λ ((T ^ e) u) = Λ ((T ^ (e + 1)) ℓ) - Λ ((T ^ e) ℓ) := by simp [u, pow_succ]
  have shift (j) : HasSum (fun m => if j < m + 1 then PowerSeries.coeff (m - j) D * (m.choose r : K) else 0) μ := by
    rw [← hasSum_nat_add_iff' j, sum_ite_of_false (by simp)]
    simpa using hμ j
  have : Λ W = ∑ j ∈ range E, μ * Λ ((T ^ j) u) := by
    refine (Λ.hasSum hW).unique ((hasSum_sum fun j _ => (shift j).mul_right _).congr_fun fun m => ?_)
    rw [← Nat.sum_antidiagonal_swap, Nat.sum_antidiagonal_eq_sum_range_succ_mk, smul_sum, map_sum]
    refine sum_congr_of_eq_on_inter (fun j _ h => ?_) (fun j _ h => ?_) fun j h _ => ?_ <;> rw [mem_range] at h
    · simp [diff, hE j (by omega), hE (j + 1) (by omega)]
    · simp [h]
    · simp [h]; ring
  simp only [← mul_sum, diff, sum_range_sub fun e => Λ ((T ^ e) ℓ), hE E le_rfl] at this
  simp [this, μ0]

end PCurvatureTheory.Diag.Fredholm
