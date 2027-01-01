import Ising.Shared.Pressure.Convergence.AnisoZeroFree
import Ising.Shared.Pressure.Convergence.AnisoCoeffBound
import Ising.Shared.Lattice.Currents.CurrentExpansion

/-!
# Convergence on the anisotropic polydisc: statement C3 of `Challenge_full.lean`
-/

namespace Ising3D

/-- The one-variable majorant `n ↦ (2n + 1)³ θⁿ` is summable for `0 ≤ θ < 1`. -/
theorem summable_odd_cube_mul_geometric (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    Summable fun n : ℕ ↦ (2 * (n : ℝ) + 1) ^ 3 * θ ^ n := by
  have hθ : ‖θ‖ < 1 := by rwa [Real.norm_of_nonneg hθ0]
  have h := ((((summable_pow_mul_geometric_of_norm_lt_one 3 hθ).mul_left 8).add
    ((summable_pow_mul_geometric_of_norm_lt_one 2 hθ).mul_left 12)).add
    ((summable_pow_mul_geometric_of_norm_lt_one 1 hθ).mul_left 6)).add
    (summable_geometric_of_lt_one hθ0 hθ1)
  convert h using 1
  funext n
  ring

/-- `2(a + b + c) + 1 ≤ (2a + 1)(2b + 1)(2c + 1)` for nonnegative reals. -/
theorem two_sum_add_one_le_prod_three (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    2 * (a + b + c) + 1 ≤ (2 * a + 1) * (2 * b + 1) * (2 * c + 1) := by
  have h : 0 ≤ 4 * (a * b + b * c + c * a) + 8 * (a * b * c) := by positivity
  have e : (2 * a + 1) * (2 * b + 1) * (2 * c + 1) =
      2 * (a + b + c) + 1 + (4 * (a * b + b * c + c * a) + 8 * (a * b * c)) := by ring
  rw [e]
  exact le_add_of_nonneg_right h

/-- **C3** (§0, convergence of `f`): `f` converges on the cluster-expansion polydisc
`D₁ = {|q| ≤ 4/9, |u| ≤ 1/1600, |v| ≤ 1/5625}` and on its `S₃` images. -/
theorem htFreeEnergy_summable_polydisc (σ : Equiv.Perm (Fin 3)) (z : Fin 3 → ℂ)
    (h₀ : ‖z (σ 0)‖ ≤ 4 / 9) (h₁ : ‖z (σ 1)‖ ≤ 1 / 1600) (h₂ : ‖z (σ 2)‖ ≤ 1 / 5625) :
    Summable fun m : Fin 3 →₀ ℕ ↦
      ((MvPowerSeries.coeff m htFreeEnergy : ℚ) : ℂ) * ∏ i, z i ^ m i := by
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = 40000 / 40401 := ⟨_, rfl⟩
  obtain ⟨ρ, hρ0, hρ1, hρ2⟩ : ∃ ρ : Fin 3 → ℝ, ρ (σ 0) = 4489 / 10000 ∧
      ρ (σ 1) = 3969 / 6250000 ∧ ρ (σ 2) = 729 / 4000000 :=
    ⟨fun d ↦ ![4489 / 10000, 3969 / 6250000, 729 / 4000000] (σ.symm d), by simp, by simp,
      by simp⟩
  have hρpos : ∀ d, 0 < ρ d := by
    intro d
    obtain ⟨i, rfl⟩ := σ.surjective d
    fin_cases i
    · change 0 < ρ (σ 0)
      rw [hρ0]
      norm_num
    · change 0 < ρ (σ 1)
      rw [hρ1]
      norm_num
    · change 0 < ρ (σ 2)
      rw [hρ2]
      norm_num
  have hzf : ∀ (Λ : Finset Site) (w : Fin 3 → ℂ), (∀ d, ‖w d‖ ≤ ρ d) →
      MvPolynomial.aeval w (halfPoly (bonds Λ)) ≠ 0 := by
    intro Λ w hw
    refine aeval_halfPoly_ne_zero σ w ?_ ?_ ?_ Λ
    · exact hρ0 ▸ hw (σ 0)
    · exact hρ1 ▸ hw (σ 1)
    · exact hρ2 ▸ hw (σ 2)
  have hz : ∀ d, ‖z d‖ ≤ ρ d * θ := by
    intro d
    obtain ⟨i, rfl⟩ := σ.surjective d
    fin_cases i
    · change ‖z (σ 0)‖ ≤ ρ (σ 0) * θ
      rw [hρ0, hθ]
      linarith
    · change ‖z (σ 1)‖ ≤ ρ (σ 1) * θ
      rw [hρ1, hθ]
      linarith
    · change ‖z (σ 2)‖ ≤ ρ (σ 2) * θ
      rw [hρ2, hθ]
      linarith
  have hθ0 : 0 ≤ θ := by norm_num [hθ]
  have hbound : ∀ m : Fin 3 →₀ ℕ,
      ‖((MvPowerSeries.coeff m htFreeEnergy : ℚ) : ℂ) * ∏ i, z i ^ m i‖ ≤
        24 * ∏ i, ((2 * (m i : ℝ) + 1) ^ 3 * θ ^ m i) := by
    intro m
    have hc := abs_coeff_htFreeEnergy_mul_le ρ hρpos hzf m
    have hdeg : (m.degree : ℝ) = m 0 + m 1 + m 2 := by
      rw [Finsupp.degree_eq_sum, Fin.sum_univ_three]; push_cast; ring
    have hcube : (2 * (m.degree : ℝ) + 1) ^ 3 ≤ ∏ i, (2 * (m i : ℝ) + 1) ^ 3 := by
      rw [Finset.prod_pow, Fin.prod_univ_three, hdeg]
      exact pow_le_pow_left₀ (by positivity)
        (two_sum_add_one_le_prod_three _ _ _ (by positivity) (by positivity) (by positivity)) 3
    have hθp : 0 ≤ ∏ i : Fin 3, θ ^ m i := Finset.prod_nonneg fun i _ ↦ pow_nonneg hθ0 _
    rw [norm_mul, Complex.norm_ratCast, norm_prod]
    calc |((MvPowerSeries.coeff m htFreeEnergy : ℚ) : ℝ)| * ∏ i, ‖z i ^ m i‖
        ≤ |((MvPowerSeries.coeff m htFreeEnergy : ℚ) : ℝ)| * ∏ i, (ρ i ^ m i * θ ^ m i) := by
          gcongr with i
          rw [norm_pow, ← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (hz i) _
      _ = (|((MvPowerSeries.coeff m htFreeEnergy : ℚ) : ℝ)| * ∏ i, ρ i ^ m i) *
            ∏ i, θ ^ m i := by
          rw [Finset.prod_mul_distrib, mul_assoc]
      _ ≤ 24 * (2 * (m.degree : ℝ) + 1) ^ 3 * ∏ i, θ ^ m i :=
          mul_le_mul_of_nonneg_right hc hθp
      _ ≤ 24 * (∏ i, (2 * (m i : ℝ) + 1) ^ 3) * ∏ i, θ ^ m i := by gcongr
      _ = 24 * ∏ i, ((2 * (m i : ℝ) + 1) ^ 3 * θ ^ m i) := by
          rw [Finset.prod_mul_distrib, mul_assoc]
  have hpi : Summable fun n : Fin 3 → ℕ ↦ ∏ i, ((2 * (n i : ℝ) + 1) ^ 3 * θ ^ n i) :=
    summable_pi_prod_of_nonneg (fun (_ : Fin 3) (n : ℕ) ↦ (2 * (n : ℝ) + 1) ^ 3 * θ ^ n)
      (fun _ n ↦ by positivity)
      fun _ ↦ summable_odd_cube_mul_geometric θ hθ0 (by norm_num [hθ])
  have hfs : Summable fun m : Fin 3 →₀ ℕ ↦ ∏ i, ((2 * (m i : ℝ) + 1) ^ 3 * θ ^ m i) :=
    (Finsupp.equivFunOnFinite.summable_iff
      (f := fun n : Fin 3 → ℕ ↦ ∏ i, ((2 * (n i : ℝ) + 1) ^ 3 * θ ^ n i))).mpr hpi
  exact Summable.of_norm_bounded (hfs.mul_left 24) hbound

end Ising3D
