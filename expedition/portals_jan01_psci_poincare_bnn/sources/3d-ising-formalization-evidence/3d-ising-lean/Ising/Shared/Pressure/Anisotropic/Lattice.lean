import Ising.Shared.Pressure.Anisotropic.Finite

/-!
# The anisotropic lattice-gas polynomial of a finite region (stage B1)

For a finite region `Λ ⊆ ℤ³` and couplings `K : Fin 3 → ℝ`:

* **B1** `anisoBS_partitionFn_eq_gasPoly`:
  `Z_Λ(K, h) = e^{Σ_b K_b + h |Λ|} Ξ_Λ(e^{-2h})` (for all real `K`, `h`);
* for `K i ≥ 0` the polynomial `Ξ_Λ = anisoBS_gasPoly Λ K` is a Lee–Yang polynomial of size
  `|Λ|` (`anisoBS_gasPoly_isLeeYangPoly`), so all the finite-volume results of
  `AnisoBSRoots.lean` and `AnisoBSFinite.lean` apply to it: zeros on the unit circle,
  `|[zⁿ] log Ξ_Λ| ≤ |Λ| / n`, convergence of the logarithmic series on `[0, 1)`, and the
  boundary series with its taper.
-/

open scoped Polynomial PowerSeries

namespace Ising3D

/-- The empty set cuts no bond. -/
theorem anisoBS_cutEnergy_empty (Λ : Finset Site) (K : Fin 3 → ℝ) :
    anisoBS_cutEnergy Λ K ∅ = 0 := by
  simp [anisoBS_cutEnergy]

/-- Complementation `S ↦ Λ \ S` does not change the cut energy. -/
theorem anisoBS_cutEnergy_sdiff (Λ : Finset Site) (K : Fin 3 → ℝ) (S : Finset Site) :
    anisoBS_cutEnergy Λ K (Λ \ S) = anisoBS_cutEnergy Λ K S := by
  rw [anisoBS_cutEnergy, anisoBS_cutEnergy, filter_cut_sdiff]

/-- For nonnegative couplings the anisotropic lattice-gas polynomial of a finite region is a
Lee–Yang polynomial of size `|Λ|`. -/
theorem anisoBS_gasPoly_isLeeYangPoly (Λ : Finset Site) (K : Fin 3 → ℝ) (hK : ∀ i, 0 ≤ K i) :
    anisoBS_IsLeeYangPoly (anisoBS_gasPoly Λ K) Λ.card := by
  rw [anisoBS_gasPoly_eq_setPoly]
  refine anisoBS_setPoly_isLeeYangPoly _ _ ?_ (fun S _ ↦ (Real.exp_pos _).le) (fun S _ ↦ ?_)
    fun z hz ↦ ?_
  · simp only [anisoBS_cutEnergy_empty, mul_zero, Real.exp_zero]
  · simp only [anisoBS_cutEnergy_sdiff]
  · refine anisoBS_setPoly_aeval_ne_zero Λ (bonds Λ) (fun b ↦ b.1)
      (fun b ↦ b.1 + unitVec b.2) (fun b ↦ Real.exp (-2 * K b.2))
      (fun b hb ↦ mem_bonds_iff.1 hb) (fun b _ ↦ ?_) _ (fun S _ ↦ ?_) z hz
    · rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      linarith [hK b.2]
    · rw [← Real.exp_sum, anisoBS_cutEnergy, Finset.mul_sum]

/-- The anisotropic lattice-gas polynomial of a ferromagnet has no zero in the open unit
disc. -/
theorem anisoBS_gasPoly_aeval_ne_zero (Λ : Finset Site) (K : Fin 3 → ℝ) (hK : ∀ i, 0 ≤ K i)
    (z : ℂ) (hz : ‖z‖ < 1) : Polynomial.aeval z (anisoBS_gasPoly Λ K) ≠ 0 :=
  (anisoBS_gasPoly_isLeeYangPoly Λ K hK).2.2.2.2 z hz

/-- The anisotropic lattice-gas polynomial is positive at nonnegative arguments (for all real
couplings). -/
theorem anisoBS_gasPoly_eval_pos (Λ : Finset Site) (K : Fin 3 → ℝ) {y : ℝ} (hy : 0 ≤ y) :
    0 < (anisoBS_gasPoly Λ K).eval y := by
  rw [anisoBS_gasPoly_eq_setPoly]
  refine anisoBS_poly_eval_pos ?_ (anisoBS_setPoly_coeff_nonneg _ _
    fun S _ ↦ (Real.exp_pos _).le) hy
  rw [anisoBS_setPoly_coeff_zero]
  simp only [anisoBS_cutEnergy_empty, mul_zero, Real.exp_zero]

/-- Lee–Yang bound on the finite-volume coefficients: `|[zⁿ] log Ξ_Λ| ≤ |Λ| / n`. -/
theorem anisoBS_abs_gasLogCoeff_le (Λ : Finset Site) (K : Fin 3 → ℝ) (hK : ∀ i, 0 ≤ K i)
    (n : ℕ) (hn : 1 ≤ n) : |anisoBS_gasLogCoeff Λ K n| ≤ (Λ.card : ℝ) / n :=
  anisoBS_poly_abs_logCoeff_le (anisoBS_gasPoly_isLeeYangPoly Λ K hK) n hn

/-- The constant coefficient of `log Ξ_Λ` vanishes (for all real couplings). -/
theorem anisoBS_gasLogCoeff_zero (Λ : Finset Site) (K : Fin 3 → ℝ) :
    anisoBS_gasLogCoeff Λ K 0 = 0 := by
  refine anisoBS_logCoeff_zero ?_
  rw [anisoBS_gasPoly_eq_setPoly, anisoBS_setPoly_coeff_zero]
  simp only [anisoBS_cutEnergy_empty, mul_zero, Real.exp_zero]

/-- For `K i ≥ 0` and `0 ≤ x < 1`, `log Ξ_Λ(x)` is the sum of its formal power series. -/
theorem anisoBS_hasSum_gasLogCoeff (Λ : Finset Site) (K : Fin 3 → ℝ) (hK : ∀ i, 0 ≤ K i)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun n : ℕ ↦ anisoBS_gasLogCoeff Λ K n * x ^ n)
      (Real.log ((anisoBS_gasPoly Λ K).eval x)) :=
  anisoBS_poly_hasSum_logCoeff (anisoBS_gasPoly_isLeeYangPoly Λ K hK) hx0 hx1

/-- **Stage B1 (lattice-gas identity).** `Z_Λ(K, h) = e^{Σ_b K_b + h|Λ|} Ξ_Λ(e^{-2h})`. -/
theorem anisoBS_partitionFn_eq_gasPoly (Λ : Finset Site) (K : Fin 3 → ℝ) (h : ℝ) :
    partitionFn Λ K h =
      Real.exp ((∑ b ∈ bonds Λ, K b.2) + h * Λ.card) *
        (anisoBS_gasPoly Λ K).eval (Real.exp (-2 * h)) := by
  rw [partitionFn, anisoBS_gasPoly, Polynomial.eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [Finset.mem_powerset] at hS
  have h1 : ∀ b ∈ bonds Λ, K b.2 * spin S b.1 * spin S (b.1 + unitVec b.2) =
      K b.2 - 2 * (if ¬(b.1 ∈ S ↔ b.1 + unitVec b.2 ∈ S) then K b.2 else 0) := by
    intro b _
    simp only [spin]
    split_ifs <;> simp_all <;> ring
  have h2 : ∀ x ∈ Λ, spin S x = 1 - 2 * (if x ∈ S then 1 else 0) := by
    intro x _
    simp only [spin]
    split_ifs <;> norm_num
  rw [Polynomial.eval_monomial, boltzmann, Finset.sum_congr rfl h1, Finset.sum_congr rfl h2,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.sum_filter, Finset.sum_boole, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr hS, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add,
    anisoBS_cutEnergy]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  ring

end Ising3D
