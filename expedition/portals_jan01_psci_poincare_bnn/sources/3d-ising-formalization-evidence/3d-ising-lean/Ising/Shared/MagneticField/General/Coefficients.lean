import Ising.Shared.MagneticField.General.Definitions
import Ising.Shared.MagneticField.Isotropic.Coefficients
import Ising.Shared.LowTemperature.Expansion.Normalize
import Ising.Shared.MagneticField.General.Diag

/-!
# The general model at low temperature: normalisation, coefficient limit and the isotropic
diagonal (locked statements)

The cluster expansion of `IsoFldGas*` for the weight `μ^{|S|} Π_d q_d^{|∂_d S|/2}` in four
variables: `log Ξ_L` is the sum of the cluster weights of the subsets of `Λ_L`; a cluster
contributing to a monomial with `μ`-exponent `n` has at most `n` sites and is connected, so
`L^{-3} [μ^n q^a] log Ξ_L` converges. Substituting `q_0 = q_1 = q_2 = w` turns `Ξ_L` into the
polynomial of the isotropic model in a field, and the coefficient of `μ^n w^m` in the
substituted series is the finite sum of the coefficients of `μ^n q^a` with `a_0 + a_1 + a_2 = m`,
so the substitution commutes with the limit.

The proofs: the cluster expansion and the placement limit are in `GenFldGasBasic` and
`GenFldGasLimit`, the diagonal renaming in `GenFldDiag`; the normalisation uses the
per-direction energy of the plus bonds of `LowTNormBonds`.
-/

open Filter Topology

namespace Ising3D

/-- The energy of a minus set `S ⊆ Λ_L` (`L ≥ 1`) on the plus bonds of the cube with couplings
`K_d` is `Σ_d K_d (L³ + L² - 2 |∂_d S|)`. -/
theorem genFldM_energy_eq (L : ℕ) (hL : 1 ≤ L) (K : Fin 3 → ℝ) {S : Finset Site}
    (hS : S ⊆ lowT_cube L) :
    quickEvalHt_energy (quickEvalHt_plusBonds (lowT_cube L)) K S =
      ∑ i : Fin 3, K i * (((L : ℝ) ^ 3 + (L : ℝ) ^ 2) - 2 * (lowT_bdry i S).card) := by
  rw [quickEvalHt_energy, ← Finset.sum_fiberwise _ Prod.snd]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lowTM_plusBonds_filter, Finset.sum_image fun v _ w _ h ↦ (Prod.mk.inj h).1]
  exact lowTM_dir_energy L hL i (K i) hS

/-- The weight of `S` as a product of powers of the variables:
`μ^{|S|} q_0^{|∂_0 S|/2} q_1^{|∂_1 S|/2} q_2^{|∂_2 S|/2}`. -/
theorem genFldM_monomial_eq (S : Finset Site) :
    (MvPolynomial.monomial (genFld_expo S) (1 : ℤ)) =
      MvPolynomial.X 0 ^ S.card * MvPolynomial.X 1 ^ ((lowT_bdry 0 S).card / 2) *
        MvPolynomial.X 2 ^ ((lowT_bdry 1 S).card / 2) *
          MvPolynomial.X 3 ^ ((lowT_bdry 2 S).card / 2) := by
  simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one,
    genFld_expo]

/-- **Normalisation.** The plus-boundary partition function with couplings `K_d` and field `h`
is `exp((K_0 + K_1 + K_2)(L³ + L²) + hL³) Ξ_L(e^{-2h}, e^{-4K_0}, e^{-4K_1}, e^{-4K_2})`. -/
theorem genFld_normalization (L : ℕ) (hL : 1 ≤ L) (K : Fin 3 → ℝ) (h : ℝ) :
    genFld_Z L K h =
      Real.exp ((K 0 + K 1 + K 2) * ((L : ℝ) ^ 3 + (L : ℝ) ^ 2) + h * (L : ℝ) ^ 3) *
        MvPolynomial.eval ![Real.exp (-2 * h), Real.exp (-4 * K 0), Real.exp (-4 * K 1),
          Real.exp (-4 * K 2)] (MvPolynomial.map (Int.castRingHom ℝ) (genFld_Xi L)) := by
  rw [genFld_Z, quickEvalHt_sum, genFld_Xi, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [genFldM_energy_eq L hL K (Finset.mem_powerset.1 hS), genFldM_monomial_eq S]
  simp only [map_mul, map_pow, MvPolynomial.map_X, MvPolynomial.eval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons, Fin.sum_univ_three]
  rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul,
    ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
    ← Real.exp_add]
  congr 1
  have hb : ∀ i : Fin 3, ((lowT_bdry i S).card : ℝ) = 2 * (((lowT_bdry i S).card / 2 : ℕ) : ℝ) :=
    fun i ↦ by exact_mod_cast (Nat.two_mul_div_two_of_even (lowT_bdry_card_even i S)).symm
  linear_combination (-2 * K 0) * hb 0 + (-2 * K 1) * hb 1 + (-2 * K 2) * hb 2

/-- **Coefficient limit.** `L^{-3} [μ^n q^a] log Ξ_L` converges to the corresponding coefficient
of `f`. -/
theorem genFld_coeff_tendsto (e : Fin 4 →₀ ℕ) :
    Tendsto (fun L : ℕ ↦ ((MvPowerSeries.coeff e (genFld_logXi L) / (L : ℚ) ^ 3 : ℚ) : ℝ)) atTop
      (𝓝 ((MvPowerSeries.coeff e genFld_freeEnergy : ℚ) : ℝ)) := by
  rw [genFldM_coeff_freeEnergy]
  exact genFldM_tendsto_real e

/-- **The isotropic diagonal.** Substituting `q_0 = q_1 = q_2 = w` in the formal reduced
pressure of the general model gives that of the isotropic model in a field (complex
coefficients; the substitution is written as in `onsager_type_subst`). -/
theorem genFld_subst_diag :
    MvPowerSeries.subst
        (fun j : Fin 4 ↦ (1 : ℂ) • (MvPowerSeries.X (![0, 1, 1, 1] j) : MvPowerSeries (Fin 2) ℂ))
        (MvPowerSeries.map (algebraMap ℚ ℂ) genFld_freeEnergy) =
      MvPowerSeries.map (algebraMap ℚ ℂ) isoFld_freeEnergy := by
  simp only [one_smul]
  rw [show (fun j : Fin 4 ↦ (MvPowerSeries.X (![0, 1, 1, 1] j) : MvPowerSeries (Fin 2) ℂ)) =
      MvPowerSeries.X ∘ (![0, 1, 1, 1] : Fin 4 → Fin 2) from rfl,
    ← MvPowerSeries.rename_eq_subst, MvPowerSeries.rename_map, genFldM_rename_freeEnergy]

end Ising3D
