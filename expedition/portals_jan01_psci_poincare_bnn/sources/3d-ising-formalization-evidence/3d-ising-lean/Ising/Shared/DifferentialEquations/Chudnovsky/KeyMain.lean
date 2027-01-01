import Ising.Shared.DifferentialEquations.Chudnovsky.Recursion
import Ising.Shared.DifferentialEquations.Chudnovsky.Wronskian

/-!
# Chudnovsky's theorem over `ℚ`: the key lemma, analytic half

If `W` is a matrix of power series with `T W' = -W B` and `det (Y^{0,U}_0 | … | Y^{0,U}_{n-1})`
vanishes, then the components of `W U` are linearly dependent over `ℚ`.
-/

open Polynomial Matrix

namespace Ising3D

/-- With `T W' = -W B`, the vectors `ψ̃_j := W Y_j` satisfy `T ψ̃_j' = ψ̃_{j+1} + j T' ψ̃_j`. -/
theorem chud_key_step {n : ℕ} (T : ℚ[X]) (B : Matrix (Fin n) (Fin n) ℚ[X])
    (W : Matrix (Fin n) (Fin n) (PowerSeries ℚ))
    (hW : ∀ a b, T • PowerSeries.derivative (W a b) = -∑ k, B k b • W a k)
    (U : Fin n → ℚ[X]) (j : ℕ) (a : Fin n) :
    (T : PowerSeries ℚ) * PowerSeries.derivative
        (∑ b, W a b * (chudY T B 0 U j b : PowerSeries ℚ)) =
      ∑ b, W a b * (chudY T B 0 U (j + 1) b : PowerSeries ℚ) +
        ((j : ℚ[X]) : PowerSeries ℚ) * (derivative T : ℚ[X]) *
          ∑ b, W a b * (chudY T B 0 U j b : PowerSeries ℚ) := by
  have hW' : ∀ b, (T : PowerSeries ℚ) * PowerSeries.derivative (W a b) =
      -∑ k, (B k b : PowerSeries ℚ) * W a k := fun b ↦ hW a b
  have hY : ∀ b, (chudY T B 0 U (j + 1) b : PowerSeries ℚ) =
      (T : PowerSeries ℚ) * PowerSeries.derivative (chudY T B 0 U j b : PowerSeries ℚ) -
        ((j : ℚ[X]) : PowerSeries ℚ) * (derivative T : ℚ[X]) *
          (chudY T B 0 U j b : PowerSeries ℚ) -
        ∑ k, (B b k : PowerSeries ℚ) * (chudY T B 0 U j k : PowerSeries ℚ) := by
    intro b
    rw [chudY_succ_apply, PowerSeries.derivative_coe, zero_add]
    simp only [← Polynomial.coeToPowerSeries.ringHom_apply, map_sub, map_mul, map_sum]
  have hcomm : ∑ b, (chudY T B 0 U j b : PowerSeries ℚ) * ∑ k, (B k b : PowerSeries ℚ) * W a k =
      ∑ b, W a b * ∑ k, (B b k : PowerSeries ℚ) * (chudY T B 0 U j k : PowerSeries ℚ) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [map_sum, Finset.mul_sum]
  simp only [Derivation.leibniz, smul_eq_mul, hY]
  calc ∑ b, (T : PowerSeries ℚ) * (W a b *
          PowerSeries.derivative (chudY T B 0 U j b : PowerSeries ℚ) +
          (chudY T B 0 U j b : PowerSeries ℚ) * PowerSeries.derivative (W a b))
      = ∑ b, W a b * ((T : PowerSeries ℚ) *
            PowerSeries.derivative (chudY T B 0 U j b : PowerSeries ℚ)) -
          ∑ b, (chudY T B 0 U j b : PowerSeries ℚ) * ∑ k, (B k b : PowerSeries ℚ) * W a k := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        linear_combination (chudY T B 0 U j b : PowerSeries ℚ) * hW' b
    _ = ∑ b, W a b * ((T : PowerSeries ℚ) *
            PowerSeries.derivative (chudY T B 0 U j b : PowerSeries ℚ)) -
          ∑ b, W a b * ∑ k, (B b k : PowerSeries ℚ) * (chudY T B 0 U j k : PowerSeries ℚ) := by
        rw [hcomm]
    _ = _ := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun b _ ↦ by ring

/-- **Key lemma, analytic half (A9.4, main part).** Let `T ∈ ℚ[X]` with `T(0) ≠ 0`,
`B ∈ M_n(ℚ[X])`, and let `W ∈ M_n(ℚ⟦X⟧)` satisfy `T W' = -W B`, i.e.
`T W_ab' = -Σ_k W_ak B_kb`. If `U ∈ ℚ[X]^n` has `det (Y^{0,U}_0 | … | Y^{0,U}_{n-1}) = 0`, then
there is `m ∈ ℚ^n`, `m ≠ 0`, with `Σ_a m_a (W U)_a = 0`, where `(W U)_a = Σ_b U_b W_ab`.
Proof: let `τ := (T : ℚ⟦X⟧)`, a unit since `T(0) ≠ 0`, and `Y_j := Y^{0,U}_j` (coerced to power
series). Put `(ψ_j)_a := τ⁻¹ ^ j * Σ_b W_ab Y_{j,b}`. From `T W' = -W B` and the recursion
`Y_{j+1} = T Y_j' - j T' Y_j - B Y_j` one gets `τ (W Y_j)' = W Y_{j+1} + j τ' W Y_j`, and
`(τ⁻¹ ^ j)' = -j τ' τ⁻¹ ^ (j+1)`; hence `ψ_j' = ψ_{j+1}`, i.e. `(ψ_0)_a^{(j)} = (ψ_j)_a`. The
matrix `M := W * (chudYmat T B U)` (coerced) has `det M = det W · det Ymat = 0`, so
`Matrix.exists_vecMul_eq_zero_iff` gives `v ∈ ℚ⟦X⟧^n`, `v ≠ 0`, with `Σ_a v_a M_{a,j} = 0` for
`j < n`; multiplying by `τ⁻¹ ^ j`, `Σ_a v_a (ψ_0)_a^{(j)} = 0` for `j < n`, and
`chud_wronskian_dependent` applies to `ψ_a := (ψ_0)_a = Σ_b U_b W_ab`. (Without inverses: the
`ψ̃_j := W Y_j` satisfy `ψ̃_{j+1} = T ψ̃_j' - j T' ψ̃_j`, so `ψ̃_j` is `T^j ψ̃_0^{(j)}` plus a
combination of lower derivatives with coefficients independent of the component.) -/
theorem chud_key_main {n : ℕ} (T : ℚ[X]) (hT0 : T.coeff 0 ≠ 0)
    (B : Matrix (Fin n) (Fin n) ℚ[X]) (W : Matrix (Fin n) (Fin n) (PowerSeries ℚ))
    (hW : ∀ a b, T • PowerSeries.derivative (W a b) = -∑ k, B k b • W a k)
    (U : Fin n → ℚ[X]) (hdet : (chudYmat T B U).det = 0) :
    ∃ m : Fin n → ℚ, m ≠ 0 ∧ ∑ a, m a • ∑ b, U b • W a b = 0 := by
  have hinv : (T : PowerSeries ℚ) * (T : PowerSeries ℚ)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe]
      exact hT0)
  -- the derivative of `τ⁻¹ ^ j`
  have hdinv : ∀ j : ℕ, PowerSeries.derivative ((T : PowerSeries ℚ)⁻¹ ^ j) =
      -(((j : ℚ[X]) : PowerSeries ℚ) * (T : PowerSeries ℚ)⁻¹ ^ (j + 1) *
        (derivative T : ℚ[X])) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, Derivation.leibniz, ih, PowerSeries.derivative_inv',
        PowerSeries.derivative_coe, smul_eq_mul, smul_eq_mul]
      push_cast
      ring
  -- `ψ_j := τ⁻¹ ^ j • W Y_j` satisfies `ψ_j' = ψ_{j+1}`
  have hψ : ∀ (j : ℕ) (a : Fin n), PowerSeries.derivative
      ((T : PowerSeries ℚ)⁻¹ ^ j * ∑ b, W a b * (chudY T B 0 U j b : PowerSeries ℚ)) =
      (T : PowerSeries ℚ)⁻¹ ^ (j + 1) *
        ∑ b, W a b * (chudY T B 0 U (j + 1) b : PowerSeries ℚ) := by
    intro j a
    have hstep := chud_key_step T B W hW U j a
    rw [Derivation.leibniz, hdinv, smul_eq_mul, smul_eq_mul]
    linear_combination ((T : PowerSeries ℚ)⁻¹ ^ (j + 1)) * hstep -
      ((T : PowerSeries ℚ)⁻¹ ^ j * PowerSeries.derivative
        (∑ b, W a b * (chudY T B 0 U j b : PowerSeries ℚ))) * hinv
  have hiter : ∀ (j : ℕ) (a : Fin n),
      (fun H : PowerSeries ℚ ↦ PowerSeries.derivative H)^[j]
        (∑ b, W a b * (U b : PowerSeries ℚ)) =
      (T : PowerSeries ℚ)⁻¹ ^ j * ∑ b, W a b * (chudY T B 0 U j b : PowerSeries ℚ) := by
    intro j a
    induction j with
    | zero => simp
    | succ j ih => rw [chud_iterate_derivative_succ, ih, hψ]
  -- the determinant of `W * Ymat` vanishes
  have hdet' : (W * (Polynomial.coeToPowerSeries.ringHom (R := ℚ)).mapMatrix
      (chudYmat T B U)).det = 0 := by
    rw [Matrix.det_mul, ← RingHom.map_det, hdet, map_zero, mul_zero]
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet'
  have hvj : ∀ j : Fin n, ∑ a, v a * ∑ b, W a b * (chudY T B 0 U j b : PowerSeries ℚ) = 0 := by
    intro j
    have := congrFun hv j
    simpa [Matrix.vecMul, dotProduct, Matrix.mul_apply] using this
  obtain ⟨c, hc0, hc⟩ := chud_wronskian_dependent
    (fun a ↦ ∑ b, W a b * (U b : PowerSeries ℚ)) v hv0 (fun j hj ↦ by
      simp only [hiter]
      have := hvj ⟨j, hj⟩
      calc ∑ a, v a * ((T : PowerSeries ℚ)⁻¹ ^ j *
              ∑ b, W a b * (chudY T B 0 U j b : PowerSeries ℚ))
          = (T : PowerSeries ℚ)⁻¹ ^ j *
              ∑ a, v a * ∑ b, W a b * (chudY T B 0 U j b : PowerSeries ℚ) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun a _ ↦ by ring
        _ = 0 := by rw [this, mul_zero])
  refine ⟨c, hc0, ?_⟩
  rw [← hc]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1
  exact Finset.sum_congr rfl fun b _ ↦ by rw [chud_smul_eq_coe_mul, mul_comm]

end Ising3D
