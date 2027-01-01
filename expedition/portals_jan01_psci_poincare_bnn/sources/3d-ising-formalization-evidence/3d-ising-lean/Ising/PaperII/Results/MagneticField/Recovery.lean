import Ising.PaperII.Results.Definitions.FieldIdentification
import Ising.PaperII.Results.Definitions.Identification
import Ising.PaperII.Results.Arithmetic.DivisibilityAndDegree
import Ising.PaperII.Arithmetic.FoldedAlgebra.Moment
import Ising.Shared.HighField.Virial.BlockTree
import Ising.Shared.HighField.Virial.Mayer
import Ising.Shared.HighField.Virial.Coefficients
import Ising.PaperII.Moments.Heights.Basic

set_option autoImplicit false

/-!
# Paper II challenge: C49 to C51 (section 6, recovery of the coefficients)

The statements are copied verbatim from Part II of `IsingGaloisPressure/Challenge.lean`; a
script compares them (`IsingGaloisPressure/compare.py`). The proofs use the library.

* A Mathlib-only section proves the formal Lagrange–Bürmann theorem over a field of
  characteristic zero: for `P = X φ`, `φ(0) ≠ 0`, `[X^j] F = [X^j] F(P) P' φ^{-(j+1)}`
  (`chRc_aux_lagrange_coeff`), hence injectivity of `F ↦ F(P)`, uniqueness of the solution of
  `R = X Ψ(R)` and Lagrange inversion `(n + 1) [X^{n+1}] R = [X^n] Ψ^{n+1}`.
* The density equation `ρ_y = a t exp Φ_y(ρ_y)` is the rescaled block-tree identity of the
  library (`blockRed_blockTree_cubic`, the Mayer bridge `blockRed_mayerCoeff_eq_connSum`).
* `ρ_y = t/(1 + t) - u 𝓑(ξ)` is `t ∂_t` of the library's (eq:ftransform), `p2C_ftransform`.
-/

namespace IsingGalois

/-! ## Lagrange–Bürmann inversion (Mathlib only) -/

section LagrangeBurmann

open PowerSeries

/-- The coefficient of `X^j` in `F(P) S` only involves the coefficients of `F` of order `≤ j`. -/
theorem chRc_aux_coeff_subst_mul {R : Type*} [CommRing R] {P : R⟦X⟧}
    (hP : constantCoeff P = 0) (F S : R⟦X⟧) (j : ℕ) :
    coeff j (F.subst P * S) = ∑ k ∈ Finset.range (j + 1), coeff k F * coeff j (P ^ k * S) := by
  have hs : HasSubst P := HasSubst.of_constantCoeff_zero' hP
  obtain ⟨G, hG⟩ : X ^ (j + 1) ∣ F - (trunc (j + 1) F : R⟦X⟧) :=
    X_pow_dvd_iff.2 fun m hm ↦ by simp [coeff_trunc, hm]
  have hF : F = (trunc (j + 1) F : R⟦X⟧) + X ^ (j + 1) * G := by rw [← hG]; ring
  obtain ⟨P', rfl⟩ := X_dvd_iff.2 hP
  have h0 : coeff j ((X * P') ^ (j + 1) * G.subst (X * P') * S) = 0 := by
    rw [mul_pow, mul_assoc, mul_assoc, coeff_X_pow_mul', ite_eq_right (by omega)]
  conv_lhs => rw [hF]
  rw [subst_add hs, subst_mul hs, subst_pow hs, subst_X hs, subst_coe hs,
    Polynomial.aeval_eq_sum_range' (natDegree_trunc_lt F j), add_mul, map_add, h0, add_zero,
    Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [smul_mul_assoc, coeff_smul, coeff_trunc,
    ite_eq_left (Finset.mem_range.1 hk), smul_eq_mul]

variable {K : Type*} [Field K]

/-- `[X^s] (ψ^s + X φ' ψ^{s+1}) = δ_{s,0}` for `ψ = φ⁻¹`: the residue computation behind the
Lagrange–Bürmann formula. -/
theorem chRc_aux_coeff_inv_pow_core [CharZero K] (φ : K⟦X⟧) (s : ℕ) :
    coeff s (φ⁻¹ ^ s + X * d⁄dX φ * φ⁻¹ ^ (s + 1)) = if s = 0 then 1 else 0 := by
  rcases s with _ | n
  · simp
  · rw [ite_eq_right (Nat.succ_ne_zero n), map_add, mul_assoc, coeff_succ_X_mul]
    have hd : d⁄dX (φ⁻¹ ^ (n + 1)) = -((n : K⟦X⟧) + 1) * (d⁄dX φ * φ⁻¹ ^ (n + 2)) := by
      rw [Derivation.leibniz_pow, derivative_inv']
      simp only [Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul, Nat.cast_add, Nat.cast_one]
      ring
    have h := congrArg (coeff n) hd
    rw [coeff_derivative, ← map_natCast (C (R := K)), ← map_one (C (R := K)), ← map_add,
      ← map_neg, mul_comm (C _), coeff_mul_C] at h
    have hn : ((n : K) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
    have : coeff (n + 1) (φ⁻¹ ^ (n + 1)) = -coeff n (d⁄dX φ * φ⁻¹ ^ (n + 2)) := by
      apply mul_right_cancel₀ hn
      rw [h]
      ring
    rw [this]
    ring

/-- `[X^j] (Xφ)^k (Xφ)' φ^{-(j+1)} = δ_{k,j}`. -/
theorem chRc_aux_coeff_pow_mul_deriv [CharZero K] {φ : K⟦X⟧} (hφ : constantCoeff φ ≠ 0) (k j : ℕ) :
    coeff j ((X * φ) ^ k * (d⁄dX (X * φ) * φ⁻¹ ^ (j + 1))) = if k = j then 1 else 0 := by
  rcases le_or_gt k j with hkj | hkj
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hkj
    have h1 : φ * φ⁻¹ = 1 := PowerSeries.mul_inv_cancel φ hφ
    have e : (X * φ) ^ k * (d⁄dX (X * φ) * φ⁻¹ ^ (k + s + 1)) =
        X ^ k * (φ⁻¹ ^ s + X * d⁄dX φ * φ⁻¹ ^ (s + 1)) := by
      rw [Derivation.leibniz, derivative_X, smul_eq_mul, smul_eq_mul]
      have e2 : (X * φ) ^ k * (X * d⁄dX φ + φ * 1) * φ⁻¹ ^ (k + s + 1) =
          X ^ k * (φ * φ⁻¹) ^ k * (φ * φ⁻¹ * φ⁻¹ ^ s + X * d⁄dX φ * φ⁻¹ ^ (s + 1)) := by ring
      rw [← mul_assoc, e2, h1]
      ring
    rw [e, coeff_X_pow_mul', ite_eq_left (by omega), Nat.add_sub_cancel_left,
      chRc_aux_coeff_inv_pow_core φ s]
    simp
  · rw [mul_pow, mul_assoc, coeff_X_pow_mul', ite_eq_right (by omega), ite_eq_right (by omega)]

/-- **Lagrange–Bürmann, coefficient form.** For `P = X φ` with `φ(0) ≠ 0` and any series `F`,
`[X^j] F = [X^j] F(P) P' φ^{-(j+1)}`. -/
theorem chRc_aux_lagrange_coeff [CharZero K] {φ : K⟦X⟧} (hφ : constantCoeff φ ≠ 0) (F : K⟦X⟧)
    (j : ℕ) :
    coeff j F = coeff j (F.subst (X * φ) * (d⁄dX (X * φ) * φ⁻¹ ^ (j + 1))) := by
  rw [chRc_aux_coeff_subst_mul (by simp) F _ j]
  simp_rw [chRc_aux_coeff_pow_mul_deriv hφ, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' (Finset.range (j + 1)) j, ite_eq_left (Finset.self_mem_range_succ j)]

/-- Substitution of `X φ`, `φ(0) ≠ 0`, is injective. -/
theorem chRc_aux_subst_injective [CharZero K] {φ : K⟦X⟧} (hφ : constantCoeff φ ≠ 0) {F G : K⟦X⟧}
    (h : F.subst (X * φ) = G.subst (X * φ)) : F = G :=
  ext fun j ↦ by rw [chRc_aux_lagrange_coeff hφ F j, h, ← chRc_aux_lagrange_coeff hφ G j]

/-- `[X^n] X f' = n [X^n] f`. -/
theorem chRc_aux_coeff_X_mul_derivative {R : Type*} [CommRing R] (f : R⟦X⟧) (n : ℕ) :
    coeff n (X * d⁄dX f) = n * coeff n f := by
  rcases n with _ | n
  · simp
  · rw [coeff_succ_X_mul, coeff_derivative, mul_comm]
    push_cast
    ring

/-- The constant coefficient of `f(a)`, `a(0) = 0`. -/
theorem chRc_aux_constantCoeff_subst {R : Type*} [CommRing R] {a : R⟦X⟧}
    (ha : constantCoeff a = 0) (f : R⟦X⟧) : constantCoeff (f.subst a) = constantCoeff f := by
  have h := constantCoeff_subst_of_constantCoeff_zero (S := R) ha f
  exact h

/-- Substitution into `1`. -/
theorem chRc_aux_subst_one {R : Type*} [CommRing R] {a : R⟦X⟧} (ha : HasSubst a) :
    (1 : R⟦X⟧).subst a = 1 := by
  rw [← coe_substAlgHom ha, map_one]

/-- Substitution commutes with the inverse. -/
theorem chRc_aux_subst_inv {Ψ a : K⟦X⟧} (hΨ : constantCoeff Ψ ≠ 0) (ha : constantCoeff a = 0) :
    Ψ⁻¹.subst a = (Ψ.subst a)⁻¹ := by
  have hs : HasSubst a := HasSubst.of_constantCoeff_zero' ha
  have hc : constantCoeff (Ψ.subst a) ≠ 0 := by
    rwa [chRc_aux_constantCoeff_subst ha]
  rw [PowerSeries.eq_inv_iff_mul_eq_one hc, ← subst_mul hs, PowerSeries.inv_mul_cancel Ψ hΨ,
    chRc_aux_subst_one hs]

/-- If `R = X Ψ(R)` with `Ψ(0) ≠ 0`, then `Q = X/Ψ` is a two-sided compositional inverse of
`R`. -/
theorem chRc_aux_inverse_of_fixed {Ψ R : K⟦X⟧} (hΨ : constantCoeff Ψ ≠ 0)
    (hR : R = X * Ψ.subst R) :
    (X * Ψ⁻¹).subst R = X ∧ R.subst (X * Ψ⁻¹) = X := by
  have hR0 : constantCoeff R = 0 := by rw [hR, map_mul, constantCoeff_X, zero_mul]
  have hs : HasSubst R := HasSubst.of_constantCoeff_zero' hR0
  have hc : constantCoeff (Ψ.subst R) ≠ 0 := by
    rwa [chRc_aux_constantCoeff_subst hR0]
  have h1 : (X * Ψ⁻¹).subst R = X := by
    rw [subst_mul hs, subst_X hs, chRc_aux_subst_inv hΨ hR0]
    nth_rewrite 1 [hR]
    rw [mul_assoc, PowerSeries.mul_inv_cancel _ hc, mul_one]
  refine ⟨h1, subst_eq_X_of_subst_eq_X _ (by simp) ?_ hs h1⟩
  rw [coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv]
  exact isUnit_iff_ne_zero.2 (inv_ne_zero hΨ)

/-- Uniqueness of the solution of `R = X Ψ(R)`, `Ψ(0) ≠ 0`. -/
theorem chRc_aux_fixed_unique {Ψ R₁ R₂ : K⟦X⟧} (hΨ : constantCoeff Ψ ≠ 0)
    (h₁ : R₁ = X * Ψ.subst R₁) (h₂ : R₂ = X * Ψ.subst R₂) : R₁ = R₂ := by
  obtain ⟨-, hQ₁⟩ := chRc_aux_inverse_of_fixed hΨ h₁
  obtain ⟨hQ₂, -⟩ := chRc_aux_inverse_of_fixed hΨ h₂
  have hR0 : constantCoeff R₂ = 0 := by rw [h₂, map_mul, constantCoeff_X, zero_mul]
  have hQ0 : constantCoeff (X * Ψ⁻¹) = 0 := by rw [map_mul, constantCoeff_X, zero_mul]
  rw [← X_subst R₁, ← hQ₂, ← subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' hQ0)
    (HasSubst.of_constantCoeff_zero' hR0), hQ₁, subst_X (HasSubst.of_constantCoeff_zero' hR0)]

/-- **Lagrange inversion.** If `R = X Ψ(R)` with `Ψ(0) ≠ 0`, then
`(n + 1) [X^{n+1}] R = [X^n] Ψ^{n+1}`. -/
theorem chRc_aux_lagrange_inversion [CharZero K] {Ψ R : K⟦X⟧} (hΨ : constantCoeff Ψ ≠ 0)
    (hR : R = X * Ψ.subst R) (n : ℕ) :
    ((n : K) + 1) * coeff (n + 1) R = coeff n (Ψ ^ (n + 1)) := by
  obtain ⟨-, h2⟩ := chRc_aux_inverse_of_fixed hΨ hR
  have hi : constantCoeff Ψ⁻¹ ≠ 0 := by
    rw [PowerSeries.constantCoeff_inv]
    exact inv_ne_zero hΨ
  have hii : Ψ⁻¹⁻¹ = Ψ :=
    ((PowerSeries.eq_inv_iff_mul_eq_one hi).2 (PowerSeries.mul_inv_cancel Ψ hΨ)).symm
  have h1 : Ψ⁻¹ * Ψ = 1 := PowerSeries.inv_mul_cancel Ψ hΨ
  have hL := chRc_aux_lagrange_coeff hi R (n + 1)
  rw [h2, hii, coeff_succ_X_mul] at hL
  have e : d⁄dX (X * Ψ⁻¹) * Ψ ^ (n + 1 + 1) = Ψ ^ (n + 1) - X * (d⁄dX Ψ * Ψ ^ n) := by
    rw [Derivation.leibniz, derivative_X, derivative_inv', smul_eq_mul, smul_eq_mul]
    linear_combination (-X * d⁄dX Ψ * Ψ ^ n * (Ψ⁻¹ * Ψ + 1) + Ψ ^ (n + 1)) * h1
  have hd : X * d⁄dX (Ψ ^ (n + 1)) = C ((n : K) + 1) * (X * (d⁄dX Ψ * Ψ ^ n)) := by
    rw [Derivation.leibniz_pow, Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul, map_add,
      map_natCast, map_one]
    push_cast
    ring
  have h3 := chRc_aux_coeff_X_mul_derivative (Ψ ^ (n + 1)) n
  rw [hd, coeff_C_mul] at h3
  rw [hL, e, map_sub]
  generalize coeff n (X * (d⁄dX Ψ * Ψ ^ n)) = c at h3 ⊢
  linear_combination -h3

/-- **Lagrange–Bürmann, derivative form.** For `P = X φ` with `φ(0) ≠ 0` and any series `Φ`,
`(j + 1) [X^{j+1}] Φ = [X^j] (Φ ∘ P)' φ^{-(j+1)}`. -/
theorem chRc_aux_coeff_succ_of_subst [CharZero K] {φ : K⟦X⟧} (hφ : constantCoeff φ ≠ 0)
    (Φ : K⟦X⟧) (j : ℕ) :
    ((j : K) + 1) * coeff (j + 1) Φ = coeff j (d⁄dX (Φ.subst (X * φ)) * φ⁻¹ ^ (j + 1)) := by
  have hs : HasSubst (X * φ) := HasSubst.of_constantCoeff_zero' (by simp)
  rw [derivative_subst hs, mul_assoc, ← chRc_aux_lagrange_coeff hφ, coeff_derivative]
  ring

/-- `[X^{j-1}] φ' φ^{-(j+1)} = -[X^j] φ^{-j}` for `j ≥ 1`, from `(φ^{-j})' = -j φ' φ^{-(j+1)}`. -/
theorem chRc_aux_coeff_deriv_mul_inv_pow [CharZero K] (φ : K⟦X⟧) (n : ℕ) :
    coeff n (d⁄dX φ * φ⁻¹ ^ (n + 2)) = -coeff (n + 1) (φ⁻¹ ^ (n + 1)) := by
  have h := chRc_aux_coeff_inv_pow_core φ (n + 1)
  rw [ite_eq_right (Nat.succ_ne_zero n), map_add, mul_assoc, coeff_succ_X_mul] at h
  linear_combination h

end LagrangeBurmann

end IsingGalois

open Polynomial Filter Topology Metric MeasureTheory
open scoped PowerSeries TensorProduct

noncomputable section

namespace IsingGalois

/-! ## The density equation -/

section DensityEquation

/-- The density series `ρ_y(t) = -Σ_{m ≥ 1} G_m(y) t^m`. -/
def chRc_aux_rho (y : ℝ) : ℝ⟦X⟧ :=
  PowerSeries.mk fun m ↦ if m = 0 then 0 else -(aeval y (G m) : ℝ)

/-- The block series `Φ_y`. -/
def chRc_aux_Phi (y : ℝ) : ℝ⟦X⟧ := blockSeries cubicLattice 0 (pairWeight (couplingOf y))

/-- `e^{-4K} = y` at `K = couplingOf y`. -/
theorem chRc_aux_exp_couplingOf {y : ℝ} (hy : 0 < y) : Real.exp (-4 * couplingOf y) = y := by
  rw [couplingOf, show -4 * (-(1 / 4) * Real.log y) = Real.log y by ring, Real.exp_log hy]

/-- `-G_m(y) = m b_m(K)` at `K = couplingOf y`. -/
theorem chRc_aux_neg_G_eval {y : ℝ} (hy : 0 < y) (m : ℕ) (hm : 1 ≤ m) :
    -(aeval y (G m) : ℝ) = m * Ising3D.mayerCoeff m (couplingOf y) := by
  have h := Ising3D.exAE_q_eval m (couplingOf y)
  rw [chRc_aux_exp_couplingOf hy] at h
  rw [ch_G_eq m hm, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap, h]
  ring

/-- Rescaling commutes with substitution. -/
theorem chRc_aux_rescale_subst {f g : ℝ⟦X⟧} (hg : PowerSeries.constantCoeff g = 0) (a : ℝ) :
    PowerSeries.rescale a (f.subst g) = f.subst (PowerSeries.rescale a g) := by
  rw [PowerSeries.rescale_eq_subst, PowerSeries.rescale_eq_subst,
    PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero' hg)
      (PowerSeries.HasSubst.smul_X' a)]

/-- `ρ_y(t) = ρ̂(a t)`: the density series is the rescaled rooted connected series. -/
theorem chRc_aux_rho_eq_rescale {y : ℝ} (hy : 0 < y) :
    chRc_aux_rho y = PowerSeries.rescale (y ^ 3) (Ising3D.blockRed_rhoSer
      Ising3D.blockRed_cubicGraph 0 (Ising3D.blockRed_beta (couplingOf y))) := by
  ext m
  rw [PowerSeries.coeff_rescale, chRc_aux_rho, PowerSeries.coeff_mk]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [Ising3D.blockRed_rhoSer]
  · rw [ite_eq_right hm.ne', Ising3D.blockEq_an_coeff_rhoSer
      (Ising3D.blockRed_mayerCoeff_eq_connSum _) m, chRc_aux_neg_G_eval hy m hm,
      ← chS6_gasActivity_eq, gasActivity_couplingOf hy]
    have : (y ^ 3) ^ m ≠ 0 := by positivity
    field_simp

/-- `Φ_y` has no constant term. -/
theorem chRc_aux_Phi_constantCoeff (y : ℝ) : PowerSeries.constantCoeff (chRc_aux_Phi y) = 0 :=
  Ising3D.blockEq_constantCoeff_bderSer _ _ _

/-- `ρ_y` has no constant term. -/
theorem chRc_aux_rho_constantCoeff (y : ℝ) : PowerSeries.constantCoeff (chRc_aux_rho y) = 0 := by
  simp [chRc_aux_rho, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- **The density equation** `ρ_y = a t exp Φ_y(ρ_y)` as formal power series in `t`. -/
theorem chRc_aux_density_eq {y : ℝ} (hy : 0 < y) :
    chRc_aux_rho y = PowerSeries.C (y ^ 3) * PowerSeries.X *
      (PowerSeries.exp ℝ).subst ((chRc_aux_Phi y).subst (chRc_aux_rho y)) := by
  have h3 := congrArg (PowerSeries.rescale (y ^ 3))
    (Ising3D.blockRed_blockTree_cubic (Ising3D.blockRed_beta (couplingOf y)))
  have h0 := Ising3D.blockEq_constantCoeff_rhoSer Ising3D.blockRed_cubicGraph 0
    (Ising3D.blockRed_beta (couplingOf y))
  rw [← chRc_aux_rho_eq_rescale hy, map_mul, PowerSeries.rescale_X,
    chRc_aux_rescale_subst (PowerSeries.constantCoeff_subst_eq_zero h0 _
      (Ising3D.blockEq_constantCoeff_bderSer _ _ _)), chRc_aux_rescale_subst h0,
    ← chRc_aux_rho_eq_rescale hy] at h3
  exact h3

end DensityEquation

/-! ## The transform `ρ_y = T - u 𝓑(ξ)` -/

section Transform

/-- Evaluation `ℚ[y] → ℝ` at `y`. -/
abbrev chRc_aux_ev (y : ℝ) : ℚ[X] →+* ℝ := (Polynomial.aeval y : ℚ[X] →ₐ[ℚ] ℝ).toRingHom

/-- `ξ = (1 - y) t/(1 + t)²`. -/
def chRc_aux_xi (y : ℝ) : ℝ⟦X⟧ :=
  PowerSeries.C (1 - y) * PowerSeries.X * ((1 + PowerSeries.X) ^ 2)⁻¹

/-- `𝓑` with the coefficients `b_n`. -/
def chRc_aux_calB (b : ℕ → ℝ) : ℝ⟦X⟧ := PowerSeries.mk fun n ↦ if n = 0 then 0 else b n

/-- `ξ` over `ℚ[y]`, evaluated at `y`. -/
theorem chRc_aux_map_xiQ (y : ℝ) :
    PowerSeries.map (chRc_aux_ev y) Ising3D.p2C_xiQ = chRc_aux_xi y := by
  have hc : PowerSeries.constantCoeff ((1 + PowerSeries.X : ℝ⟦X⟧) ^ 2) ≠ 0 := by simp
  have hs : Ising3D.p2C_sSer ℝ = PowerSeries.X * ((1 + PowerSeries.X) ^ 2)⁻¹ :=
    (PowerSeries.eq_mul_inv_iff_mul_eq hc).2 (Ising3D.p2C_sSer_rel ℝ)
  rw [Ising3D.p2C_xiQ, map_mul, PowerSeries.map_C, Ising3D.p2C_sSer_map, hs, chRc_aux_xi,
    mul_assoc]
  simp

/-- `ξ` has no constant term. -/
theorem chRc_aux_xi_constantCoeff (y : ℝ) : PowerSeries.constantCoeff (chRc_aux_xi y) = 0 := by
  simp [chRc_aux_xi]

/-- `t f_y'(t) = ρ_y(t)`. -/
theorem chRc_aux_X_mul_derivative_fser (y : ℝ) :
    PowerSeries.X * d⁄dX (PowerSeries.map (chRc_aux_ev y) Ising3D.p2C_fser) = chRc_aux_rho y := by
  ext n
  rw [chRc_aux_coeff_X_mul_derivative, PowerSeries.coeff_map, Ising3D.p2C_fser,
    PowerSeries.coeff_mk, chRc_aux_rho, PowerSeries.coeff_mk]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [ite_eq_right hn.ne', ite_eq_right hn.ne', ch_G_eq n hn]
    have : (n : ℝ) ≠ 0 := by positivity
    simp only [map_neg, map_smul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Rat.smul_def,
      ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]
    push_cast
    field_simp

/-- `t 𝓕_y'(t) = 𝓑_y(t)` with `𝓕_y` the evaluation of `𝓕`. -/
theorem chRc_aux_X_mul_derivative_Fser (y : ℝ) :
    PowerSeries.X * d⁄dX (PowerSeries.map (chRc_aux_ev y) Ising3D.p2C_Fser) =
      chRc_aux_calB fun n ↦ Bval n y := by
  ext n
  rw [chRc_aux_coeff_X_mul_derivative, PowerSeries.coeff_map, Ising3D.p2C_Fser,
    PowerSeries.coeff_mk, chRc_aux_calB, PowerSeries.coeff_mk]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [ite_eq_right hn.ne', ite_eq_right hn.ne', ch_Bval_eq n hn]
    have : (n : ℝ) ≠ 0 := by positivity
    simp only [map_smul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Rat.smul_def,
      ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]
    push_cast
    field_simp

/-- `t log(1 + t)' = t/(1 + t)`. -/
theorem chRc_aux_X_mul_derivative_log :
    PowerSeries.X * d⁄dX (PowerSeries.log ℝ) =
      PowerSeries.X * (1 + PowerSeries.X)⁻¹ := by
  have hc : PowerSeries.constantCoeff (1 + PowerSeries.X : ℝ⟦X⟧) ≠ 0 := by simp
  rw [(PowerSeries.eq_inv_iff_mul_eq_one hc).2 (PowerSeries.derivative_log_mul_one_add_X)]

/-- `t ξ'(t) = u ξ`. -/
theorem chRc_aux_X_mul_derivative_xi (y : ℝ) :
    PowerSeries.X * d⁄dX (chRc_aux_xi y) =
      (1 - PowerSeries.X) * (1 + PowerSeries.X)⁻¹ * chRc_aux_xi y := by
  have hc : PowerSeries.constantCoeff (1 + PowerSeries.X : ℝ⟦X⟧) ≠ 0 := by simp
  have hv : (1 + PowerSeries.X) * (1 + PowerSeries.X : ℝ⟦X⟧)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ hc
  rw [chRc_aux_xi, ← PowerSeries.inv_pow]
  simp only [Derivation.leibniz, Derivation.leibniz_pow, PowerSeries.derivative_inv',
    PowerSeries.derivative_C, PowerSeries.derivative_X, map_add, smul_eq_mul,
    Derivation.map_one_eq_zero, nsmul_eq_mul]
  linear_combination (-(PowerSeries.C (1 - y)) * PowerSeries.X * (1 + PowerSeries.X)⁻¹ ^ 2) * hv

/-- **The density in the magnetic coordinate** (derivative of eq:ftransform):
`ρ_y = t/(1 + t) - u 𝓑(ξ, y)`. -/
theorem chRc_aux_transform (y : ℝ) :
    chRc_aux_rho y = PowerSeries.X * (1 + PowerSeries.X)⁻¹ -
      (1 - PowerSeries.X) * (1 + PowerSeries.X)⁻¹ *
        (chRc_aux_calB fun n ↦ Bval n y).subst (chRc_aux_xi y) := by
  have hs : PowerSeries.HasSubst (chRc_aux_xi y) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (chRc_aux_xi_constantCoeff y)
  have hsQ : PowerSeries.HasSubst Ising3D.p2C_xiQ :=
    PowerSeries.HasSubst.of_constantCoeff_zero' Ising3D.p2C_xiQ_constantCoeff
  have hf := congrArg (PowerSeries.map (chRc_aux_ev y)) Ising3D.p2C_ftransform
  have h2 : MvPowerSeries.map (chRc_aux_ev y) Ising3D.p2C_xiQ = chRc_aux_xi y :=
    chRc_aux_map_xiQ y
  have hm : PowerSeries.map (chRc_aux_ev y) (Ising3D.p2C_Fser.subst Ising3D.p2C_xiQ) =
      (PowerSeries.map (chRc_aux_ev y) Ising3D.p2C_Fser).subst (chRc_aux_xi y) := by
    have h1 := PowerSeries.map_subst (h := chRc_aux_ev y) hsQ Ising3D.p2C_Fser
    rw [h2] at h1
    exact h1
  rw [map_sub, PowerSeries.map_log, hm] at hf
  rw [← chRc_aux_X_mul_derivative_fser, hf, map_sub, mul_sub, chRc_aux_X_mul_derivative_log,
    PowerSeries.derivative_subst hs, ← chRc_aux_X_mul_derivative_Fser, PowerSeries.subst_mul hs,
    PowerSeries.subst_X hs]
  linear_combination (-(d⁄dX (PowerSeries.map (chRc_aux_ev y) Ising3D.p2C_Fser)).subst
    (chRc_aux_xi y)) * chRc_aux_X_mul_derivative_xi y

end Transform

/-! ## Consequences of the density equation -/

section Recovery

/-- `T = t/(1 + t)`. -/
def chRc_aux_T : ℝ⟦X⟧ := PowerSeries.X * (1 + PowerSeries.X)⁻¹

/-- `u = (1 - t)/(1 + t)`. -/
def chRc_aux_u : ℝ⟦X⟧ := (1 - PowerSeries.X) * (1 + PowerSeries.X)⁻¹

/-- The series `Ψ = a exp Φ_y` of the density equation `ρ = t Ψ(ρ)`. -/
def chRc_aux_Psi (y : ℝ) : ℝ⟦X⟧ :=
  PowerSeries.C (y ^ 3) * (PowerSeries.exp ℝ).subst (chRc_aux_Phi y)

/-- `Ψ(0) = a ≠ 0`. -/
theorem chRc_aux_Psi_constantCoeff {y : ℝ} (hy : 0 < y) :
    PowerSeries.constantCoeff (chRc_aux_Psi y) ≠ 0 := by
  rw [chRc_aux_Psi, map_mul, PowerSeries.constantCoeff_C,
    chRc_aux_constantCoeff_subst (chRc_aux_Phi_constantCoeff y), PowerSeries.constantCoeff_exp]
  simp only [mul_one]
  positivity

/-- `Ψ(R) = a exp Φ_y(R)`. -/
theorem chRc_aux_Psi_subst (y : ℝ) {R : ℝ⟦X⟧} (hR : PowerSeries.constantCoeff R = 0) :
    (chRc_aux_Psi y).subst R =
      PowerSeries.C (y ^ 3) * (PowerSeries.exp ℝ).subst ((chRc_aux_Phi y).subst R) := by
  have hs : PowerSeries.HasSubst R := PowerSeries.HasSubst.of_constantCoeff_zero' hR
  rw [chRc_aux_Psi, PowerSeries.subst_mul hs, PowerSeries.subst_C,
    PowerSeries.subst_comp_subst_apply
      (PowerSeries.HasSubst.of_constantCoeff_zero' (chRc_aux_Phi_constantCoeff y)) hs]
  rfl

/-- The density equation in the form `ρ = t Ψ(ρ)`. -/
theorem chRc_aux_rho_fixed {y : ℝ} (hy : 0 < y) :
    chRc_aux_rho y = PowerSeries.X * (chRc_aux_Psi y).subst (chRc_aux_rho y) := by
  rw [chRc_aux_Psi_subst y (chRc_aux_rho_constantCoeff y)]
  nth_rewrite 1 [chRc_aux_density_eq hy]
  ring

/-- The functional equation (eq:arithmetic-functional) for coefficients `b`. -/
def chRc_aux_eqn (y : ℝ) (b : ℕ → ℝ) : Prop :=
  chRc_aux_u * (chRc_aux_calB b).subst (chRc_aux_xi y) =
    chRc_aux_T - PowerSeries.C (y ^ 3) * PowerSeries.X * (PowerSeries.exp ℝ).subst
      ((chRc_aux_Phi y).subst (chRc_aux_T - chRc_aux_u * (chRc_aux_calB b).subst (chRc_aux_xi y)))

/-- The coefficients `B_n(y)` satisfy (eq:arithmetic-functional). -/
theorem chRc_aux_eqn_Bval {y : ℝ} (hy : 0 < y) : chRc_aux_eqn y fun n ↦ Bval n y := by
  have hρ := chRc_aux_transform y
  rw [← chRc_aux_T, ← chRc_aux_u] at hρ
  rw [chRc_aux_eqn, ← hρ, ← chRc_aux_density_eq hy, hρ]
  ring

/-- `T - u 𝓑_b(ξ)` has no constant term. -/
theorem chRc_aux_R_constantCoeff (y : ℝ) (b : ℕ → ℝ) :
    PowerSeries.constantCoeff
      (chRc_aux_T - chRc_aux_u * (chRc_aux_calB b).subst (chRc_aux_xi y)) = 0 := by
  rw [map_sub, map_mul, chRc_aux_constantCoeff_subst (chRc_aux_xi_constantCoeff y),
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply (chRc_aux_calB b), chRc_aux_calB,
    PowerSeries.coeff_mk, ite_eq_left rfl, chRc_aux_T, map_mul, PowerSeries.constantCoeff_X]
  ring

/-- `ξ = t ⋅ (1 - y)/(1 + t)²`. -/
theorem chRc_aux_xi_eq (y : ℝ) :
    chRc_aux_xi y = PowerSeries.X * (PowerSeries.C (1 - y) * ((1 + PowerSeries.X) ^ 2)⁻¹) := by
  rw [chRc_aux_xi]
  ring

/-- The equation (eq:arithmetic-functional) determines the coefficients. -/
theorem chRc_aux_eqn_unique {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) (b : ℕ → ℝ)
    (hb : chRc_aux_eqn y b) (n : ℕ) (hn : 1 ≤ n) : b n = Bval n y := by
  have hR : chRc_aux_T - chRc_aux_u * (chRc_aux_calB b).subst (chRc_aux_xi y) =
      PowerSeries.X * (chRc_aux_Psi y).subst
        (chRc_aux_T - chRc_aux_u * (chRc_aux_calB b).subst (chRc_aux_xi y)) := by
    rw [chRc_aux_Psi_subst y (chRc_aux_R_constantCoeff y b)]
    rw [chRc_aux_eqn] at hb
    linear_combination -hb
  have hRρ := chRc_aux_fixed_unique (chRc_aux_Psi_constantCoeff hy0) hR (chRc_aux_rho_fixed hy0)
  have hρ := chRc_aux_transform y
  rw [← chRc_aux_T, ← chRc_aux_u, ← hRρ] at hρ
  have hu : chRc_aux_u ≠ 0 := by
    intro h
    have := congrArg PowerSeries.constantCoeff h
    simp [chRc_aux_u] at this
  have hB := mul_left_cancel₀ hu (sub_right_injective hρ)
  have hc : PowerSeries.constantCoeff
      (PowerSeries.C (1 - y) * ((1 + PowerSeries.X : ℝ⟦X⟧) ^ 2)⁻¹) ≠ 0 := by
    simp only [map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_inv, map_pow,
      map_add, map_one, PowerSeries.constantCoeff_X]
    norm_num
    linarith
  rw [chRc_aux_xi_eq] at hB
  have h := congrArg (PowerSeries.coeff n) (chRc_aux_subst_injective hc hB)
  rw [chRc_aux_calB, chRc_aux_calB, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    ite_eq_right (by omega : n ≠ 0), ite_eq_right (by omega : n ≠ 0)] at h
  exact h

/-- `exp(m Φ) = (exp Φ)^m`. -/
theorem chRc_aux_exp_subst_nsmul {g : ℝ⟦X⟧} (hg : PowerSeries.constantCoeff g = 0) (m : ℕ) :
    (PowerSeries.exp ℝ).subst ((m : ℝ) • g) = ((PowerSeries.exp ℝ).subst g) ^ m := by
  rw [PowerSeries.smul_eq_C_mul, Ising3D.p2C_subst_C_mul _ _ _ hg,
    ← PowerSeries.exp_pow_eq_rescale_exp,
    PowerSeries.subst_pow (PowerSeries.HasSubst.of_constantCoeff_zero' hg)]

/-- **Lagrange inversion of the density equation.** For `m ≥ 1`,
`-G_m(y) = (a^m/m) [r^{m-1}] e^{m Φ_y(r)}`. -/
theorem chRc_aux_neg_G_lagrange {y : ℝ} (hy : 0 < y) (m : ℕ) (hm : 1 ≤ m) :
    -(aeval y (G m) : ℝ) = (y ^ 3) ^ m / m *
      PowerSeries.coeff (m - 1) ((PowerSeries.exp ℝ).subst ((m : ℝ) • chRc_aux_Phi y)) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have h := chRc_aux_lagrange_inversion (chRc_aux_Psi_constantCoeff hy) (chRc_aux_rho_fixed hy) n
  rw [chRc_aux_rho, PowerSeries.coeff_mk, ite_eq_right (Nat.succ_ne_zero n), chRc_aux_Psi,
    mul_pow, ← map_pow, PowerSeries.coeff_C_mul,
    ← chRc_aux_exp_subst_nsmul (chRc_aux_Phi_constantCoeff y)] at h
  rw [Nat.add_sub_cancel, div_mul_eq_mul_div, ← h]
  push_cast
  field_simp

/-- **The moment transform at `y`**:
`(1 - y)^n B_n(y) = ½ binom(2n, n) + Σ binom(2n, n+m) G_m(y)`. -/
theorem chRc_aux_moment (y : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    (1 - y) ^ n * Bval n y = ((2 * n).choose n : ℝ) / 2 +
      ∑ m ∈ Finset.Icc 1 n, ((2 * n).choose (n + m) : ℝ) * (aeval y (G m) : ℝ) := by
  obtain ⟨P, hC, hB, -⟩ := divisibility_and_degree n hn
  have h := congrArg (aeval y) hC
  rw [Cpoly, map_mul, map_pow, map_sub, map_one, aeval_X, ← hB] at h
  rw [Bval, ← h, map_add, map_sum, aeval_C]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_smul, Rat.smul_def]
    push_cast
    rfl

/-- **Lagrange–Bürmann for the block series.** With `ρ_y = t φ_y`, for `j ≥ 1`,
`[r^j] Φ_y = (1/j) [t^{j-1}] φ_y' φ_y^{-(j+1)} = -(1/j) [t^j] φ_y^{-j}`. -/
theorem chRc_aux_polynomials_to_blocks {y : ℝ} (hy : 0 < y) (j : ℕ) (hj : 1 ≤ j) :
    let φ : ℝ⟦X⟧ := PowerSeries.mk fun n ↦ -(aeval y (G (n + 1)) : ℝ)
    PowerSeries.coeff j (chRc_aux_Phi y) =
        1 / j * PowerSeries.coeff (j - 1) (d⁄dX φ * φ⁻¹ ^ (j + 1)) ∧
      PowerSeries.coeff j (chRc_aux_Phi y) = -(1 / j) * PowerSeries.coeff j (φ⁻¹ ^ j) := by
  intro φ
  have hρ : chRc_aux_rho y = PowerSeries.X * φ := by
    ext n
    rcases n with _ | n
    · simp [chRc_aux_rho]
    · rw [PowerSeries.coeff_succ_X_mul, chRc_aux_rho, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
        ite_eq_right (Nat.succ_ne_zero n)]
  have hD := chRc_aux_density_eq hy
  rw [hρ] at hD
  have hX0 : PowerSeries.constantCoeff (PowerSeries.X * φ) = 0 := by
    rw [map_mul, PowerSeries.constantCoeff_X, zero_mul]
  set g : ℝ⟦X⟧ := (chRc_aux_Phi y).subst (PowerSeries.X * φ) with hg
  have hg0 : PowerSeries.constantCoeff g = 0 := by
    rw [hg, chRc_aux_constantCoeff_subst hX0, chRc_aux_Phi_constantCoeff]
  have hφ : φ = PowerSeries.C (y ^ 3) * (PowerSeries.exp ℝ).subst g :=
    mul_left_cancel₀ PowerSeries.X_ne_zero (hD.trans (by ring))
  have hφ0 : PowerSeries.constantCoeff φ ≠ 0 := by
    rw [hφ, map_mul, PowerSeries.constantCoeff_C, chRc_aux_constantCoeff_subst hg0,
      PowerSeries.constantCoeff_exp]
    simp only [mul_one]
    positivity
  have hd : d⁄dX g = d⁄dX φ * φ⁻¹ := by
    rw [PowerSeries.eq_mul_inv_iff_mul_eq hφ0]
    rw [hφ]
    rw [Derivation.leibniz, PowerSeries.derivative_C, smul_zero, add_zero, smul_eq_mul,
      PowerSeries.derivative_subst (PowerSeries.HasSubst.of_constantCoeff_zero' hg0),
      PowerSeries.derivative_exp]
    ring
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have h := chRc_aux_coeff_succ_of_subst hφ0 (chRc_aux_Phi y) k
  rw [← hg, hd, mul_assoc, ← pow_succ'] at h
  have h2 : ((k : ℝ) + 1) * PowerSeries.coeff (k + 1) (chRc_aux_Phi y) =
      -PowerSeries.coeff (k + 1) (φ⁻¹ ^ (k + 1)) :=
    h.trans (chRc_aux_coeff_deriv_mul_inv_pow φ k)
  have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
  rw [Nat.add_sub_cancel]
  push_cast
  constructor
  · rw [← h]
    field_simp
  · field_simp
    linear_combination h2

end Recovery

/-- **C49 (eq:arithmetic-functional, the density equation for `𝓑`).** Fix `0 < y < 1`, `a = y³`,
and read the series in `t` formally. With `u = (1 - t)/(1 + t)` and `ξ = (1 - y)t/(1 + t)²`,
`ρ_y(t) = t/(1 + t) - u 𝓑(ξ, y)` and
`u 𝓑(ξ, y) = t/(1 + t) - a t exp[Φ_y(t/(1 + t) - u 𝓑(ξ, y))]`. The equation determines every
`B_n(y)` recursively: any coefficients `b_n` (`n ≥ 1`) that satisfy it in place of `B_n(y)` are the
`B_n(y)`. -/
theorem arithmetic_functional (y : ℝ) (hy0 : 0 < y) (hy1 : y < 1) :
    let T : ℝ⟦X⟧ := PowerSeries.X * (1 + PowerSeries.X)⁻¹
    let u : ℝ⟦X⟧ := (1 - PowerSeries.X) * (1 + PowerSeries.X)⁻¹
    let ξ : ℝ⟦X⟧ := PowerSeries.C (1 - y) * PowerSeries.X * ((1 + PowerSeries.X) ^ 2)⁻¹
    let calBOf : (ℕ → ℝ) → ℝ⟦X⟧ := fun b ↦ PowerSeries.mk fun n ↦ if n = 0 then 0 else b n
    let eqn : (ℕ → ℝ) → Prop := fun b ↦
      u * (calBOf b).subst ξ = T - PowerSeries.C (y ^ 3) * PowerSeries.X *
        (PowerSeries.exp ℝ).subst
          ((blockSeries cubicLattice 0 (pairWeight (couplingOf y))).subst
            (T - u * (calBOf b).subst ξ))
    (PowerSeries.mk fun m ↦ if m = 0 then 0 else -(aeval y (G m) : ℝ)) =
        T - u * (calBOf fun n ↦ Bval n y).subst ξ ∧
      eqn (fun n ↦ Bval n y) ∧ ∀ b : ℕ → ℝ, eqn b → ∀ n : ℕ, 1 ≤ n → b n = Bval n y := by
  intro T u ξ calBOf eqn
  exact ⟨chRc_aux_transform y, chRc_aux_eqn_Bval hy0, chRc_aux_eqn_unique hy0 hy1⟩

set_option linter.unusedVariables false in
/-- **C50 (eq:blocks-to-polynomials, from the block sums to the polynomials).** Fix `0 < y < 1`,
`a = y³`. Lagrange inversion of (eq:density-functional) gives, for `m ≥ 1`,
`-G_m(y) = [t^m] ρ_y(t) = (a^m/m) [r^{m-1}] e^{m Φ_y(r)}`, and for `n ≥ 1`
`(1 - y)^n B_n(y) = ½ binom(2n, n) - Σ_{m=1}^n binom(2n, n+m) (a^m/m) [r^{m-1}] e^{m Φ_y(r)}`. -/
theorem blocks_to_polynomials (y : ℝ) (hy0 : 0 < y) (hy1 : y < 1) :
    (∀ m : ℕ, 1 ≤ m → -(aeval y (G m) : ℝ) = (y ^ 3) ^ m / m *
      PowerSeries.coeff (m - 1) ((PowerSeries.exp ℝ).subst
        ((m : ℝ) • blockSeries cubicLattice 0 (pairWeight (couplingOf y))))) ∧
    ∀ n : ℕ, 1 ≤ n → (1 - y) ^ n * Bval n y = ((2 * n).choose n : ℝ) / 2 -
      ∑ m ∈ Finset.Icc 1 n, ((2 * n).choose (n + m) : ℝ) * ((y ^ 3) ^ m / m *
        PowerSeries.coeff (m - 1) ((PowerSeries.exp ℝ).subst
          ((m : ℝ) • blockSeries cubicLattice 0 (pairWeight (couplingOf y))))) := by
  refine ⟨fun m hm ↦ chRc_aux_neg_G_lagrange hy0 m hm, fun n hn ↦ ?_⟩
  rw [chRc_aux_moment y n hn, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have h := chRc_aux_neg_G_lagrange hy0 m (Finset.mem_Icc.1 hm).1
  rw [chRc_aux_Phi] at h
  rw [← h]
  ring

set_option linter.unusedVariables false in
/-- **C51 (eq:polynomials-to-blocks, from the polynomials to the block sums).** Fix `0 < y < 1`
and write `ρ_y(t) = t φ_y(t)`, `φ_y(t) = -Σ_{m ≥ 1} G_m(y) t^{m-1}`. For `j ≥ 1`,
`[r^j] Φ_y(r) = (1/j) [t^{j-1}] φ_y'(t)/φ_y(t)^{j+1} = -(1/j) [t^j] (t/ρ_y(t))^j`. -/
theorem polynomials_to_blocks (y : ℝ) (hy0 : 0 < y) (hy1 : y < 1) (j : ℕ) (hj : 1 ≤ j) :
    let φ : ℝ⟦X⟧ := PowerSeries.mk fun n ↦ -(aeval y (G (n + 1)) : ℝ)
    PowerSeries.coeff j (blockSeries cubicLattice 0 (pairWeight (couplingOf y))) =
        1 / j * PowerSeries.coeff (j - 1) (PowerSeries.derivative (R := ℝ) φ * φ⁻¹ ^ (j + 1)) ∧
      PowerSeries.coeff j (blockSeries cubicLattice 0 (pairWeight (couplingOf y))) =
        -(1 / j) * PowerSeries.coeff j (φ⁻¹ ^ j) :=
  chRc_aux_polynomials_to_blocks hy0 j hj

end IsingGalois
