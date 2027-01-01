import Ising.PaperII.DifferentialAlgebra.Layers.Kernels
import Ising.PaperII.Moments.Thermodynamics.Definitions

set_option autoImplicit false

/-!
# Paper II, Appendix I: the integral kernel is differentially transcendental (cor:KDT)

Source: App. I l.513-529; `sections/06-magnetic-field.tex`, (eq:regularized-kernel).

The kernel is `𝒦(y, u) = (2u/(1-u²)) 𝓑((1-u²) ξ₀, y) = u Σ_{n ≥ 1} m_n(y) (1-u²)^{n-1}`,
`ξ₀ = (1-y)/4`, `m_n = 2 ξ₀^n B_n`. The paper considers its formal germ at `u = 1` with `y`
indeterminate. With `v = u - 1` as local variable this is the power series `p2Q_calK E y₀`
of `P2QDefs.lean`; `E(u) = E(v)` and `∂_u = ∂_v`, so a differential equation in `u` over
`E(u)` is one in `v` over `E(v)`.

* `p2Q_calK_rel`: `𝓑((1-u²)ξ₀, y₀) · 2u = (1-u²) · 𝒦(y₀, u)`, (eq:regularized-kernel) without
  denominators: the right-hand factor `1 - u² = -v(2+v)` vanishes at `v = 0`, and `𝒦` is
  nevertheless a power series in `v` ("the apparent pole cancels").
* `p2Q_kernel_branch` (audit I.54): the branch `u = √(1 - ξ/ξ₀)` with `u(0) = 1` and
  `𝓑(ξ, y₀) = ((1-u²)/(2u)) 𝒦(y₀, u)`.
* `p2Q_KDT` (audit I.53): cor:KDT.
* `p2Q_kernel_library`: at a real coupling the library's kernel `exAG_kernelB` is the sum
  `u Σ_j m_{j+1} (1-u²)^j` whose formal germ at `u = 1` is `p2Q_calK`.
-/

open PowerSeries
open scoped Polynomial

namespace Ising3D

noncomputable section

/-- The series `w = 1 - u² = -v(2+v)` in `v = u - 1`. -/
def p2Q_wSer (E : Type*) [CommRing E] : E⟦X⟧ :=
  -(X * (2 + X))

/-- `w = 1 - u²` for `u = 1 + v`. -/
theorem p2Q_wSer_eq (E : Type*) [CommRing E] : p2Q_wSer E = 1 - (1 + X) ^ 2 := by
  rw [p2Q_wSer]
  ring

/-- `w` has no constant term. -/
theorem p2Q_wSer_constantCoeff (E : Type*) [CommRing E] : constantCoeff (p2Q_wSer E) = 0 := by
  rw [p2Q_wSer, map_neg, map_mul, constantCoeff_X, zero_mul, neg_zero]

/-- `ξ₀ = (1 - y₀)/4`. -/
def p2Q_xi0 (E : Type*) [CommRing E] [Algebra ℚ E] (y₀ : E) : E :=
  algebraMap ℚ E (1 / 4) * (1 - y₀)

/-- **(eq:regularized-kernel), cleared.** In `E⟦v⟧`, `u = 1 + v`, `w = 1 - u²`:
`𝓑(ξ₀ w, y₀) · 2u = w · 𝒦(y₀, u)`. -/
theorem p2Q_calK_rel (E : Type*) [CommRing E] [Algebra ℚ E] (y₀ : E) :
    ((p2Q_calB E y₀).subst (PowerSeries.C (p2Q_xi0 E y₀) * p2Q_wSer E) : E⟦X⟧) *
        (2 * (1 + X)) = p2Q_wSer E * p2Q_calK E y₀ := by
  have hw : HasSubst (p2Q_wSer E) := HasSubst.of_constantCoeff_zero' (p2Q_wSer_constantCoeff E)
  have h1 : 2 * PowerSeries.rescale (p2Q_xi0 E y₀) (p2Q_calB E y₀) =
      X * PowerSeries.mk fun j ↦ p2Q_mom E y₀ (j + 1) := by
    ext n
    have h2 : (2 : E⟦X⟧) = PowerSeries.C 2 := by rw [map_ofNat]
    rw [h2, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, p2Q_calB, PowerSeries.coeff_mk]
    rcases n with _ | n
    · rw [PowerSeries.coeff_zero_X_mul, p2Q_B_zero, map_zero, mul_zero, mul_zero]
    · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, p2Q_mom, p2Q_xi0, mul_assoc]
  have h3 := congrArg (PowerSeries.substAlgHom hw) h1
  rw [map_mul, map_mul, map_ofNat, PowerSeries.substAlgHom_X, PowerSeries.coe_substAlgHom] at h3
  rw [p2C_subst_C_mul _ _ _ (p2Q_wSer_constantCoeff E), p2Q_calK]
  change _ = p2Q_wSer E * ((1 + X) * (PowerSeries.mk fun j ↦ p2Q_mom E y₀ (j + 1)).subst
    (p2Q_wSer E))
  linear_combination (1 + X) * h3

/-- The value at `u = 1` is the first moment: `𝒦(y₀, 1) = m_1(y₀)`. -/
theorem p2Q_calK_constantCoeff (E : Type*) [CommRing E] [Algebra ℚ E] (y₀ : E) :
    constantCoeff (p2Q_calK E y₀) = p2Q_mom E y₀ 1 := by
  rw [p2Q_calK, map_mul, map_add, map_one, constantCoeff_X, add_zero, one_mul,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have h := exAA_coeff_subst (p2Q_wSer E) (PowerSeries.mk fun j ↦ p2Q_mom E y₀ (j + 1))
    (p2Q_wSer_constantCoeff E) 0 0 le_rfl
  rw [Finset.sum_range_one, pow_zero, PowerSeries.coeff_mk, PowerSeries.coeff_zero_one,
    mul_one] at h
  exact h

/-- **The branch `u = √(1 - ξ/ξ₀)`** (audit I.54; App. I l.520-526). Let `E` be a field of
characteristic zero and `y₀ ≠ 1`, so that `ξ₀ = (1 - y₀)/4 ≠ 0`. There is exactly one power
series `ψ ∈ E⟦ξ⟧` without constant term such that `u = 1 + ψ` satisfies `u² = 1 - ξ/ξ₀`; it is
algebraic, hence differentially algebraic, and
`𝓑(ξ, y₀) · 2u = (1 - u²) · 𝒦(y₀, u)`, i.e. `𝓑 = ((1-u²)/(2u)) 𝒦(y₀, u)`. -/
theorem p2Q_kernel_branch {E : Type*} [Field E] [CharZero E] {y₀ : E} (hy : y₀ ≠ 1) :
    ∃ ψ : E⟦X⟧, (constantCoeff ψ = 0 ∧
        (1 + ψ) ^ 2 = 1 - PowerSeries.C (p2Q_xi0 E y₀)⁻¹ * X) ∧
      (∀ ψ' : E⟦X⟧, constantCoeff ψ' = 0 →
        (1 + ψ') ^ 2 = 1 - PowerSeries.C (p2Q_xi0 E y₀)⁻¹ * X → ψ' = ψ) ∧
      p2Q_DAlg ψ ∧ ψ ≠ 0 ∧
      p2Q_calB E y₀ * (2 * (1 + ψ)) =
        (1 - (1 + ψ) ^ 2) * ((p2Q_calK E y₀).subst ψ : E⟦X⟧) := by
  have hξ : p2Q_xi0 E y₀ ≠ 0 := by
    rw [p2Q_xi0]
    refine mul_ne_zero ?_ (sub_ne_zero.mpr hy.symm)
    rw [Ne, _root_.map_eq_zero]
    norm_num
  set c := p2Q_xi0 E y₀ with hc
  set P : E⟦X⟧ := PowerSeries.C c * p2Q_wSer E with hP
  have hP0 : constantCoeff P = 0 := by
    rw [hP, map_mul, p2Q_wSer_constantCoeff, mul_zero]
  have hP1 : PowerSeries.coeff 1 P = -(2 * c) := by
    have h1 : PowerSeries.coeff 1 (X * (2 + X) : E⟦X⟧) = 2 :=
      (PowerSeries.coeff_succ_X_mul 0 (2 + X : E⟦X⟧)).trans (by
        rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_add, map_ofNat,
          constantCoeff_X, add_zero])
    rw [hP, PowerSeries.coeff_C_mul, p2Q_wSer, map_neg, h1]
    ring
  have hPu : IsUnit (PowerSeries.coeff 1 P) := by
    rw [hP1]
    exact isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr (mul_ne_zero two_ne_zero hξ))
  set ψ := P.substInvOfIsUnit hPu with hψ
  have hψ0 : constantCoeff ψ = 0 := PowerSeries.constantCoeff_substInvOfIsUnit P hPu
  have hψs : HasSubst ψ := HasSubst.of_constantCoeff_zero' hψ0
  have hPψ : (P.subst ψ : E⟦X⟧) = X := PowerSeries.subst_substInvOfIsUnit_right P hP0 hPu
  have hwψ : ((p2Q_wSer E).subst ψ : E⟦X⟧) = 1 - (1 + ψ) ^ 2 := by
    rw [p2Q_wSer_eq, ← PowerSeries.coe_substAlgHom hψs, map_sub, map_pow, map_add, map_one,
      PowerSeries.substAlgHom_X]
  have hCψ : ∀ a : E, ((PowerSeries.C a : E⟦X⟧).subst ψ : E⟦X⟧) = PowerSeries.C a := by
    intro a
    rw [← PowerSeries.coe_substAlgHom hψs]
    exact (PowerSeries.substAlgHom hψs).commutes a
  have hrel : PowerSeries.C c * (1 - (1 + ψ) ^ 2) = X := by
    rw [← hwψ, ← hCψ c, ← PowerSeries.coe_substAlgHom hψs, ← map_mul,
      PowerSeries.coe_substAlgHom]
    exact hPψ
  have hcc : (PowerSeries.C c⁻¹ : E⟦X⟧) * PowerSeries.C c = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hξ, map_one]
  have hsq : (1 + ψ) ^ 2 = 1 - PowerSeries.C c⁻¹ * X := by
    linear_combination (-PowerSeries.C c⁻¹ : E⟦X⟧) * hrel + (1 - (1 + ψ) ^ 2) * hcc
  have hψne : ψ ≠ 0 := by
    intro h0
    rw [h0, add_zero, one_pow, sub_self, mul_zero] at hrel
    exact X_ne_zero hrel.symm
  refine ⟨ψ, ⟨hψ0, hsq⟩, fun ψ' hψ'0 hψ' ↦ ?_, ?_, hψne, ?_⟩
  · have h1 : (ψ' - ψ) * (2 + ψ' + ψ) = 0 := by linear_combination hψ' - hsq
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact sub_eq_zero.mp h2
    · exfalso
      have h3 := congrArg (constantCoeff (R := E)) h2
      rw [map_add, map_add, hψ0, hψ'0, map_ofNat, map_zero, add_zero, add_zero] at h3
      exact two_ne_zero h3
  · refine p2Q_DAlg_of_isAlgebraic ⟨(1 + Polynomial.X) ^ 2 -
      (1 - Polynomial.C (Polynomial.C c⁻¹ * Polynomial.X)), fun h0 ↦ ?_, ?_⟩
    · have h1 := congrArg (fun q : E[X][X] ↦ (q.eval 1).eval 0) h0
      norm_num at h1
    · simp only [map_sub, map_pow, map_add, map_one, Polynomial.aeval_C, Polynomial.aeval_X,
        spread_algebraMap_coe, Polynomial.coe_mul, Polynomial.coe_X, Polynomial.coe_C]
      rw [hsq, sub_self]
  · have h := congrArg (PowerSeries.substAlgHom hψs) (p2Q_calK_rel E y₀)
    rw [map_mul, map_mul, map_mul, map_add, map_one, map_ofNat, PowerSeries.substAlgHom_X,
      PowerSeries.coe_substAlgHom, hwψ] at h
    rw [← h]
    congr 1
    have h2 : (PowerSeries.subst ψ ((p2Q_calB E y₀).subst P : E⟦X⟧) : E⟦X⟧) =
        p2Q_calB E y₀ := by
      rw [PowerSeries.subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' hP0) hψs, hPψ]
      exact PowerSeries.X_subst _
    exact h2.symm

/-- **Transfer from `𝒦` to `𝓑`** (App. I l.526-527): if the germ of `𝒦(y₀, u)` at `u = 1` is
differentially algebraic in `u`, then `𝓑(ξ, y₀)` is differentially algebraic in `ξ`. -/
theorem p2Q_DAlg_calB_of_calK {E : Type*} [Field E] [CharZero E] {y₀ : E} (hy : y₀ ≠ 1)
    (h : p2Q_DAlg (p2Q_calK E y₀)) : p2Q_DAlg (p2Q_calB E y₀) := by
  obtain ⟨ψ, ⟨hψ0, -⟩, -, hψd, hψne, hrel⟩ := p2Q_kernel_branch hy
  have hu : p2Q_DAlg (1 + ψ) := p2Q_DAlg_add p2Q_DAlg_one hψd
  have h2 : p2Q_DAlg (2 * (1 + ψ)) := by
    have h3 : (2 : E⟦X⟧) = PowerSeries.C 2 := by rw [map_ofNat]
    rw [h3]
    exact p2Q_DAlg_mul (p2Q_DAlg_C 2) hu
  have hne : 2 * (1 + ψ) ≠ 0 := by
    intro h0
    have h3 := congrArg (constantCoeff (R := E)) h0
    rw [map_mul, map_add, map_one, hψ0, add_zero, mul_one, map_ofNat, map_zero] at h3
    exact two_ne_zero h3
  refine p2Q_DAlg_of_mul hne h2 ?_
  rw [mul_comm, hrel]
  exact p2Q_DAlg_mul (p2Q_DAlg_sub p2Q_DAlg_one (p2Q_DAlg_pow hu 2))
    (p2Q_DAlg_subst hψ0 hψne hψd h)

/-- The kernel at a transcendental point of a field: the germ of `𝒦(y₀, u)` at `u = 1`
satisfies no algebraic differential equation in `u`, in the cleared and in the field form. -/
theorem p2Q_calK_transcendental {E : Type*} [Field E] [Algebra ℚ E] {y₀ : E}
    (hy : Transcendental ℚ y₀) :
    ¬ p2Q_DAlg (p2Q_calK E y₀) ∧ ¬ p2Q_DAlgField (p2Q_calK E y₀) := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ E).injective
  have hne : y₀ ≠ 1 := by
    intro h1
    rw [h1] at hy
    exact hy isAlgebraic_one
  have hA : ¬ p2Q_DAlg (p2Q_calK E y₀) := by
    intro h
    obtain rfl : ‹Algebra ℚ E› = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
    exact (p2Q_kernels_transcendental hy).2 (p2Q_DAlg_calB_of_calK hne h)
  exact ⟨hA, fun h ↦ hA ((p2Q_DAlgField_iff _).mp h)⟩

/-- **cor:KDT** (audit I.53; App. I l.513-519). Take the formal germ at `u = 1`, keeping `y`
indeterminate: constants `E₀ = k((y))` (`k = ℂ` in the paper), local variable `v = u - 1`.

1. `𝓑(0, y) = 0`, and the apparent pole of (eq:regularized-kernel) cancels: there is exactly
   one power series `K` in `v` with `𝓑((1-u²)ξ₀, y) · 2u = (1-u²) · K`, namely
   `p2Q_calK E₀ y`;
2. `𝒦(y, u)` is differentially transcendental in `u` over `E₀(u)`. -/
theorem p2Q_KDT (k : Type*) [Field k] [CharZero k] :
    (constantCoeff (p2Q_calB (LaurentSeries k) (p2Q_yL k)) = 0 ∧
      ∀ K : (LaurentSeries k)⟦X⟧,
        ((p2Q_calB (LaurentSeries k) (p2Q_yL k)).subst
            (PowerSeries.C (p2Q_xi0 (LaurentSeries k) (p2Q_yL k)) *
              p2Q_wSer (LaurentSeries k)) : (LaurentSeries k)⟦X⟧) * (2 * (1 + X)) =
          p2Q_wSer (LaurentSeries k) * K ↔ K = p2Q_calK (LaurentSeries k) (p2Q_yL k)) ∧
      ¬ p2Q_DAlgField (p2Q_calK (LaurentSeries k) (p2Q_yL k)) := by
  have h2 : (2 : LaurentSeries k) ≠ 0 := by
    have : CharZero (LaurentSeries k) :=
      charZero_of_injective_algebraMap (algebraMap ℚ (LaurentSeries k)).injective
    exact two_ne_zero
  refine ⟨⟨(p2Q_kernels_constantCoeff _ _).1, fun K ↦ ⟨fun h ↦ ?_, ?_⟩⟩,
    (p2Q_calK_transcendental (p2Q_transcendental_yL k)).2⟩
  · rw [p2Q_calK_rel] at h
    refine (mul_left_cancel₀ ?_ h).symm
    rw [p2Q_wSer, neg_ne_zero]
    refine mul_ne_zero X_ne_zero fun h0 ↦ ?_
    have h3 := congrArg (constantCoeff (R := LaurentSeries k)) h0
    rw [map_add, map_ofNat, constantCoeff_X, add_zero, map_zero] at h3
    exact h2 h3
  · rintro rfl
    exact p2Q_calK_rel _ _

/-- **The kernel in the library.** At a real coupling `K` (`y = e^{-4K}`) and `u² ≠ 1` the
library's kernel `exAG_kernelB K u = (2u/(1-u²)) 𝓑((1-u²)ξ₀, y)` of (eq:regularized-kernel) is
`u Σ_{j ≥ 0} m_{j+1}(y) (1-u²)^j`, with the moments `m_n = p2Q_mom ℝ y n` from which the
formal germ `p2Q_calK ℝ y` is built by the substitution `1 - u² = -v(2+v)`. (The sums are the
library's real `tsum`; they converge for `0 < u < 1`.) -/
theorem p2Q_kernel_library (K u : ℝ) (hu : u ^ 2 ≠ 1) :
    exAG_kernelB K u =
      u * ∑' j : ℕ, p2Q_mom ℝ (exAE_y K) (j + 1) * (1 - u ^ 2) ^ j := by
  have hw : 1 - u ^ 2 ≠ 0 := fun h ↦ hu (by linarith)
  rw [exAG_kernelB, exAG_AisoB, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [p2Q_mom, exAE_d]
  have h1 : (algebraMap ℚ ℝ) (1 / 4) = 1 / 4 := by norm_num
  rw [h1, mul_pow, pow_succ (1 - u ^ 2)]
  field_simp

end

end Ising3D
