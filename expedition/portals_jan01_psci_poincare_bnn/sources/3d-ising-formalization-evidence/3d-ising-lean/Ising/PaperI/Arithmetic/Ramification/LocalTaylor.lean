import Ising.PaperI.Arithmetic.Ramification.Definitions
import Ising.PaperI.Arithmetic.Ramification.LocalTaylorBase

/-!
# Stage L3a of `lem:local`: Hasse derivatives extended to a finite separable extension

`D_x^{[j]}` on a finite separable extension `E` of `𝕃 = 𝔽₂((1/x))` (l.1902 "the Hasse
derivative extended to the extension", l.3216) is encoded by a Taylor homomorphism
`τ : E →+* E⟦Z⟧` (`combRD_IsTaylor`: `τ h ≡ h mod Z`, `τ x = x + Z`). This file shows the
encoding is faithful.

Locked statements:
* `combRD_taylor_exists`: a Taylor homomorphism exists;
* `combRD_taylor_unique`: it is unique;
* `combRD_taylor_base`: on `𝕃` itself its coefficients are the termwise Hasse derivatives
  `combRD_hasseW` (so on `E` they extend the Hasse derivatives of the base);
* `combRD_taylor_coeff_w`: `x^j D_x^{[j]} w = w` for `w = 1/x` (characteristic two);
* `combRD_coeff_sq`: in characteristic two, `[Z^j] F² = [j even] ([Z^{j/2}] F)²`.

Proofs. Existence: on `𝕃`, `τ_𝕃 f := Σ_j combRD_hasseW j f Z^j` is a ring homomorphism
(`combRD_locTaylor_base` in `CombRDLocTaylorBase.lean`: Leibniz rule from the Chu-Vandermonde
identity for `Ring.choose`); for `E`, take a primitive element `θ` with separable minimal
polynomial `Q`; `Q^{τ_𝕃}` has the simple root `θ` modulo `Z`, so Hensel's lemma in the
`Z`-adically complete ring `E⟦Z⟧` (`IsAdicComplete.henselianRing`) gives a root `Y ≡ θ`;
`PowerBasis.lift` gives `τ`, and `τ ≡ id mod Z` by `PowerBasis.algHom_ext`.
Uniqueness: on `𝕃`, by strong induction on `j` through the `p`-basis `𝕃 = 𝕃² + 𝕃² w`
(`combRD_locTaylor_sq_decomp`): for `g = a² + b² w`, `τ_j(g)` is determined by `τ_i` for
`i < j` (`combRD_coeff_sq`) and by `τ(w) = τ(x)⁻¹` (`combRD_locTaylor_ext_base`); on `E`, every
`h` is a simple root of its separable minimal polynomial, and two roots of `Q^{τ_𝕃}` in `E⟦Z⟧`
congruent modulo `Z` to a simple root coincide (`combRD_locTaylor_root_unique`).
`coeff_w`: `(x + Z) τ(w) = 1` gives `x τ_{j+1}(w) = τ_j(w)` in characteristic two.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open PowerSeries

local notation "𝕃" => LaurentSeries (ZMod 2)

/-- **In characteristic two, `[Z^j] F² = [j even] ([Z^{j/2}] F)²`.** -/
theorem combRD_coeff_sq {R : Type*} [CommRing R] [CharP R 2] (F : PowerSeries R) (j : ℕ) :
    coeff j (F ^ 2) = if Even j then coeff (j / 2) F ^ 2 else 0 := by
  have h := artTower_coeff_pow_two_pow F 1 j
  rw [pow_one] at h
  rw [h]
  exact if_congr even_iff_two_dvd.symm rfl rfl

/-- **Uniqueness on the base field**: two ring homomorphisms `φ, φ' : 𝕃 →+* E⟦Z⟧` lifting
`algebraMap 𝕃 E` modulo `Z` and agreeing at `x` are equal (induction on the coefficient index
through the `p`-basis `𝕃 = 𝕃² + 𝕃² w` and `[Z^j] F² = [j even] ([Z^{j/2}] F)²`). -/
theorem combRD_locTaylor_ext_base {E : Type*} [Field E] [Algebra 𝕃 E]
    (φ φ' : 𝕃 →+* PowerSeries E) (h0 : ∀ f, constantCoeff (φ f) = algebraMap 𝕃 E f)
    (h0' : ∀ f, constantCoeff (φ' f) = algebraMap 𝕃 E f) (hx : φ combRD_xw = φ' combRD_xw) :
    φ = φ' := by
  have : CharP 𝕃 2 := modTwo_laurent_charP
  have : CharP E 2 := charP_of_injective_algebraMap (algebraMap 𝕃 E).injective 2
  have hxw := combRD_locTaylor_xw_mul_ww
  have hw : φ combRD_ww = φ' combRD_ww := by
    calc φ combRD_ww = φ combRD_ww * (φ' combRD_xw * φ' combRD_ww) := by
          rw [← map_mul, hxw, map_one, mul_one]
      _ = (φ combRD_xw * φ combRD_ww) * φ' combRD_ww := by rw [hx]; ring
      _ = φ' combRD_ww := by rw [← map_mul, hxw, map_one, one_mul]
  have key : ∀ j f, coeff j (φ f) = coeff j (φ' f) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro f
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, h0, h0']
      have hsq : ∀ c i, i ≤ j → coeff i (φ c ^ 2) = coeff i (φ' c ^ 2) := by
        intro c i hi
        rw [combRD_coeff_sq, combRD_coeff_sq, ih (i / 2) (by omega)]
      obtain ⟨a, b, rfl⟩ := combRD_locTaylor_sq_decomp f
      simp only [map_add, map_mul, map_pow]
      rw [hsq a j le_rfl, coeff_mul, coeff_mul, hw]
      refine congrArg _ (Finset.sum_congr rfl fun pq hpq ↦ ?_)
      rw [hsq b pq.1 (Finset.HasAntidiagonal.antidiagonal.fst_le hpq)]
  ext f j
  exact key j f

/-- **Uniqueness of simple roots in `K⟦Z⟧`**: two roots `Y, Y'` of a polynomial `Q` over `K⟦Z⟧`
with the same constant coefficient are equal when `Q'(Y)` has a nonzero constant coefficient. -/
theorem combRD_locTaylor_root_unique {K : Type*} [Field K] (Q : Polynomial (PowerSeries K))
    {Y Y' : PowerSeries K} (hY : Q.eval Y = 0) (hY' : Q.eval Y' = 0)
    (h0 : constantCoeff Y = constantCoeff Y')
    (hd : constantCoeff (Q.derivative.eval Y) ≠ 0) : Y = Y' := by
  obtain ⟨k, hk⟩ := Q.binomExpansion Y (Y' - Y)
  rw [add_sub_cancel, hY', hY, zero_add] at hk
  have hprod : (Y' - Y) * (Q.derivative.eval Y + k * (Y' - Y)) = 0 := by
    linear_combination -hk
  rcases mul_eq_zero.mp hprod with h | h
  · exact (sub_eq_zero.mp h).symm
  · refine absurd ?_ hd
    have h1 := congrArg constantCoeff h
    rwa [map_add, map_mul, map_sub, h0, sub_self, mul_zero, add_zero, map_zero] at h1

variable (E : Type*) [Field E] [Algebra 𝕃 E] [FiniteDimensional 𝕃 E] [Algebra.IsSeparable 𝕃 E]

/-- **Existence** of the extended Hasse derivatives (l.3216): a Taylor homomorphism for `x`
exists on `E`. -/
theorem combRD_taylor_exists : ∃ τ : E →+* PowerSeries E, combRD_IsTaylor E τ := by
  set σ : 𝕃 →+* PowerSeries E :=
    (PowerSeries.map (algebraMap 𝕃 E)).comp combRD_locTaylor_base with hσ
  have hσ0 : (constantCoeff (R := E)).comp σ = algebraMap 𝕃 E := by
    ext f
    rw [RingHom.comp_apply, hσ, RingHom.comp_apply, ← coeff_zero_eq_constantCoeff_apply,
      coeff_map, coeff_zero_eq_constantCoeff_apply, combRD_locTaylor_base_constantCoeff]
  let pb := Field.powerBasisOfFiniteOfSeparable 𝕃 E
  have hmon : (minpoly 𝕃 pb.gen).Monic := minpoly.monic (IsIntegral.of_finite 𝕃 pb.gen)
  have hsep : (minpoly 𝕃 pb.gen).Separable := Algebra.IsSeparable.isSeparable 𝕃 pb.gen
  have hev : ∀ (Y : PowerSeries E) (P : Polynomial 𝕃),
      constantCoeff ((P.map σ).eval Y) = Polynomial.aeval (constantCoeff Y) P := by
    intro Y P
    rw [Polynomial.eval_map, Polynomial.hom_eval₂, hσ0, Polynomial.aeval_def]
  obtain ⟨Y, hY, hYθ⟩ := HenselianRing.is_henselian (I := Ideal.span {(X : PowerSeries E)})
    ((minpoly 𝕃 pb.gen).map σ) (hmon.map σ) (C pb.gen)
    (by rw [Ideal.mem_span_singleton, X_dvd_iff, hev, constantCoeff_C, minpoly.aeval])
    (by
      refine IsUnit.map _ ?_
      rw [isUnit_iff_constantCoeff, Polynomial.derivative_map, hev, constantCoeff_C]
      exact (hsep.aeval_derivative_ne_zero (minpoly.aeval 𝕃 pb.gen)).isUnit)
  have hY0 : constantCoeff Y = pb.gen := by
    rw [Ideal.mem_span_singleton, X_dvd_iff, map_sub, constantCoeff_C, sub_eq_zero] at hYθ
    exact hYθ
  obtain ⟨τ, hτθ, hτc⟩ : ∃ τ : E →+* PowerSeries E,
      τ pb.gen = Y ∧ ∀ c : 𝕃, τ (algebraMap 𝕃 E c) = σ c := by
    let _ : Algebra 𝕃 (PowerSeries E) := σ.toAlgebra
    have hYP : Polynomial.aeval Y (minpoly 𝕃 pb.gen) = 0 := by
      rw [Polynomial.aeval_def, RingHom.algebraMap_toAlgebra, ← Polynomial.eval_map]
      exact hY
    exact ⟨(pb.lift Y hYP).toRingHom, pb.lift_gen Y hYP, fun c ↦ (pb.lift Y hYP).commutes c⟩
  refine ⟨τ, fun h ↦ ?_, ?_⟩
  · let ψ : E →ₐ[𝕃] E :=
      { (constantCoeff (R := E)).comp τ with
        commutes' := fun c ↦ by
          change constantCoeff (τ (algebraMap 𝕃 E c)) = algebraMap 𝕃 E c
          rw [hτc]
          exact RingHom.congr_fun hσ0 c }
    have hψ : ψ = AlgHom.id 𝕃 E := pb.algHom_ext (by
      change constantCoeff (τ pb.gen) = pb.gen
      rw [hτθ, hY0])
    exact AlgHom.congr_fun hψ h
  · rw [hτc, hσ, RingHom.comp_apply, combRD_locTaylor_base_xw, map_add, map_C, map_X]

set_option linter.unusedSectionVars false in
/-- **Uniqueness** of the extended Hasse derivatives. -/
theorem combRD_taylor_unique (τ τ' : E →+* PowerSeries E) (hτ : combRD_IsTaylor E τ)
    (hτ' : combRD_IsTaylor E τ') : τ = τ' := by
  have hbase : τ.comp (algebraMap 𝕃 E) = τ'.comp (algebraMap 𝕃 E) :=
    combRD_locTaylor_ext_base _ _ (fun f ↦ hτ.1 _) (fun f ↦ hτ'.1 _) (by
      rw [RingHom.comp_apply, RingHom.comp_apply, hτ.2, hτ'.2])
  have hc : ∀ σ : E →+* PowerSeries E, combRD_IsTaylor E σ →
      (constantCoeff (R := E)).comp (σ.comp (algebraMap 𝕃 E)) = algebraMap 𝕃 E := by
    intro σ hσ
    ext f
    exact hσ.1 _
  have hroot : ∀ (σ : E →+* PowerSeries E) (h : E),
      ((minpoly 𝕃 h).map (σ.comp (algebraMap 𝕃 E))).eval (σ h) = 0 := by
    intro σ h
    rw [Polynomial.eval_map, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, minpoly.aeval,
      map_zero]
  ext1 h
  refine combRD_locTaylor_root_unique _ (hroot τ h) ?_ (by rw [hτ.1, hτ'.1]) ?_
  · rw [hbase]
    exact hroot τ' h
  · rw [Polynomial.derivative_map, Polynomial.eval_map, Polynomial.hom_eval₂, hc τ hτ, hτ.1,
      ← Polynomial.aeval_def]
    exact (Algebra.IsSeparable.isSeparable 𝕃 h).aeval_derivative_ne_zero (minpoly.aeval 𝕃 h)

/-- **On the base field** the Taylor homomorphism is the termwise Hasse derivative:
`[Z^j] τ f = D_x^{[j]} f`. -/
theorem combRD_taylor_base (τ : 𝕃 →+* PowerSeries 𝕃) (hτ : combRD_IsTaylor 𝕃 τ) (j : ℕ)
    (f : 𝕃) : coeff j (τ f) = combRD_hasseW j f := by
  have hT : combRD_IsTaylor 𝕃 combRD_locTaylor_base := ⟨combRD_locTaylor_base_constantCoeff, by
    rw [Algebra.algebraMap_self, RingHom.id_apply]
    exact combRD_locTaylor_base_xw⟩
  rw [combRD_taylor_unique 𝕃 τ combRD_locTaylor_base hτ hT, combRD_locTaylor_base_coeff]

set_option linter.unusedSectionVars false in
/-- `x^j D_x^{[j]} w = w` for `w = 1/x` (in characteristic two, `D_x^{[j]} x⁻¹ = x^{-j-1}`). -/
theorem combRD_taylor_coeff_w (τ : E →+* PowerSeries E) (hτ : combRD_IsTaylor E τ) (j : ℕ) :
    algebraMap 𝕃 E combRD_xw ^ j * coeff j (τ (algebraMap 𝕃 E combRD_ww)) =
      algebraMap 𝕃 E combRD_ww := by
  have : CharP 𝕃 2 := modTwo_laurent_charP
  have : CharP E 2 := charP_of_injective_algebraMap (algebraMap 𝕃 E).injective 2
  have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
  have hxw : algebraMap 𝕃 E combRD_xw * algebraMap 𝕃 E combRD_ww = 1 := by
    rw [← map_mul, combRD_locTaylor_xw_mul_ww, map_one]
  have hprod : (C (algebraMap 𝕃 E combRD_xw) + X) * τ (algebraMap 𝕃 E combRD_ww) = 1 := by
    rw [← hτ.2, ← map_mul, hxw, map_one]
  induction j with
  | zero =>
    have h0 := congrArg constantCoeff hprod
    rw [map_mul, map_add, constantCoeff_C, constantCoeff_X, add_zero, map_one] at h0
    rw [pow_zero, one_mul, coeff_zero_eq_constantCoeff_apply]
    linear_combination algebraMap 𝕃 E combRD_ww * h0 -
      constantCoeff (τ (algebraMap 𝕃 E combRD_ww)) * hxw
  | succ j ih =>
    have h1 := congrArg (coeff (j + 1)) hprod
    rw [add_mul, map_add, coeff_C_mul, coeff_succ_X_mul, coeff_one,
      ite_eq_right (Nat.succ_ne_zero j)] at h1
    calc algebraMap 𝕃 E combRD_xw ^ (j + 1) * coeff (j + 1) (τ (algebraMap 𝕃 E combRD_ww))
        = algebraMap 𝕃 E combRD_xw ^ j *
            (algebraMap 𝕃 E combRD_xw * coeff (j + 1) (τ (algebraMap 𝕃 E combRD_ww))) := by
          ring
      _ = algebraMap 𝕃 E combRD_xw ^ j * coeff j (τ (algebraMap 𝕃 E combRD_ww)) := by
          congr 1
          linear_combination h1 - coeff j (τ (algebraMap 𝕃 E combRD_ww)) * h2
      _ = algebraMap 𝕃 E combRD_ww := ih

end

end Ising3D
