import Ising.PaperII.MagneticField.Transforms.BridgeDefs
import Ising.PaperII.Moments.Transforms.Dvd
import Ising.PaperII.Moments.Transforms.Euler

/-!
# Stage ExAI (second part): the substitution `y = ((1 - v)/(1 + v))²`

`cubic_ising_onsager.tex`, tex l.809-822. Basic properties of the series
`y(v) = ((1 - v)/(1 + v))²` (`exAI_yser`) and of the substitutions `exAI_yv`, `exAI_yvQ`:

* `exAI_yser_mul`, `exAI_one_sub_yser`: `y(v) (1 + v)² = (1 - v)²` and
  `(1 - y(v)) (1 + v)² = 4v` ("`1 - y(v) = 4v/(1 + v)²` has a simple zero at `v = 0`");
* `exAI_yv_map`, `exAI_yvQ_map`: the substitution commutes with changes of coefficients;
* `exAI_yser_subst_cat`, `exAI_yv_subst_cat`: in the variable `d = (1 - y)/4 = v/(1 + v)²`,
  whose inverse `v(d) = d (1 + v)²` is the Catalan series, `y(v(d)) = 1 - 4d` and
  `p(y(v(d))) = p(1 - 4d)` (the form used by the finite transforms of stage ExAJ);
* `exAI_dvd_of_yv_order`: **the polynomial argument of tex l.822.** If an integer polynomial
  `p(y)` vanishes to order at least `n` in `v` after the substitution `y = y(v)`, then
  `(1 - y)^n` divides `p` in `ℤ[y]` (over `ℚ[y]` because `1 - y(v)` has a simple zero, and then
  over `ℤ[y]` by monic division).
-/

open Polynomial
open scoped PowerSeries

set_option autoImplicit false

namespace Ising3D

noncomputable section

/-- `(1 + v)²` is invertible in `R⟦v⟧`. -/
theorem exAI_yv_sq_mul_inv (R : Type*) [CommRing R] :
    (1 + PowerSeries.X : R⟦X⟧) ^ 2 * PowerSeries.invOfUnit ((1 + PowerSeries.X) ^ 2) 1 = 1 :=
  PowerSeries.mul_invOfUnit _ _ (by simp)

/-- `y(v) (1 + v)² = (1 - v)²`. -/
theorem exAI_yser_mul (R : Type*) [CommRing R] :
    exAI_yser R * (1 + PowerSeries.X) ^ 2 = (1 - PowerSeries.X) ^ 2 := by
  rw [exAI_yser]
  linear_combination (1 - PowerSeries.X : R⟦X⟧) ^ 2 * exAI_yv_sq_mul_inv R

/-- `(1 - y(v)) (1 + v)² = 4v`: the series `1 - y(v) = 4v/(1 + v)²` has a simple zero at
`v = 0` (tex l.822). -/
theorem exAI_one_sub_yser (R : Type*) [CommRing R] :
    (1 - exAI_yser R) * (1 + PowerSeries.X) ^ 2 = 4 * PowerSeries.X := by
  linear_combination -(exAI_yser_mul R)

/-- A series `Y` with `Y (1 + v)² = (1 - v)²` is `y(v)`. -/
theorem exAI_yser_unique (R : Type*) [CommRing R] (Y : R⟦X⟧)
    (h : Y * (1 + PowerSeries.X) ^ 2 = (1 - PowerSeries.X) ^ 2) : Y = exAI_yser R := by
  have h2 := exAI_yser_mul R
  linear_combination (PowerSeries.invOfUnit ((1 + PowerSeries.X : R⟦X⟧) ^ 2) 1) * (h - h2) -
    (Y - exAI_yser R) * exAI_yv_sq_mul_inv R

/-- `y(v)` is the square of `(1 - v)/(1 + v)`. -/
theorem exAI_yser_eq_sq (R : Type*) [CommRing R] :
    exAI_yser R =
      ((1 - PowerSeries.X) * PowerSeries.invOfUnit (1 + PowerSeries.X : R⟦X⟧) 1) ^ 2 := by
  have h1 : (1 + PowerSeries.X : R⟦X⟧) * PowerSeries.invOfUnit (1 + PowerSeries.X) 1 = 1 :=
    PowerSeries.mul_invOfUnit _ _ (by simp)
  refine (exAI_yser_unique R _ ?_).symm
  linear_combination ((1 - PowerSeries.X : R⟦X⟧) ^ 2 *
    ((1 + PowerSeries.X) * PowerSeries.invOfUnit (1 + PowerSeries.X : R⟦X⟧) 1 + 1)) * h1

/-- The constant term of `y(v)` is `1`. -/
theorem exAI_yser_constantCoeff (R : Type*) [CommRing R] :
    PowerSeries.constantCoeff (exAI_yser R) = 1 := by
  have h := congrArg PowerSeries.constantCoeff (exAI_yser_mul R)
  simpa using h

/-- The substitution sends the variable `y` to `y(v)`. -/
theorem exAI_yv_X (R : Type*) [CommRing R] : exAI_yv R X = exAI_yser R := by
  rw [exAI_yv, coe_eval₂RingHom, eval₂_X]

/-- The substitution sends `1 - y` to `1 - y(v)`. -/
theorem exAI_yv_one_sub_X (R : Type*) [CommRing R] :
    exAI_yv R (1 - X) = 1 - exAI_yser R := by
  rw [map_sub, map_one, exAI_yv_X]

/-- A change of coefficients sends `y(v)` to `y(v)`. -/
theorem exAI_yser_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (exAI_yser R).map f = exAI_yser S := by
  refine exAI_yser_unique S _ ?_
  have h := congrArg (PowerSeries.map f) (exAI_yser_mul R)
  simpa using h

/-- The substitution `y ↦ y(v)` over `R` is the substitution over `ℤ` followed by the change of
coefficients `ℤ → R`. -/
theorem exAI_yv_map (R : Type*) [CommRing R] (p : ℤ[X]) :
    (exAI_yv ℤ p).map (Int.castRingHom R) = exAI_yv R p := by
  have h : (PowerSeries.map (Int.castRingHom R)).comp (exAI_yv ℤ) = exAI_yv R := by
    refine Polynomial.ringHom_ext (fun a ↦ ?_) ?_
    · simp [exAI_yv]
    · rw [RingHom.comp_apply, exAI_yv_X, exAI_yv_X, exAI_yser_map]
  exact congrArg (fun g : ℤ[X] →+* R⟦X⟧ ↦ g p) h

/-- The substitution on rational polynomials restricts to the substitution on integer
polynomials. -/
theorem exAI_yvQ_map (p : ℤ[X]) : exAI_yvQ (p.map (Int.castRingHom ℚ)) = exAI_yv ℚ p := by
  have h : exAI_yvQ.comp (mapRingHom (Int.castRingHom ℚ)) = exAI_yv ℚ := by
    refine Polynomial.ringHom_ext (fun a ↦ ?_) ?_
    · simp [exAI_yv, exAI_yvQ]
    · simp [exAI_yv, exAI_yvQ]
  exact congrArg (fun g : ℤ[X] →+* ℚ⟦X⟧ ↦ g p) h

/-- The substitution on rational polynomials sends `y` to `y(v)`. -/
theorem exAI_yvQ_X : exAI_yvQ X = exAI_yser ℚ := by
  rw [exAI_yvQ, coe_eval₂RingHom, eval₂_X]

/-- The constant term of `p(y(v))` is `p(1)`. -/
theorem exAI_yvQ_constantCoeff (p : ℚ[X]) :
    PowerSeries.constantCoeff (exAI_yvQ p) = p.eval 1 := by
  rw [exAI_yvQ, coe_eval₂RingHom, hom_eval₂, exAI_yser_constantCoeff]
  have h : (PowerSeries.constantCoeff (R := ℚ)).comp PowerSeries.C = RingHom.id ℚ := by
    ext a
    simp
  rw [h]
  rfl

/-- Over `ℚ`: if `p(y(v))` is divisible by `v^n`, then `p` is divisible by `(1 - y)^n`, because
`1 - y(v) = 4v/(1 + v)²` has a simple zero at `v = 0`. -/
theorem exAI_yvQ_dvd (n : ℕ) : ∀ p : ℚ[X],
    (PowerSeries.X : ℚ⟦X⟧) ^ n ∣ exAI_yvQ p → (1 - X : ℚ[X]) ^ n ∣ p := by
  induction n with
  | zero => intro p _; simp
  | succ n ih =>
    intro p hp
    have h0 : p.eval 1 = 0 := by
      rw [← exAI_yvQ_constantCoeff, ← PowerSeries.X_dvd_iff]
      exact (dvd_pow_self _ (Nat.succ_ne_zero n)).trans hp
    have hroot : (X - 1) * (p /ₘ (X - C 1)) = p := by
      have h := mul_divByMonic_eq_iff_isRoot.2 h0
      rwa [C_1] at h
    set p1 := p /ₘ (X - C 1) with hp1
    have hy : exAI_yvQ p * (1 + PowerSeries.X) ^ 2 = PowerSeries.X * (-4 * exAI_yvQ p1) := by
      rw [← hroot, map_mul, map_sub, exAI_yvQ_X, map_one]
      linear_combination (-exAI_yvQ p1) * exAI_one_sub_yser ℚ
    have h1 : (PowerSeries.X : ℚ⟦X⟧) ^ (n + 1) ∣ PowerSeries.X * (-4 * exAI_yvQ p1) := by
      rw [← hy]
      exact Dvd.dvd.mul_right hp _
    rw [pow_succ', mul_dvd_mul_iff_left PowerSeries.X_ne_zero] at h1
    have h2 : (PowerSeries.X : ℚ⟦X⟧) ^ n ∣ exAI_yvQ p1 := by
      obtain ⟨c, hc⟩ := h1
      refine ⟨PowerSeries.C (-(1 / 4) : ℚ) * c, ?_⟩
      have h4 : (PowerSeries.C (-(1 / 4) : ℚ) : ℚ⟦X⟧) * -4 = 1 := by
        rw [← map_ofNat (PowerSeries.C (R := ℚ)) 4, ← map_neg, ← map_mul]
        norm_num
      linear_combination (PowerSeries.C (-(1 / 4) : ℚ) : ℚ⟦X⟧) * hc - exAI_yvQ p1 * h4
    obtain ⟨r, hr⟩ := ih p1 h2
    refine ⟨-r, ?_⟩
    rw [← hroot, hr]
    ring

/-- **The polynomial argument of tex l.822.** Let `p ∈ ℤ[y]` be such that `p(y(v))`,
`y(v) = ((1 - v)/(1 + v))²`, vanishes to order at least `n` at `v = 0`. Then `(1 - y)^n`
divides `p` in `ℤ[y]`: over `ℚ[y]` because `1 - y(v) = 4v/(1 + v)²` has a simple zero at
`v = 0`, hence over `ℤ[y]` by monic polynomial division. -/
theorem exAI_dvd_of_yv_order (n : ℕ) (p : ℤ[X])
    (h : ∀ m < n, PowerSeries.coeff m (exAI_yv ℚ p) = 0) : (1 - X : ℤ[X]) ^ n ∣ p := by
  refine exAA_one_sub_dvd_of_map_dvd n p (exAI_yvQ_dvd n _ ?_)
  rw [exAI_yvQ_map, PowerSeries.X_pow_dvd_iff]
  exact h

/-! ### The variable `d = v/(1 + v)²` -/

/-- **`y(v(d)) = 1 - 4d`.** Substituting the Catalan series `v(d) = d (1 + v(d))²`
(`exAA_catR`) for `v` in `y(v) = ((1 - v)/(1 + v))²` gives `1 - 4d`, because
`(1 - v)² = (1 - 4d)(1 + v)²`: the thermal variable `d = (1 - y)/4` of (ons:temperature) is
`v/(1 + v)²`. -/
theorem exAI_yser_subst_cat (R : Type*) [CommRing R] :
    (exAI_yser R).subst (exAA_catR R) = 1 - 4 * PowerSeries.X := by
  have hs := exAA_catR_hasSubst R
  have h := congrArg (PowerSeries.substAlgHom hs) (exAI_yser_mul R)
  rw [map_mul, map_pow, map_pow, map_add, map_sub, map_one, PowerSeries.substAlgHom_X hs,
    PowerSeries.coe_substAlgHom hs, exAA_catR_sq] at h
  have hinv : (1 + exAA_catR R) ^ 2 * PowerSeries.invOfUnit ((1 + exAA_catR R) ^ 2) 1 = 1 :=
    PowerSeries.mul_invOfUnit _ _ (by simp [exAA_catR_constantCoeff])
  linear_combination (PowerSeries.invOfUnit ((1 + exAA_catR R) ^ 2) 1) * h -
    ((exAI_yser R).subst (exAA_catR R) - (1 - 4 * PowerSeries.X)) * hinv

/-- **`p(y(v(d))) = p(1 - 4d)`** for every integer polynomial `p(y)`: the substitution
`y ↦ y(v)` followed by the substitution of the Catalan series `v = v(d)` is the composition with
`1 - 4d`, as a power series in `d` over `R`. -/
theorem exAI_yv_subst_cat (R : Type*) [CommRing R] (p : ℤ[X]) :
    (exAI_yv R p).subst (exAA_catR R) =
      PowerSeries.map (Int.castRingHom R) ((p.comp (1 - 4 * X) : ℤ[X]) : ℤ⟦X⟧) := by
  have hs := exAA_catR_hasSubst R
  have h : ((PowerSeries.substAlgHom hs : R⟦X⟧ →ₐ[R] R⟦X⟧) : R⟦X⟧ →+* R⟦X⟧).comp (exAI_yv R) =
      ((PowerSeries.map (Int.castRingHom R)).comp
        (Polynomial.coeToPowerSeries.ringHom (R := ℤ))).comp (compRingHom (1 - 4 * X)) := by
    refine Polynomial.ringHom_ext (fun a ↦ ?_) ?_
    · simp [exAI_yv]
    · simp only [RingHom.comp_apply, exAI_yv_X, RingHom.coe_coe, PowerSeries.coe_substAlgHom hs,
        exAI_yser_subst_cat, coe_compRingHom_apply, X_comp,
        Polynomial.coeToPowerSeries.ringHom_apply]
      have h4 : PowerSeries.map (Int.castRingHom R) (((4 : ℤ[X]) : ℤ⟦X⟧)) = 4 := by
        rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_ofNat, map_ofNat]
      simp [h4]
  have h2 := congrArg (fun g : ℤ[X] →+* R⟦X⟧ ↦ g p) h
  simpa [PowerSeries.coe_substAlgHom hs] using h2

end

end Ising3D
