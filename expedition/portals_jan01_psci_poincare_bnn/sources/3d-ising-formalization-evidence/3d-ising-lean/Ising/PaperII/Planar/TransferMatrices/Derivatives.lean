import Ising.Shared.Analysis.PowerSeries.RegAt

/-!
# The derivation `∂_x` of the rational function field `K(x)`

Generic part of stage AX (Theorem `sec:thm:non-D-finite` of `manuscript/cubic_ising_ams.tex`,
l.5089-5209), where `∂_x` acts on rational functions in `x`. Mathlib has no derivative on
`RatFunc`, so it is built here from the quotient rule:

* `cubAX_abs_quot p q = (p' q - p q') / q²` for polynomials `p, q`;
* `cubAX_abs_dfun f = cubAX_abs_quot (num f) (denom f)`;
* `cubAX_abs_dfun_div`: the quotient rule holds for every representation `f = p / q`;
* `cubAX_abs_ratDeriv K : Derivation K (RatFunc K) (RatFunc K)`, with
  `cubAX_abs_ratDeriv_algebraMap` (it extends `Polynomial.derivative`);
* `cubAX_abs_ratDeriv_mem_regAt`: over `ℚ`, `∂_x` preserves the functions regular at a point
  `ω ∈ ℂ` (library `regAt`), and so do its iterates.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open scoped Polynomial

variable {K : Type*} [Field K]

/-- The quotient-rule expression `(p' q - p q') / q²` in `K(x)`, for polynomials `p, q`. -/
def cubAX_abs_quot (p q : K[X]) : RatFunc K :=
  algebraMap K[X] (RatFunc K) (Polynomial.derivative p * q - p * Polynomial.derivative q) /
    algebraMap K[X] (RatFunc K) (q ^ 2)

/-- The derivative `∂_x f` of a rational function, by the quotient rule applied to its reduced
representation `num f / denom f`. -/
def cubAX_abs_dfun (f : RatFunc K) : RatFunc K :=
  cubAX_abs_quot f.num f.denom

/-- The quotient-rule expression does not depend on the representation: if `p / q = p₂ / q₂`
(cross-multiplied: `p q₂ = p₂ q`) with `q, q₂ ≠ 0`, the two expressions agree. -/
theorem cubAX_abs_quot_eq {p q p₂ q₂ : K[X]} (hq : q ≠ 0) (hq₂ : q₂ ≠ 0)
    (h : p * q₂ = p₂ * q) : cubAX_abs_quot p q = cubAX_abs_quot p₂ q₂ := by
  have hd := congrArg Polynomial.derivative h
  simp only [Polynomial.derivative_mul] at hd
  have key : (Polynomial.derivative p * q - p * Polynomial.derivative q) * q₂ ^ 2 =
      (Polynomial.derivative p₂ * q₂ - p₂ * Polynomial.derivative q₂) * q ^ 2 := by
    linear_combination (q * q₂) * hd -
      (q₂ * Polynomial.derivative q + q * Polynomial.derivative q₂) * h
  have hinj := RatFunc.algebraMap_injective K
  have h1 : algebraMap K[X] (RatFunc K) (q ^ 2) ≠ 0 := by
    rw [Ne, ← map_zero (algebraMap K[X] (RatFunc K))]
    exact fun h0 ↦ pow_ne_zero 2 hq (hinj h0)
  have h2 : algebraMap K[X] (RatFunc K) (q₂ ^ 2) ≠ 0 := by
    rw [Ne, ← map_zero (algebraMap K[X] (RatFunc K))]
    exact fun h0 ↦ pow_ne_zero 2 hq₂ (hinj h0)
  unfold cubAX_abs_quot
  rw [div_eq_div_iff h1 h2, ← map_mul, ← map_mul, key]

/-- The quotient rule: `∂_x (p / q) = (p' q - p q') / q²` for every representation with
`q ≠ 0`. -/
theorem cubAX_abs_dfun_div (p q : K[X]) (hq : q ≠ 0) :
    cubAX_abs_dfun (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) =
      cubAX_abs_quot p q := by
  unfold cubAX_abs_dfun
  refine cubAX_abs_quot_eq (RatFunc.denom_ne_zero _) hq ?_
  exact (RatFunc.num_mul_eq_mul_denom_iff hq).mpr rfl

/-- The image of a nonzero polynomial in `K(x)` is nonzero. -/
theorem cubAX_abs_algebraMap_ne_zero {q : K[X]} (hq : q ≠ 0) :
    algebraMap K[X] (RatFunc K) q ≠ 0 := by
  rw [Ne, ← map_zero (algebraMap K[X] (RatFunc K))]
  exact fun h0 ↦ hq (RatFunc.algebraMap_injective K h0)

/-- The quotient-rule expression is additive: `(a/b + c/e)' = (a/b)' + (c/e)'`. -/
theorem cubAX_abs_quot_add {a b c e : K[X]} (hb : b ≠ 0) (he : e ≠ 0) :
    cubAX_abs_quot (a * e + c * b) (b * e) = cubAX_abs_quot a b + cubAX_abs_quot c e := by
  have hb' := cubAX_abs_algebraMap_ne_zero hb
  have he' := cubAX_abs_algebraMap_ne_zero he
  unfold cubAX_abs_quot
  simp only [Polynomial.derivative_mul, map_add, map_mul, map_sub, map_pow]
  field_simp
  ring

/-- The quotient-rule expression satisfies the Leibniz rule. -/
theorem cubAX_abs_quot_mul {a b c e : K[X]} (hb : b ≠ 0) (he : e ≠ 0) :
    cubAX_abs_quot (a * c) (b * e) =
      algebraMap K[X] (RatFunc K) a / algebraMap K[X] (RatFunc K) b * cubAX_abs_quot c e +
        algebraMap K[X] (RatFunc K) c / algebraMap K[X] (RatFunc K) e * cubAX_abs_quot a b := by
  have hb' := cubAX_abs_algebraMap_ne_zero hb
  have he' := cubAX_abs_algebraMap_ne_zero he
  unfold cubAX_abs_quot
  simp only [Polynomial.derivative_mul, map_add, map_mul, map_sub, map_pow]
  field_simp
  ring

/-- `∂_x` is additive. -/
theorem cubAX_abs_dfun_add (f g : RatFunc K) :
    cubAX_abs_dfun (f + g) = cubAX_abs_dfun f + cubAX_abs_dfun g := by
  have hb : f.denom ≠ 0 := RatFunc.denom_ne_zero f
  have he : g.denom ≠ 0 := RatFunc.denom_ne_zero g
  have hfg : f + g = algebraMap K[X] (RatFunc K) (f.num * g.denom + g.num * f.denom) /
      algebraMap K[X] (RatFunc K) (f.denom * g.denom) := by
    conv_lhs => rw [← RatFunc.num_div_denom f, ← RatFunc.num_div_denom g]
    rw [div_add_div _ _ (cubAX_abs_algebraMap_ne_zero hb) (cubAX_abs_algebraMap_ne_zero he)]
    simp only [map_add, map_mul]
    ring
  rw [hfg, cubAX_abs_dfun_div _ _ (mul_ne_zero hb he), cubAX_abs_quot_add hb he]
  rfl

/-- `∂_x` satisfies the Leibniz rule. -/
theorem cubAX_abs_dfun_mul (f g : RatFunc K) :
    cubAX_abs_dfun (f * g) = f * cubAX_abs_dfun g + g * cubAX_abs_dfun f := by
  have hb : f.denom ≠ 0 := RatFunc.denom_ne_zero f
  have he : g.denom ≠ 0 := RatFunc.denom_ne_zero g
  have hfg : f * g = algebraMap K[X] (RatFunc K) (f.num * g.num) /
      algebraMap K[X] (RatFunc K) (f.denom * g.denom) := by
    conv_lhs => rw [← RatFunc.num_div_denom f, ← RatFunc.num_div_denom g]
    rw [div_mul_div_comm, map_mul, map_mul]
  rw [hfg, cubAX_abs_dfun_div _ _ (mul_ne_zero hb he), cubAX_abs_quot_mul hb he,
    RatFunc.num_div_denom, RatFunc.num_div_denom]
  rfl

/-- `∂_x` extends the derivative of polynomials. -/
theorem cubAX_abs_dfun_algebraMap (p : K[X]) :
    cubAX_abs_dfun (algebraMap K[X] (RatFunc K) p) =
      algebraMap K[X] (RatFunc K) (Polynomial.derivative p) := by
  have h1 : algebraMap K[X] (RatFunc K) p =
      algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) 1 := by
    rw [map_one, div_one]
  rw [h1, cubAX_abs_dfun_div _ _ one_ne_zero]
  unfold cubAX_abs_quot
  simp

/-- `∂_x` is `K`-linear. -/
def cubAX_abs_dlin (K : Type*) [Field K] : RatFunc K →ₗ[K] RatFunc K where
  toFun := cubAX_abs_dfun
  map_add' := cubAX_abs_dfun_add
  map_smul' c f := by
    rw [Algebra.smul_def, Algebra.smul_def, RingHom.id_apply, cubAX_abs_dfun_mul]
    have hc : algebraMap K (RatFunc K) c = algebraMap K[X] (RatFunc K) (Polynomial.C c) :=
      (RatFunc.algebraMap_C c).symm
    rw [hc, cubAX_abs_dfun_algebraMap, Polynomial.derivative_C, map_zero, mul_zero, add_zero]

/-- The derivation `∂_x` of the rational function field `K(x)` (the quotient rule). -/
def cubAX_abs_ratDeriv (K : Type*) [Field K] : Derivation K (RatFunc K) (RatFunc K) :=
  Derivation.mk' (cubAX_abs_dlin K) fun f g ↦ by
    change cubAX_abs_dfun (f * g) = f * cubAX_abs_dfun g + g * cubAX_abs_dfun f
    exact cubAX_abs_dfun_mul f g

/-- `∂_x` agrees with the quotient-rule function `cubAX_abs_dfun`. -/
theorem cubAX_abs_ratDeriv_apply (f : RatFunc K) :
    cubAX_abs_ratDeriv K f = cubAX_abs_dfun f := rfl

/-- `∂_x` extends the derivative of polynomials: `∂_x p = p'`. -/
theorem cubAX_abs_ratDeriv_algebraMap (p : K[X]) :
    cubAX_abs_ratDeriv K (algebraMap K[X] (RatFunc K) p) =
      algebraMap K[X] (RatFunc K) (Polynomial.derivative p) :=
  cubAX_abs_dfun_algebraMap p

/-- The Leibniz rule for `∂_x`, stated for the underlying function (this form avoids the two
`ℚ`-algebra structures on `ℚ(x)` that the generic `Derivation` lemmas would have to unify). -/
theorem cubAX_abs_ratDeriv_mul (f g : RatFunc K) :
    cubAX_abs_ratDeriv K (f * g) = f * cubAX_abs_ratDeriv K g + g * cubAX_abs_ratDeriv K f :=
  cubAX_abs_dfun_mul f g

/-- `∂_x` is additive (function form). -/
theorem cubAX_abs_ratDeriv_add (f g : RatFunc K) :
    cubAX_abs_ratDeriv K (f + g) = cubAX_abs_ratDeriv K f + cubAX_abs_ratDeriv K g :=
  cubAX_abs_dfun_add f g

/-- The power rule `∂_x (f^{n+1}) = (n + 1) f^n ∂_x f`. -/
theorem cubAX_abs_ratDeriv_pow_succ (f : RatFunc K) (n : ℕ) :
    cubAX_abs_ratDeriv K (f ^ (n + 1)) =
      ((n + 1 : ℕ) : RatFunc K) * f ^ n * cubAX_abs_ratDeriv K f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, cubAX_abs_ratDeriv_mul, ih]
    push_cast
    ring

/-- `∂_x x = 1`. -/
theorem cubAX_abs_ratDeriv_X : cubAX_abs_ratDeriv K (RatFunc.X : RatFunc K) = 1 := by
  rw [← RatFunc.algebraMap_X, cubAX_abs_ratDeriv_algebraMap, Polynomial.derivative_X, map_one]

/-- The quotient rule for `∂_x`, for any representation `p / q` with `q ≠ 0`. -/
theorem cubAX_abs_ratDeriv_div (p q : K[X]) (hq : q ≠ 0) :
    cubAX_abs_ratDeriv K (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) =
      algebraMap K[X] (RatFunc K) (Polynomial.derivative p * q - p * Polynomial.derivative q) /
        algebraMap K[X] (RatFunc K) (q ^ 2) :=
  cubAX_abs_dfun_div p q hq

/-- Over `ℚ`, `∂_x` maps rational functions regular at `ω ∈ ℂ` to rational functions regular
at `ω`. -/
theorem cubAX_abs_ratDeriv_mem_regAt {ω : ℂ} {f : RatFunc ℚ} (hf : f ∈ regAt ω) :
    cubAX_abs_ratDeriv ℚ f ∈ regAt ω := by
  rw [cubAX_abs_ratDeriv_apply]
  unfold cubAX_abs_dfun cubAX_abs_quot
  refine div_mem_regAt _ _ ?_
  rw [map_pow]
  exact pow_ne_zero 2 (mem_regAt_iff.mp hf)

/-- Over `ℚ`, every iterate `∂_x^ℓ` preserves regularity at `ω ∈ ℂ`. -/
theorem cubAX_abs_ratDeriv_iterate_mem_regAt {ω : ℂ} {f : RatFunc ℚ} (hf : f ∈ regAt ω)
    (ℓ : ℕ) : (⇑(cubAX_abs_ratDeriv ℚ))^[ℓ] f ∈ regAt ω := by
  induction ℓ with
  | zero => exact hf
  | succ ℓ ih =>
    rw [Function.iterate_succ_apply']
    exact cubAX_abs_ratDeriv_mem_regAt ih

end

end Ising3D
