import Ising.PaperII.DifferentialAlgebra.Closure.Additive
import Ising.PaperII.Arithmetic.CyclotomicNorms.Fixed
import Ising.PaperII.Arithmetic.FoldedAlgebra.Series

set_option autoImplicit false

/-!
# Paper II, Appendix I: the logarithm at finite volume (stage P2R)

Source: `appendices/I-differential-transcendence.tex`, l.200-257 (audit entries I.25-I.30).

Fix a periodic cube of side `L`, `V = L³`, and let `E = ℚ(y)`. The paper works over `E` and notes
that "the residue argument remains valid after extending the constants"; here everything is
stated over an arbitrary extension field `E' ⊇ E` of constants for `∂_ξ` (the paper's case is
`E' = E`, see `p2R_FVser_self`). The series `𝓕_V` is `p2C_FV L ∈ E⟦ξ⟧` of stage P2C, the norm
polynomial `N = Nm(1 - ξ α) ∈ E[ξ]` is `p2C_normPoly L`, and the ambient field is `E'((ξ))`.

* `p2R_FV_rational` (I.25): `Q_V/(1+t)^V ∈ E(ξ)`, and `∂_ξ 𝓕_V = 𝓑_V/ξ` is the rational function
  `p2R_BVrat L E' = -(2V)⁻¹ N'/N`.
* `p2R_FV_system` (I.26): the matrix `Y = [[1, 𝓕_V], [0, 1]]` and (eq:logarithm-pv).
* `p2R_norm_expansion`, `p2R_norm_nonconstant` (I.27).
* `p2R_BV_residue`, `p2R_rational_deriv_residue`, `p2R_BV_no_primitive` (I.28).
* `p2R_FV_transcendental` (I.29).
* `p2R_FV_isPicardVessiot`, `p2R_FV_dGal`, `p2R_FV_integration_constant` (I.30).
-/

open scoped Polynomial PowerSeries

namespace Ising3D

noncomputable section

universe u

attribute [-instance] HahnSeries.powerSeriesAlgebra

/-! ## The objects over an extension of the constants -/

/-- The norm polynomial `N(ξ) = Nm(1 - ξ α)` with coefficients in an extension `E'` of `ℚ(y)`. -/
def p2R_NV (L : ℕ) [NeZero L] (E' : Type u) [Field E'] [Algebra (RatFunc ℚ) E'] : E'[X] :=
  (p2C_normPoly L).map (algebraMap (RatFunc ℚ) E')

/-- The series `𝓕_V(ξ, y)` with coefficients in an extension `E'` of `ℚ(y)`. -/
def p2R_FVser (L : ℕ) [NeZero L] (E' : Type u) [Field E'] [Algebra (RatFunc ℚ) E'] : E'⟦X⟧ :=
  PowerSeries.map (algebraMap (RatFunc ℚ) E') (p2C_FV L)

/-- The series `𝓑_V(ξ, y)` with coefficients in an extension `E'` of `ℚ(y)`. -/
def p2R_BVser (L : ℕ) [NeZero L] (E' : Type u) [Field E'] [Algebra (RatFunc ℚ) E'] : E'⟦X⟧ :=
  PowerSeries.map (algebraMap (RatFunc ℚ) E') (p2C_BVser L)

/-- The rational function `𝓑_V/ξ = -(2V)⁻¹ N'(ξ)/N(ξ)`. -/
def p2R_BVrat (L : ℕ) [NeZero L] (E' : Type u) [Field E'] [Algebra (RatFunc ℚ) E'] : RatFunc E' :=
  RatFunc.C (-(2 * (L : E') ^ 3)⁻¹) *
    (algebraMap E'[X] (RatFunc E') (Polynomial.derivative (p2R_NV L E')) /
      algebraMap E'[X] (RatFunc E') (p2R_NV L E'))

/-- For `E' = E = ℚ(y)` these are the series of stage P2C. -/
theorem p2R_FVser_self (L : ℕ) [NeZero L] :
    p2R_FVser L (RatFunc ℚ) = p2C_FV L ∧ p2R_BVser L (RatFunc ℚ) = p2C_BVser L ∧
      p2R_NV L (RatFunc ℚ) = p2C_normPoly L := by
  refine ⟨?_, ?_, ?_⟩
  · ext n
    rw [p2R_FVser, PowerSeries.coeff_map]
    rfl
  · ext n
    rw [p2R_BVser, PowerSeries.coeff_map]
    rfl
  · rw [p2R_NV, Algebra.algebraMap_self, Polynomial.map_id]

variable (L : ℕ) [NeZero L] (E' : Type u) [Field E'] [Algebra (RatFunc ℚ) E']

/-- Extensions of `ℚ(y)` have characteristic zero. -/
theorem p2R_charZero : CharZero E' :=
  charZero_of_injective_algebraMap (algebraMap (RatFunc ℚ) E').injective

/-- `2V ≠ 0` in `E'`. -/
theorem p2R_twoV_ne_zero : (2 * (L : E') ^ 3) ≠ 0 := by
  have := p2R_charZero E'
  exact mul_ne_zero two_ne_zero (pow_ne_zero 3 (Nat.cast_ne_zero.mpr (NeZero.ne L)))

/-- The norm polynomial has constant term one. -/
theorem p2R_NV_coeff_zero : (p2R_NV L E').coeff 0 = 1 := by
  rw [p2R_NV, Polynomial.coeff_map, p2C_normPoly_coeff_zero, map_one]

/-- The norm polynomial is not zero. -/
theorem p2R_NV_ne_zero : p2R_NV L E' ≠ 0 := fun h ↦ by
  have h1 := p2R_NV_coeff_zero L E'
  rw [h, Polynomial.coeff_zero] at h1
  exact zero_ne_one h1

/-- `2V ∂_ξ 𝓕_V · N = -N'` as power series. -/
theorem p2R_FVser_deriv :
    PowerSeries.derivative (p2R_FVser L E') * (p2R_NV L E' : E'⟦X⟧) =
      PowerSeries.C (-(2 * (L : E') ^ 3)⁻¹) *
        ((Polynomial.derivative (p2R_NV L E') : E'[X]) : E'⟦X⟧) := by
  have hder : ∀ G : (RatFunc ℚ)⟦X⟧, PowerSeries.derivative
      (PowerSeries.map (algebraMap (RatFunc ℚ) E') G) =
        PowerSeries.map (algebraMap (RatFunc ℚ) E') (PowerSeries.derivative G) := by
    intro G
    ext n
    simp [PowerSeries.coeff_derivative]
  have hN : (p2R_NV L E' : E'⟦X⟧) = PowerSeries.map (algebraMap (RatFunc ℚ) E')
      ((p2C_normPoly L : (RatFunc ℚ)[X]) : (RatFunc ℚ)⟦X⟧) := by
    rw [p2R_NV, Polynomial.polynomial_map_coe]
  have h0 := p2C_logOf_deriv (p2C_normPoly_constantCoeff L)
  have h1 : PowerSeries.derivative (p2C_FV L) * ((p2C_normPoly L : (RatFunc ℚ)[X]) :
      (RatFunc ℚ)⟦X⟧) = PowerSeries.C (-(2 * (L : RatFunc ℚ) ^ 3)⁻¹) *
        PowerSeries.derivative ((p2C_normPoly L : (RatFunc ℚ)[X]) : (RatFunc ℚ)⟦X⟧) := by
    rw [p2C_FV, p2C_norm_series, ← h0, map_neg, Derivation.map_smul, PowerSeries.smul_eq_C_mul,
      map_neg]
    ring
  have h2 := congrArg (PowerSeries.map (algebraMap (RatFunc ℚ) E')) h1
  rw [map_mul, map_mul, ← hder, ← hder, ← hN, PowerSeries.map_C] at h2
  rw [p2R_FVser, h2, PowerSeries.derivative_coe]
  congr 2
  rw [map_neg, map_inv₀, map_mul, map_pow, map_ofNat, map_natCast]

omit [Algebra (RatFunc ℚ) E'] in
/-- Polynomials in `ξ`, expanded at `0`. -/
theorem p2R_expandAt_zero [CharZero E'] (p : E'[X]) :
    p2R_expandAt (0 : E') (algebraMap E'[X] (RatFunc E') p) = p2R_ser (p : E'⟦X⟧) := by
  rw [p2R_expandAt_algebraMap, p2R_aeval_x_ofPS, map_zero, zero_add, p2C_aeval_X_series]
  rfl

/-- **Audit I.25** (l.212-215). The ratio `Q_V(t, y)/(1 + t)^V` lies in `E(ξ)`; the derivative
`∂_ξ 𝓕_V = 𝓑_V/ξ` is rational in `ξ`: in `E'((ξ))` it is the expansion of the rational function
`-(2V)⁻¹ N'/N`. -/
theorem p2R_FV_rational [CharZero E'] :
    p2B_RV L ∈ p2B_xiField p2B_yc ∧
      (p2R_laurent E' 0).d (p2R_ser (p2R_FVser L E')) = p2R_expandAt 0 (p2R_BVrat L E') ∧
      (p2R_laurent E' 0).x * p2R_expandAt 0 (p2R_BVrat L E') = p2R_ser (p2R_BVser L E') := by
  have h1 : (p2R_laurent E' 0).d (p2R_ser (p2R_FVser L E')) = p2R_expandAt 0 (p2R_BVrat L E') := by
    have h2 := congrArg (p2R_ser (E := E')) (p2R_FVser_deriv L E')
    have hmul : ∀ f g : E'⟦X⟧, p2R_ser (f * g) = p2R_ser f * p2R_ser g := fun f g ↦
      map_mul (p2R_laurentExpansion E').map f g
    have hN0 : p2R_ser (p2R_NV L E' : E'⟦X⟧) ≠ 0 := by
      rw [← p2R_expandAt_zero]
      refine (map_ne_zero _).mpr fun h0 ↦ p2R_NV_ne_zero L E' ?_
      exact IsFractionRing.injective E'[X] (RatFunc E') (by rw [h0, map_zero])
    rw [hmul, hmul] at h2
    have h3 : (p2R_laurent E' 0).d (p2R_ser (p2R_FVser L E')) =
        p2R_ser (PowerSeries.derivative (p2R_FVser L E')) :=
      ((p2R_laurentExpansion E').map_d _).symm
    rw [h3, p2R_BVrat, map_mul, map_div₀, p2R_expandAt_zero, p2R_expandAt_zero, ← mul_div_assoc,
      eq_div_iff hN0, h2, ← RatFunc.algebraMap_C, p2R_expandAt_zero, Polynomial.coe_C]
  refine ⟨p2B_RV_mem L, h1, ?_⟩
  have h4 : p2R_BVser L E' = PowerSeries.X * PowerSeries.derivative (p2R_FVser L E') := by
    ext n
    rw [p2R_BVser, (p2C_foldseries L).2.2, map_mul, PowerSeries.map_X, p2R_FVser]
    congr 2
    ext n
    simp [PowerSeries.coeff_derivative]
  have hX : (p2R_laurent E' 0).x = p2R_ser PowerSeries.X :=
    ((p2R_laurentExpansion E').map_X).symm
  rw [← h1, h4, hX]
  have h5 := (p2R_laurentExpansion E').map_d (p2R_FVser L E')
  exact (congrArg (fun t ↦ p2R_ser PowerSeries.X * t) h5.symm).trans
    (map_mul (p2R_laurentExpansion E').map _ _).symm

/-- `Y(0) = I`: the value at `ξ = 0` of the matrix `[[1, 𝓕_V], [0, 1]]` is the identity. -/
theorem p2R_FV_system_initial :
    (p2R_uniMatrix (p2R_FVser L E')).map PowerSeries.constantCoeff = 1 := by
  have h1 : PowerSeries.constantCoeff (p2R_FVser L E') = 0 := by
    rw [p2R_FVser, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, (p2C_FV_primitive L).1, map_zero]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [p2R_uniMatrix, h1]

/-- **Audit I.26, (eq:logarithm-pv)** (l.215-221). In `E'((ξ))` the matrix `Y = [[1, 𝓕_V], [0, 1]]`
is a fundamental matrix (`det Y = 1`) of `∂_ξ Y = [[0, 𝓑_V/ξ], [0, 0]] Y` with `Y(0) = I`; the
entry `𝓑_V/ξ` is the rational function `p2R_BVrat`, and `ξ · (𝓑_V/ξ) = 𝓑_V`. -/
theorem p2R_FV_system [CharZero E'] :
    (p2R_uniMatrix (p2R_ser (p2R_FVser L E'))).det = 1 ∧
      (p2R_uniMatrix (p2R_ser (p2R_FVser L E'))).map (fun a ↦ (p2R_laurent E' 0).d a) =
        p2R_nilMatrix (p2R_expandAt 0 (p2R_BVrat L E')) *
          p2R_uniMatrix (p2R_ser (p2R_FVser L E')) ∧
      (p2R_laurent E' 0).x * p2R_expandAt 0 (p2R_BVrat L E') = p2R_ser (p2R_BVser L E') ∧
      (p2R_uniMatrix (p2R_FVser L E')).map PowerSeries.constantCoeff = 1 := by
  obtain ⟨-, h1, h2⟩ := p2R_FV_rational L E'
  refine ⟨?_, ?_, h2, p2R_FV_system_initial L E'⟩
  · rw [p2R_uniMatrix, Matrix.det_fin_two_of]
    simp
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [p2R_uniMatrix, p2R_nilMatrix, Matrix.mul_apply, Fin.sum_univ_two, h1]

omit E' [Field E'] [Algebra (RatFunc ℚ) E'] in
/-- **Audit I.27** (l.222-225). After the substitution `ξ = (1 - y) t/(1 + t)²` the norm polynomial
has the expansion `Nm(1 - ξ α) = 1 + 2V (y³ - 1) t + O(t²)`. The hypothesis `L ≥ 2` is needed: on
the torus of side one every bond is a loop and the norm is the constant `1`. -/
theorem p2R_norm_expansion (hL : 2 ≤ L) :
    PowerSeries.coeff 0 (Polynomial.aeval p2C_xiE (p2C_normPoly L)) = 1 ∧
      PowerSeries.coeff 1 (Polynomial.aeval p2C_xiE (p2C_normPoly L)) =
        2 * (L : RatFunc ℚ) ^ 3 * (RatFunc.X ^ 3 - 1) := by
  have hfold := p2C_fold_poly L (RatFunc ℚ)⟦X⟧ p2C_xiE PowerSeries.X p2C_xiE_rel
  rw [p2C_aeval_X_series] at hfold
  set N : (RatFunc ℚ)⟦X⟧ := Polynomial.aeval p2C_xiE (p2C_normPoly L) with hN
  -- first order expansions
  have hQ0 : PowerSeries.coeff 0 ((p2C_QE L : (RatFunc ℚ)[X]) : (RatFunc ℚ)⟦X⟧) = 1 := by
    rw [Polynomial.coeff_coe, p2C_QE_coeff_zero]
  have hQ1 : PowerSeries.coeff 1 ((p2C_QE L : (RatFunc ℚ)[X]) : (RatFunc ℚ)⟦X⟧) =
      (L : RatFunc ℚ) ^ 3 * RatFunc.X ^ 3 := by
    rw [Polynomial.coeff_coe, p2C_QE, Polynomial.coeff_map, p2B_Q_coeff_one L hL, p2C_iota,
      p2C_iotaQ]
    simp [RatFunc.algebraMap_X]
  have hmul1 : ∀ f g : (RatFunc ℚ)⟦X⟧, PowerSeries.coeff 1 (f * g) =
      PowerSeries.coeff 0 f * PowerSeries.coeff 1 g +
        PowerSeries.coeff 1 f * PowerSeries.coeff 0 g := by
    intro f g
    rw [PowerSeries.coeff_mul, show Finset.HasAntidiagonal.antidiagonal 1 =
      ({(0, 1), (1, 0)} : Finset (ℕ × ℕ)) by rfl, Finset.sum_pair (by simp)]
  have hmul0 : ∀ f g : (RatFunc ℚ)⟦X⟧, PowerSeries.coeff 0 (f * g) =
      PowerSeries.coeff 0 f * PowerSeries.coeff 0 g := by
    intro f g
    simp
  have hT : ∀ n : ℕ, PowerSeries.coeff 0 ((1 + PowerSeries.X : (RatFunc ℚ)⟦X⟧) ^ n) = 1 ∧
      PowerSeries.coeff 1 ((1 + PowerSeries.X : (RatFunc ℚ)⟦X⟧) ^ n) = n := by
    intro n
    induction n with
    | zero => simp [PowerSeries.coeff_one]
    | succ n ih =>
      rw [pow_succ, hmul0, hmul1, ih.1, ih.2]
      simp [PowerSeries.coeff_one, PowerSeries.coeff_X, add_comm]
  obtain ⟨hT0, hT1⟩ := hT (2 * L ^ 3)
  have e0 := congrArg (PowerSeries.coeff 0) hfold
  have e1 := congrArg (PowerSeries.coeff 1) hfold
  rw [hmul0, hT0, mul_one, pow_two, hmul0, hQ0, mul_one] at e0
  rw [hmul1, hT0, hT1, mul_one, pow_two, hmul1, hQ0, hQ1, e0] at e1
  refine ⟨e0, ?_⟩
  push_cast at e1
  linear_combination e1

omit E' [Field E'] [Algebra (RatFunc ℚ) E'] in
/-- **Audit I.27** (l.222-224): the polynomial `Nm(1 - ξ α)` is not constant. -/
theorem p2R_norm_nonconstant (hL : 2 ≤ L) : 0 < (p2C_normPoly L).natDegree := by
  by_contra hcon
  obtain ⟨-, h1⟩ := p2R_norm_expansion L hL
  rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_not_pos hcon), Polynomial.aeval_C,
    ← PowerSeries.C_eq_algebraMap, PowerSeries.coeff_C] at h1
  simp only [one_ne_zero, ↓reduceIte] at h1
  have hV : (2 * (L : RatFunc ℚ) ^ 3) ≠ 0 := p2R_twoV_ne_zero L (RatFunc ℚ)
  have h2 := (mul_eq_zero.mp h1.symm).resolve_left hV
  -- `y³ ≠ 1` in `ℚ(y)`
  have h3 : (Polynomial.X ^ 3 - 1 : ℚ[X]) = 0 := by
    apply IsFractionRing.injective ℚ[X] (RatFunc ℚ)
    rw [map_sub, map_pow, map_one, map_zero, RatFunc.algebraMap_X, h2]
  have h4 := congrArg (Polynomial.eval 0) h3
  simp at h4

/-- The norm polynomial over an extension of the constants is not constant. -/
theorem p2R_NV_natDegree_pos (hL : 2 ≤ L) : 0 < (p2R_NV L E').natDegree := by
  rw [p2R_NV, Polynomial.natDegree_map_eq_of_injective (algebraMap (RatFunc ℚ) E').injective]
  exact p2R_norm_nonconstant L hL

/-- **Audit I.28, the residues of `𝓑_V/ξ`** (l.225-228). Let `ρ` be an element of an extension `E'`
of `E` (for the paper: an algebraic closure of `E`), and `e` the multiplicity of `ρ` as a zero of
`Nm(1 - ξ α)`. Then the residue of `𝓑_V/ξ` at `ρ` is `-e/(2V)`. -/
theorem p2R_BV_residue [CharZero E'] (ρ : E') :
    p2R_residue ρ (p2R_expandAt ρ (p2R_BVrat L E')) =
      -((p2R_NV L E').rootMultiplicity ρ : E') / (2 * (L : E') ^ 3) := by
  rw [p2R_BVrat, map_mul, ← RatFunc.algebraMap_C, p2R_expandAt_algebraMap, Polynomial.aeval_C,
    ← Algebra.smul_def, p2R_residue_smul, p2R_residue_logDeriv ρ _ (p2R_NV_ne_zero L E')]
  ring

omit [Algebra (RatFunc ℚ) E'] in
/-- **Audit I.28, derivatives have zero residues** (l.229-230): the derivative of a rational
function has zero residue at every point. -/
theorem p2R_rational_deriv_residue [CharZero E'] (ρ : E') (a : RatFunc E') :
    p2R_residue ρ (p2R_expandAt ρ (cubAX_abs_ratDeriv E' a)) = 0 := by
  rw [p2R_expandAt_deriv, p2R_residue_deriv]

/-- **Audit I.28, conclusion** (l.230): `𝓑_V/ξ` has no primitive in `E'(ξ)`. -/
theorem p2R_BV_no_primitive [CharZero E'] (hL : 2 ≤ L) (a : RatFunc E') :
    cubAX_abs_ratDeriv E' a ≠ p2R_BVrat L E' :=
  p2R_no_rational_primitive _ (p2R_NV_natDegree_pos L E' hL) _
    (neg_ne_zero.mpr (inv_ne_zero (p2R_twoV_ne_zero L E'))) a

/-- `∂_ξ 𝓕_V` lies in the subfield `E'(ξ)` of `E'((ξ))`. -/
theorem p2R_FV_deriv_mem [CharZero E'] :
    (p2R_laurent E' 0).d (p2R_ser (p2R_FVser L E')) ∈ p2R_rat (p2R_laurent E' 0) := by
  rw [(p2R_FV_rational L E').2.1]
  exact (p2R_mem_rat_iff 0 _).mpr ⟨_, rfl⟩

/-- **Audit I.29** (l.209-211, l.232-237): `𝓕_V` is transcendental over `E'(ξ)`, for every field
`E' ⊇ E` of constants, in particular over `E(ξ)`. -/
theorem p2R_FV_transcendental [CharZero E'] (hL : 2 ≤ L) :
    Transcendental (p2R_rat (p2R_laurent E' 0)) (p2R_ser (p2R_FVser L E')) := by
  refine p2R_transcendental_of_no_primitive (p2R_rat_stable _) (p2R_FV_deriv_mem L E') ?_
  intro a ha h
  obtain ⟨r, rfl⟩ := (p2R_mem_rat_iff 0 a).mp ha
  rw [(p2R_FV_rational L E').2.1, ← p2R_expandAt_deriv] at h
  exact p2R_BV_no_primitive L E' hL r ((p2R_expandAt (0 : E')).injective h)

omit [Algebra (RatFunc ℚ) E'] in
/-- A Laurent series with derivative zero is a constant. -/
theorem p2R_lsD_eq_zero [CharZero E'] (f : HahnSeries ℤ E') (hf : p2R_lsD E' E' f = 0) :
    algebraMap E' (HahnSeries ℤ E') (f.coeff 0) = f := by
  have h1 : ∀ n : ℤ, n ≠ 0 → f.coeff n = 0 := by
    intro n hn
    have h2 := p2R_lsD_coeff (E := E') f (n - 1)
    rw [hf, HahnSeries.coeff_zero, sub_add_cancel, zsmul_eq_mul] at h2
    exact (mul_eq_zero.mp h2.symm).resolve_left (Int.cast_ne_zero.mpr hn)
  refine HahnSeries.ext (funext fun n ↦ ?_)
  rw [HahnSeries.algebraMap_apply, HahnSeries.C_apply]
  by_cases hn : n = 0
  · rw [hn, HahnSeries.coeff_single_same]
    rfl
  · rw [HahnSeries.coeff_single_of_ne hn, h1 n hn]

omit [Algebra (RatFunc ℚ) E'] in
/-- The constants of `E'((ξ - c))` are the elements of `E'` (l.241-242). -/
theorem p2R_laurent_constants [CharZero E'] (c : E') (f : (p2R_laurent E' c).K)
    (hf : (p2R_laurent E' c).d f = 0) : ∃ a : E', algebraMap E' (p2R_laurent E' c).K a = f :=
  ⟨_, p2R_lsD_eq_zero E' f hf⟩

/-- The field `E'(ξ)(𝓕_V) ⊆ E'((ξ))` generated by the entries of `Y` (l.239-240). -/
abbrev p2R_LV : IntermediateField (p2R_rat (p2R_laurent E' 0)) (p2R_laurent E' 0).K :=
  IntermediateField.adjoin (p2R_rat (p2R_laurent E' 0)) {p2R_ser (p2R_FVser L E')}

/-- The element `𝓕_V` of `E'(ξ)(𝓕_V)`. -/
def p2R_LVgen : p2R_LV L E' :=
  IntermediateField.AdjoinSimple.gen (p2R_rat (p2R_laurent E' 0)) (p2R_ser (p2R_FVser L E'))

/-- The derivation `∂_ξ` of `E'(ξ)(𝓕_V)`. -/
def p2R_LVder [CharZero E'] : p2B_ZDer (p2R_LV L E') :=
  p2R_restrict (p2R_laurent E' 0).d (p2R_LV L E')
    (p2R_adjoin_stable (p2R_rat_stable _) (p2R_FV_deriv_mem L E'))

/-- The derivation is the restriction of `d/dξ` on `E'((ξ))`. -/
theorem p2R_LVder_coe [CharZero E'] (a : p2R_LV L E') :
    ((p2R_LVder L E' a : p2R_LV L E') : (p2R_laurent E' 0).K) = (p2R_laurent E' 0).d a :=
  rfl

/-- The function `𝓑_V/ξ` as an element of the subfield `E'(ξ)` of `E'((ξ))`. -/
def p2R_BVmem [CharZero E'] : p2R_rat (p2R_laurent E' 0) :=
  ⟨p2R_expandAt 0 (p2R_BVrat L E'), (p2R_mem_rat_iff 0 _).mpr ⟨_, rfl⟩⟩

/-- **Audit I.30, the Picard–Vessiot extension** (l.239-243). The field `E'(ξ)(𝓕_V)`, generated by
the entries of `Y` inside `E'((ξ))`, is a Picard–Vessiot extension of `E'(ξ)` for the system
`∂_ξ Y = [[0, 𝓑_V/ξ], [0, 0]] Y` of (eq:logarithm-pv). -/
theorem p2R_FV_isPicardVessiot [CharZero E'] :
    p2PV_IsPicardVessiot (p2R_rat (p2R_laurent E' 0)) (fun _ : Unit ↦ p2R_LVder L E')
      (fun _ : Unit ↦ p2R_nilMatrix (p2R_BVmem L E')) := by
  have h1 : p2R_BVmem L E' = ⟨_, p2R_FV_deriv_mem L E'⟩ :=
    Subtype.ext (p2R_FV_rational L E').2.1.symm
  rw [h1]
  refine p2R_primitive_isPicardVessiot (p2R_rat_stable _) (p2R_FV_deriv_mem L E') fun x hx ↦ ?_
  obtain ⟨a, rfl⟩ := p2R_laurent_constants E' 0 x hx
  exact (p2R_rat _).algebraMap_mem a

/-- **Audit I.30, the differential Galois group is `𝔾_a`** (l.244-251). For every field `E' ⊇ ℚ(y)`
of constants, `c ↦ (𝓕_V ↦ 𝓕_V + c)` is an isomorphism of the additive group `(E', +) = 𝔾_a(E')` onto
the group of the differential automorphisms of `E'(ξ)(𝓕_V)` over `E'(ξ)`. -/
theorem p2R_FV_dGal [CharZero E'] (hL : 2 ≤ L) :
    ∃ Φ : Multiplicative E' ≃* p2PV_dGal (p2R_rat (p2R_laurent E' 0))
        (fun _ : Unit ↦ p2R_LVder L E'),
      ∀ c : E', (((Φ (Multiplicative.ofAdd c)).1 (p2R_LVgen L E') : p2R_LV L E') :
        (p2R_laurent E' 0).K) =
          p2R_ser (p2R_FVser L E') + algebraMap E' (p2R_laurent E' 0).K c :=
  p2R_primitive_dGal (p2R_rat_stable _) (p2R_FV_deriv_mem L E') (p2R_laurent_constants E' 0)
    (p2R_FV_transcendental L E' hL)

omit E' [Field E'] [Algebra (RatFunc ℚ) E'] in
/-- **Audit I.30, the integration constant** (l.252-253): among the formal series `G ∈ E⟦ξ⟧` with
`ξ ∂_ξ G = 𝓑_V` the condition `G(0) = 0` selects `𝓕_V`, the series of (eq:trace-log). -/
theorem p2R_FV_integration_constant (G : (RatFunc ℚ)⟦X⟧)
    (hG : PowerSeries.X * PowerSeries.derivative G = p2C_BVser L) :
    (∃ c : RatFunc ℚ, G = p2C_FV L + PowerSeries.C c) ∧
      (PowerSeries.constantCoeff G = 0 ↔ G = p2C_FV L) := by
  have h1 : PowerSeries.derivative G = PowerSeries.derivative (p2C_FV L) := by
    rw [(p2C_foldseries L).2.2] at hG
    exact mul_left_cancel₀ PowerSeries.X_ne_zero hG
  have h0 : PowerSeries.constantCoeff (p2C_FV L) = 0 := (p2C_FV_primitive L).1
  refine ⟨⟨PowerSeries.constantCoeff G, ?_⟩, fun h ↦ ?_, fun h ↦ by rw [h, h0]⟩
  · refine PowerSeries.derivative.ext ?_ ?_
    · rw [map_add, PowerSeries.derivative_C, add_zero, h1]
    · rw [map_add, h0, zero_add, PowerSeries.constantCoeff_C]
  · exact PowerSeries.derivative.ext h1 (by rw [h, h0])

end

end Ising3D
