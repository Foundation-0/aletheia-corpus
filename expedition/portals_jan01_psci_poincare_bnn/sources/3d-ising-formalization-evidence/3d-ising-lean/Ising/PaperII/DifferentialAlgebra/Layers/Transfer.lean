import Ising.PaperII.DifferentialAlgebra.Layers.Magnetization
import Ising.PaperII.DifferentialAlgebra.Layers.Tame
import Ising.PaperII.Pressure.Uniqueness.Rows

set_option autoImplicit false

/-!
# Paper II, Appendix I: the substitution `ξ = (1 - y) t/(1 + t)²`

Source: App. I l.181-191 (proof of cor:DTkernels) and (eq:ftransform).

* `p2Q_ftransform`: (eq:ftransform) `f(t, y₀) = log(1 + t) - 𝓕((1 - y₀) t/(1 + t)², y₀)` at
  every point `y₀` of every commutative `ℚ`-algebra, by base change from the identity
  `p2C_ftransform` over `ℚ[y]`.
* `p2Q_calB_eq_X_mul`: `𝓑 = ξ ∂_ξ 𝓕` at every point.
* `p2Q_jetMatrix φ`: the matrix `M` of the triangular transformation of jets under
  `G ↦ G ∘ φ`: `∂^j (G ∘ φ) = Σ_{i ≤ j} M_{j i} · (∂^i G) ∘ φ` (`p2Q_iterDeriv_subst`),
  lower triangular with diagonal `(φ')^j`.
* `p2Q_substitution`: all assertions of l.181-191 about `ξ = c t/(1 + t)²`, `c ≠ 0`: the
  formula for `∂_t ξ`, its constant coefficient `c`, the formal inverse at the origin, the
  triangular transformation of jets with rational coefficients, and its invertibility.
* `p2Q_DAlg_subst_xi_iff`: `G ∘ ξ` is differentially algebraic if and only if `G` is.
-/

open PowerSeries
open scoped Polynomial

namespace Ising3D

noncomputable section

/-! ## The substitution -/

/-- `ξ = c t/(1+t)²` is `c` times the series `s = t/(1+t)²` of stage P2C. -/
theorem p2Q_xi_eq (E : Type*) [CommRing E] (c : E) :
    p2Q_xi E c = PowerSeries.C c * p2C_sSer E := by
  rw [p2Q_xi, ← p2C_sSer_map (Int.castRingHom E)]
  rfl

/-- `ξ (1 + t)² = c t`. -/
theorem p2Q_xi_rel (E : Type*) [CommRing E] (c : E) :
    p2Q_xi E c * (1 + X) ^ 2 = PowerSeries.C c * X := by
  rw [p2Q_xi_eq, mul_assoc, p2C_sSer_rel]

/-- `ξ` has no constant term. -/
theorem p2Q_xi_constantCoeff (E : Type*) [CommRing E] (c : E) :
    constantCoeff (p2Q_xi E c) = 0 := by
  rw [p2Q_xi_eq, map_mul, p2C_sSer_constantCoeff, mul_zero]

/-- The substitution is admissible. -/
theorem p2Q_xi_hasSubst (E : Type*) [CommRing E] (c : E) : HasSubst (p2Q_xi E c) :=
  HasSubst.of_constantCoeff_zero' (p2Q_xi_constantCoeff E c)

/-- `ξ` at the point `y₀` is the value at `y₀` of the series `(1 - y) t/(1+t)²` over `ℚ[y]`. -/
theorem p2Q_xi_eq_map (E : Type*) [CommRing E] [Algebra ℚ E] (y₀ : E) :
    p2Q_xi E (1 - y₀) = PowerSeries.map (p2Q_at y₀) p2C_xiQ := by
  have h : p2Q_at y₀ (1 - Polynomial.X) = 1 - y₀ := by
    rw [map_sub, map_one, p2Q_at_apply, Polynomial.aeval_X]
  rw [p2Q_xi_eq, p2C_xiQ, map_mul, p2C_sSer_map, PowerSeries.map_C, h]

/-- `1 + t` is a unit. -/
theorem p2Q_one_add_X_isUnit (E : Type*) [CommRing E] : IsUnit (1 + X : E⟦X⟧) :=
  PowerSeries.isUnit_iff_constantCoeff.2 (by simp)

/-- **The derivative of the substitution** (App. I l.182-186):
`∂_t ξ · (1 + t)³ = c (1 - t)`. -/
theorem p2Q_xi_derivative (E : Type*) [CommRing E] (c : E) :
    d⁄dX (p2Q_xi E c) * (1 + X) ^ 3 = PowerSeries.C c * (1 - X) := by
  have h := congrArg (⇑(d⁄dX : Derivation E E⟦X⟧ E⟦X⟧)) (p2Q_xi_rel E c)
  have h1 : d⁄dX (1 + X : E⟦X⟧) = 1 := by
    rw [map_add, PowerSeries.derivative_X, Derivation.map_one_eq_zero, zero_add]
  have h2 : d⁄dX (PowerSeries.C c : E⟦X⟧) = 0 := PowerSeries.derivative_C
  rw [Derivation.leibniz, Derivation.leibniz, Derivation.leibniz_pow, h1, h2,
    PowerSeries.derivative_X] at h
  simp only [smul_eq_mul, nsmul_eq_mul, mul_one, mul_zero, add_zero, Nat.cast_ofNat,
    Nat.add_one_sub_one, pow_one] at h
  linear_combination (1 + X) * h - 2 * p2Q_xi_rel E c

/-- `∂_t ξ` has constant coefficient `c`. -/
theorem p2Q_xi_derivative_constantCoeff (E : Type*) [CommRing E] (c : E) :
    constantCoeff (d⁄dX (p2Q_xi E c)) = c := by
  have h := congrArg (constantCoeff (R := E)) (p2Q_xi_derivative E c)
  simpa using h

/-! ## (eq:ftransform) and (eq:FBprimitive) at a point -/

/-- **(eq:ftransform) at every point.** For every commutative `ℚ`-algebra `E` and `y₀ ∈ E`, in
`E⟦t⟧`: `f(t, y₀) = log(1 + t) - 𝓕((1 - y₀) t/(1 + t)², y₀)`. -/
theorem p2Q_ftransform (E : Type*) [CommRing E] [Algebra ℚ E] (y₀ : E) :
    p2Q_fser E y₀ = PowerSeries.log E -
      ((p2Q_calF E y₀).subst (p2Q_xi E (1 - y₀)) : E⟦X⟧) := by
  have hs : HasSubst p2C_xiQ := HasSubst.of_constantCoeff_zero' p2C_xiQ_constantCoeff
  have h1 : PowerSeries.map (p2Q_at y₀) (p2C_Fser.subst p2C_xiQ : ℚ[X]⟦X⟧) =
      ((p2Q_calF E y₀).subst (p2Q_xi E (1 - y₀)) : E⟦X⟧) := by
    rw [p2Q_calF_eq_map, p2Q_xi_eq_map]
    exact PowerSeries.map_subst hs p2C_Fser
  rw [p2Q_fser_eq_map, p2C_ftransform, map_sub, PowerSeries.map_log, h1]

/-- `𝓑 = ξ ∂_ξ 𝓕` at every point (eq:FBprimitive). -/
theorem p2Q_calB_eq_X_mul (E : Type*) [CommRing E] [Algebra ℚ E] (y₀ : E) :
    p2Q_calB E y₀ = X * d⁄dX (p2Q_calF E y₀) := by
  have h := spread_iterDeriv_map (p2Q_at y₀) 1 p2C_Fser
  change d⁄dX (PowerSeries.map (p2Q_at y₀) p2C_Fser) =
    PowerSeries.map (p2Q_at y₀) (d⁄dX p2C_Fser) at h
  rw [p2Q_calB_eq_map, p2C_FB_primitive.1, map_mul, PowerSeries.map_X, ← h, ← p2Q_calF_eq_map]

/-- `𝓑(0, y₀) = 0` and `𝓕(0, y₀) = 0`. -/
theorem p2Q_kernels_constantCoeff (E : Type*) [CommRing E] [Algebra ℚ E] (y₀ : E) :
    constantCoeff (p2Q_calB E y₀) = 0 ∧ constantCoeff (p2Q_calF E y₀) = 0 := by
  constructor
  · rw [p2Q_calB_eq_map, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      p2C_FB_primitive.2.2.2, map_zero]
  · rw [p2Q_calF_eq_map, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      p2C_FB_primitive.2.2.1, map_zero]

/-! ## The triangular transformation of jets (App. I l.188-191) -/

/-- The matrix of the transformation of jets under `G ↦ G ∘ φ`: `M_{0 0} = 1` and
`M_{j+1, i} = ∂ M_{j i} + φ' M_{j, i-1}`. -/
def p2Q_jetMatrix {E : Type*} [CommRing E] (φ : E⟦X⟧) : ℕ → ℕ → E⟦X⟧
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | j + 1, 0 => d⁄dX (p2Q_jetMatrix φ j 0)
  | j + 1, i + 1 => d⁄dX (p2Q_jetMatrix φ j (i + 1)) + d⁄dX φ * p2Q_jetMatrix φ j i

/-- The jet matrix is lower triangular. -/
theorem p2Q_jetMatrix_of_lt {E : Type*} [CommRing E] (φ : E⟦X⟧) :
    ∀ j i : ℕ, j < i → p2Q_jetMatrix φ j i = 0
  | 0, i + 1, _ => rfl
  | j + 1, i + 1, h => by
    rw [p2Q_jetMatrix, p2Q_jetMatrix_of_lt φ j (i + 1) (by omega),
      p2Q_jetMatrix_of_lt φ j i (by omega), map_zero, mul_zero, add_zero]

/-- The diagonal of the jet matrix is `(φ')^j`. -/
theorem p2Q_jetMatrix_diag {E : Type*} [CommRing E] (φ : E⟦X⟧) (j : ℕ) :
    p2Q_jetMatrix φ j j = (d⁄dX φ) ^ j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [p2Q_jetMatrix, p2Q_jetMatrix_of_lt φ j (j + 1) (by omega), map_zero, zero_add, ih,
      pow_succ, mul_comm]

/-- **The jets transform triangularly**: the `j`-th derivative of `G ∘ φ` is `(φ')^j` times
`G^{(j)} ∘ φ` plus a combination of the lower derivatives `G^{(i)} ∘ φ`, `i < j`, whose
coefficients depend on `φ` only. -/
theorem p2Q_iterDeriv_subst {E : Type*} [CommRing E] {φ : E⟦X⟧} (hφ : HasSubst φ)
    (G : E⟦X⟧) (j : ℕ) :
    spread_iterDeriv j (G.subst φ : E⟦X⟧) =
      ∑ i ∈ Finset.range (j + 1),
        p2Q_jetMatrix φ j i * ((spread_iterDeriv i G).subst φ : E⟦X⟧) := by
  induction j with
  | zero =>
    rw [Finset.sum_range_one, p2Q_jetMatrix, one_mul]
    rfl
  | succ j ih =>
    have hd : ∀ i, d⁄dX ((spread_iterDeriv i G).subst φ : E⟦X⟧) =
        ((spread_iterDeriv (i + 1) G).subst φ : E⟦X⟧) * d⁄dX φ := fun i ↦ by
      rw [PowerSeries.derivative_subst hφ, spread_iterDeriv_succ]
    rw [spread_iterDeriv_succ, ih, map_sum]
    simp only [Derivation.leibniz, smul_eq_mul, hd]
    rw [Finset.sum_add_distrib, Finset.sum_range_succ' _ (j + 1)]
    simp only [p2Q_jetMatrix, add_mul, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ' (fun i ↦ ((spread_iterDeriv i G).subst φ : E⟦X⟧) *
      d⁄dX (p2Q_jetMatrix φ j i)) j, Finset.sum_range_succ (fun i ↦
      d⁄dX (p2Q_jetMatrix φ j (i + 1)) * ((spread_iterDeriv (i + 1) G).subst φ : E⟦X⟧)) j,
      p2Q_jetMatrix_of_lt φ j (j + 1) (by omega), map_zero, zero_mul, add_zero]
    have e1 : ∑ i ∈ Finset.range (j + 1), p2Q_jetMatrix φ j i *
        (((spread_iterDeriv (i + 1) G).subst φ : E⟦X⟧) * d⁄dX φ) =
        ∑ i ∈ Finset.range (j + 1), d⁄dX φ * p2Q_jetMatrix φ j i *
          ((spread_iterDeriv (i + 1) G).subst φ : E⟦X⟧) :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    have e2 : ∑ i ∈ Finset.range j, ((spread_iterDeriv (i + 1) G).subst φ : E⟦X⟧) *
        d⁄dX (p2Q_jetMatrix φ j (i + 1)) =
        ∑ i ∈ Finset.range j, d⁄dX (p2Q_jetMatrix φ j (i + 1)) *
          ((spread_iterDeriv (i + 1) G).subst φ : E⟦X⟧) :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    rw [e1, e2]
    ring

/-- A series is *rational with a pole at `-1` only* when some `G (1+t)^N` is a polynomial. -/
def p2Q_poleOne {E : Type*} [CommRing E] (G : E⟦X⟧) : Prop :=
  ∃ (N : ℕ) (p : E[X]), G * (1 + X) ^ N = (p : E⟦X⟧)

/-- Closure of `p2Q_poleOne` under sums, products and derivatives. -/
theorem p2Q_poleOne_closure {E : Type*} [CommRing E] {G H : E⟦X⟧} (hG : p2Q_poleOne G) :
    (p2Q_poleOne H → p2Q_poleOne (G + H) ∧ p2Q_poleOne (G * H)) ∧ p2Q_poleOne (d⁄dX G) := by
  have hu : ((1 + Polynomial.X : E[X]) : E⟦X⟧) = 1 + X := by
    rw [Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X]
  obtain ⟨N, p, hp⟩ := hG
  refine ⟨?_, ?_⟩
  · rintro ⟨M, q, hq⟩
    refine ⟨⟨N + M, p * (1 + Polynomial.X) ^ M + q * (1 + Polynomial.X) ^ N, ?_⟩,
      ⟨N + M, p * q, ?_⟩⟩
    · rw [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_pow,
        Polynomial.coe_pow, hu, ← hp, ← hq]
      ring
    · rw [Polynomial.coe_mul, ← hp, ← hq]
      ring
  · refine ⟨N + 1, Polynomial.derivative p * (1 + Polynomial.X) - (N : E[X]) * p, ?_⟩
    have h1 : d⁄dX (1 + X : E⟦X⟧) = 1 := by
      rw [map_add, PowerSeries.derivative_X, Derivation.map_one_eq_zero, zero_add]
    have h := congrArg (⇑(d⁄dX : Derivation E E⟦X⟧ E⟦X⟧)) hp
    rw [Derivation.leibniz, Derivation.leibniz_pow, h1, PowerSeries.derivative_coe] at h
    simp only [smul_eq_mul, nsmul_eq_mul, mul_one] at h
    have hN : ((N : E[X]) : E⟦X⟧) = (N : E⟦X⟧) := by
      rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_natCast]
    rw [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_mul, hu, hN, ← hp, ← h]
    rcases N with _ | N
    · simp only [Nat.cast_zero]
      ring
    · rw [Nat.add_one_sub_one]
      ring

/-- The entries of the jet matrix of `ξ = c t/(1+t)²` are rational functions of `t` with a
pole at `t = -1` only ("lower derivatives with rational coefficients"). -/
theorem p2Q_jetMatrix_xi_rational {E : Type*} [CommRing E] (c : E) :
    ∀ j i : ℕ, p2Q_poleOne (p2Q_jetMatrix (p2Q_xi E c) j i) := by
  have hd : p2Q_poleOne (d⁄dX (p2Q_xi E c)) := by
    refine ⟨3, Polynomial.C c * (1 - Polynomial.X), ?_⟩
    rw [p2Q_xi_derivative, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_sub,
      Polynomial.coe_one, Polynomial.coe_X]
  intro j
  induction j with
  | zero =>
    rintro (_ | i)
    · exact ⟨0, 1, by rw [p2Q_jetMatrix, pow_zero, one_mul, Polynomial.coe_one]⟩
    · exact ⟨0, 0, by rw [p2Q_jetMatrix, zero_mul, Polynomial.coe_zero]⟩
  | succ j ih =>
    rintro (_ | i)
    · rw [p2Q_jetMatrix]
      exact (p2Q_poleOne_closure (H := 0) (ih 0)).2
    · rw [p2Q_jetMatrix]
      exact ((p2Q_poleOne_closure (p2Q_poleOne_closure (H := 0) (ih (i + 1))).2).1
        ((p2Q_poleOne_closure hd).1 (ih i)).2).1

/-- **The substitution of (eq:ftransform)** (audit I.21; App. I l.181-191). Let `E` be a field
and `c ≠ 0` (`c = 1 - y` over `E₀ = ℂ((y))`), `ξ = c t/(1+t)²`. Then

1. `ξ (1+t)² = c t` and `∂_t ξ · (1+t)³ = c (1 - t)`;
2. `∂_t ξ` has constant coefficient `c ≠ 0`;
3. `ξ` has a two-sided compositional inverse `ψ` without constant term;
4. for every series `G` the `j`-th `t`-derivative of `G ∘ ξ` is
   `Σ_{i ≤ j} M_{j i} · (∂_ξ^i G) ∘ ξ`, where `M = p2Q_jetMatrix ξ` does not depend on `G`,
   `M_{j j} = (∂_t ξ)^j`, `M_{j i} = 0` for `i > j`, and all `M_{j i}` are rational functions
   of `t` (with a pole at `t = -1` only);
5. the transformation is invertible: the matrix `(M_{j i})_{j, i < N}` is invertible over
   `E⟦t⟧` for every `N`. -/
theorem p2Q_substitution {E : Type*} [Field E] {c : E} (hc : c ≠ 0) :
    (p2Q_xi E c * (1 + X) ^ 2 = PowerSeries.C c * X ∧
      d⁄dX (p2Q_xi E c) * (1 + X) ^ 3 = PowerSeries.C c * (1 - X)) ∧
    constantCoeff (d⁄dX (p2Q_xi E c)) = c ∧
    (∃ ψ : E⟦X⟧, constantCoeff ψ = 0 ∧ ((p2Q_xi E c).subst ψ : E⟦X⟧) = X ∧
      (ψ.subst (p2Q_xi E c) : E⟦X⟧) = X) ∧
    ((∀ (G : E⟦X⟧) (j : ℕ), spread_iterDeriv j (G.subst (p2Q_xi E c) : E⟦X⟧) =
        ∑ i ∈ Finset.range (j + 1), p2Q_jetMatrix (p2Q_xi E c) j i *
          ((spread_iterDeriv i G).subst (p2Q_xi E c) : E⟦X⟧)) ∧
      (∀ j, p2Q_jetMatrix (p2Q_xi E c) j j = (d⁄dX (p2Q_xi E c)) ^ j) ∧
      (∀ j i, j < i → p2Q_jetMatrix (p2Q_xi E c) j i = 0) ∧
      ∀ j i, ∃ (N : ℕ) (p : E[X]),
        p2Q_jetMatrix (p2Q_xi E c) j i * (1 + X) ^ N = (p : E⟦X⟧)) ∧
    ∀ N : ℕ, IsUnit (Matrix.of fun j i : Fin N ↦ p2Q_jetMatrix (p2Q_xi E c) j i) := by
  refine ⟨⟨p2Q_xi_rel E c, p2Q_xi_derivative E c⟩, p2Q_xi_derivative_constantCoeff E c, ?_,
    ⟨p2Q_iterDeriv_subst (p2Q_xi_hasSubst E c), p2Q_jetMatrix_diag _, p2Q_jetMatrix_of_lt _,
      p2Q_jetMatrix_xi_rational c⟩, fun N ↦ ?_⟩
  · have h := p2D_tinv_spec c hc
    exact ⟨p2D_tinv c, h.1, h.2.2.1, h.2.2.2.1⟩
  · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isLowerTriangular]
    · refine IsUnit.prod_univ_iff.mpr fun i ↦ ?_
      rw [Matrix.of_apply, p2Q_jetMatrix_diag]
      refine IsUnit.pow _ (PowerSeries.isUnit_iff_constantCoeff.2 ?_)
      rw [p2Q_xi_derivative_constantCoeff]
      exact isUnit_iff_ne_zero.mpr hc
    · intro i j hij
      exact p2Q_jetMatrix_of_lt _ _ _ hij

/-! ## Transfer of differential algebraicity -/

/-- `ξ = c t/(1+t)²` is differentially algebraic (it is rational). -/
theorem p2Q_DAlg_xi {E : Type*} [Field E] [CharZero E] (c : E) : p2Q_DAlg (p2Q_xi E c) := by
  have h1 : p2Q_DAlg ((1 + X) ^ 2 : E⟦X⟧) :=
    p2Q_DAlg_pow (p2Q_DAlg_add p2Q_DAlg_one p2Q_DAlg_X) 2
  refine p2Q_DAlg_of_mul (((p2Q_one_add_X_isUnit E).pow 2).ne_zero) h1 ?_
  rw [mul_comm, p2Q_xi_rel]
  exact p2Q_DAlg_mul (p2Q_DAlg_C c) p2Q_DAlg_X

/-- The inverse substitution `t_c(ξ)`, the root of `c T = ξ (1 + T)²`, is differentially
algebraic (it is algebraic). -/
theorem p2Q_DAlg_tinv {E : Type*} [Field E] [CharZero E] (c : E) (hc : c ≠ 0) :
    p2Q_DAlg (p2D_tinv c) := by
  refine p2Q_DAlg_of_isAlgebraic ⟨Polynomial.C Polynomial.X * (1 + Polynomial.X) ^ 2 -
    Polynomial.C (Polynomial.C c) * Polynomial.X, fun h0 ↦ ?_, ?_⟩
  · have h1 := congrArg (fun q : E[X][X] ↦ q.eval 0) h0
    simp at h1
  · have h := (p2D_tinv_spec c hc).2.1
    simp only [map_sub, map_mul, map_pow, map_add, map_one, Polynomial.aeval_C,
      Polynomial.aeval_X, spread_algebraMap_coe, Polynomial.coe_X, Polynomial.coe_C]
    rw [h, sub_self]

/-- **The substitution does not change differential algebraicity** (App. I l.188-192): for
`c ≠ 0`, `G(c t/(1+t)²)` is differentially algebraic in `t` if and only if `G` is
differentially algebraic in `ξ`. -/
theorem p2Q_DAlg_subst_xi_iff {E : Type*} [Field E] [CharZero E] {c : E} (hc : c ≠ 0)
    (G : E⟦X⟧) : p2Q_DAlg (G.subst (p2Q_xi E c) : E⟦X⟧) ↔ p2Q_DAlg G := by
  have hspec := p2D_tinv_spec c hc
  have hξ0 : p2Q_xi E c ≠ 0 := by
    intro h0
    have h1 := p2Q_xi_derivative_constantCoeff E c
    rw [h0, map_zero, map_zero] at h1
    exact hc h1.symm
  constructor
  · intro h
    have hψ : HasSubst (p2D_tinv c) := HasSubst.of_constantCoeff_zero' hspec.1
    have hψ0 : p2D_tinv c ≠ 0 := by
      intro h0
      have h1 : ((p2D_tinv c).subst (p2Q_xi E c) : E⟦X⟧) = X := hspec.2.2.2.1
      rw [h0, ← PowerSeries.coe_substAlgHom (p2Q_xi_hasSubst E c), map_zero] at h1
      exact X_ne_zero h1.symm
    have h1 := p2Q_DAlg_subst hspec.1 hψ0 (p2Q_DAlg_tinv c hc) h
    have h2 : (PowerSeries.subst (p2D_tinv c) (G.subst (p2Q_xi E c) : E⟦X⟧) : E⟦X⟧) = G := by
      rw [PowerSeries.subst_comp_subst_apply (p2Q_xi_hasSubst E c) hψ]
      have h3 : ((p2Q_xi E c).subst (p2D_tinv c) : E⟦X⟧) = X := hspec.2.2.1
      rw [h3]
      exact PowerSeries.X_subst G
    rwa [h2] at h1
  · exact p2Q_DAlg_subst (p2Q_xi_constantCoeff E c) hξ0 (p2Q_DAlg_xi c)

end

end Ising3D
