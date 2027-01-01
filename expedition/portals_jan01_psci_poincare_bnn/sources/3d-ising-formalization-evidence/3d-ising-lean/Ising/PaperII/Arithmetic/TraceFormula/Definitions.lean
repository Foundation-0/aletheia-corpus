import Ising.PaperII.DifferentialAlgebra.Closure.PicardVessiot
import Ising.PaperII.Moments.Tori.Definitions

set_option autoImplicit false

/-!
# Stage P2A: the Kummer extension of §3.1 (definitions)

Definitions for §3.1 "The differential equations and their Kummer extension" and for
Appendix H.1 (Theorem `thm:trace4`) of "Differential Galois theory and the exact free energy of
the three-dimensional Ising model" (Paper II).

## The setting, for a field `k`, a finite vertex type `Λ` and an order `q`

* `p2A_L k Λ = k(z_v : v ∈ Λ)`, the fraction field of `MvPolynomial Λ k`; `p2A_z k v = z_v`.
* `p2A_Estar k Λ q = k(z_v^q : v ∈ Λ)`, an intermediate field of `p2A_L k Λ / k`
  (eq:kummer-fields; the paper has `q = 7`, `k = k₀ = ℚ(ζ₇)(t, y)`).
* `p2A_deltaK k v`, the `k`-derivation `δ_v = z_v ∂/∂z_v` of `p2A_L k Λ` (eq:kummer-euler), the
  extension by the quotient rule (`p2A_fracDer`) of `X_v ∂/∂X_v`; `p2A_delta k v` is the same
  map as a `ℤ`-derivation of the field (`p2A_intDer`), the form used by `p2PV_IsPicardVessiot`.
* `p2A_P F v`, the matrix `(P_v)_{ij} = 1_{i = j = v}` of (eq:vertex-system); `p2A_Y k Λ`, the
  fundamental matrix `diag(z_v)` of (eq:kummer-matrix).
* `p2A_tau k c`, the automorphism `z_v ↦ c_v z_v` of `p2A_L k Λ / k`; `p2A_sigma hζ j`, the
  automorphism `σ_j : z_v ↦ ζ^{j_v} z_v` of (eq:kummer-action) as an `E^*`-automorphism.
* `p2A_Tq k Λ q = q^{-V} Tr_{L/E^*}`, the normalized trace.

## Laurent polynomials

* `p2A_zmon k r = ∏_v z_v^{r_v}` for `r : Λ → ℤ`; `p2A_laurent k Λ`, the `k`-algebra map from
  the Laurent polynomial ring `AddMonoidAlgebra k (Λ → ℤ)` to `p2A_L k Λ`;
  `p2A_CT f = f.coeff 0`, the constant term `CT_z`; `p2A_qpart q f`, the part of `f` whose
  exponents are all divisible by `q`; `p2A_InBox d f`, the support of `f` lies in the box
  `|r_v| ≤ d_v`.

## Graphs

A graph is given by a finite family of bonds `B` with two ends `src dst : B → Λ` (multiple
bonds and loops are allowed; a loop counts twice in the degree). Simple graphs
(`p2A_graphSrc`, `p2A_graphDst`), the torus `(ℤ/L)³` with its `3L³` bonds
(`p2A_torusSrc`, `p2A_torusDst`) and finite subsets of `ℤ³` (`p2A_siteSrc`, `p2A_siteDst`) are
instances, as are the `d`-dimensional torus and finite subsets of `ℤ^d` of Appendix H.

* `p2A_deg src dst v = d_v`; `p2A_inner src dst S`, the bonds with both ends in `S`.
* `p2A_PhiL src dst a w`, the Laurent polynomial
  `∏_v (1 + a_v z_v^{-d_v}) ∏_b (1 + z_{src b} + z_{dst b} + w_b z_{src b} z_{dst b})`, over any
  commutative ring; `p2A_Phi src dst a w`, the same product in the field `p2A_L k Λ`
  (eq:incidence-product: `a_v = t y³`, `w_b = y⁻¹`; Appendix H: `a_v = t Y_4`,
  `w_b = y_{i(b)}⁻¹`).
* `p2A_QG src dst a w = Σ_S ∏_{v ∈ S} a_v ∏_{b ⊆ S} w_b` (eq:Qdef, second form).
* `p2A_QZ src dst = Σ_S t^{|S|} y^{3|S| - e(S)}` in `(ℤ[X])[X]` (eq:Qdef, first form), the
  shape of the library's `exAH_Q` and `exAH_QV`; `p2A_ev t y`, evaluation of such a polynomial
  at `(t, y)`.
* `p2A_Pi k d = ∏_{j=1}^{d} (1 - X²/j²)` and `p2A_projector k src dst = ∏_v Π_v(δ_v)`
  (eq:vertex-projector).
* `p2A_explicit ζ src dst a w`, the sum over phases of (eq:explicitQ).
* `p2A_PhiGraph G a w`, `p2A_QGraph G a w`: the same objects for a `SimpleGraph`, written with
  products over the edge set as in the paper.
* `p2A_dirA t y`, `p2A_dirW dir y`, `p2A_QDir src dst dir t y`: the directional weights
  `t Y_d`, `y_i⁻¹` and the polynomial `Q_G^{(d)} = Σ_S t^{|S|} ∏_i y_i^{|S| - e_i(S)}`
  (eq:directional-Q) of Appendices G and H.

## The fields of the paper

* `p2A_k0 = ℚ(ζ₇)(t, y)`, modelled as the fraction field of `(ℚ(ζ₇)[y])[t]`, with
  `p2A_zeta7`, `p2A_t0`, `p2A_y0`.
* `p2A_kd d q = ℚ(ζ_q)(y_1, …, y_d)(t)`, modelled as the fraction field of `F[t]`,
  `F = p2A_Fd d q` the fraction field of `ℚ(ζ_q)[y_1, …, y_d]`, with `p2A_zetad`, `p2A_td`,
  `p2A_yd`.
-/

open scoped Polynomial

namespace Ising3D

noncomputable section

/-! ### The extension of a derivation to the fraction field -/

section FracDer

variable {R A : Type*} [CommRing R] [CommRing A] [IsDomain A] [Algebra R A]

/-- The value of the quotient rule `(D a · b - a · D b) / b²` on a chosen representation
`x = a / b` of an element of the fraction field. -/
def p2A_fracDerFun (D : Derivation R A A) (x : FractionRing A) : FractionRing A :=
  let a := Classical.choose (IsFractionRing.div_surjective A x)
  let b := Classical.choose (Classical.choose_spec (IsFractionRing.div_surjective A x))
  (algebraMap A (FractionRing A) (D a) * algebraMap A (FractionRing A) b -
    algebraMap A (FractionRing A) a * algebraMap A (FractionRing A) (D b)) /
      algebraMap A (FractionRing A) b ^ 2

/-- The quotient rule does not depend on the representation of the fraction. -/
theorem p2A_fracDerFun_div (D : Derivation R A A) (a b : A) (hb : b ≠ 0) :
    p2A_fracDerFun D (algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) b) =
      (algebraMap A (FractionRing A) (D a) * algebraMap A (FractionRing A) b -
        algebraMap A (FractionRing A) a * algebraMap A (FractionRing A) (D b)) /
          algebraMap A (FractionRing A) b ^ 2 := by
  set x : FractionRing A := algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) b
    with hx
  obtain ⟨hd, hcd⟩ := Classical.choose_spec
    (Classical.choose_spec (IsFractionRing.div_surjective A x))
  set c := Classical.choose (IsFractionRing.div_surjective A x) with hc
  set d := Classical.choose (Classical.choose_spec (IsFractionRing.div_surjective A x)) with hdd
  have hinj := IsFractionRing.injective A (FractionRing A)
  have hd0 : algebraMap A (FractionRing A) d ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ hinj]
    exact nonZeroDivisors.ne_zero hd
  have hb0 : algebraMap A (FractionRing A) b ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ hinj]
    exact hb
  have h1 : algebraMap A (FractionRing A) c * algebraMap A (FractionRing A) b =
      algebraMap A (FractionRing A) a * algebraMap A (FractionRing A) d := by
    have := hcd
    rw [hx, div_eq_div_iff hd0 hb0] at this
    exact this
  have h1A : c * b = a * d := by
    apply hinj
    rw [map_mul, map_mul, h1]
  have h2 := congrArg (fun p => algebraMap A (FractionRing A) (D p)) h1A
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul] at h2
  change (algebraMap A (FractionRing A) (D c) * algebraMap A (FractionRing A) d -
    algebraMap A (FractionRing A) c * algebraMap A (FractionRing A) (D d)) /
      algebraMap A (FractionRing A) d ^ 2 = _
  rw [div_eq_div_iff (pow_ne_zero 2 hd0) (pow_ne_zero 2 hb0)]
  linear_combination (algebraMap A (FractionRing A) b * algebraMap A (FractionRing A) d) * h2 -
    (algebraMap A (FractionRing A) (D b) * algebraMap A (FractionRing A) d +
      algebraMap A (FractionRing A) (D d) * algebraMap A (FractionRing A) b) * h1

/-- The extension of a derivation of a domain to its fraction field by the quotient rule. -/
def p2A_fracDer (D : Derivation R A A) : Derivation R (FractionRing A) (FractionRing A) where
  toLinearMap :=
    { toFun := p2A_fracDerFun D
      map_add' := by
        intro x y
        obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective A x
        obtain ⟨c, d, hd, rfl⟩ := IsFractionRing.div_surjective A y
        have hinj := IsFractionRing.injective A (FractionRing A)
        have hb1 : b ≠ 0 := nonZeroDivisors.ne_zero hb
        have hd1 : d ≠ 0 := nonZeroDivisors.ne_zero hd
        have hb0 : algebraMap A (FractionRing A) b ≠ 0 := by
          rwa [Ne, map_eq_zero_iff _ hinj]
        have hd0 : algebraMap A (FractionRing A) d ≠ 0 := by
          rwa [Ne, map_eq_zero_iff _ hinj]
        have hsum : algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) b +
            algebraMap A (FractionRing A) c / algebraMap A (FractionRing A) d =
            algebraMap A (FractionRing A) (a * d + b * c) /
              algebraMap A (FractionRing A) (b * d) := by
          rw [div_add_div _ _ hb0 hd0]
          simp only [map_add, map_mul]
        rw [hsum, p2A_fracDerFun_div D _ _ (mul_ne_zero hb1 hd1), p2A_fracDerFun_div D _ _ hb1,
          p2A_fracDerFun_div D _ _ hd1]
        simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul]
        field_simp
        ring
      map_smul' := by
        intro r x
        obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective A x
        have hb1 : b ≠ 0 := nonZeroDivisors.ne_zero hb
        have hsm : r • (algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) b) =
            algebraMap A (FractionRing A) (algebraMap R A r * a) /
              algebraMap A (FractionRing A) b := by
          rw [Algebra.smul_def, IsScalarTower.algebraMap_apply R A (FractionRing A), map_mul,
            mul_div_assoc]
        rw [hsm, p2A_fracDerFun_div D _ _ hb1, p2A_fracDerFun_div D _ _ hb1]
        simp only [Derivation.leibniz, Derivation.map_algebraMap, smul_eq_mul, mul_zero,
          add_zero, map_mul, RingHom.id_apply, Algebra.smul_def,
          IsScalarTower.algebraMap_apply R A (FractionRing A)]
        ring }
  map_one_eq_zero' := by
    change p2A_fracDerFun D 1 = 0
    have h := p2A_fracDerFun_div D (1 : A) 1 one_ne_zero
    simpa using h
  leibniz' := by
    intro x y
    change p2A_fracDerFun D (x * y) = x • p2A_fracDerFun D y + y • p2A_fracDerFun D x
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective A x
    obtain ⟨c, d, hd, rfl⟩ := IsFractionRing.div_surjective A y
    have hinj := IsFractionRing.injective A (FractionRing A)
    have hb1 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have hd1 : d ≠ 0 := nonZeroDivisors.ne_zero hd
    have hb0 : algebraMap A (FractionRing A) b ≠ 0 := by
      rwa [Ne, map_eq_zero_iff _ hinj]
    have hd0 : algebraMap A (FractionRing A) d ≠ 0 := by
      rwa [Ne, map_eq_zero_iff _ hinj]
    have hprod : algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) b *
        (algebraMap A (FractionRing A) c / algebraMap A (FractionRing A) d) =
        algebraMap A (FractionRing A) (a * c) / algebraMap A (FractionRing A) (b * d) := by
      rw [div_mul_div_comm]
      simp only [map_mul]
    rw [hprod, p2A_fracDerFun_div D _ _ (mul_ne_zero hb1 hd1), p2A_fracDerFun_div D _ _ hb1,
      p2A_fracDerFun_div D _ _ hd1]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul]
    field_simp
    ring

/-- The extended derivation restricts to the given one on the domain. -/
theorem p2A_fracDer_algebraMap (D : Derivation R A A) (a : A) :
    p2A_fracDer D (algebraMap A (FractionRing A) a) = algebraMap A (FractionRing A) (D a) := by
  change p2A_fracDerFun D _ = _
  have h := p2A_fracDerFun_div D a 1 one_ne_zero
  simpa using h

end FracDer

/-- A derivation of a field `K` over some base ring, regarded as a `ℤ`-derivation of `K` (the
form used by `p2PV_constants`, `p2PV_dGal` and `p2PV_IsPicardVessiot`). -/
def p2A_intDer {R K : Type*} [CommRing R] [Field K] [Algebra R K] (D : Derivation R K K) :
    Derivation ℤ K K where
  toLinearMap := D.toLinearMap.toAddMonoidHom.toIntLinearMap
  map_one_eq_zero' := D.map_one_eq_zero
  leibniz' := D.leibniz

/-- `p2A_intDer D` is the same map as `D`. -/
theorem p2A_intDer_apply {R K : Type*} [CommRing R] [Field K] [Algebra R K]
    (D : Derivation R K K) (x : K) : p2A_intDer D x = D x := rfl

/-! ### The fields `L = k(z_v)` and `E^* = k(z_v^q)`, the derivations `δ_v` -/

section Setting

variable (k : Type*) [Field k] (Λ : Type*)

/-- The field `L_G = k(z_v : v ∈ Λ)` of (eq:kummer-fields), with the `z_v` algebraically
independent over `k`: the fraction field of the polynomial ring `k[z_v : v ∈ Λ]`. -/
abbrev p2A_L : Type _ := FractionRing (MvPolynomial Λ k)

variable {Λ}

/-- The generator `z_v` of `L_G = k(z_v : v ∈ Λ)`. -/
def p2A_z (v : Λ) : p2A_L k Λ :=
  algebraMap (MvPolynomial Λ k) (p2A_L k Λ) (MvPolynomial.X v)

/-- The generators `z_v` are nonzero. -/
theorem p2A_z_ne_zero (v : Λ) : p2A_z k v ≠ 0 := by
  rw [p2A_z, Ne, map_eq_zero_iff _ (IsFractionRing.injective (MvPolynomial Λ k) (p2A_L k Λ))]
  exact MvPolynomial.X_ne_zero v

variable (Λ)

/-- The base field `E_G^* = k(u_v : v ∈ Λ)`, `u_v = z_v^q`, of (eq:kummer-fields): the subfield
of `L_G` generated over `k` by the `q`-th powers of the `z_v` (the paper has `q = 7`). -/
def p2A_Estar (q : ℕ) : IntermediateField k (p2A_L k Λ) :=
  IntermediateField.adjoin k (Set.range fun v : Λ => p2A_z k v ^ q)

variable {Λ}

/-- The Euler derivation `δ_v = z_v ∂/∂z_v` of `L_G` (eq:kummer-euler), as a `k`-derivation: the
extension to the fraction field of `X_v ∂/∂X_v` on the polynomial ring. -/
def p2A_deltaK (v : Λ) : Derivation k (p2A_L k Λ) (p2A_L k Λ) :=
  p2A_fracDer ((MvPolynomial.X v : MvPolynomial Λ k) • MvPolynomial.pderiv v)

/-- The Euler derivation `δ_v = z_v ∂/∂z_v` of `L_G` (eq:kummer-euler), as a `ℤ`-derivation of
the field `L_G` (`p2A_intDer` of the `k`-derivation `p2A_deltaK k v`). -/
def p2A_delta (v : Λ) := p2A_intDer (p2A_deltaK k v)

/-- The two forms of the Euler derivation are the same map. -/
theorem p2A_delta_apply (v : Λ) (x : p2A_L k Λ) : p2A_delta k v x = p2A_deltaK k v x := rfl

/-- `δ_v` on a polynomial: `δ_v p = z_v ∂p/∂z_v`. -/
theorem p2A_deltaK_algebraMap (v : Λ) (p : MvPolynomial Λ k) :
    p2A_deltaK k v (algebraMap (MvPolynomial Λ k) (p2A_L k Λ) p) =
      p2A_z k v * algebraMap (MvPolynomial Λ k) (p2A_L k Λ) (MvPolynomial.pderiv v p) := by
  rw [p2A_deltaK, p2A_fracDer_algebraMap, smul_apply, smul_eq_mul, map_mul, p2A_z]

/-- (eq:kummer-euler) `δ_v z_w = 1_{v = w} z_w`, for the `k`-derivation. -/
theorem p2A_deltaK_z [DecidableEq Λ] (v w : Λ) :
    p2A_deltaK k v (p2A_z k w) = if v = w then p2A_z k w else 0 := by
  rw [p2A_z, p2A_deltaK_algebraMap, MvPolynomial.pderiv_X]
  by_cases h : v = w
  · subst h
    simp [p2A_z]
  · simp [h]

/-- A `k`-derivation of `L_G` is determined by its values on the generators `z_v`. -/
theorem p2A_derivation_ext {D₁ D₂ : Derivation k (p2A_L k Λ) (p2A_L k Λ)}
    (h : ∀ v, D₁ (p2A_z k v) = D₂ (p2A_z k v)) : D₁ = D₂ := by
  have h1 : D₁.compAlgebraMap (MvPolynomial Λ k) = D₂.compAlgebraMap (MvPolynomial Λ k) := by
    apply MvPolynomial.derivation_ext
    intro v
    exact h v
  ext x
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial Λ k) x
  have ha := DFunLike.congr_fun h1 a
  have hb := DFunLike.congr_fun h1 b
  simp only [Derivation.compAlgebraMap_apply] at ha hb
  rw [Derivation.leibniz_div, Derivation.leibniz_div, ha, hb]

/-- The derivations `δ_v` commute. -/
theorem p2A_deltaK_comm (v w : Λ) (x : p2A_L k Λ) :
    p2A_deltaK k v (p2A_deltaK k w x) = p2A_deltaK k w (p2A_deltaK k v x) := by
  classical
  have h : ⁅p2A_deltaK k v, p2A_deltaK k w⁆ = 0 := by
    apply p2A_derivation_ext
    intro u
    rw [Derivation.commutator_apply, p2A_deltaK_z, p2A_deltaK_z]
    by_cases h1 : w = u <;> by_cases h2 : v = u <;> simp [h1, h2, p2A_deltaK_z]
  have h2 := DFunLike.congr_fun h x
  rw [Derivation.commutator_apply] at h2
  exact sub_eq_zero.mp (by simpa using h2)

variable (Λ) in
/-- The matrix `P_v` of the system (eq:vertex-system): `(P_v)_{ij} = 1_{i = j = v}`. -/
def p2A_P (F : Type*) [Zero F] [One F] [DecidableEq Λ] (v : Λ) : Matrix Λ Λ F :=
  Matrix.of fun i j => if i = v ∧ j = v then 1 else 0

variable (Λ) in
/-- The fundamental matrix `Y = diag(z_v : v ∈ Λ)` of (eq:kummer-matrix). -/
def p2A_Y [DecidableEq Λ] : Matrix Λ Λ (p2A_L k Λ) := Matrix.diagonal (p2A_z k)

variable (Λ) in
/-- The normalized trace `T_q = q^{-V} Tr_{L/E^*}`, `V = |Λ|` (the left-hand side of
(eq:projection); `T_q` in Theorem `thm:trace4`). -/
def p2A_Tq [Fintype Λ] (q : ℕ) (x : p2A_L k Λ) : p2A_Estar k Λ q :=
  ((q : p2A_Estar k Λ q)⁻¹) ^ Fintype.card Λ * Algebra.trace (p2A_Estar k Λ q) (p2A_L k Λ) x

end Setting

/-! ### The automorphisms `z_v ↦ c_v z_v` -/

section Automorphisms

variable (k : Type*) [Field k] {Λ : Type*}

/-- The substitution `z_v ↦ c_v z_v` on the polynomial ring. -/
def p2A_scalePoly (c : Λ → k) : MvPolynomial Λ k →ₐ[k] MvPolynomial Λ k :=
  MvPolynomial.aeval fun v => MvPolynomial.C (c v) * MvPolynomial.X v

/-- Substitutions compose by multiplying the factors. -/
theorem p2A_scalePoly_comp (c c' : Λ → k) :
    (p2A_scalePoly k c).comp (p2A_scalePoly k c') = p2A_scalePoly k (c * c') := by
  apply MvPolynomial.algHom_ext
  intro v
  simp only [p2A_scalePoly, AlgHom.comp_apply, MvPolynomial.aeval_X, map_mul,
    MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, Pi.mul_apply]
  ring

/-- The substitution by the factors `1` is the identity. -/
theorem p2A_scalePoly_one : p2A_scalePoly k (1 : Λ → k) = AlgHom.id k (MvPolynomial Λ k) := by
  apply MvPolynomial.algHom_ext
  intro v
  simp [p2A_scalePoly]

/-- The substitution `z_v ↦ c_v z_v` for invertible factors, an automorphism of the polynomial
ring. -/
def p2A_scaleEquiv (c : Λ → kˣ) : MvPolynomial Λ k ≃ₐ[k] MvPolynomial Λ k :=
  AlgEquiv.ofAlgHom (p2A_scalePoly k fun v => (c v : k))
    (p2A_scalePoly k fun v => ((c v)⁻¹ : kˣ))
    (by
      rw [p2A_scalePoly_comp, ← p2A_scalePoly_one]
      congr 1
      funext v
      simp)
    (by
      rw [p2A_scalePoly_comp, ← p2A_scalePoly_one]
      congr 1
      funext v
      simp)

/-- The automorphism `τ_c : z_v ↦ c_v z_v` of `L_G = k(z_v)` over `k`. -/
def p2A_tau (c : Λ → kˣ) : p2A_L k Λ ≃ₐ[k] p2A_L k Λ :=
  IsFractionRing.algEquivOfAlgEquiv (p2A_scaleEquiv k c)

/-- `τ_c (z_v) = c_v z_v`. -/
theorem p2A_tau_z (c : Λ → kˣ) (v : Λ) :
    p2A_tau k c (p2A_z k v) = algebraMap k (p2A_L k Λ) (c v) * p2A_z k v := by
  rw [p2A_tau, p2A_z, IsFractionRing.algEquivOfAlgEquiv_algebraMap]
  simp only [p2A_scaleEquiv, AlgEquiv.ofAlgHom_apply, p2A_scalePoly, MvPolynomial.aeval_X,
    map_mul]
  rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]

/-- `τ_c` fixes `E^* = k(z_v^q)` pointwise when every `c_v` is a `q`-th root of unity. -/
theorem p2A_tau_fix (q : ℕ) (c : Λ → kˣ) (hc : ∀ v, c v ^ q = 1) (x : p2A_L k Λ)
    (hx : x ∈ p2A_Estar k Λ q) : p2A_tau k c x = x := by
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    simp only [map_pow, p2A_tau_z, mul_pow]
    rw [← map_pow, ← Units.val_pow_eq_pow_val, hc v, Units.val_one, map_one, one_mul]
  | algebraMap x => exact (p2A_tau k c).commutes x
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | inv x _ hx => rw [map_inv₀, hx]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]

/-- The automorphism `σ_j : z_v ↦ ζ^{j_v} z_v`, `j ∈ (ℤ/q)^Λ`, of (eq:kummer-action), as an
automorphism of `L_G` over `E_G^* = k(z_v^q)`. -/
def p2A_sigma {q : ℕ} [NeZero q] {ζ : k} (hζ : IsPrimitiveRoot ζ q) (j : Λ → ZMod q) :
    p2A_L k Λ ≃ₐ[p2A_Estar k Λ q] p2A_L k Λ :=
  AlgEquiv.ofCommutes
    (p2A_tau k fun v => (hζ.isUnit (NeZero.ne q)).unit ^ (j v).val).toRingEquiv (by
      intro e
      refine p2A_tau_fix k q _ ?_ _ e.2
      intro v
      rw [← pow_mul, mul_comm, pow_mul]
      have h1 : (hζ.isUnit (NeZero.ne q)).unit ^ q = 1 := by
        apply Units.ext
        rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, hζ.pow_eq_one, Units.val_one]
      rw [h1, one_pow])

end Automorphisms

/-! ### Laurent polynomials -/

section Laurent

variable (k : Type*) [Field k] {Λ : Type*} [Fintype Λ]

/-- The Laurent monomial `z^r = ∏_v z_v^{r_v}`, `r ∈ ℤ^Λ`, an element of `L_G`. -/
def p2A_zmon (r : Λ → ℤ) : p2A_L k Λ := ∏ v, p2A_z k v ^ r v

/-- `z^0 = 1`. -/
theorem p2A_zmon_zero : p2A_zmon k (0 : Λ → ℤ) = 1 := by
  simp [p2A_zmon]

/-- `z^{r + s} = z^r z^s`. -/
theorem p2A_zmon_add (r s : Λ → ℤ) : p2A_zmon k (r + s) = p2A_zmon k r * p2A_zmon k s := by
  simp only [p2A_zmon, Pi.add_apply, zpow_add₀ (p2A_z_ne_zero k _), Finset.prod_mul_distrib]

variable (Λ) in
/-- The embedding of the Laurent polynomial ring `k[z_v^{±1}]`, modelled as the additive monoid
algebra of `ℤ^Λ`, into `L_G = k(z_v)`: the monomial with exponent `r` goes to `z^r`. -/
def p2A_laurent : AddMonoidAlgebra k (Λ → ℤ) →ₐ[k] p2A_L k Λ :=
  AddMonoidAlgebra.lift k (p2A_L k Λ) (Λ → ℤ)
    { toFun := fun r => p2A_zmon k (Multiplicative.toAdd r)
      map_one' := p2A_zmon_zero k
      map_mul' := fun _ _ => p2A_zmon_add k _ _ }

end Laurent

section LaurentRing

variable {R : Type*} [CommRing R] {Λ : Type*}

/-- The constant term `CT_z f` of a Laurent polynomial in the variables `z_v`. -/
def p2A_CT (f : AddMonoidAlgebra R (Λ → ℤ)) : R := f.coeff 0

/-- The part of a Laurent polynomial whose exponents `r_v` are all divisible by `q`. -/
def p2A_qpart (q : ℕ) (f : AddMonoidAlgebra R (Λ → ℤ)) : AddMonoidAlgebra R (Λ → ℤ) :=
  AddMonoidAlgebra.ofCoeff
    (letI := Classical.decPred fun r : Λ → ℤ => ∀ v, (q : ℤ) ∣ r v
     f.coeff.filter fun r => ∀ v, (q : ℤ) ∣ r v)

/-- The exponents of the Laurent polynomial `f` lie in the box `|r_v| ≤ d_v`. -/
def p2A_InBox (d : Λ → ℕ) (f : AddMonoidAlgebra R (Λ → ℤ)) : Prop :=
  ∀ r, f.coeff r ≠ 0 → ∀ v, |r v| ≤ (d v : ℤ)

end LaurentRing

/-! ### Graphs given by a family of bonds -/

section Graph

variable {Λ B : Type*} [Fintype Λ] [DecidableEq Λ] [Fintype B]

/-- The degree `d_v` of the vertex `v` in the graph with bonds `b : B` joining `src b` and
`dst b`; a loop counts twice. -/
def p2A_deg (src dst : B → Λ) (v : Λ) : ℕ :=
  (Finset.univ.filter fun b => src b = v).card + (Finset.univ.filter fun b => dst b = v).card

/-- The bonds with both ends in `S`; the cardinality is `e_G(S)`. -/
def p2A_inner (src dst : B → Λ) (S : Finset Λ) : Finset B :=
  Finset.univ.filter fun b => src b ∈ S ∧ dst b ∈ S

/-- The Laurent polynomial of (eq:incidence-product) with vertex activities `a_v` and bond
weights `w_b`,
`Φ = ∏_v (1 + a_v z_v^{-d_v}) ∏_b (1 + z_{src b} + z_{dst b} + w_b z_{src b} z_{dst b})`,
over a commutative ring `R`. -/
def p2A_PhiL {R : Type*} [CommRing R] (src dst : B → Λ) (a : Λ → R) (w : B → R) :
    AddMonoidAlgebra R (Λ → ℤ) :=
  (∏ v, (1 + AddMonoidAlgebra.single (-(p2A_deg src dst v : ℤ) • Pi.single v (1 : ℤ)) (a v))) *
    ∏ b, (1 + AddMonoidAlgebra.single (Pi.single (src b) (1 : ℤ)) 1 +
      AddMonoidAlgebra.single (Pi.single (dst b) (1 : ℤ)) 1 +
      AddMonoidAlgebra.single (Pi.single (src b) (1 : ℤ) + Pi.single (dst b) 1) (w b))

/-- The product (eq:incidence-product) in the field `L_G = k(z_v)`,
`Φ_G = ∏_v (1 + a_v z_v^{-d_v}) ∏_b (1 + z_{src b} + z_{dst b} + w_b z_{src b} z_{dst b})`
(the paper: `a_v = t y³`, `w_b = y⁻¹`). -/
def p2A_Phi {k : Type*} [Field k] (src dst : B → Λ) (a : Λ → k) (w : B → k) : p2A_L k Λ :=
  (∏ v, (1 + algebraMap k (p2A_L k Λ) (a v) * (p2A_z k v ^ p2A_deg src dst v)⁻¹)) *
    ∏ b, (1 + p2A_z k (src b) + p2A_z k (dst b) +
      algebraMap k (p2A_L k Λ) (w b) * p2A_z k (src b) * p2A_z k (dst b))

/-- The normalized partition function in its second form (eq:Qdef),
`Q_G = Σ_{S ⊆ Λ} ∏_{v ∈ S} a_v ∏_{b ⊆ S} w_b`. -/
def p2A_QG {R : Type*} [CommRing R] (src dst : B → Λ) (a : Λ → R) (w : B → R) : R :=
  ∑ S : Finset Λ, (∏ v ∈ S, a v) * ∏ b ∈ p2A_inner src dst S, w b

/-- The normalized partition function in its first form (eq:Qdef),
`Q_G(t, y) = Σ_{S ⊆ Λ} t^{|S|} y^{3|S| - e_G(S)}`, a polynomial in `t` with coefficients in
`ℤ[y]` (the conventions of `exAH_Q`). -/
def p2A_QZ (src dst : B → Λ) : (ℤ[X])[X] :=
  ∑ S : Finset Λ,
    Polynomial.monomial S.card ((Polynomial.X : ℤ[X]) ^ (3 * S.card - (p2A_inner src dst S).card))

/-- The sum over the phases of (eq:explicitQ),
`Σ_{j ∈ (ℤ/q)^Λ} ∏_v (1 + a_v ζ^{-d_v j_v}) ∏_b (1 + ζ^{j_s} + ζ^{j_t} + w_b ζ^{j_s + j_t})`. -/
def p2A_explicit {k : Type*} [Field k] (q : ℕ) [NeZero q] (ζ : k) (src dst : B → Λ) (a : Λ → k)
    (w : B → k) : k :=
  ∑ j : Λ → ZMod q,
    (∏ v, (1 + a v * (ζ ^ (p2A_deg src dst v * (j v).val))⁻¹)) *
      ∏ b, (1 + ζ ^ (j (src b)).val + ζ ^ (j (dst b)).val +
        w b * ζ ^ ((j (src b)).val + (j (dst b)).val))

end Graph

/-- Evaluation of a polynomial of `(ℤ[y])[t]` at a point `(t, y)` of a commutative ring. -/
def p2A_ev {R : Type*} [CommRing R] (t y : R) : (ℤ[X])[X] →+* R :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (Int.castRingHom R) y) t

/-! ### The differential projector -/

section Projector

variable (k : Type*) [Field k] {Λ : Type*}

/-- The polynomial `Π(X) = ∏_{j=1}^{d} (1 - X²/j²)` of the proof of Theorem `thm:kummer`. -/
def p2A_Pi (d : ℕ) : k[X] :=
  ∏ j ∈ Finset.Icc 1 d, (1 - Polynomial.C (((j : k) ^ 2)⁻¹) * Polynomial.X ^ 2)

/-- Polynomials in commuting elements commute. -/
theorem p2A_commute_aeval {A : Type*} [Ring A] [Algebra k A] {x y : A} (h : Commute x y)
    (p p' : k[X]) : Commute (Polynomial.aeval x p) (Polynomial.aeval y p') := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr =>
    rw [map_add]
    exact hp.add_left hr
  | monomial n c =>
    induction p' using Polynomial.induction_on' with
    | add p r hp hr =>
      rw [map_add]
      exact hp.add_right hr
    | monomial m c' =>
      rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial]
      exact ((Algebra.commute_algebraMap_left c _).mul_left
        ((Algebra.commute_algebraMap_right c' _).mul_right (h.pow_pow n m)))

/-- The operator `Π_v(δ_v) = ∏_{j=1}^{d_v} (1 - δ_v²/j²)` on `L_G`, for the degrees `d`. -/
def p2A_PiOp (d : Λ → ℕ) (v : Λ) : Module.End k (p2A_L k Λ) :=
  Polynomial.aeval (p2A_deltaK k v : Module.End k (p2A_L k Λ)) (p2A_Pi k (d v))

/-- The operators `Π_v(δ_v)` commute. -/
theorem p2A_PiOp_commute (d : Λ → ℕ) (v w : Λ) :
    Commute (p2A_PiOp k d v) (p2A_PiOp k d w) := by
  apply p2A_commute_aeval
  apply LinearMap.ext
  intro x
  exact p2A_deltaK_comm k v w x

/-- The differential projector `∏_{v ∈ Λ} ∏_{j=1}^{d_v} (1 - δ_v²/j²)` of
(eq:vertex-projector), the product of the commuting operators `Π_v(δ_v)`. -/
def p2A_projector [Fintype Λ] (d : Λ → ℕ) : Module.End k (p2A_L k Λ) :=
  Finset.univ.noncommProd (p2A_PiOp k d) (fun v _ w _ _ => p2A_PiOp_commute k d v w)

end Projector

/-! ### Simple graphs -/

section SimpleGraphDefs

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (G : SimpleGraph Λ) [DecidableRel G.Adj]

/-- One end of each edge of a simple graph (a choice of orientation); the bonds of the graph
are its edges. -/
def p2A_graphSrc : G.edgeSet → Λ := fun e => (Quot.out (e : Sym2 Λ)).1

/-- The other end of each edge of a simple graph. -/
def p2A_graphDst : G.edgeSet → Λ := fun e => (Quot.out (e : Sym2 Λ)).2

/-- The edge factor `1 + z_v + z_w + c z_v z_w` of (eq:local-factors) at the edge `{v, w}`. -/
def p2A_edgeFactor (k : Type*) [Field k] (c : k) : Sym2 Λ → p2A_L k Λ :=
  Sym2.lift ⟨fun x y => 1 + p2A_z k x + p2A_z k y +
    algebraMap k (p2A_L k Λ) c * p2A_z k x * p2A_z k y, fun x y => by ring⟩

/-- The product (eq:incidence-product) of a simple graph `G`,
`Φ_G = ∏_v (1 + a_v z_v^{-d_v}) ∏_{{v,w} ∈ E_G} (1 + z_v + z_w + w_{vw} z_v z_w)`. -/
def p2A_PhiGraph {k : Type*} [Field k] (a : Λ → k) (w : Sym2 Λ → k) : p2A_L k Λ :=
  (∏ v, (1 + algebraMap k (p2A_L k Λ) (a v) * (p2A_z k v ^ G.degree v)⁻¹)) *
    ∏ e ∈ G.edgeFinset, p2A_edgeFactor k (w e) e

/-- The normalized partition function (eq:Qdef) of a simple graph `G`,
`Q_G = Σ_{S ⊆ Λ} ∏_{v ∈ S} a_v ∏_{e ∈ E_G, e ⊆ S} w_e`. -/
def p2A_QGraph {R : Type*} [CommRing R] (a : Λ → R) (w : Sym2 Λ → R) : R :=
  ∑ S : Finset Λ, (∏ v ∈ S, a v) * ∏ e ∈ G.edgeFinset.filter (fun e => e.toFinset ⊆ S), w e

/-- The sum over the phases of (eq:explicitQ) for a simple graph `G`. -/
def p2A_explicitGraph {k : Type*} [Field k] (q : ℕ) [NeZero q] (ζ : k) (a : Λ → k)
    (w : Sym2 Λ → k) : k :=
  ∑ j : Λ → ZMod q,
    (∏ v, (1 + a v * (ζ ^ (G.degree v * (j v).val))⁻¹)) *
      ∏ e ∈ G.edgeFinset, Sym2.lift ⟨fun x y => 1 + ζ ^ (j x).val + ζ ^ (j y).val +
        w e * ζ ^ ((j x).val + (j y).val), fun x y => by ring⟩ e

end SimpleGraphDefs

/-! ### Directional weights (Appendices G and H) -/

section Directional

variable {Λ B : Type*} [Fintype Λ] [DecidableEq Λ] [Fintype B] {d : ℕ}

/-- The vertex activity `t Y_d`, `Y_d = ∏_i y_i`, the same at every vertex. -/
def p2A_dirA {R : Type*} [CommRing R] (t : R) (y : Fin d → R) : Λ → R := fun _ => t * ∏ i, y i

/-- The bond weight `y_i⁻¹` of a bond parallel to the axis `i = dir b`. -/
def p2A_dirW {k : Type*} [Field k] (dir : B → Fin d) (y : Fin d → k) : B → k :=
  fun b => (y (dir b))⁻¹

/-- The normalized partition function (eq:directional-Q),
`Q_G^{(d)}(t, y) = Σ_{S ⊆ Λ} t^{|S|} ∏_i y_i^{p_i(S)}`, `p_i(S) = |S| - e_i(S)`, where `e_i(S)`
counts the bonds in direction `i` with both ends in `S`. -/
def p2A_QDir {R : Type*} [CommRing R] (src dst : B → Λ) (dir : B → Fin d) (t : R)
    (y : Fin d → R) : R :=
  ∑ S : Finset Λ, t ^ S.card *
    ∏ i, y i ^ (S.card - ((p2A_inner src dst S).filter fun b => dir b = i).card)

/-- The Laurent polynomial `Φ_G^{(d)}` of Appendices G and H in the field `k(z_v)`,
`∏_v (1 + t Y_d z_v^{-d_v}) ∏_i ∏_{{v,w} ∈ E_i} (1 + z_v + z_w + y_i⁻¹ z_v z_w)`. -/
def p2A_PhiDir {k : Type*} [Field k] (src dst : B → Λ) (dir : B → Fin d) (t : k)
    (y : Fin d → k) : p2A_L k Λ :=
  p2A_Phi src dst (p2A_dirA t y) (p2A_dirW dir y)

end Directional

/-! ### Lattices -/

section Lattices

/-- The ends of the `3L³` bonds `(x, i) = {x, x + e_i}` of the torus `(ℤ/L)³`: first end. -/
def p2A_torusSrc (L : ℕ) : InfraSite L × Fin 3 → InfraSite L := fun b => b.1

/-- The ends of the bonds `(x, i) = {x, x + e_i}` of the torus `(ℤ/L)³`: second end. -/
def p2A_torusDst (L : ℕ) : InfraSite L × Fin 3 → InfraSite L := fun b => b.1 + infraUnit L b.2

/-- The first end of a bond `(x, i) = {x, x + e_i}` of a finite `V ⊆ ℤ³`. -/
def p2A_siteSrc (V : Finset Site) : {b // b ∈ bonds V} → {x // x ∈ V} := fun b =>
  ⟨b.1.1, (Finset.mem_product.mp (Finset.mem_filter.mp b.2).1).1⟩

/-- The second end of a bond `(x, i) = {x, x + e_i}` of a finite `V ⊆ ℤ³`. -/
def p2A_siteDst (V : Finset Site) : {b // b ∈ bonds V} → {x // x ∈ V} := fun b =>
  ⟨b.1.1 + unitVec b.1.2, (Finset.mem_filter.mp b.2).2⟩

variable {d : ℕ}

/-- The sites of the `d`-dimensional torus with side lengths `N_1, …, N_d`. -/
abbrev p2A_TorusSite (N : Fin d → ℕ) : Type := (i : Fin d) → ZMod (N i)

/-- First end of the bond `(x, i) = {x, x + e_i}` of the `d`-dimensional torus. -/
def p2A_torusdSrc (N : Fin d → ℕ) : p2A_TorusSite N × Fin d → p2A_TorusSite N := fun b => b.1

/-- Second end of the bond `(x, i) = {x, x + e_i}` of the `d`-dimensional torus. -/
def p2A_torusdDst (N : Fin d → ℕ) [∀ i, NeZero (N i)] :
    p2A_TorusSite N × Fin d → p2A_TorusSite N := fun b => b.1 + Pi.single b.2 1

/-- The axis of the bond `(x, i)` of the `d`-dimensional torus. -/
def p2A_torusdDir (N : Fin d → ℕ) : p2A_TorusSite N × Fin d → Fin d := fun b => b.2

/-- The nearest-neighbour bonds `(x, i) = {x, x + e_i}` of a finite `V ⊆ ℤ^d` with both ends in
`V` (for `d = 3` these are the `bonds V` of the library). -/
def p2A_latBonds (V : Finset (Fin d → ℤ)) : Finset ((Fin d → ℤ) × Fin d) :=
  (V ×ˢ Finset.univ).filter fun b => b.1 + Pi.single b.2 1 ∈ V

/-- First end of a bond of a finite `V ⊆ ℤ^d`. -/
def p2A_latSrc (V : Finset (Fin d → ℤ)) : {b // b ∈ p2A_latBonds V} → {x // x ∈ V} := fun b =>
  ⟨b.1.1, (Finset.mem_product.mp (Finset.mem_filter.mp b.2).1).1⟩

/-- Second end of a bond of a finite `V ⊆ ℤ^d`. -/
def p2A_latDst (V : Finset (Fin d → ℤ)) : {b // b ∈ p2A_latBonds V} → {x // x ∈ V} := fun b =>
  ⟨b.1.1 + Pi.single b.1.2 1, (Finset.mem_filter.mp b.2).2⟩

/-- The axis of a bond of a finite `V ⊆ ℤ^d`. -/
def p2A_latDir (V : Finset (Fin d → ℤ)) : {b // b ∈ p2A_latBonds V} → Fin d := fun b => b.1.2

end Lattices

/-! ### The fields of the paper -/

section Fields

/-- A primitive `q`-th root of unity `ζ_q` of the cyclotomic field `ℚ(ζ_q)`. -/
def p2A_zetaQ (q : ℕ) [NeZero q] : CyclotomicField q ℚ :=
  @IsCyclotomicExtension.zeta q _ ℚ (CyclotomicField q ℚ) _ _ (CyclotomicField.algebra q ℚ)
    (CyclotomicField.isCyclotomicExtension q ℚ)

/-- `ζ_q` is a primitive `q`-th root of unity. -/
theorem p2A_zetaQ_spec (q : ℕ) [NeZero q] : IsPrimitiveRoot (p2A_zetaQ q) q :=
  @IsCyclotomicExtension.zeta_spec q _ ℚ (CyclotomicField q ℚ) _ _ (CyclotomicField.algebra q ℚ)
    (CyclotomicField.isCyclotomicExtension q ℚ)

/-- The field of constants `k₀ = ℚ(ζ₇)(t, y)` of (eq:kummer-fields), modelled as the fraction
field of the polynomial ring `(ℚ(ζ₇)[y])[t]`. -/
abbrev p2A_k0 : Type := FractionRing ((CyclotomicField 7 ℚ)[X][X])

/-- The primitive seventh root of unity `ζ = ζ₇` of `k₀`. -/
def p2A_zeta7 : p2A_k0 := algebraMap (CyclotomicField 7 ℚ) p2A_k0 (p2A_zetaQ 7)

/-- The indeterminate `t` (the magnetic fugacity) of `k₀`. -/
def p2A_t0 : p2A_k0 := algebraMap ((CyclotomicField 7 ℚ)[X][X]) p2A_k0 Polynomial.X

/-- The indeterminate `y` of `k₀`. -/
def p2A_y0 : p2A_k0 :=
  algebraMap ((CyclotomicField 7 ℚ)[X][X]) p2A_k0 (Polynomial.C Polynomial.X)

/-- The field `ℚ(ζ_q)(y_1, …, y_d)`: the fraction field of `ℚ(ζ_q)[y_1, …, y_d]`. -/
abbrev p2A_Fd (d q : ℕ) [NeZero q] : Type :=
  FractionRing (MvPolynomial (Fin d) (CyclotomicField q ℚ))

/-- The field `ℚ(ζ_q, t, y_1, …, y_d)` of Theorem `thm:trace4` (`d = 4`), modelled as the
fraction field of `F[t]`, `F = ℚ(ζ_q)(y_1, …, y_d)`. -/
abbrev p2A_kd (d q : ℕ) [NeZero q] : Type := FractionRing ((p2A_Fd d q)[X])

/-- The primitive `q`-th root of unity `ζ_q` of `ℚ(ζ_q, t, y)`. -/
def p2A_zetad (d q : ℕ) [NeZero q] : p2A_kd d q :=
  algebraMap (CyclotomicField q ℚ) (p2A_kd d q) (p2A_zetaQ q)

/-- The indeterminate `t` of `ℚ(ζ_q, t, y)`. -/
def p2A_td (d q : ℕ) [NeZero q] : p2A_kd d q :=
  algebraMap ((p2A_Fd d q)[X]) (p2A_kd d q) Polynomial.X

/-- The indeterminate `y_i` in `F = ℚ(ζ_q)(y_1, …, y_d)`. -/
def p2A_yF (d q : ℕ) [NeZero q] (i : Fin d) : p2A_Fd d q :=
  algebraMap (MvPolynomial (Fin d) (CyclotomicField q ℚ)) (p2A_Fd d q) (MvPolynomial.X i)

/-- The indeterminate `y_i` of `ℚ(ζ_q, t, y)`. -/
def p2A_yd (d q : ℕ) [NeZero q] (i : Fin d) : p2A_kd d q :=
  algebraMap (p2A_Fd d q) (p2A_kd d q) (p2A_yF d q i)

end Fields

end

end Ising3D
