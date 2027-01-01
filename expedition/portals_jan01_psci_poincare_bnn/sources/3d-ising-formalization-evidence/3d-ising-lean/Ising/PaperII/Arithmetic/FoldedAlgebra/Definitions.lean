import Ising.PaperII.Moments.Tori.Definitions

/-!
# Stage P2C: the algebra `A_V`, its folded norm and trace, the formal series (definitions)

Definitions for Theorem `thm:fold` and Theorem `thm:moment` of section 4 of "Differential Galois
theory and the exact free energy of the three-dimensional Ising model" (Paper II,
`sections/04-coefficient-reconstruction.tex`, lines 138-420), for the clauses of section 3.4
(eq:finite-newton, eq:bulk-powers) and section 6 (eq:response-trace) that use them, and for the
Euler-operator steps of the paper's proof of Theorem `thm:integrality` (lines 432-472).

## The field `E` and the algebra `A_V`

* `E = ℚ(y)` is `RatFunc ℚ`, the variable `y` is `RatFunc.X`; `p2C_iota : ℤ[y] → E` and
  `p2C_iotaQ : ℚ[y] → E` are the coefficient maps.
* `p2C_QE L = Q_V(Z, y) ∈ E[Z]`, the image of the torus polynomial `exAH_Q L` (`V = L³`).
* `p2C_A L = E[Z]/(Q_V(Z, y))`, the algebra `A_V` (an `AdjoinRoot`); `p2C_Z L` the class of `Z`,
  `p2C_Zinv L` its inverse, `p2C_alpha L = (2 + Z + Z⁻¹)/(1 - y)`.
* Extension of scalars: for an `E`-algebra `K` the algebra `A_V ⊗_E K` is `K ⊗[E] p2C_A L` with
  its `K`-algebra structure; `p2C_foldElt L K x = 1 - x α` for `x : K`.
* `p2C_BV L n = (2V)⁻¹ Tr_{A_V/E}(αⁿ)`, the paper's `B_{V,n}` (eq:fold);
  `p2C_H L m = H_m[Q_V](y)`, the coefficient of `tᵐ` of `t ∂_t Q_V / Q_V` (eq:Hdef).
* `p2C_normPoly L = Nm(1 - ξ α) ∈ E[ξ]`, the norm over the polynomial ring `E[ξ]`; for every
  `E`-algebra `K` and `x : K` the norm of `1 - x α` over `K` is its value at `x`
  (`p2C_norm_eq_aeval`, file `P2CFold.lean`).
* `p2C_FV L`, `p2C_BVser L`, `p2C_TV L`: the series `𝓕_V` (eq:Fnorm), `𝓑_V` (eq:Bresolvent) and
  `𝒯_V` (eq:response-trace) in `E⟦ξ⟧`, defined by the norm and the trace over the power series
  ring `E⟦ξ⟧` (the "formal expansions at `ξ = 0`").
* `p2C_sSer R = t/(1 + t)²` and `p2C_xiE = (1 - y) t/(1 + t)²`, `p2C_xiQ` (the same over
  `ℚ[y]`): the substitution (eq:magnetic-coordinates) as power series in `t`.

## The zeros over a splitting field

* `p2C_roots L F`: the roots `r_j` of `Q_V` in an extension `F` of `E`, with multiplicity;
  `p2C_alphaRoot F r = (2 + r + r⁻¹)/(1 - y)`, the paper's `α_j`.

## The formal series in two variables

* `p2C_Bser`, `p2C_Fser`: `𝓑 = Σ B_n ξⁿ` and `𝓕 = Σ B_n ξⁿ/n` (eq:Bndef), series in `ξ` over
  `ℚ[y]`, with `B_n = exAE_B n`;
* `p2C_fser`: `f(t, y) = -Σ G_m tᵐ/m` (eq:newton), with `G_m = exAE_q m`;
* `p2C_Cser`: `Σ C_j sʲ/j` with `C_j = exAE_C j = (1 - y)ʲ B_j`.

## The vertex fugacities (Euler operators)

* `p2C_Qmv L`: the polynomial `Q_V(𝐭, y) = Σ_S y^{3|S| - e(S)} ∏_{i ∈ S} t_i` of
  (eq:vertex-fugacity) in the variables `y` (`none`) and `t_i` (`some i`);
* `p2C_theta j = x_j ∂/∂x_j`, the Euler operator of the variable `j` (so `p2C_theta none` is
  `y ∂_y` and `p2C_theta (some i)` is `θ_i`); `p2C_thetaProd S = ∏_{j ∈ S} θ_j`;
* `p2C_opA L = 3 Σ_i θ_i - Σ_{bonds} θ_i θ_j`, the operator `A` of (eq:euler-edges);
* `p2C_yOne`: the substitution `y = 1`; `p2C_diag`: the substitution `t_i = t`, with values
  in `(ℤ[y])[t]`; `p2C_Multiaffine F`: degree at most one in each `t_i`; `p2C_taylorY r Q`: the
  coefficient of `(y - 1)^r` of `Q ∈ (ℤ[y])[t]`.
-/

open Polynomial
open scoped TensorProduct PowerSeries

set_option autoImplicit false

namespace Ising3D

noncomputable section

/-! ### The field `E = ℚ(y)` and the algebra `A_V` -/

/-- The coefficient map `ℚ[y] → E = ℚ(y)`. -/
def p2C_iotaQ : ℚ[X] →+* RatFunc ℚ := algebraMap ℚ[X] (RatFunc ℚ)

/-- The coefficient map `ℤ[y] → E = ℚ(y)`. -/
def p2C_iota : ℤ[X] →+* RatFunc ℚ := p2C_iotaQ.comp (mapRingHom (Int.castRingHom ℚ))

/-- The torus polynomial `Q_V(Z, y)` as a polynomial in `Z` over `E = ℚ(y)`, `V = L³`: the image
of `exAH_Q L` (the paper's `Q_V`, eq:Qdef). -/
def p2C_QE (L : ℕ) [NeZero L] : (RatFunc ℚ)[X] := (exAH_Q L).map p2C_iota

/-- The finite `E`-algebra `A_V = E[Z]/(Q_V(Z, y))` of Theorem `thm:fold`. -/
abbrev p2C_A (L : ℕ) [NeZero L] : Type := AdjoinRoot (p2C_QE L)

/-- The class `Z` of the indeterminate in `A_V`. -/
def p2C_Z (L : ℕ) [NeZero L] : p2C_A L := AdjoinRoot.root (p2C_QE L)

/-- The inverse `Z⁻¹` of the class of the indeterminate in `A_V` (`Z` is invertible:
`p2C_Z_invertible`). -/
def p2C_Zinv (L : ℕ) [NeZero L] : p2C_A L := Ring.inverse (p2C_Z L)

/-- The element `α = (2 + Z + Z⁻¹)/(1 - y)` of `A_V` (Theorem `thm:fold`). -/
def p2C_alpha (L : ℕ) [NeZero L] : p2C_A L :=
  (1 - RatFunc.X : RatFunc ℚ)⁻¹ • (2 + p2C_Z L + p2C_Zinv L)

/-- The element `1 - x α` of the algebra `A_V ⊗_E K` obtained by extension of scalars to an
`E`-algebra `K`, for `x : K`. -/
def p2C_foldElt (L : ℕ) [NeZero L] (K : Type*) [CommRing K] [Algebra (RatFunc ℚ) K] (x : K) :
    K ⊗[RatFunc ℚ] p2C_A L :=
  1 - x ⊗ₜ[RatFunc ℚ] p2C_alpha L

/-- The coefficient `B_{V,n}(y) = (2V)⁻¹ Tr_{A_V/E}(αⁿ)` of (eq:fold), `V = L³`. -/
def p2C_BV (L : ℕ) [NeZero L] (n : ℕ) : RatFunc ℚ :=
  (2 * (L : RatFunc ℚ) ^ 3)⁻¹ * Algebra.trace (RatFunc ℚ) (p2C_A L) (p2C_alpha L ^ n)

/-- The coefficient `H_m[Q_V](y) = [tᵐ] (t ∂_t Q_V)/Q_V` of (eq:Hdef), an element of `E`; the
quotient is taken in `E⟦t⟧`. -/
def p2C_H (L : ℕ) [NeZero L] (m : ℕ) : RatFunc ℚ :=
  PowerSeries.coeff m (PowerSeries.X * d⁄dX (p2C_QE L : PowerSeries (RatFunc ℚ)) *
    (p2C_QE L : PowerSeries (RatFunc ℚ))⁻¹)

/-- The norm `Nm(1 - ξ α)` as a polynomial in `ξ` over `E`: the norm of `1 - ξ α` in
`A_V ⊗_E E[ξ]` over the polynomial ring `E[ξ]`. -/
def p2C_normPoly (L : ℕ) [NeZero L] : (RatFunc ℚ)[X] :=
  Algebra.norm (RatFunc ℚ)[X] (p2C_foldElt L (RatFunc ℚ)[X] X)

/-- The series `𝓕_V(ξ, y) = -(2V)⁻¹ log Nm(1 - ξ α)` of (eq:Fnorm), in `E⟦ξ⟧`: the norm is taken
over the power series ring `E⟦ξ⟧` and `log` is the formal logarithm. -/
def p2C_FV (L : ℕ) [NeZero L] : PowerSeries (RatFunc ℚ) :=
  -((2 * (L : RatFunc ℚ) ^ 3)⁻¹ • PowerSeries.logOf
    (Algebra.norm (PowerSeries (RatFunc ℚ))
      (p2C_foldElt L (PowerSeries (RatFunc ℚ)) PowerSeries.X)))

/-- The series `𝓑_V(ξ, y) = (2V)⁻¹ Tr(ξ α/(1 - ξ α))` of (eq:Bresolvent), in `E⟦ξ⟧`: the trace is
taken over the power series ring `E⟦ξ⟧`, in which `1 - ξ α` is invertible. -/
def p2C_BVser (L : ℕ) [NeZero L] : PowerSeries (RatFunc ℚ) :=
  (2 * (L : RatFunc ℚ) ^ 3)⁻¹ • Algebra.trace (PowerSeries (RatFunc ℚ))
    (PowerSeries (RatFunc ℚ) ⊗[RatFunc ℚ] p2C_A L)
    ((PowerSeries.X ⊗ₜ[RatFunc ℚ] p2C_alpha L) *
      Ring.inverse (p2C_foldElt L (PowerSeries (RatFunc ℚ)) PowerSeries.X))

/-- The normalized trace `𝒯_V(ξ, y) = V⁻¹ Tr((1 - ξ α)⁻¹)` of (eq:response-trace), in `E⟦ξ⟧`. -/
def p2C_TV (L : ℕ) [NeZero L] : PowerSeries (RatFunc ℚ) :=
  ((L : RatFunc ℚ) ^ 3)⁻¹ • Algebra.trace (PowerSeries (RatFunc ℚ))
    (PowerSeries (RatFunc ℚ) ⊗[RatFunc ℚ] p2C_A L)
    (Ring.inverse (p2C_foldElt L (PowerSeries (RatFunc ℚ)) PowerSeries.X))

/-- The series `s(t) = t/(1 + t)²` in `R⟦t⟧`. -/
def p2C_sSer (R : Type*) [CommRing R] : PowerSeries R :=
  PowerSeries.X * PowerSeries.invOfUnit ((1 + PowerSeries.X) ^ 2) 1

/-- The substitution `ξ = (1 - y) t/(1 + t)²` of (eq:magnetic-coordinates) as a power series in
`t` over `E = ℚ(y)`. -/
def p2C_xiE : PowerSeries (RatFunc ℚ) :=
  PowerSeries.C (1 - RatFunc.X : RatFunc ℚ) * p2C_sSer (RatFunc ℚ)

/-- The substitution `ξ = (1 - y) t/(1 + t)²` as a power series in `t` over `ℚ[y]`. -/
def p2C_xiQ : PowerSeries ℚ[X] :=
  PowerSeries.C (1 - X : ℚ[X]) * p2C_sSer ℚ[X]

/-! ### The zeros over a splitting field -/

/-- The roots `r_j` of `Q_V(Z, y)` in an extension `F` of `E`, with multiplicity. -/
def p2C_roots (L : ℕ) [NeZero L] (F : Type*) [Field F] [Algebra (RatFunc ℚ) F] : Multiset F :=
  ((p2C_QE L).map (algebraMap (RatFunc ℚ) F)).roots

/-- The paper's `α_j = (2 + r_j + r_j⁻¹)/(1 - y)` for an element `r` of an extension `F` of
`E`. -/
def p2C_alphaRoot (F : Type*) [Field F] [Algebra (RatFunc ℚ) F] (r : F) : F :=
  (algebraMap (RatFunc ℚ) F (1 - RatFunc.X))⁻¹ * (2 + r + r⁻¹)

/-! ### The formal series in two variables -/

/-- The series `𝓑(ξ, y) = Σ_{n ≥ 1} B_n(y) ξⁿ` of (eq:Bndef), in `ξ` over `ℚ[y]`. -/
def p2C_Bser : PowerSeries ℚ[X] :=
  PowerSeries.mk fun n ↦ if n = 0 then 0 else (exAE_B n).map (Int.castRingHom ℚ)

/-- The series `𝓕(ξ, y) = Σ_{n ≥ 1} B_n(y) ξⁿ/n` of (eq:Bndef), in `ξ` over `ℚ[y]`. -/
def p2C_Fser : PowerSeries ℚ[X] :=
  PowerSeries.mk fun n ↦ if n = 0 then 0 else (n : ℚ)⁻¹ • (exAE_B n).map (Int.castRingHom ℚ)

/-- The series `f(t, y) = -Σ_{m ≥ 1} G_m(y) tᵐ/m` of (eq:newton), in `t` over `ℚ[y]`. -/
def p2C_fser : PowerSeries ℚ[X] :=
  PowerSeries.mk fun m ↦ if m = 0 then 0 else -((m : ℚ)⁻¹ • (exAE_q m).map (Int.castRingHom ℚ))

/-- The series `Σ_{j ≥ 1} C_j(y) sʲ/j` with `C_j = (1 - y)ʲ B_j` (section 6, proof of the
inverse moment transformation), in `s` over `ℚ[y]`. -/
def p2C_Cser : PowerSeries ℚ[X] :=
  PowerSeries.mk fun j ↦ if j = 0 then 0 else (j : ℚ)⁻¹ • (exAE_C j).map (Int.castRingHom ℚ)

/-! ### The vertex fugacities and the Euler operators -/

/-- The polynomial `Q_V(𝐭, y) = Σ_{S ⊆ Λ} y^{3|S| - e(S)} ∏_{i ∈ S} t_i` of (eq:vertex-fugacity)
on the torus of side `L`: the variable `none` is `y`, the variable `some i` is the fugacity `t_i`
of the vertex `i`. -/
def p2C_Qmv (L : ℕ) [NeZero L] : MvPolynomial (Option (InfraSite L)) ℤ :=
  ∑ S : Finset (InfraSite L),
    MvPolynomial.X none ^ (3 * S.card - (exAH_torusBonds L S).card) *
      ∏ i ∈ S, MvPolynomial.X (some i)

/-- The Euler operator `θ_j = x_j ∂/∂x_j` of the variable `j`, a `ℤ`-linear endomorphism of the
polynomial ring. -/
def p2C_theta {σ : Type*} (j : σ) : Module.End ℤ (MvPolynomial σ ℤ) :=
  LinearMap.mulLeft ℤ (MvPolynomial.X j) ∘ₗ
    (MvPolynomial.pderiv (R := ℤ) (σ := σ) j).toLinearMap

/-- A monomial is an eigenvector of the Euler operator `θ_j`, with eigenvalue its exponent of the
variable `j`. -/
theorem p2C_theta_monomial {σ : Type*} (j : σ) (s : σ →₀ ℕ) (a : ℤ) :
    p2C_theta j (MvPolynomial.monomial s a) = (s j : ℤ) • MvPolynomial.monomial s a := by
  classical
  rw [p2C_theta, LinearMap.comp_apply, LinearMap.mulLeft_apply]
  change MvPolynomial.X j * MvPolynomial.pderiv j (MvPolynomial.monomial s a) = _
  rw [MvPolynomial.pderiv_monomial, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
    MvPolynomial.smul_monomial]
  rcases Nat.eq_zero_or_pos (s j) with h | h
  · simp [h]
  · have hs : Finsupp.single j 1 + (s - Finsupp.single j 1) = s := by
      ext k
      rcases eq_or_ne k j with rfl | hk
      · simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.tsub_apply]
        omega
      · simp [Finsupp.single_eq_of_ne hk]
    rw [hs]
    congr 1
    simp [mul_comm]

/-- The Euler operators commute. -/
theorem p2C_theta_commute {σ : Type*} (i j : σ) : Commute (p2C_theta i) (p2C_theta j) := by
  refine MvPolynomial.linearMap_ext fun s ↦ LinearMap.ext fun a ↦ ?_
  change p2C_theta i (p2C_theta j (MvPolynomial.monomial s a)) =
    p2C_theta j (p2C_theta i (MvPolynomial.monomial s a))
  rw [p2C_theta_monomial, p2C_theta_monomial, map_zsmul, map_zsmul, p2C_theta_monomial,
    p2C_theta_monomial, smul_comm]

/-- The product `∏_{j ∈ S} θ_j` of the Euler operators of a finite set of variables. -/
def p2C_thetaProd {σ : Type*} (S : Finset σ) : Module.End ℤ (MvPolynomial σ ℤ) :=
  S.noncommProd (fun j ↦ p2C_theta j) fun i _ j _ _ ↦ p2C_theta_commute i j

/-- The operator `A = 3 Σ_i θ_i - Σ_{{i,j} ∈ E_G} θ_i θ_j` of (eq:euler-edges) on the torus of
side `L`; the bond `(x, d)` joins `x` and `x + e_d`. -/
def p2C_opA (L : ℕ) [NeZero L] : Module.End ℤ (MvPolynomial (Option (InfraSite L)) ℤ) :=
  3 • ∑ x : InfraSite L, p2C_theta (some x) -
    ∑ b : InfraSite L × Fin 3, p2C_theta (some b.1) * p2C_theta (some (b.1 + infraUnit L b.2))

/-- The substitution `y = 1` in a polynomial in `y` and the vertex fugacities. -/
def p2C_yOne (σ : Type*) : MvPolynomial (Option σ) ℤ →ₐ[ℤ] MvPolynomial (Option σ) ℤ :=
  MvPolynomial.aeval fun o ↦ o.elim 1 fun i ↦ MvPolynomial.X (some i)

/-- The substitution `t_i = t` for all vertices: a polynomial in `y` and the vertex fugacities
becomes a polynomial in `t` with coefficients in `ℤ[y]`. -/
def p2C_diag (σ : Type*) : MvPolynomial (Option σ) ℤ →ₐ[ℤ] (ℤ[X])[X] :=
  MvPolynomial.aeval fun o ↦ o.elim (C X) fun _ ↦ X

/-- A polynomial in `y` and the vertex fugacities is multiaffine in the fugacities: every
monomial has degree at most one in each `t_i`. -/
def p2C_Multiaffine {σ : Type*} (F : MvPolynomial (Option σ) ℤ) : Prop :=
  ∀ m ∈ F.support, ∀ i : σ, m (some i) ≤ 1

/-- The coefficient of `(y - 1)^r` of a polynomial in `t` with coefficients in `ℤ[y]`: the
polynomial in `t` whose coefficients are the Taylor coefficients of order `r` at `y = 1`. -/
def p2C_taylorY (r : ℕ) (Q : (ℤ[X])[X]) : ℤ[X] :=
  ∑ k ∈ Finset.range (Q.natDegree + 1), monomial k ((taylor 1 (Q.coeff k)).coeff r)

end

end Ising3D
