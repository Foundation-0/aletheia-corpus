import Ising.PaperII.Arithmetic.FoldedAlgebra.Roots
import Ising.PaperII.Supplements.Connections.Glue

/-!
# Stage P2S, part 6a: Theorem `thm:fold` as one statement

Paper II, `sections/04-coefficient-reconstruction.tex`, lines 177-217; problem 5 of the audit of
the main text. Stage C proves the clauses separately; here they are assembled into `p2S_fold`.

Dictionary: `E = ℚ(y) = RatFunc ℚ` with `y = RatFunc.X`; `Q_V(Z, y) = p2C_QE L ∈ E[Z]`, `V = L³`;
`A_V = E[Z]/(Q_V) = p2C_A L`, `Z = p2C_Z L`, `Z⁻¹ = p2C_Zinv L`, `α = p2C_alpha L`;
`A_V ⊗_E K = K ⊗[E] A_V` and `1 - x α = p2C_foldElt L K x` for an `E`-algebra `K`;
`E(ξ)` and `E(t)` are two copies of `RatFunc E` (variable `RatFunc.X`), related by the substitution
`ξ = (1 - y) t/(1 + t)²`; `E⟦ξ⟧ = PowerSeries E`, `E((ξ)) = LaurentSeries E`, and the *formal
expansion at `ξ = 0`* of an element of `E(ξ)` is its image under `p2S_expand : E(ξ) → E((ξ))`, the
ring homomorphism that is the inclusion `E[ξ] ⊂ E⟦ξ⟧ ⊂ E((ξ))` on polynomials.

The functions of (eq:Fnorm), (eq:Bresolvent) are taken in `E(ξ)`: `𝓑_V` is the element
`p2S_calBV L` of `E(ξ)`, and `𝓕_V` is `-(2V)⁻¹` times the formal logarithm of the expansion of the
norm. `p2S_expansion_norm` and `p2S_expansion_calBV` say that the expansions are the power series
`p2C_FV L` and `p2C_BVser L` of stage C, which were defined by extending the scalars to `E⟦ξ⟧`.
-/

open Polynomial TensorProduct

open scoped PowerSeries LaurentSeries

set_option autoImplicit false

universe u

namespace Ising3D

noncomputable section

/-- The formal expansion at `ξ = 0`: the ring homomorphism `E(ξ) → E((ξ))` that extends the
inclusion of the polynomials `E[ξ]` (`p2S_expand_coe`); `E = ℚ(y)`. -/
def p2S_expand : RatFunc (RatFunc ℚ) →+* (RatFunc ℚ)⸨X⸩ :=
  IsFractionRing.lift (FaithfulSMul.algebraMap_injective (RatFunc ℚ)[X] (RatFunc ℚ)⸨X⸩)

/-- The expansion of a polynomial in `ξ` is the polynomial, viewed as a series. -/
theorem p2S_expand_coe (p : (RatFunc ℚ)[X]) :
    p2S_expand (algebraMap (RatFunc ℚ)[X] (RatFunc (RatFunc ℚ)) p) =
      HahnSeries.ofPowerSeries ℤ (RatFunc ℚ) (p : (RatFunc ℚ)⟦X⟧) := by
  rw [p2S_expand, IsFractionRing.lift_algebraMap]
  rfl

/-- `𝓑_V(ξ, y) = (2V)⁻¹ Tr(ξ α/(1 - ξ α))` of (eq:Bresolvent) as an element of `E(ξ)`: the trace of
the algebra `A_V ⊗_E E(ξ)` over `E(ξ)`. The inverse is `Ring.inverse`; the element `1 - ξ α` is
invertible (`p2S_expansion_calBV`). -/
def p2S_calBV (L : ℕ) [NeZero L] : RatFunc (RatFunc ℚ) :=
  (2 * (L : RatFunc (RatFunc ℚ)) ^ 3)⁻¹ * Algebra.trace (RatFunc (RatFunc ℚ))
    (RatFunc (RatFunc ℚ) ⊗[RatFunc ℚ] p2C_A L)
    (((RatFunc.X : RatFunc (RatFunc ℚ)) ⊗ₜ[RatFunc ℚ] p2C_alpha L) *
      Ring.inverse (p2C_foldElt L (RatFunc (RatFunc ℚ)) RatFunc.X))

/-- The formal expansion at `ξ = 0` of the norm of `1 - ξ α` over `E(ξ)` is its norm over `E⟦ξ⟧`, a
power series with constant term one. -/
theorem p2S_expansion_norm (L : ℕ) [NeZero L] :
    p2S_expand
        (Algebra.norm (RatFunc (RatFunc ℚ)) (p2C_foldElt L (RatFunc (RatFunc ℚ)) RatFunc.X)) =
      HahnSeries.ofPowerSeries ℤ (RatFunc ℚ) (Algebra.norm (RatFunc ℚ)⟦X⟧
        (p2C_foldElt L (RatFunc ℚ)⟦X⟧ PowerSeries.X)) ∧
      PowerSeries.constantCoeff (Algebra.norm (RatFunc ℚ)⟦X⟧
        (p2C_foldElt L (RatFunc ℚ)⟦X⟧ PowerSeries.X)) = 1 := by
  constructor
  · rw [p2C_norm_eq_aeval, RatFunc.aeval_X_left_eq_algebraMap, p2S_expand_coe, p2C_norm_series]
  · rw [p2C_norm_series, p2C_normPoly_constantCoeff]

/-- The element `1 - ξ α` of `A_V ⊗_E E(ξ)` is invertible, and the formal expansion at `ξ = 0` of
`𝓑_V = (2V)⁻¹ Tr(ξ α/(1 - ξ α)) ∈ E(ξ)` is the power series `p2C_BVser L` of stage C. -/
theorem p2S_expansion_calBV (L : ℕ) [NeZero L] :
    IsUnit (p2C_foldElt L (RatFunc (RatFunc ℚ)) RatFunc.X) ∧
      p2S_expand (p2S_calBV L) =
        HahnSeries.ofPowerSeries ℤ (RatFunc ℚ) (p2C_BVser L) := by
  have hN0 : aeval (RatFunc.X : RatFunc (RatFunc ℚ)) (p2C_normPoly L) ≠ 0 := by
    rw [RatFunc.aeval_X_left_eq_algebraMap]
    intro h
    have h1 : p2C_normPoly L = 0 :=
      (map_eq_zero_iff _ (IsFractionRing.injective (RatFunc ℚ)[X] (RatFunc (RatFunc ℚ)))).1 h
    have h2 := p2C_normPoly_coeff_zero L
    rw [h1, coeff_zero] at h2
    exact zero_ne_one h2
  have hu := p2C_foldElt_isUnit L (RatFunc (RatFunc ℚ)) RatFunc.X hN0
  refine ⟨hu, ?_⟩
  have h1 := (p2C_resolvent_trace L (RatFunc (RatFunc ℚ)) RatFunc.X _
    (Ring.mul_inverse_cancel _ hu)).1
  have h2 := (p2C_resolvent_trace L (RatFunc ℚ)⟦X⟧ PowerSeries.X _
    (Ring.mul_inverse_cancel _ (p2C_foldElt_series_isUnit L))).1
  have hX : p2S_expand RatFunc.X = HahnSeries.ofPowerSeries ℤ (RatFunc ℚ) PowerSeries.X := by
    rw [← RatFunc.algebraMap_X, p2S_expand_coe, Polynomial.coe_X]
  rw [RatFunc.aeval_X_left_eq_algebraMap, RatFunc.aeval_X_left_eq_algebraMap] at h1
  rw [p2C_aeval_X_series, p2C_aeval_X_series] at h2
  rw [p2S_calBV, p2C_BVser]
  generalize Algebra.trace (RatFunc (RatFunc ℚ)) (RatFunc (RatFunc ℚ) ⊗[RatFunc ℚ] p2C_A L)
    (((RatFunc.X : RatFunc (RatFunc ℚ)) ⊗ₜ[RatFunc ℚ] p2C_alpha L) *
      Ring.inverse (p2C_foldElt L (RatFunc (RatFunc ℚ)) RatFunc.X)) = T at h1 ⊢
  generalize Algebra.trace (RatFunc ℚ)⟦X⟧ ((RatFunc ℚ)⟦X⟧ ⊗[RatFunc ℚ] p2C_A L)
    (((PowerSeries.X : (RatFunc ℚ)⟦X⟧) ⊗ₜ[RatFunc ℚ] p2C_alpha L) *
      Ring.inverse (p2C_foldElt L (RatFunc ℚ)⟦X⟧ PowerSeries.X)) = T' at h2 ⊢
  have h3 := congrArg p2S_expand h1
  have h4 := congrArg (HahnSeries.ofPowerSeries ℤ (RatFunc ℚ)) h2
  rw [map_mul, map_neg, map_mul, p2S_expand_coe, p2S_expand_coe, hX] at h3
  rw [map_mul, map_neg, map_mul] at h4
  have hN : HahnSeries.ofPowerSeries ℤ (RatFunc ℚ)
      ((p2C_normPoly L : (RatFunc ℚ)[X]) : (RatFunc ℚ)⟦X⟧) ≠ 0 := by
    intro h
    have h5 := (map_eq_zero_iff _ HahnSeries.ofPowerSeries_injective).1 h
    have h6 := p2C_normPoly_constantCoeff L
    rw [h5, map_zero] at h6
    exact zero_ne_one h6
  have h7 := mul_right_cancel₀ hN (h3.trans h4.symm)
  have hc : HahnSeries.ofPowerSeries ℤ (RatFunc ℚ)
      (PowerSeries.C ((2 * (L : RatFunc ℚ) ^ 3)⁻¹)) =
      p2S_expand (2 * (L : RatFunc (RatFunc ℚ)) ^ 3)⁻¹ := by
    rw [HahnSeries.ofPowerSeries_C, map_inv₀, map_inv₀, map_mul, map_mul, map_pow, map_pow,
      map_natCast, map_natCast, map_ofNat, map_ofNat]
  rw [map_mul, h7, ← hc, ← map_mul, PowerSeries.smul_eq_C_mul]

/-- **Theorem `thm:fold` (folded norm and trace), as a whole** (`04`, lines 177-217), for every
torus, `V = L³`.

1. `Q_V(0, y) = 1`, so `Z` and `Q_V(Z, y)` are relatively prime and `Z` is invertible in
   `A_V = E[Z]/(Q_V(Z, y))`, with inverse `Z⁻¹`; `α = (2 + Z + Z⁻¹)/(1 - y) ∈ A_V`.
2. (eq:fold), first line: `Nm_{A_V ⊗_E E(ξ)/E(ξ)}(1 - ξ α) = Q_V(t, y)²/(1 + t)^{2V}` under the
   substitution `ξ = (1 - y) t/(1 + t)²`, that is after the unique `E`-embedding `E(ξ) → E(t)` with
   this value at `ξ`; and the same identity with `E(ξ)` the subfield of `E(t)` generated by
   `(1 - y) t/(1 + t)²` (the fixed field of Theorem `thm:fixed`).
3. (eq:fold), second line: `B_{V,n}(y) := (2V)⁻¹ Tr_{A_V/E}(αⁿ) = (2V)⁻¹ Σ_j α_jⁿ` with
   `α_j = (2 + r_j + r_j⁻¹)/(1 - y)`, where `r_j` runs through the `V` roots of `Q_V`, with
   multiplicity, in any extension `F` of `E` in which `Q_V` splits.
4. (eq:Fnorm), (eq:Bresolvent), (eq:foldseries): the formal expansions at `ξ = 0` of
   `𝓕_V = -(2V)⁻¹ log Nm(1 - ξ α)` and `𝓑_V = (2V)⁻¹ Tr(ξ α/(1 - ξ α))` are
   `𝓕_V = Σ_{n ≥ 1} B_{V,n} ξⁿ/n` and `𝓑_V = Σ_{n ≥ 1} B_{V,n} ξⁿ = ξ ∂_ξ 𝓕_V`. Here `N ∈ E⟦ξ⟧`
   is the expansion of the norm, `𝓕` and `𝓑` the two expansions.
5. (eq:fold-log): after substitution of `ξ = (1 - y) t/(1 + t)²`,
   `V⁻¹ log Q_V(t, y) = log(1 + t) - 𝓕_V(ξ, y)` in `E⟦t⟧`. -/
theorem p2S_fold (L : ℕ) [NeZero L] :
    ((p2C_QE L).coeff 0 = 1 ∧ IsCoprime (X : (RatFunc ℚ)[X]) (p2C_QE L) ∧ IsUnit (p2C_Z L) ∧
      p2C_Z L * p2C_Zinv L = 1 ∧
      p2C_alpha L = (1 - RatFunc.X : RatFunc ℚ)⁻¹ • (2 + p2C_Z L + p2C_Zinv L)) ∧
    ((∃! φ : RatFunc (RatFunc ℚ) →ₐ[RatFunc ℚ] RatFunc (RatFunc ℚ),
        φ RatFunc.X = RatFunc.C (1 - RatFunc.X : RatFunc ℚ) * RatFunc.X / (1 + RatFunc.X) ^ 2) ∧
      (∀ φ : RatFunc (RatFunc ℚ) →ₐ[RatFunc ℚ] RatFunc (RatFunc ℚ),
        φ RatFunc.X = RatFunc.C (1 - RatFunc.X : RatFunc ℚ) * RatFunc.X / (1 + RatFunc.X) ^ 2 →
        φ (Algebra.norm (RatFunc (RatFunc ℚ))
            (1 - (RatFunc.X : RatFunc (RatFunc ℚ)) ⊗ₜ[RatFunc ℚ] p2C_alpha L)) =
          algebraMap (RatFunc ℚ)[X] (RatFunc (RatFunc ℚ)) (p2C_QE L) ^ 2 /
            (1 + RatFunc.X) ^ (2 * L ^ 3)) ∧
      ((Algebra.norm (p2B_xiField p2B_yc)
          (1 - IntermediateField.AdjoinSimple.gen (RatFunc ℚ) (p2B_xi p2B_yc) ⊗ₜ[RatFunc ℚ]
            p2C_alpha L) : p2B_xiField p2B_yc) : RatFunc (RatFunc ℚ)) =
        algebraMap (RatFunc ℚ)[X] (RatFunc (RatFunc ℚ)) (p2C_QE L) ^ 2 /
          (1 + RatFunc.X) ^ (2 * L ^ 3)) ∧
    (∀ n : ℕ, p2C_BV L n =
        (2 * (L : RatFunc ℚ) ^ 3)⁻¹ * Algebra.trace (RatFunc ℚ) (p2C_A L) (p2C_alpha L ^ n) ∧
      ∀ (F : Type u) [Field F] [Algebra (RatFunc ℚ) F],
        ((p2C_QE L).map (algebraMap (RatFunc ℚ) F)).Splits →
        Multiset.card ((p2C_QE L).map (algebraMap (RatFunc ℚ) F)).roots = L ^ 3 ∧
        algebraMap (RatFunc ℚ) F (p2C_BV L n) =
          (2 * (L : F) ^ 3)⁻¹ * (((p2C_QE L).map (algebraMap (RatFunc ℚ) F)).roots.map fun r ↦
            ((2 + r + r⁻¹) / (1 - algebraMap (RatFunc ℚ) F RatFunc.X)) ^ n).sum) ∧
    ∃ N 𝓕 𝓑 : (RatFunc ℚ)⟦X⟧,
      (HahnSeries.ofPowerSeries ℤ (RatFunc ℚ) N = p2S_expand
          (Algebra.norm (RatFunc (RatFunc ℚ))
            (1 - (RatFunc.X : RatFunc (RatFunc ℚ)) ⊗ₜ[RatFunc ℚ] p2C_alpha L)) ∧
        PowerSeries.constantCoeff N = 1 ∧
        𝓕 = -((2 * (L : RatFunc ℚ) ^ 3)⁻¹ • PowerSeries.logOf N) ∧
        HahnSeries.ofPowerSeries ℤ (RatFunc ℚ) 𝓑 =
          p2S_expand (p2S_calBV L)) ∧
      (𝓕 = PowerSeries.mk (fun n ↦ if n = 0 then 0 else p2C_BV L n / n) ∧
        𝓑 = PowerSeries.mk (fun n ↦ if n = 0 then 0 else p2C_BV L n) ∧
        𝓑 = PowerSeries.X * d⁄dX 𝓕) ∧
      ((L : RatFunc ℚ) ^ 3)⁻¹ •
          PowerSeries.logOf ((p2C_QE L : (RatFunc ℚ)[X]) : (RatFunc ℚ)⟦X⟧) =
        PowerSeries.log (RatFunc ℚ) - (𝓕.subst p2C_xiE : (RatFunc ℚ)⟦X⟧) := by
  obtain ⟨hcop, hu, hinv, -⟩ := p2C_Z_invertible L
  refine ⟨⟨p2C_QE_coeff_zero L, hcop, hu, hinv, rfl⟩, ⟨p2C_xiHom_exists, fun φ hφ ↦ p2C_fold L φ hφ,
    p2Z_fold_norm_xiField L⟩, fun n ↦ ⟨rfl, fun F _ _ hF ↦ ⟨p2C_roots_card L F hF, ?_⟩⟩, ?_⟩
  · rw [(p2C_BV_roots L F hF n).2]
    congr 2
    refine Multiset.map_congr rfl fun r _ ↦ ?_
    rw [p2C_alphaRoot, map_sub, map_one]
    ring
  · obtain ⟨h1, h2, h3⟩ := p2C_foldseries L
    refine ⟨Algebra.norm (RatFunc ℚ)⟦X⟧ (p2C_foldElt L (RatFunc ℚ)⟦X⟧ PowerSeries.X), p2C_FV L,
      p2C_BVser L, ⟨(p2S_expansion_norm L).1.symm, (p2S_expansion_norm L).2, rfl,
        (p2S_expansion_calBV L).2.symm⟩, ⟨?_, h2, h3⟩, p2C_fold_log L⟩
    rw [h1]
    ext n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    split_ifs
    · rfl
    · ring

end

end Ising3D
