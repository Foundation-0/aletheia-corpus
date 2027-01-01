import Ising.PaperII.Arithmetic.CyclotomicNorms.Fixed
import Ising.PaperII.Arithmetic.CyclotomicNorms.Int
import Ising.PaperII.Arithmetic.FoldedAlgebra.Roots

set_option autoImplicit false

/-!
# Paper II: the models of stages B and C are the same

Stage B (`P2B*`) works in the rational function field `E(t)`, `E = ℚ(y)`, with the fixed field
`E(ξ) = p2B_xiField p2B_yc` of the spin reversal `σ : t ↦ t⁻¹` (Theorem `thm:fixed`). Stage C
(`P2C*`) proves the folded norm formula of Theorem `thm:fold` for an arbitrary pair of fields
over `E` with an embedding. This file identifies the objects and states the chain of §4.2
(tex 241–256 of `sections/04-coefficient-reconstruction.tex`) in the model of stage B:

`R_V² = Nm_{E(t)/E(ξ)}(R_V) = Nm_{A_V ⊗_E E(ξ)/E(ξ)}(1 - ξ α)`, `R_V = Q_V(t, y)/(1 + t)^V`,

together with the sentence "the norm of the quadratic extension multiplies the values at `t`
and `t⁻¹`", for an arbitrary field of constants `K` (the paper applies it to a splitting field
`F` of `Q_V` over `E`).
-/

namespace Ising3D

open Polynomial

open scoped TensorProduct PowerSeries

/-- The torus polynomial `Q_V(t, y)` over `E = ℚ(y)` is the same polynomial in stages B and
C. -/
theorem p2Z_QE_eq_QV (L : ℕ) [NeZero L] : p2C_QE L = p2B_QV L := by
  rfl

/-- The coefficient `H_m[Q_V](y) = [tᵐ] (t ∂_t Q_V)/Q_V` of (eq:Hdef) is the same element of
`E` in stages B and C. -/
theorem p2Z_H_eq (L : ℕ) [NeZero L] (m : ℕ) : p2C_H L m = p2B_H (p2B_QV L) m := by
  have hQ : (p2B_QV L).coeff 0 = 1 := (p2B_QV_monic L).2.2
  have hc : PowerSeries.constantCoeff (p2B_QV L : PowerSeries (RatFunc ℚ)) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, hQ]
    exact one_ne_zero
  have h := p2B_logDer_spec (p2B_QV L) hQ
  have h2 : PowerSeries.X * d⁄dX (p2B_QV L : PowerSeries (RatFunc ℚ)) *
      (p2B_QV L : PowerSeries (RatFunc ℚ))⁻¹ = p2B_logDer (p2B_QV L) := by
    symm
    rw [PowerSeries.eq_mul_inv_iff_mul_eq hc, mul_comm, h, Polynomial.coe_mul, Polynomial.coe_X,
      PowerSeries.derivative_coe]
  rw [p2C_H, p2Z_QE_eq_QV, p2B_H, ← h2]

/-- (§4.2, tex 242–244) "The extension `F(t)/F(ξ)` still has degree two … Its norm multiplies
the values at `t` and `t⁻¹`": for every field `K` and every `c ≠ 0`, the norm of `K(t)` over
`K(ξ)`, `ξ = c t/(1 + t)²`, is `f ↦ f · σ(f)`, `σ : t ↦ t⁻¹`. -/
theorem p2Z_quadratic_field_norm {K : Type*} [Field K] (c : K) (hc : c ≠ 0) (f : RatFunc K) :
    ((Algebra.norm (p2B_xiField c) f : p2B_xiField c) : RatFunc K) = f * p2B_sigma K f := by
  classical
  have := p2B_fixed_isGalois c hc
  have := p2B_fixed_finiteDimensional c hc
  have h := Algebra.norm_eq_prod_automorphisms (p2B_xiField c) f
  have hu : (Finset.univ : Finset (RatFunc K ≃ₐ[p2B_xiField c] RatFunc K)) =
      {1, p2B_sigmaXi c} := by
    ext τ
    simpa using p2B_fixed_gal c hc τ
  rw [hu, Finset.prod_pair (p2B_sigmaXi_ne_one c).symm] at h
  exact h

/-- (§4.2, tex 252–256, first equality) `R_V² = Nm_{E(t)/E(ξ)}(R_V)` for
`R_V = Q_V(t, y)/(1 + t)^V`. -/
theorem p2Z_RV_sq_norm (L : ℕ) [NeZero L] :
    ((Algebra.norm (p2B_xiField p2B_yc) (p2B_RV L) : p2B_xiField p2B_yc) :
        RatFunc (RatFunc ℚ)) = p2B_RV L ^ 2 := by
  rw [p2Z_quadratic_field_norm p2B_yc p2B_yc_ne_zero, p2B_RV_sigma, sq]

/-- (Theorem `thm:fold`, (eq:fold), first line, in the model of stage B)
`Nm_{A_V ⊗_E E(ξ)/E(ξ)}(1 - ξ α) = Q_V(t, y)²/(1 + t)^{2V}`, where `E(ξ)` is the fixed field of
Theorem `thm:fixed` inside `E(t)` and `ξ` its generator `(1 - y) t/(1 + t)²`. -/
theorem p2Z_fold_norm_xiField (L : ℕ) [NeZero L] :
    ((Algebra.norm (p2B_xiField p2B_yc)
        (p2C_foldElt L (p2B_xiField p2B_yc)
          (IntermediateField.AdjoinSimple.gen (RatFunc ℚ) (p2B_xi p2B_yc))) :
        p2B_xiField p2B_yc) : RatFunc (RatFunc ℚ)) =
      algebraMap (RatFunc ℚ)[X] (RatFunc (RatFunc ℚ)) (p2B_QV L) ^ 2 /
        (1 + RatFunc.X) ^ (2 * L ^ 3) := by
  have h1 := p2B_one_add_X_ne_zero (RatFunc ℚ)
  have h := p2C_fold_norm L (p2B_xiField p2B_yc) (RatFunc (RatFunc ℚ)) (p2B_xiField p2B_yc).val
    (IntermediateField.AdjoinSimple.gen (RatFunc ℚ) (p2B_xi p2B_yc)) RatFunc.X (by
      change p2B_xi p2B_yc * (1 + RatFunc.X) ^ 2 = _
      rw [p2B_xi, p2B_s, RatFunc.algebraMap_eq_C, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 h1)]
      rfl)
  refine h.trans ?_
  rw [p2Z_QE_eq_QV, ← RatFunc.algebraMap_X, Polynomial.aeval_algebraMap_apply,
    Polynomial.aeval_X_left_apply]

/-- (§4.2, tex 252–256) The chain
`R_V² = Nm_{E(t)/E(ξ)}(R_V) = Nm_{A_V ⊗_E E(ξ)/E(ξ)}(1 - ξ α)`: the quadratic norm of `R_V`
and the norm of `1 - ξ α` over the algebra `A_V` are the same element of `E(ξ)`. -/
theorem p2Z_norm_chain (L : ℕ) [NeZero L] :
    Algebra.norm (p2B_xiField p2B_yc) (p2B_RV L) =
      Algebra.norm (p2B_xiField p2B_yc)
        (p2C_foldElt L (p2B_xiField p2B_yc)
          (IntermediateField.AdjoinSimple.gen (RatFunc ℚ) (p2B_xi p2B_yc))) := by
  apply Subtype.val_injective
  refine (p2Z_RV_sq_norm L).trans ((p2Z_fold_norm_xiField L).trans ?_).symm
  rw [p2B_RV, div_pow, ← pow_mul, mul_comm (L ^ 3) 2]

end Ising3D
