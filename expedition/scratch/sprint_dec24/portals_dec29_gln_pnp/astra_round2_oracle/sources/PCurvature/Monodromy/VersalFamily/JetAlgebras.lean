import PCurvature.Monodromy.VersalFamily.InverseFunctionTheorem
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
namespace PCurvatureTheory.Monodromy.Versal
open MvPolynomial Function
open RingHom (ker)
variable {τ : Type} [Fintype τ]

open scoped Matrix.Norms.Operator in
theorem exists_normed_quotient {z : τ → ℂ} {k : ℕ} {I} (le : point z ^ k ≤ I) : ∃ (R : Type) (_ : NormedCommRing R) (_ : NormedAlgebra ℂ R)
    (_ : FiniteDimensional ℂ R) (θ : MvPolynomial τ ℂ →ₐ[ℂ] R), Surjective θ ∧ ker θ = I := by
  obtain ⟨R, _, _, θ, onto, h⟩ : ∃ (R : Type) (_ : CommRing R) (_ : Algebra ℂ R) (θ : MvPolynomial τ ℂ →ₐ[ℂ] R), Surjective θ ∧ ker θ = I :=
    ⟨_, inferInstance, inferInstance, Ideal.Quotient.mkₐ ℂ I, Ideal.Quotient.mk_surjective, Ideal.mk_ker⟩
  have := Algebra.FiniteType.of_surjective θ onto
  have : Algebra.IsIntegral ℂ R := ⟨onto.forall.2 fun f => ⟨_, (Polynomial.monic_X_sub_C (f.eval z)).pow k, by
    have : θ _ = 0 := h.ge (le (Ideal.pow_mem_pow (x := f - C (f.eval z)) (by simp [point]) k))
    rw [map_pow, map_sub] at this
    simpa [Polynomial.eval₂_pow] using this⟩⟩
  have fin : Module.Finite ℂ R := Algebra.IsIntegral.finite
  let b := Module.finBasis ℂ R
  let n := NormedCommRing.induced R _ (Algebra.leftMulMatrix b) (Algebra.leftMulMatrix_injective b)
  exact ⟨R, n, NormedAlgebra.induced ℂ R _ (Algebra.leftMulMatrix b), fin, θ, onto, h⟩

variable (τ) in
theorem exists_free [DecidableEq τ] (k : ℕ) :
    ∃ (T : Type) (_ : NormedCommRing T) (_ : NormedAlgebra ℂ T) (_ : FiniteDimensional ℂ T), Nonempty (Free ℂ T τ (k + 2)) := by
  have vars : idealOfVars τ ℂ = point 0 := by
    ext; rw [← pow_one (idealOfVars τ ℂ), mem_pow_idealOfVars_iff']
    simp [point, Finsupp.degree_eq_zero_iff, constantCoeff_eq]
  obtain ⟨T, _, _, fin, μ, onto, h⟩ := exists_normed_quotient (congrArg (· ^ (k + 2)) vars).ge
  obtain ⟨ρ, hρ⟩ : ∃ ρ : T →ₐ[ℂ] ℂ, ∀ f, ρ (μ f) = f.eval 0 :=
    ⟨μ.liftOfSurjective onto (aeval 0) (h.le.trans ((Ideal.pow_le_self (by simp)).trans vars.le)), fun f => AlgHom.liftOfSurjective_apply ..⟩
  obtain ⟨σ, hσ⟩ := μ.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 onto)
  have lin t f : (σ (μ f)).coeff (.single t 1) = (pderiv t f).eval 0 := by
    have := (mem_pow_idealOfVars_iff' ..).1 (h.le ((RingHom.sub_mem_ker_iff μ).2 congr($hσ (μ f)))) (.single t 1) (by simp)
    simpa [sub_eq_zero, constantCoeff_eq, coeff_pderiv] using this
  refine ⟨T, _, _, fin, ⟨μ, ρ, fun t => lcoeff ℂ (.single t 1) ∘ₗ σ, onto, h, ?_, fun t => onto.forall₂.2 fun f g => ?_, fun t s => ?_⟩⟩
  · ext; simp [vars, point, hρ]
  · rw [← map_mul]; simp only [LinearMap.comp_apply, lcoeff_apply, lin, hρ, pderiv_mul]; simp
  · simp [lin, Pi.single_apply, apply_ite constantCoeff]

end PCurvatureTheory.Monodromy.Versal
