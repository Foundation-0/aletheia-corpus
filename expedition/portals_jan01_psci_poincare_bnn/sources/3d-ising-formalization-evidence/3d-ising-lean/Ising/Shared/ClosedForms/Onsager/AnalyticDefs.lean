import Ising.Shared.ClosedForms.Onsager.Definitions

/-!
# Evaluating Onsager-type integrands on the torus

The characters `z^b ↦ e^{i ⟨b, θ⟩}` of `ℤ^m` and the value `P(t, e^{iθ})` of a polynomial in the
couplings with Laurent-polynomial coefficients in the angles, at real couplings `t` and real
angles `θ`. These are the integrands of the analytic form of the no-Onsager-formula theorem
(`OnsagerAnalytic.lean`).
-/

namespace Ising3D

/-- The character `z^b ↦ e^{i ⟨b, θ⟩}` of `ℤ^m` at the angles `θ`. -/
noncomputable def onsager_character {m : ℕ} (θ : Fin m → ℝ) :
    Multiplicative (Fin m →₀ ℤ) →* ℂ where
  toFun b := Complex.exp (Complex.I * ∑ j, ((Multiplicative.toAdd b j : ℤ) : ℂ) * (θ j : ℂ))
  map_one' := by simp
  map_mul' a b := by
    rw [← Complex.exp_add]
    congr 1
    simp only [toAdd_mul, Finsupp.coe_add, Pi.add_apply, Int.cast_add, add_mul,
      Finset.sum_add_distrib, mul_add]

/-- The value `P(t, e^{iθ})` of a polynomial in the couplings with Laurent-polynomial
coefficients in the angles, at real couplings `t` and angles `θ`. -/
noncomputable def onsager_eval {n m : ℕ} (P : MvPolynomial (Fin n) (onsager_Angle m))
    (t : Fin n → ℝ) (θ : Fin m → ℝ) : ℂ :=
  MvPolynomial.eval₂ (AddMonoidAlgebra.lift ℂ ℂ (Fin m →₀ ℤ) (onsager_character θ)).toRingHom
    (fun d ↦ (t d : ℂ)) P

end Ising3D
