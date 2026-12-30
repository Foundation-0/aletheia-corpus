module
public import Mathlib

@[expose] public section

namespace WittJetsTheory
variable {σ R : Type*} [CommSemiring R]

theorem coeff_zero (m : σ →₀ ℕ) : (0 : MvPolynomial σ R).coeff m = 0 := rfl

theorem coeff_congr (a : σ →₀ ℕ) {P Q : MvPolynomial σ R} (h : P = Q) : P.coeff a = Q.coeff a := by rw [h]

end WittJetsTheory
