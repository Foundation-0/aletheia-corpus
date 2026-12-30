module

public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.Statements.ThetaSeries

namespace AbcNumberFields.ThetaHeights

open MvPolynomial

variable {g : ℕ}

private theorem siegelHolomorphic_const (a : ℂ) :
    SiegelHolomorphic (fun _ : Matrix (Fin g) (Fin g) ℂ => a) :=
  fun _ _ _ => differentiableAt_const a

private theorem siegelHolomorphic_add {F G : Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : SiegelHolomorphic F) (hG : SiegelHolomorphic G) :
    SiegelHolomorphic (fun τ => F τ + G τ) :=
  fun τ hτ D => (hF τ hτ D).add (hG τ hτ D)

private theorem siegelHolomorphic_mul {F G : Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : SiegelHolomorphic F) (hG : SiegelHolomorphic G) :
    SiegelHolomorphic (fun τ => F τ * G τ) :=
  fun τ hτ D => (hF τ hτ D).mul (hG τ hτ D)

public theorem siegelHolomorphicPolynomial_holds : SiegelHolomorphicPolynomial := by
  intro g σ F hF P
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [aeval_C]
    exact ⟨siegelHolomorphic_const _, continuousOn_const⟩
  | add p q hp hq =>
    simp only [map_add]
    exact ⟨siegelHolomorphic_add hp.1 hq.1, hp.2.add hq.2⟩
  | mul_X p s hp =>
    simp only [map_mul, aeval_X]
    exact ⟨siegelHolomorphic_mul hp.1 (hF s).1, hp.2.mul (hF s).2⟩

end AbcNumberFields.ThetaHeights
