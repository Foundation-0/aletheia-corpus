/- Reading edition
Uses complementary power cancellation to recover stage inputs from evaluated cleared
numerators multiplied by the inverse of the common denominator.
-/

import P.Arithmetic.S.StagePolynomialBoundsAndClearingStatements

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta Indices2

namespace StageInputReconstruction

variable {s r g : ℕ} {φ : Type} [Fintype φ] {R : Type} [CommRing R]

theorem eval_cleared_zero_div_eq (hF : ComplementaryPowerCancellation) (P : Wiring s r φ) (𝓛 : RationalPolynomialData (Fin s) r)
    (c : 𝓛.γ → R) (x : SectionInputIndex s r φ → R) (E : R)
    (hden : evaluationHom2 c x (exists_shift_large_norm_denominator P 𝓛 g) * E = 1) (a : Poly 𝓛.γ s r φ) :
    E * evaluationHom2 c x (scaledPoly P 𝓛 g 0 a) = evaluationHom2 c x a := by
  have hE : E * ∏ i, evaluationHom2 c x (stageFactorPoly P 𝓛 i) ^ weight13 g = 1 := by
    rw [exists_shift_large_norm_denominator, map_prod] at hden
    simp only [map_pow] at hden
    rw [mul_comm]
    exact hden
  have h := hF R (FactorIndex s r φ) (fun i => evaluationHom2 c x (stageFactorPoly P 𝓛 i)) (weight13 g) 0 E
    (evaluationHom2 c x a) (fun _ => Nat.zero_le _) hE
  simp only [Pi.zero_apply, Nat.sub_zero, pow_zero, Finset.prod_const_one, mul_one] at h
  rw [scaledPoly, map_mul, map_prod]
  simp only [Pi.zero_apply, Nat.sub_zero, map_pow]
  exact h

end StageInputReconstruction

open StageInputReconstruction in
theorem stage_input_reconstruction : StageInputReconstruction := by
  intro hF s r D W T θ e t g φ _ _ P 𝓛 _ R _ c x E hden z j f
  refine ⟨rfl, ?_⟩
  rintro ((((_ | l) | l) | q) | _ | q) <;>
    simp only [z, Wiring.variableAssignment, clearedRepresentatives, entryNumeratorPoly, Sum.elim_inl, Sum.elim_inr,
      Option.elim_none, Option.elim_some]
  all_goals exact (eval_cleared_zero_div_eq hF P 𝓛 c x E hden _).symm

end ArithmeticCore.FixedDegree2
