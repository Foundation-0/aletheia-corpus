/- Reading edition
Expands the Witt symbol of each relation polynomial, verifies its weight balance, and
derives a truncated identity using a Teichmüller multiple.
-/

import P.Arithmetic.F.FrobeniusLiftDivisibility

noncomputable section
namespace ArithmeticCore.Flat.One
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial HeightElimination ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

namespace RootConstraintExpansion

variable {p : ℕ} [Fact p.Prime] {r m : ℕ}

theorem symbol_relation_poly (f : RelationIndex3 r) :
    Flat.symbol p (m + 1) f.constraintPolynomial =
      wittVariables p (constDepthSucc (Constraint r) m) (PrimeFieldClosure p) (.inr (f, 2)) *
              (wittVariables p (constDepthSucc (Constraint r) m) (PrimeFieldClosure p) (.inl 1) -
                (periodSlopes f.1 : WittVector p (CombinationSystem p (m + 1) (Constraint r))) *
                    wittVariables p (constDepthSucc (Constraint r) m) (PrimeFieldClosure p) (.inl 0)) -
        wittVariables p (constDepthSucc (Constraint r) m) (PrimeFieldClosure p) (.inr (f,
            0)) ^ f.e * wittVariables p (constDepthSucc (Constraint r) m) (PrimeFieldClosure p) (.inr (f, 1)) := by
  rw [Flat.symbol, ← coe_eval₂Hom]
  simp only [RelationIndex3.constraintPolynomial, joinedRays, map_sub, map_mul, map_pow, map_intCast, eval₂Hom_X']

theorem relation_weight_balance2 (f : RelationIndex3 r) : f.e * f.lossWeight 0 + f.lossWeight 1 = f.lossWeight 2 + 1 := by
  obtain ⟨j, _ | i⟩ := f
  · show r * 1 + 2 = r + 1 + 1
    omega
  · show (i + 1 : ℕ) * 4 + (8 * (i + 1 : ℕ) + 9) = 12 * (i + 1 : ℕ) + 8 + 1
    omega

theorem truncate_teichmuller_mul_variable (f : RelationIndex3 r) (w : WittVector p (CombinationSystem p (m + 1) (Constraint r)))
    (hw : WittVector.truncate (m + 1) (wittVariables p (constDepthSucc (Constraint r) m) (PrimeFieldClosure p) (.inr (f, 2)) * w) =
      WittVector.truncate (m + 1)
        (WittVector.teichmuller p ((wittVariables p (constDepthSucc (Constraint r) m) (PrimeFieldClosure p) (.inr (f,
            2))).coeff 0 ^ (m + 1)))) :
    WittVector.truncate (m + 1)
        (WittVector.teichmuller p ((wittVariables p (constDepthSucc (Constraint r) m) (PrimeFieldClosure p) (.inr (f,
            2))).coeff 0 ^ (m + 1)) *
          wittVariables p (constDepthSucc (Constraint r) m) (PrimeFieldClosure p) (.inl 1)) =
      WittVector.truncate (m + 1)
        (WittVector.map C (periodSlopes f.1 : WittVector p (PrimeFieldClosure p)) *
            (WittVector.teichmuller p ((wittVariables p (constDepthSucc (Constraint r) m) (PrimeFieldClosure p) (.inr (f,
                2))).coeff 0 ^ (m + 1)) *
              wittVariables p (constDepthSucc (Constraint r) m) (PrimeFieldClosure p) (.inl 0)) +
          wittVariables p (constDepthSucc (Constraint r) m) (PrimeFieldClosure p) (.inr (f, 0)) ^ f.e *
            (wittVariables p (constDepthSucc (Constraint r) m) (PrimeFieldClosure p) (.inr (f, 1)) * w) +
          Flat.symbol p (m + 1) f.constraintPolynomial * w) := by
  rw [symbol_relation_poly, map_intCast]
  simp only [map_add, map_mul, map_sub, map_pow] at hw ⊢
  rw [← hw]
  ring

end RootConstraintExpansion
end ArithmeticCore.Flat.One
