/- Reading edition
Defines an injective realization relating generator substitutions to algebraic number
automorphisms and a root predicate bounding integer polynomial degree and coefficients.
-/

import P.Periods.G.GoodReductionCertificateEnumeration
import P.Periods.C.CompanionAlgebraArithmeticTests

namespace PeriodLatticeRealization.PeriodEncodingEnumeration

open AbelianVarietyGalois BoundedHeightSearch

structure IsGaloisEmbedding {s : ℕ} {f : Fin (s + 1) → ℤ} (Z : Finset (CompanionAlgebra f)) (φ : CompanionAlgebra f →+* AlgNumbers) : Prop where
  injective : Function.Injective φ
  restrict : ∀ γ : RingAut AlgNumbers, ∃ r ∈ Z, ∀ x, γ (φ x) = φ (quadratic_packing_normal_form r x)
  extend : ∀ r ∈ Z, quadratic_packing_normal_form r (companionGenerator f) = r ∧ ∃ γ : RingAut AlgNumbers, ∀ x, γ (φ x) = φ (quadratic_packing_normal_form r x)

def IsHeightBounded (H : ℕ) (z : AlgNumbers) : Prop :=
  ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ H ∧ (∀ i, (P.coeff i).natAbs ≤ H) ∧ Polynomial.aeval z P = 0

end PeriodLatticeRealization.PeriodEncodingEnumeration
