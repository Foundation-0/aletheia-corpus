/- Reading edition
Shows that the Riemann–Roch space of a divisor is trivial under the stated degree
hypothesis, using nonnegativity of degree for effective divisors and principal divisors
having degree zero.
-/

import P.Arithmetic.A.AdelicRiemannRochRoadmap
import P.Arithmetic.F.FrameDerivationAtUniformizer

namespace ArithmeticCore.ValuedFunctionFields

theorem Divisor2.degree_nonneg3 {k F : Type} [Field k] [Field F] [Algebra k F] (D : Divisor2 k F)
    (h : ∀ P, 0 ≤ D P) : 0 ≤ D.indexWeight := by
  unfold Divisor2.indexWeight Finsupp.sum
  exact Finset.sum_nonneg fun P _ => h P

theorem negative_degree_sections_trivial : NegativeDegreeVanishingStep := by
  intro hD hCondition hI hM k F _ _ _ _ E hE
  rw [eq_bot_iff]
  intro f hf
  rw [Submodule.mem_bot]
  by_contra hfNeZero2
  rw [hI k F] at hf
  have hnn : 0 ≤ (principalDivisor k f + E).indexWeight := by
    apply Divisor2.degree_nonneg3
    intro P
    rw [Finsupp.add_apply, principal_divisor_apply2 hCondition hfNeZero2]
    have := (hf P).resolve_left hfNeZero2
    omega
  rw [Divisor2.degree_add3, hD k F f hfNeZero2] at hnn
  omega

end ArithmeticCore.ValuedFunctionFields
