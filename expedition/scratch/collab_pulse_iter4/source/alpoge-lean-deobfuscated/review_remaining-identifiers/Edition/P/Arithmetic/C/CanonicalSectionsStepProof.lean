/- Reading edition
Proves the canonical sections step by combining Riemann–Roch, degree, and principal
divisor facts to compare section spaces for divisors at two distinct places.
-/

import P.Arithmetic.A.AdelicRiemannRochRoadmap
import P.Arithmetic.F.FrameDerivationAtUniformizer
import P.Arithmetic.R.RiemannRochAssemblyFromAxioms

namespace ArithmeticCore.ValuedFunctionFields

open scoped Classical

theorem canonical_sections_step : CanonicalSectionsStep := by
  intro hRadius hDAux hLocalAux hPD hI hDLe hFibreInterp hM hFE hA hC hR k F _ _ _ _ P Q hg hPQ
  set E : Divisor2 k F := Finsupp.single Q 1 - Finsupp.single P 1 with hE
  have hDegZero : E.indexWeight = 0 := by rw [hE, Divisor2.degree_sub, Divisor2.degree_single4, Divisor2.degree_single4]; ring
  have hl := hLocalAux k F E (by rw [hDegZero, hg]; norm_num)
  rw [hDegZero, hg] at hl
  have hNeBot : riemannRochSpace2 k E ≠ ⊥ := by
    intro h; rw [h, finrank_bot] at hl; norm_num at hl
  obtain ⟨x, hxE, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hNeBot
  rw [hI k F] at hxE
  have hValGe : ∀ R : Place5 k F, -(E R) ≤ R.order3 x := fun R => (hxE R).resolve_left hx0
  have hD0 : ∀ R : Place5 k F, (principalDivisor k x + E) R = 0 := by
    have hnn : ∀ R, 0 ≤ (principalDivisor k x + E) R := by
      intro R; rw [Finsupp.add_apply, principal_divisor_apply2 hFibreInterp hx0]; have := hValGe R; omega
    have hsum : (principalDivisor k x + E).indexWeight = 0 := by rw [Divisor2.degree_add3, hDLe k F x hx0, hDegZero]; ring
    intro R
    by_contra hRBound
    have hmem : R ∈ (principalDivisor k x + E).support := Finsupp.mem_support_iff.mpr hRBound
    unfold Divisor2.indexWeight Finsupp.sum at hsum
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun R _ => hnn R)).mp hsum R hmem
    exact hRBound this
  have hOrderEqNeg : ∀ R : Place5 k F, R.order3 x = -(E R) := by
    intro R; have := hD0 R; rw [Finsupp.add_apply, principal_divisor_apply2 hFibreInterp hx0] at this; omega
  have hEP : E P = -1 := by
    rw [hE, Finsupp.sub_apply, Finsupp.single_apply, Finsupp.single_apply, if_neg hPQ.symm, if_pos rfl]; norm_num
  have hEQ : E Q = 1 := by
    rw [hE, Finsupp.sub_apply, Finsupp.single_apply, Finsupp.single_apply, if_pos rfl, if_neg hPQ]; norm_num
  have hEOther : ∀ R, R ≠ P → R ≠ Q → E R = 0 := by
    intro R h1 h2
    rw [hE, Finsupp.sub_apply, Finsupp.single_apply, Finsupp.single_apply, if_neg (Ne.symm h2),
      if_neg (Ne.symm h1)]; norm_num
  have hxP : P.order3 x = 1 := by rw [hOrderEqNeg, hEP]; norm_num
  have hxQ : Q.order3 x = -1 := by rw [hOrderEqNeg, hEQ]
  refine ⟨x, hxP, hxQ, fun R h1 h2 => by rw [hOrderEqNeg, hEOther R h1 h2]; norm_num, ?_⟩
  have hnc : ∀ c : k, x ≠ algebraMap k F c := by
    intro c hc
    have hc0 : c ≠ 0 := by rintro rfl; exact hx0 (by simpa using hc)
    rw [hc, hC k F P c hc0] at hxP
    norm_num at hxP
  obtain ⟨_, hDivEq⟩ := hPD k F x hnc
  have hDivisorEq : principalDivisor k x = Finsupp.single P 1 - Finsupp.single Q 1 := by
    ext R
    rw [principal_divisor_apply2 hFibreInterp hx0, hOrderEqNeg, hE]
    simp only [Finsupp.sub_apply]
    ring
  have hpd : (principalDivisor k x).poleDegree = 1 := by
    rw [hDivisorEq]
    unfold Divisor2.poleDegree
    rw [Finsupp.sum_of_support_subset _ (s := {P, Q}) ?_ _ (fun _ _ => by simp)]
    · rw [Finset.sum_pair hPQ]
      simp [Finsupp.single_apply, hPQ, hPQ.symm]
    · intro R hR
      rw [Finsupp.mem_support_iff] at hR
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra h
      push_neg at h
      apply hR
      simp [Finsupp.single_apply, Ne.symm h.1, Ne.symm h.2]
  rw [hpd] at hDivEq
  exact IntermediateField.finrank_eq_one_iff_eq_top.mp (by exact_mod_cast hDivEq.symm)

end ArithmeticCore.ValuedFunctionFields
