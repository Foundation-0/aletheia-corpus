/- Reading edition
Proves the basic facts statement from the standing context, using multiplicativity of
projective vanishing orders and the additive valuation to describe local membership at
each place.
-/

import P.Arithmetic.D.DerivedImageProgramStatements
import P.Arithmetic.T.TensorBoxesOrthonormalFramesAndDivisorWeights

namespace ArithmeticCore.ValuedFunctionFields.riemannRoch

open Module TensorProduct
open scoped NNReal Classical

theorem basic_facts_hold : RiemannRochStep := by
  intro cl k F _ _ _ _ X
  have hM := cl.existence3
  have hA := cl.dualSpan
  have hloc : ∀ (P : Place5 k F) n f, f ∈ orderFiltration P n ↔ P.OrderAtLeast3 n f := by
    intro P n f
    refine ⟨fun hf => ?_, fun hf => Submodule.subset_span hf⟩
    induction hf using Submodule.span_induction with
    | mem f hf => exact hf
    | zero => exact P.upperTail_zero2 n
    | add f g _ _ hf hg => exact hA k F P n f g hf hg
    | smul c f _ hf =>
      rw [Algebra.smul_def]
      simpa using P.bounded_mul67 hM (P.ordGe_zero_algebraMap cl.valZero c) hf
  refine ⟨hloc, fun E => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · ext f
    rw [cl.spaceMono, Submodule.mem_iInf]
    exact forall_congr' fun P => (hloc P _ f).symm
  · intro E' f hf f' hf'
    rw [cl.spaceMono] at hf hf' ⊢
    intro P
    rw [Finsupp.add_apply, neg_add]
    exact P.bounded_mul67 hM (hf P) (hf' P)
  · intro f
    by_cases hf : f = 0
    · simp [hf, Place5.OrderAtLeast3]
    · refine ((cl.finiteSupport2 k F f hf).union E.support.finite_toSet).subset ?_
      intro P hP
      simp only [Set.mem_setOf_eq] at hP
      by_contra hNonzero
      simp only [Set.mem_union, Set.mem_setOf_eq, Finset.mem_coe, Finsupp.mem_support_iff, not_or,
        not_not] at hNonzero
      obtain ⟨h1, h2⟩ := hNonzero
      exact hP (Or.inr (by omega))
  · intro hg
    have rr := cl.degreeMul k F X E
    have hpos : 0 < finrank k (riemannRochSpace2 k E) := by omega
    have hNonzero : riemannRochSpace2 k E ≠ ⊥ := fun h => by
      rw [h, finrank_bot] at hpos
      exact lt_irrefl 0 hpos
    obtain ⟨f, hf, hfNeZero2⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hNonzero
    exact ⟨f, hf, hfNeZero2⟩
  · intro hg P
    have nb := cl.weightSpec2 k F E P hg
    have : FiniteDimensional k (riemannRochSpace2 k (E - Finsupp.single P 1)) := cl.finiteDim k F _
    have hnot : ¬ riemannRochSpace2 k E ≤ riemannRochSpace2 k (E - Finsupp.single P 1) := fun hle => by
      have := Submodule.finrank_mono hle
      omega
    obtain ⟨f, hf, hf'⟩ := SetLike.not_le_iff_exists.1 hnot
    have hfNeZero2 : f ≠ 0 := fun h => hf' (h ▸ Submodule.zero_mem _)
    refine ⟨f, hf, hfNeZero2, ?_⟩
    rw [cl.spaceMono] at hf hf'
    obtain ⟨Q, hQ⟩ := not_forall.1 hf'
    have hQP : Q = P := by
      by_contra hNonzero
      apply hQ
      simpa [Finsupp.single_apply, Ne.symm hNonzero] using hf Q
    subst hQP
    have h1 := (Q.upperTail_iff_of_ne_zero hfNeZero2).1 (hf Q)
    have h2 : ¬ (-((E - Finsupp.single Q 1 : Divisor2 k F) Q) ≤ Q.order3 f) := fun h => hQ (Or.inr h)
    simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same] at h2
    omega
  · intro f hf hfNeZero2 T
    have hClosure := cl.gluingBound k F f hfNeZero2
    rw [cl.spaceMono] at hf
    have hnn : ∀ P, 0 ≤ (principalDivisor k f + E) P := fun P => by
      rw [Finsupp.add_apply, principal_divisor_apply2 cl.finiteSupport2 hfNeZero2]
      have := (P.upperTail_iff_of_ne_zero hfNeZero2).1 (hf P)
      omega
    have hsum : ∑ P ∈ T, (P.order3 f + E P) = ∑ P ∈ T, (principalDivisor k f + E) P := Finset.sum_congr rfl fun P _ => by
      rw [Finsupp.add_apply, principal_divisor_apply2 cl.finiteSupport2 hfNeZero2]
    have hWeightEq : E.indexWeight = (principalDivisor k f + E).indexWeight := by rw [degree_add3, hClosure, zero_add]
    rw [hsum, hWeightEq]
    calc ∑ P ∈ T, (principalDivisor k f + E) P = ∑ P ∈ T.filter (· ∈ (principalDivisor k f + E).support), (principalDivisor k f + E) P := by
          rw [Finset.sum_filter_of_ne]
          intro P _ h
          exact Finsupp.mem_support_iff.2 h
      _ ≤ ∑ P ∈ (principalDivisor k f + E).support, (principalDivisor k f + E) P :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun P hP => (Finset.mem_filter.1 hP).2) (fun P _ _ => hnn P)
      _ = (principalDivisor k f + E).indexWeight := rfl
  · intro hg P h
    have hb : X.R 1 (-E) = ⊥ := cl.weightGluing k F (1 • X.K + -E) (by
      rw [degree_add3, degree_zsmul2, one_mul, degree_neg2, cl.degreeAdd k F X]
      omega)
    have hSingleton := (cl.diffAux k F X E {P} fun _ => h).2 (by
      intro q hq
      rw [hb, Submodule.mem_bot] at hq
      subst hq
      simp [Frame.residue4, Place5.laurentCoeff, Place5.valuation_order_zero])
    obtain ⟨f, h1, h2⟩ := hSingleton
    exact ⟨f, h1 P (Finset.mem_singleton_self P), fun P' hP' => h2 P' (by simpa using hP')⟩

end ArithmeticCore.ValuedFunctionFields.riemannRoch
