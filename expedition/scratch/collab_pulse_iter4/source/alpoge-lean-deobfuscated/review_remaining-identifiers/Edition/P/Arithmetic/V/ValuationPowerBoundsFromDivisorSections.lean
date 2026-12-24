/- Reading edition
Shows that a nonnegative divisor's coefficient at a place is at most its degree. When the
degree is at least twice the genus, a section with the prescribed order exists, giving the
valuation power bounds.
-/

import P.Arithmetic.D.DependencyStatementsForAutomorphismBounds
import P.Arithmetic.R.ReductionMapsAndBranchLocalOrders
import P.Arithmetic.F.FrameDerivationAtUniformizer

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.CurveAutomorphisms

open Module Finset
open scoped NNReal Classical

set_option linter.unusedSectionVars false

namespace DivisorSectionExistence

variable {L K : Type} [Field L] [Field K] [Algebra L K] [IsCurveFunctionField L K]

theorem le_degree_of_nonneg (D : Divisor2 L K) (h : ∀ Q, 0 ≤ D Q) (P : Place5 L K) : D P ≤ D.indexWeight := by
  classical
  unfold Divisor2.indexWeight Finsupp.sum
  by_cases h0 : D P = 0
  · rw [h0]; exact Finset.sum_nonneg fun Q _ => h Q
  · exact Finset.single_le_sum (f := fun Q => D Q) (fun Q _ => h Q) (Finsupp.mem_support_iff.2 h0)

theorem exists_section_order_eq (hC : FunctionFieldInputs) (D : Divisor2 L K) (P : Place5 L K) (h : 2 * (genus2 L K : ℤ) ≤ D.indexWeight) :
    ∃ q ∈ riemannRochSpace2 L D, q ≠ 0 ∧ P.order3 q = -(D P) := by
  have hI := hC.spaceMono
  have hnb := hC.weightSpec2 L K D P h
  have hle : D - Finsupp.single P 1 ≤ D := by
    intro Q
    rw [Finsupp.sub_apply, Finsupp.single_apply]
    split_ifs <;> omega
  have hlt : riemannRochSpace2 L (D - Finsupp.single P 1) < riemannRochSpace2 L D := by
    refine lt_of_le_of_ne (riemann_roch_space_mono hI hle) fun h => ?_
    rw [h] at hnb
    omega
  obtain ⟨q, hqm, hq'⟩ := SetLike.exists_of_lt hlt
  have hq := (hI L K D q).1 hqm
  rw [hI] at hq'
  obtain ⟨Q, hQ⟩ := not_forall.1 hq'
  have hQP : Q = P := by
    by_contra hNonzero
    apply hQ
    have := hq Q
    rwa [Finsupp.sub_apply, Finsupp.single_apply, if_neg (Ne.symm hNonzero), sub_zero]
  rw [hQP] at hQ
  have hqNe16 : q ≠ 0 := fun h => hQ (Or.inl h)
  have hOrderLtNegSub : P.order3 q < -((D - Finsupp.single P 1 : Divisor2 L K) P) := by
    by_contra h
    exact hQ (Or.inr (not_lt.1 h))
  have hOrderBound := (P.upperTail_iff_of_ne_zero hqNe16).1 (hq P)
  rw [Finsupp.sub_apply, Finsupp.single_eq_same] at hOrderLtNegSub
  exact ⟨q, hqm, hqNe16, by omega⟩

end DivisorSectionExistence

theorem valuation_power_bounds_holds : GapSequenceImplication := by
  classical
  intro hC hValuationAux hProjectiveFiltration L K _ _ _ _ X E φ e ζ d s hP P hESpec
  have hI := hC.spaceMono
  have hM := hC.existence3
  have hfr := (hProjectiveFiltration L K X E φ e ζ d s hP).2.1
  have hFiltrationSpec := (hProjectiveFiltration L K X E φ e ζ d s hP).2.2.1
  have : Module.Finite L (X.R 2 E) := hC.finiteDim L K _
  obtain ⟨O', hExtensionAux7, hExtensionSpec4⟩ := (hValuationAux L K P).2 (X.R 2 E) inferInstance
  have hmem : ∀ q, q ∈ X.R 2 E ↔ ∀ Q : Place5 L K, Q.OrderAtLeast3 (-(((2 : ℤ) • X.K + E) Q)) q :=
    fun q => hI L K ((2 : ℤ) • X.K + E) q
  have hpos : ∀ q ∈ X.R 2 E, q ≠ 0 → 1 ≤ P.order3 q + 2 * X.K P + 2 := by
    intro q hq hqNe16
    have := (P.upperTail_iff_of_ne_zero hqNe16).1 ((hmem q).1 hq P)
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hESpec] at this
    omega
  have hMemShiftedImage : ∀ n : ℕ, n ∈ O'.image (fun j => (j + 2 * X.K P + 2).toNat) ↔
      ∃ q ∈ X.R 2 E, q ≠ 0 ∧ P.order3 q + 2 * X.K P + 2 = n := by
    intro n
    rw [Finset.mem_image]
    constructor
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨q, hq, hqNe16, rfl⟩ := (hExtensionSpec4 j).1 hj
      exact ⟨q, hq, hqNe16, (Int.toNat_of_nonneg (by linarith [hpos q hq hqNe16])).symm⟩
    · rintro ⟨q, hq, hqNe16, hEq81⟩
      exact ⟨P.order3 q, (hExtensionSpec4 _).2 ⟨q, hq, hqNe16, rfl⟩, by rw [hEq81]; simp⟩
  have hinj : Set.InjOn (fun j => (j + 2 * X.K P + 2).toNat) O' := by
    intro a ha b hb hab
    obtain ⟨q, hq, hqNe16, rfl⟩ := (hExtensionSpec4 a).1 ha
    obtain ⟨q', hq', hQPrimeNeZero, rfl⟩ := (hExtensionSpec4 b).1 hb
    have h1 := hpos q hq hqNe16
    have h2 := hpos q' hq' hQPrimeNeZero
    have e1 := Int.toNat_of_nonneg (show (0 : ℤ) ≤ P.order3 q + 2 * X.K P + 2 by omega)
    have e2 := Int.toNat_of_nonneg (show (0 : ℤ) ≤ P.order3 q' + 2 * X.K P + 2 by omega)
    have := congrArg (fun n : ℕ => (n : ℤ)) hab
    simp only at this
    rw [e1, e2] at this
    linarith
  refine ⟨O'.image (fun j => (j + 2 * X.K P + 2).toNat), ?_, ?_, ?_, ?_, fun j hj => (hMemShiftedImage j).1 hj⟩
  · rw [Finset.card_image_of_injOn hinj, hExtensionAux7, hfr]
  · intro n hn
    obtain ⟨q, hq, hqNe16, hEq81⟩ := (hMemShiftedImage n).1 hn
    have h1 := hpos q hq hqNe16
    have hGluing3 := hC.gluingBound L K q hqNe16
    have hle := DivisorSectionExistence.le_degree_of_nonneg (principalDivisor L q + ((2 : ℤ) • X.K + E)) (fun Q => by
        have := (Q.upperTail_iff_of_ne_zero hqNe16).1 ((hmem q).1 hq Q)
        rw [Finsupp.add_apply, principal_divisor_apply2 hC.finiteSupport2 hqNe16]
        linarith) P
    rw [Divisor2.degree_add3, hGluing3, zero_add, Finsupp.add_apply, principal_divisor_apply2 hC.finiteSupport2 hqNe16] at hle
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hESpec] at hle
    constructor <;> omega
  · intro j hj1 hJUpper
    rw [hMemShiftedImage]
    have hs1 : Divisor2.indexWeight (Finsupp.single P (1 : ℤ) : Divisor2 L K) = 1 := by simp [Divisor2.indexWeight]
    have hDegree := hP.deg
    obtain ⟨q, hq, hqNe16, hOrderSpec⟩ := DivisorSectionExistence.exists_section_order_eq hC ((2 : ℤ) • X.K + E - ((j : ℤ) - 1) • Finsupp.single P 1) P
      (by rw [Divisor2.degree_sub, Divisor2.degree_zsmul, hs1]; omega)
    refine ⟨q, ?_, hqNe16, ?_⟩
    · refine riemann_roch_space_mono hI ?_ hq
      intro Q
      rw [Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
      split_ifs <;> nlinarith
    · rw [hOrderSpec]
      simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_eq_same, hESpec]
      ring
  · intro hg1
    rw [hMemShiftedImage]
    have h0 : (riemannRochSpace2 L (0 : Divisor2 L K)) ≠ ⊥ := by
      intro h
      have := const_mem_rrSpace_zero (F := K) hI hC.valZero (1 : L)
      rw [h, map_one] at this
      exact one_ne_zero ((Submodule.mem_bot L).1 this)
    have hK0 : riemannRochSpace2 L X.K ≠ ⊥ := by
      intro h
      have hZeroDivisorEq := hC.degreeMul L K X 0
      rw [sub_zero, h, hg1] at hZeroDivisorEq
      simp [Divisor2.indexWeight] at hZeroDivisorEq
      have := hC.finiteDim L K 0
      exact h0 (Submodule.finrank_eq_zero.1 hZeroDivisorEq)
    obtain ⟨ω, hω, hOmegaNeZero⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK0
    have hOmegaSpec := (hI L K X.K ω).1 hω
    have hGluing3 := hC.gluingBound L K ω hOmegaNeZero
    have hle := DivisorSectionExistence.le_degree_of_nonneg (principalDivisor L ω + X.K) (fun Q => by
        have := (Q.upperTail_iff_of_ne_zero hOmegaNeZero).1 (hOmegaSpec Q)
        rw [Finsupp.add_apply, principal_divisor_apply2 hC.finiteSupport2 hOmegaNeZero]
        linarith) P
    rw [Divisor2.degree_add3, hGluing3, zero_add, hC.degreeAdd L K X, hg1, Finsupp.add_apply,
      principal_divisor_apply2 hC.finiteSupport2 hOmegaNeZero] at hle
    have hOmegaAtPlace := (P.upperTail_iff_of_ne_zero hOmegaNeZero).1 (hOmegaSpec P)
    refine ⟨ω ^ 2, ?_, pow_ne_zero _ hOmegaNeZero, ?_⟩
    · rw [hmem]
      intro Q
      rw [Q.upperTail_iff_of_ne_zero (pow_ne_zero _ hOmegaNeZero), Q.order_pow18 hM hOmegaNeZero]
      have := (Q.upperTail_iff_of_ne_zero hOmegaNeZero).1 (hOmegaSpec Q)
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      rcases hP.red Q with h | h <;> rw [h] <;> push_cast <;> linarith
    · rw [P.order_pow18 hM hOmegaNeZero]
      push_cast at hle ⊢
      linarith

end ArithmeticCore.ValuedFunctionFields.CurveAutomorphisms
