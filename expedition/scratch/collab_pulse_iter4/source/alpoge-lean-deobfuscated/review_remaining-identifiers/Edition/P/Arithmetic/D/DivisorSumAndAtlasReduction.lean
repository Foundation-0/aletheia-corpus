/- Reading edition
Shows that summing a nonnegative divisor over any finite set of places stays below its
total weight, and proves the large parameter atlas reduction from curve function field
hypotheses.
-/

import P.Arithmetic.D.DependencyStatementsForAutomorphismBounds
import P.Arithmetic.R.ReductionMapsAndBranchLocalOrders
import P.Arithmetic.F.FrameDerivationAtUniformizer

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.CurveAutomorphisms

open Module Finset
open scoped NNReal Classical

set_option linter.unusedSectionVars false

namespace LargeParameterAtlas

variable {L K : Type} [Field L] [Field K] [Algebra L K] [IsCurveFunctionField L K]

theorem sum_le_weight_of_nonneg (D : Divisor2 L K) (h : ∀ Q, 0 ≤ D Q) (S : Finset (Place5 L K)) :
    ∑ Q ∈ S, D Q ≤ D.indexWeight := by
  classical
  unfold Divisor2.indexWeight Finsupp.sum
  rw [← Finset.sum_filter_ne_zero]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro Q hQ
    exact Finsupp.mem_support_iff.2 (Finset.mem_filter.1 hQ).2
  · intro Q _ _
    exact h Q

end LargeParameterAtlas

theorem large_parameter_atlas_reduction_holds : MultiplicityImplication := by
  classical
  intro hC hCSpec hMatrixInput hMatrixH hValuationAux hFiltration L K _ _ _ _ X E φ e ζ d s hP j
  have hI := hC.spaceMono
  have hM := hC.existence3
  have hfr := (hFiltration L K X E φ e ζ d s hP).2.1
  have hFiltProp := (hFiltration L K X E φ e ζ d s hP).2.2.1
  unfold eigenspaceDim
  by_cases hm : finrank L ↥(X.R 2 E ⊓ (pull X φ).eigenspace (ζ ^ j)) = 0
  · rw [hm]; simp
  have hfo : IsOfFinOrder φ := isOfFinOrder_iff_pow_eq_one.2 ⟨e, hP.pos, hP.pow⟩
  obtain ⟨h, Z, hZSpec, -⟩ := hMatrixH L K φ hfo
  have := hC.liftExt L K
  obtain ⟨P, hPNotMemZ⟩ := Infinite.exists_notMem_finset Z
  have hper : Function.minimalPeriod (act2 φ) P = orderOf φ := by
    by_contra hc
    exact hPNotMemZ ((hZSpec P).2 hc)
  have hFinDim : FiniteDimensional L (X.R 2 E) := hC.finiteDim L K _
  have hFinDimEigen : FiniteDimensional L ↥(X.R 2 E ⊓ (pull X φ).eigenspace (ζ ^ j)) :=
    Submodule.finiteDimensional_of_le inf_le_left
  obtain ⟨O, hOCard, hOMem⟩ := (hValuationAux L K P).2 _ hFinDimEigen
  have hmem : ∀ q, q ∈ X.R 2 E ↔ ∀ Q : Place5 L K, Q.OrderAtLeast3 (-(((2 : ℤ) • X.K + E) Q)) q :=
    fun q => hI L K ((2 : ℤ) • X.K + E) q
  have hLowerBound : ∀ i ∈ O, -(2 * X.K P + E P) ≤ i := by
    intro i hi
    obtain ⟨q, hq, hqNeZero9, rfl⟩ := (hOMem i).1 hi
    have := (P.upperTail_iff_of_ne_zero hqNeZero9).1 ((hmem q).1 (Submodule.mem_inf.1 hq).1 P)
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at this
    exact this
  have hONonempty : O.Nonempty := by
    rw [← Finset.card_pos, hOCard]
    exact Nat.pos_of_ne_zero hm
  have hMaxMem : O.max' hONonempty ∈ O := O.max'_mem hONonempty
  have hcard : (O.card : ℤ) ≤ O.max' hONonempty + (2 * X.K P + E P) + 1 := by
    have hsub : O ⊆ Finset.Icc (-(2 * X.K P + E P)) (O.max' hONonempty) :=
      fun i hi => Finset.mem_Icc.2 ⟨hLowerBound i hi, O.le_max' i hi⟩
    have := Finset.card_le_card hsub
    rw [Int.card_Icc] at this
    omega
  obtain ⟨q, hq, hqNeZero9, hqProp⟩ := (hOMem _).1 hMaxMem
  have hqW := (Submodule.mem_inf.1 hq).1
  have hEigen : pull X φ q = ζ ^ j • q := Module.End.mem_eigenspace_iff.1 (Submodule.mem_inf.1 hq).2
  have hζ : ζ ^ j ≠ 0 := pow_ne_zero _ (hP.prim.ne_zero (Nat.pos_iff_ne_zero.1 hP.pos))
  have hD : ∀ Q, (principalDivisor L q + ((2 : ℤ) • X.K + E)) Q = Q.order3 q + 2 * X.K Q + E Q := by
    intro Q
    rw [Finsupp.add_apply, principal_divisor_apply2 hC.finiteSupport2 hqNeZero9]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    ring
  have hinv : ∀ Q : Place5 L K, (principalDivisor L q + ((2 : ℤ) • X.K + E)) (act2 φ Q) =
      (principalDivisor L q + ((2 : ℤ) • X.K + E)) Q := by
    intro Q
    have h1 := ((hCSpec L K K X X φ).2.2 Q (act2 φ Q) rfl).1 q hqNeZero9
    have h2 : φ q * X.D (φ X.x) ^ 2 = algebraMap L K (ζ ^ j) * q := by
      show pull X φ q = _
      rw [hEigen, Algebra.smul_def]
    rw [h2, (act2 φ Q).order_const_mul hM hC.valZero hζ] at h1
    rw [hD, hD, hP.inv Q]
    linarith
  have hOrbitEq : ∀ i : ℕ, (principalDivisor L q + ((2 : ℤ) • X.K + E)) ((act2 φ)^[i] P) =
      (principalDivisor L q + ((2 : ℤ) • X.K + E)) P := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', hinv, ih]
  have hInjOn : Set.InjOn (fun i => (act2 φ)^[i] P) (Finset.range (orderOf φ) : Set ℕ) := by
    intro a ha b hb hab
    have ha' : a < Function.minimalPeriod (act2 φ) P := by rw [hper]; exact Finset.mem_range.1 ha
    have hb' : b < Function.minimalPeriod (act2 φ) P := by rw [hper]; exact Finset.mem_range.1 hb
    exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod ha' hb').1 hab
  have hD0 : ∀ Q, 0 ≤ (principalDivisor L q + ((2 : ℤ) • X.K + E)) Q := fun Q => by
    have := (Q.upperTail_iff_of_ne_zero hqNeZero9).1 ((hmem q).1 hqW Q)
    rw [hD]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at this
    linarith
  have hSumBound := LargeParameterAtlas.sum_le_weight_of_nonneg _ hD0 ((Finset.range (orderOf φ)).image fun i => (act2 φ)^[i] P)
  rw [Divisor2.degree_add3, hC.gluingBound L K q hqNeZero9, zero_add] at hSumBound
  have hOrbitBound : ∀ Q ∈ (Finset.range (orderOf φ)).image (fun i => (act2 φ)^[i] P),
      ((finrank L ↥(X.R 2 E ⊓ (pull X φ).eigenspace (ζ ^ j)) : ℤ) - 1) ≤
        (principalDivisor L q + ((2 : ℤ) • X.K + E)) Q := by
    intro Q hQ
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hQ
    rw [hOrbitEq i, hD, hqProp]
    omega
  have hCardSum := Finset.card_nsmul_le_sum _ _ _ hOrbitBound
  rw [Finset.card_image_of_injOn hInjOn, Finset.card_range, nsmul_eq_mul] at hCardSum
  have hDeg := hP.deg
  zify at hfr hDeg ⊢
  nlinarith

end ArithmeticCore.ValuedFunctionFields.CurveAutomorphisms
