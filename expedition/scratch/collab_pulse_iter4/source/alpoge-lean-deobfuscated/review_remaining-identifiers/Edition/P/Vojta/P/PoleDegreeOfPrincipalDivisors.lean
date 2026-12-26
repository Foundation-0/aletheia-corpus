/- Reading edition
Computes the degree of a function as the total pole multiplicity of its principal divisor,
expresses it as finite sums over supporting places, and shows zero and pole counts agree.
-/

import P.Vojta.C.CurveFunctionFieldDefinabilityInterface

noncomputable section
namespace ArithmeticCore.Vojta.PoleDegree
open ValuedFunctionFields
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem ord_zero (P : Place5 k K) : P.order3 (0 : K) = 0 := by
  have h0 : (0 : K) ∈ P.R := P.R.zero_mem
  have hS : ¬ BddAbove {n : ℕ | ∃ h : (0 : K) ∈ P.R,
      (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} := by
    rintro ⟨b, hb⟩
    have hm : b + 1 ∈ {n : ℕ | ∃ h : (0 : K) ∈ P.R,
        (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} := ⟨h0, Ideal.zero_mem _⟩
    have := hb hm
    omega
  unfold Place5.order3 Place5.idealOrder2
  rw [if_pos h0, Nat.sSup_of_not_bddAbove hS]
  simp

theorem divisor_zero : ValuedFunctionFields.principalDivisor k (0 : K) = 0 := by
  have h : (Function.support fun P : Place5 k K => P.order3 (0 : K)) = ∅ := by
    ext P; simp [ord_zero]
  unfold ValuedFunctionFields.principalDivisor Divisor2.ofFunctionOrZero
  rw [dif_pos (by rw [h]; exact Set.finite_empty)]
  ext P
  simp [ord_zero]

theorem poleDeg_eq_sum (D : Divisor2 k K) (s : Finset (Place5 k K)) (hs : D.support ⊆ s) :
    D.poleDegree = ∑ P ∈ s, max 0 (-D P) :=
  Finsupp.sum_of_support_subset D hs (fun _ n => max 0 (-n)) (fun _ _ => by simp)

theorem degree_eq_sum_of_support_subset3 (D : Divisor2 k K) (s : Finset (Place5 k K)) (hs : D.support ⊆ s) :
    D.indexWeight = ∑ P ∈ s, D P :=
  Finsupp.sum_of_support_subset D hs (fun _ n => n) (fun _ _ => rfl)

theorem poleDeg_nonneg (D : Divisor2 k K) : 0 ≤ D.poleDegree := by
  rw [poleDeg_eq_sum D D.support subset_rfl]
  exact Finset.sum_nonneg fun _ _ => le_max_left _ _

theorem functionDegree_eq_poleDeg (f : K) : (functionDegree k f : ℤ) = (ValuedFunctionFields.principalDivisor k f).poleDegree :=
  Int.toNat_of_nonneg (poleDeg_nonneg _)

theorem functionDegree_zero : functionDegree k (0 : K) = 0 := by
  unfold functionDegree
  rw [divisor_zero]
  simp [Divisor2.poleDegree]

variable [IsCurveFunctionField k K] (L : FunctionFieldInputs)
include L

theorem divisor_apply2 {f : K} (hf : f ≠ 0) (P : Place5 k K) : ValuedFunctionFields.principalDivisor k f P = P.order3 f := by
  have h : (Function.support fun P : Place5 k K => P.order3 f).Finite := L.finiteSupport2 k K f hf
  unfold ValuedFunctionFields.principalDivisor Divisor2.ofFunctionOrZero
  rw [dif_pos h]
  rfl

theorem mem_support_principal_of_ord_ne_zero {f : K} (hf : f ≠ 0) {P : Place5 k K} (h : P.order3 f ≠ 0) :
    P ∈ (ValuedFunctionFields.principalDivisor k f).support := by
  rw [Finsupp.mem_support_iff, divisor_apply2 L hf]; exact h

theorem functionDegree_eq_sum_poles {f : K} (hf : f ≠ 0) (s : Finset (Place5 k K))
    (hs : ∀ P : Place5 k K, P.order3 f ≠ 0 → P ∈ s) :
    (functionDegree k f : ℤ) = ∑ P ∈ s, max 0 (-P.order3 f) := by
  rw [functionDegree_eq_poleDeg, poleDeg_eq_sum _ s]
  · exact Finset.sum_congr rfl fun P _ => by rw [divisor_apply2 L hf]
  · intro P hP
    rw [Finsupp.mem_support_iff, divisor_apply2 L hf] at hP
    exact hs P hP

theorem sum_zeros_eq_sum_poles {f : K} (hf : f ≠ 0) (s : Finset (Place5 k K))
    (hs : ∀ P : Place5 k K, P.order3 f ≠ 0 → P ∈ s) :
    ∑ P ∈ s, max 0 (P.order3 f) = ∑ P ∈ s, max 0 (-P.order3 f) := by
  have h0 : (ValuedFunctionFields.principalDivisor k f).indexWeight = 0 := L.gluingBound k K f hf
  rw [degree_eq_sum_of_support_subset3 _ s (fun P hP => hs P (by rwa [Finsupp.mem_support_iff, divisor_apply2 L hf] at hP))] at h0
  have h1 : ∑ P ∈ s, ValuedFunctionFields.principalDivisor k f P = ∑ P ∈ s, (max 0 (P.order3 f) - max 0 (-P.order3 f)) :=
    Finset.sum_congr rfl fun P _ => by
      rw [divisor_apply2 L hf]; simp only [max_def]; split_ifs <;> omega
  rw [h1, Finset.sum_sub_distrib] at h0
  linarith

theorem ord_inv2 {f : K} (hf : f ≠ 0) (P : Place5 k K) : P.order3 f⁻¹ = -P.order3 f := by
  have h := L.existence3 k K P f f⁻¹ hf (inv_ne_zero hf)
  rw [mul_inv_cancel₀ hf] at h
  have h1 : P.order3 (1 : K) = 0 := by
    have := L.valZero k K P 1 one_ne_zero
    rwa [map_one] at this
  omega

end ArithmeticCore.Vojta.PoleDegree
