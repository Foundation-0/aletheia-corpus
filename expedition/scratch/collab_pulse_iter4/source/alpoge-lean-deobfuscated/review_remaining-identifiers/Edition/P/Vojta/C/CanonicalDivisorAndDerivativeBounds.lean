/- Reading edition
Bounds the positive part and support of a frame’s canonical divisor and controls pole
degrees of regular form coefficients and derivatives.
-/

import P.Vojta.F.FrameDerivativePoleBounds

noncomputable section
namespace ArithmeticCore.Vojta.DivisorSpaces
open ValuedFunctionFields PoleDegree
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K] (L : FunctionFieldInputs)
include L

theorem canonical_positive_sum_le (X : Frame k K) (s : Finset (Place5 k K)) (hs1 : X.K.support ⊆ s)
    (hxSupport6 : ∀ P : Place5 k K, P.order3 X.x ≠ 0 → P ∈ s) :
    ∑ P ∈ s, max 0 (X.K P) ≤ 2 * (genus2 k K : ℤ) - 2 + 2 * functionDegree k X.x := by
  have hDegreeK : X.K.indexWeight = 2 * (genus2 k K : ℤ) - 2 := L.degreeAdd k K X
  rw [degree_eq_sum_of_support_subset3 X.K s hs1] at hDegreeK
  have h1 : ∑ P ∈ s, max 0 (X.K P) = ∑ P ∈ s, X.K P + ∑ P ∈ s, max 0 (-X.K P) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun P _ => by simp only [max_def]; split_ifs <;> omega
  have h2 : ∑ P ∈ s, max 0 (-X.K P) ≤ 2 * functionDegree k X.x := by
    rw [functionDegree_eq_sum_poles L (frame_x_ne_zero X) s hxSupport6, Finset.mul_sum]
    exact Finset.sum_le_sum fun P _ => (canonical_pole_bound L X P).1
  linarith

theorem canonical_support_card_le (X : Frame k K) :
    {P | X.K P ≠ 0}.ncard ≤ 2 * genus2 k K + 4 * functionDegree k X.x := by
  let s := X.K.support ∪ (ValuedFunctionFields.principalDivisor k X.x).support
  have hs1 : X.K.support ⊆ s := Finset.subset_union_left
  have hxSupport6 : ∀ P : Place5 k K, P.order3 X.x ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_right _ (mem_support_principal_of_ord_ne_zero L (frame_x_ne_zero X) h)
  have e1 : {P | X.K P ≠ 0} = ↑X.K.support := by ext P; simp
  rw [e1, Set.ncard_coe_finset]
  have hc : (X.K.support.card : ℤ) ≤ ∑ P ∈ s, (max 0 (X.K P) + max 0 (-P.order3 X.x)) := by
    calc (X.K.support.card : ℤ) = ∑ P ∈ X.K.support, (1 : ℤ) := by simp
      _ ≤ ∑ P ∈ X.K.support, (max 0 (X.K P) + max 0 (-P.order3 X.x)) :=
          Finset.sum_le_sum fun P hP => by
            have hK : X.K P ≠ 0 := Finsupp.mem_support_iff.mp hP
            have h2 := (canonical_pole_bound L X P).2
            by_cases h : X.K P < 0
            · have := h2 h; simp only [max_def]; split_ifs <;> omega
            · simp only [max_def]; split_ifs <;> omega
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hs1 fun P _ _ => by
          simp only [max_def]; split_ifs <;> omega
  rw [Finset.sum_add_distrib, ← functionDegree_eq_sum_poles L (frame_x_ne_zero X) s hxSupport6] at hc
  have := canonical_positive_sum_le L X s hs1 hxSupport6
  have hp : (0 : ℤ) ≤ functionDegree k X.x := by positivity
  zify; linarith

theorem pole_degree_regular_form_le (X : Frame k K) (w : ℕ) :
    ∀ φ ∈ X.R w 0, functionDegree k φ ≤ w * (2 * genus2 k K + 2 * functionDegree k X.x) := by
  intro φ hφ
  by_cases h0 : φ = 0
  · rw [h0, functionDegree_zero]; exact Nat.zero_le _
  have hφ' : φ ∈ riemannRochSpace2 k ((w : ℤ) • X.K + 0) := hφ
  have hm : ∀ P : Place5 k K, P.OrderAtLeast3 (-((w : ℤ) * X.K P)) φ := by
    intro P
    have := (L.spaceMono k K _ φ).mp hφ' P
    simpa using this
  let s := X.K.support ∪ (ValuedFunctionFields.principalDivisor k X.x).support ∪ (ValuedFunctionFields.principalDivisor k φ).support
  have hs1 : X.K.support ⊆ s := fun P h => Finset.mem_union_left _ (Finset.mem_union_left _ h)
  have hxSupport6 : ∀ P : Place5 k K, P.order3 X.x ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (mem_support_principal_of_ord_ne_zero L (frame_x_ne_zero X) h))
  have hSupport46 : ∀ P : Place5 k K, P.order3 φ ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_right _ (mem_support_principal_of_ord_ne_zero L h0 h)
  have hw : (0 : ℤ) ≤ w := by positivity
  have hK := canonical_positive_sum_le L X s hs1 hxSupport6
  zify
  rw [functionDegree_eq_sum_poles L h0 s hSupport46]
  calc ∑ P ∈ s, max 0 (-P.order3 φ) ≤ ∑ P ∈ s, (w : ℤ) * max 0 (X.K P) :=
        Finset.sum_le_sum fun P _ => by
          rcases hm P with h | h
          · exact absurd h h0
          rcases le_total 0 (X.K P) with hk | hk
          · rw [max_eq_right hk]; exact max_le (mul_nonneg hw hk) (by linarith)
          · rw [max_eq_left hk, mul_zero]
            exact max_le le_rfl (by nlinarith [mul_nonneg hw (neg_nonneg.mpr hk)])
    _ = (w : ℤ) * ∑ P ∈ s, max 0 (X.K P) := by rw [Finset.mul_sum]
    _ ≤ (w : ℤ) * (2 * (genus2 k K : ℤ) + 2 * functionDegree k X.x) :=
        mul_le_mul_of_nonneg_left (by linarith) hw

theorem pole_degree_derivative_le (X : Frame k K) (f : K) :
    functionDegree k (X.D f) ≤ 2 * functionDegree k f + 2 * genus2 k K + 2 * functionDegree k X.x := by
  by_cases hf : f = 0
  · rw [hf, map_zero, functionDegree_zero]; exact Nat.zero_le _
  by_cases hD : X.D f = 0
  · rw [hD, functionDegree_zero]; exact Nat.zero_le _
  let s := X.K.support ∪ (ValuedFunctionFields.principalDivisor k X.x).support ∪ (ValuedFunctionFields.principalDivisor k f).support ∪
    (ValuedFunctionFields.principalDivisor k (X.D f)).support
  have hs1 : X.K.support ⊆ s := fun P h =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hxSupport6 : ∀ P : Place5 k K, P.order3 X.x ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (mem_support_principal_of_ord_ne_zero L (frame_x_ne_zero X) h)))
  have hSupport46 : ∀ P : Place5 k K, P.order3 f ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (mem_support_principal_of_ord_ne_zero L hf h))
  have hSupportSub : ∀ P : Place5 k K, P.order3 (X.D f) ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_right _ (mem_support_principal_of_ord_ne_zero L hD h)
  zify
  rw [functionDegree_eq_sum_poles L hD s hSupportSub]
  have h1 : ∑ P ∈ s, max 0 (-P.order3 (X.D f)) ≤
      ∑ P ∈ s, (max 0 (X.K P) + 2 * max 0 (-P.order3 f)) :=
    Finset.sum_le_sum fun P _ => deriv_pole_bound L X P hf hD
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← functionDegree_eq_sum_poles L hf s hSupport46] at h1
  have := canonical_positive_sum_le L X s hs1 hxSupport6
  linarith

end ArithmeticCore.Vojta.DivisorSpaces
