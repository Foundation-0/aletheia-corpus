/- Reading edition
Shows the pole divisor of a nonzero function has finite support and is nonnegative, and
expresses its degree as the finite sum of max(0, −ord_P x) over the poles.
-/

import P.Arithmetic.A.AdelicRiemannRochRoadmap

namespace ArithmeticCore.ValuedFunctionFields

open scoped Classical

namespace PoleDivisor

variable {k F : Type} [Field k] [Field F] [Algebra k F]

private theorem adjoin_inv_eq_adjoin2 {x : F} :
    IntermediateField.adjoin k {x⁻¹} = IntermediateField.adjoin k {x} := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_simple_le_iff]
    exact inv_mem (IntermediateField.mem_adjoin_simple_self k x)
  · rw [IntermediateField.adjoin_simple_le_iff]
    simpa using inv_mem (IntermediateField.mem_adjoin_simple_self k x⁻¹)

private theorem pole_support_finite (hDataZ : orderFiniteSupport) [IsCurveFunctionField k F] {x : F} (hx : x ≠ 0) :
    (Function.support fun P : Place5 k F => max 0 (-P.order3 x)).Finite :=
  (hDataZ k F x hx).subset fun P hP => by
    simp only [Function.mem_support] at hP
    simp only [Set.mem_ofPred_eq]
    omega

private theorem principal_pole_degree_eq_sum (hDataZ : orderFiniteSupport) [IsCurveFunctionField k F] {x : F} (hx : x ≠ 0) :
    (principalDivisor k x).poleDegree = ∑ P ∈ (hDataZ k F x hx).toFinset, max 0 (-P.order3 x) := by
  unfold Divisor2.poleDegree
  rw [Finsupp.sum_of_support_subset _ (s := (hDataZ k F x hx).toFinset)]
  · exact Finset.sum_congr rfl fun P _ => by rw [principal_divisor_apply2 hDataZ hx]
  · intro P hP
    rw [Finsupp.mem_support_iff, principal_divisor_apply2 hDataZ hx] at hP
    simpa using hP
  · intro _ _
    simp

private theorem poleDivisor_degree_eq_sum (hDataZ : orderFiniteSupport) [IsCurveFunctionField k F] {x : F} (hx : x ≠ 0) :
    (poleDivisor2 k x).indexWeight = ∑ P ∈ (hDataZ k F x hx).toFinset, max 0 (-P.order3 x) := by
  have hsupp := pole_support_finite (k := k) hDataZ hx
  unfold Divisor2.indexWeight
  rw [Finsupp.sum_of_support_subset _ (s := (hDataZ k F x hx).toFinset)]
  · unfold poleDivisor2
    exact Finset.sum_congr rfl fun P _ => by rw [Divisor2.assemble_apply _ hsupp]
  · intro P hP
    unfold poleDivisor2 at hP
    rw [Finsupp.mem_support_iff, Divisor2.assemble_apply _ hsupp] at hP
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    omega
  · intro _ _
    rfl

private theorem poleDivisor_nonneg (hDataZ : orderFiniteSupport) [IsCurveFunctionField k F] {x : F} (hx : x ≠ 0) :
    0 ≤ poleDivisor2 k x := by
  have hsupp := pole_support_finite (k := k) hDataZ hx
  intro P
  unfold poleDivisor2
  rw [Divisor2.assemble_apply _ hsupp]
  simp

end PoleDivisor

open PoleDivisor in
theorem poleDivisor_degree_property : PoleDegreeStep := by
  intro hPL hBasis _ hFibre hInterp hDataZ hM k F _ _ _ _ x hx
  obtain ⟨-, hfin⟩ := hInterp k F x hx
  refine ⟨hfin, ?_⟩
  have hx0 : x ≠ 0 := by simpa using hx 0
  set n : ℤ := (Module.finrank (IntermediateField.adjoin k {x}) F : ℤ)
  set d : ℤ := ∑ P ∈ (hDataZ k F x hx0).toFinset, max 0 (-P.order3 x) with hd
  rw [principal_pole_degree_eq_sum hDataZ hx0, ← hd]
  apply le_antisymm
  · have hinv : ∀ c : k, x⁻¹ ≠ algebraMap k F c := by
      intro c hc
      apply hx c⁻¹
      rw [map_inv₀, ← hc, inv_inv]
    have h := hBasis k F x⁻¹ (hDataZ k F x hx0).toFinset hinv
    rw [adjoin_inv_eq_adjoin2] at h
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun P _ => ?_)) h
    rw [P.valuation_order_inv hM hx0]
  · obtain ⟨c, hc⟩ := hPL k F x hx
    set l : ℤ := (Module.finrank k (riemannRochSpace2 k (0 : Divisor2 k F)) : ℤ)
    have hbound : ∀ r : ℕ, (r : ℤ) * n - c ≤ l + r * d := by
      intro r
      have hle : (0 : Divisor2 k F) ≤ (r : ℤ) • poleDivisor2 k x :=
        smul_nonneg (by positivity) (poleDivisor_nonneg hDataZ hx0)
      have h := hFibre k F 0 _ hle
      rw [sub_zero, Divisor2.degree_zsmul, poleDivisor_degree_eq_sum hDataZ hx0, ← hd] at h
      exact le_trans (hc r) h
    by_contra hlt
    rw [not_le] at hlt
    have h := hbound (c + l).toNat.succ
    push_cast at h
    nlinarith [Int.self_le_toNat (c + l)]

end ArithmeticCore.ValuedFunctionFields
