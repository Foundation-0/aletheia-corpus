/- Reading edition
Relates pole divisor degree to principal divisor pole degree and shows subtracting a
principal divisor does not raise the Riemann–Roch dimension, combining these into a
dimension bound.
-/

import P.Arithmetic.A.AdelicRiemannRochRoadmap

namespace ArithmeticCore.ValuedFunctionFields

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

private theorem pole_divisor_degree_eq_negative_part_degree (hDataZ : orderFiniteSupport) {x : F} (hx : x ≠ 0) :
    (poleDivisor2 k x).indexWeight = (principalDivisor k x).poleDegree := by
  have hfin : (Function.support fun P : Place5 k F => max 0 (-(P.order3 x))).Finite := by
    refine (hDataZ k F x hx).subset fun P hP => ?_
    intro h0
    apply hP
    simp only [h0, neg_zero, max_self]
  have happ : ∀ P : Place5 k F, poleDivisor2 k x P = max 0 (-(P.order3 x)) := fun P =>
    Divisor2.assemble_apply _ hfin P
  have hsub : (poleDivisor2 k x).support ⊆ (principalDivisor k x).support := by
    intro P hP
    rw [Finsupp.mem_support_iff] at hP ⊢
    rw [principal_divisor_apply2 hDataZ hx]
    intro h0
    apply hP
    rw [happ, h0, neg_zero, max_self]
  unfold Divisor2.indexWeight Divisor2.poleDegree
  rw [Finsupp.sum_of_support_subset _ hsub _ (fun _ _ => rfl), Finsupp.sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [happ, principal_divisor_apply2 hDataZ hx]

private theorem finrank_sub_principal_le (hM : OrderMul) (hDataZ : orderFiniteSupport) (hF : rrSpaceFiniteDim)
    (hI : memRRSpaceIff) (A : Divisor2 k F) {z : F} (hz : z ≠ 0) :
    Module.finrank k (riemannRochSpace2 k (A - principalDivisor k z)) ≤ Module.finrank k (riemannRochSpace2 k A) := by
  have := hF k F A
  have hMulInvMem : ∀ f ∈ riemannRochSpace2 k (A - principalDivisor k z), LinearMap.mulLeft k z⁻¹ f ∈ riemannRochSpace2 k A := by
    intro f hf
    rw [hI k F] at hf ⊢
    intro P
    have hf' := hf P
    rw [Finsupp.sub_apply, principal_divisor_apply2 hDataZ hz] at hf'
    have hzi : P.OrderAtLeast3 (-(P.order3 z)) z⁻¹ :=
      (P.upperTail_iff_of_ne_zero (inv_ne_zero hz)).mpr (le_of_eq (P.valuation_order_inv hM hz).symm)
    have h := P.bounded_mul67 hM hzi hf'
    rw [show -P.order3 z + -(A P - P.order3 z) = -(A P) by ring] at h
    exact h
  refine LinearMap.finrank_le_finrank_of_injective
    (f := (LinearMap.mulLeft k z⁻¹).restrict hMulInvMem) ?_
  intro f g hfg
  apply Subtype.ext
  have h := congrArg Subtype.val hfg
  simp only [LinearMap.coe_restrict_apply, LinearMap.mulLeft_apply] at h
  exact mul_left_cancel₀ (inv_ne_zero hz) h

theorem riemannRoch_dimension_bound : RiemannInequalityStep := by
  intro hPL hInterp hFibre hF hS hI hDataZ hM _ _ _ _ k F _ _ _ _
  obtain ⟨x, hxt, -⟩ := IsCurveFunctionField.exists_transcendental5 (k := k) (F := F)
  have hnc : ∀ c : k, x ≠ algebraMap k F c := by
    rintro c rfl
    exact hxt (isAlgebraic_algebraMap c)
  have hx0 : x ≠ 0 := by simpa using hnc 0
  obtain ⟨c, hc⟩ := hPL k F x hnc
  obtain ⟨hfd, hpd⟩ := hInterp k F x hnc
  set n := Module.finrank (IntermediateField.adjoin k {x}) F with hn
  have hnpos : 0 < n := Module.finrank_pos
  have hIndexWeight : (poleDivisor2 k x).indexWeight = n := by rw [pole_divisor_degree_eq_negative_part_degree hDataZ hx0, hpd]
  refine ⟨c + 1, fun E => ?_⟩
  set B := poleDivisor2 k x
  set A := E ⊔ 0
  have hELeA : E ≤ A := le_sup_left
  have hANonneg : 0 ≤ A := le_sup_right
  set r : ℕ := (c + A.indexWeight + 1).toNat
  have hr : c + A.indexWeight + 1 ≤ (r : ℤ) * n := by
    have h1 : c + A.indexWeight + 1 ≤ (r : ℤ) := Int.self_le_toNat _
    have h2 : (r : ℤ) ≤ (r : ℤ) * n := by
      have : (1 : ℤ) ≤ n := by exact_mod_cast hnpos
      nlinarith [Int.natCast_nonneg r]
    linarith
  have hSmulWeight : ((r : ℤ) • B).indexWeight = (r : ℤ) * n := by rw [Divisor2.degree_zsmul, hIndexWeight]
  have hsub : (r : ℤ) • B - A ≤ (r : ℤ) • B := sub_le_self _ hANonneg
  have h2 := hS k F _ _ hsub
  rw [sub_sub_cancel] at h2
  have hpos : 0 < Module.finrank k (riemannRochSpace2 k ((r : ℤ) • B - A)) := by
    have := hc r
    have : (0 : ℤ) < Module.finrank k (riemannRochSpace2 k ((r : ℤ) • B - A)) := by linarith
    exact_mod_cast this
  obtain ⟨z, hzMem, hzNeZero⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := riemannRochSpace2 k ((r : ℤ) • B - A))
    (by intro h; rw [h, finrank_bot] at hpos; exact lt_irrefl 0 hpos)
  have hle : A - principalDivisor k z ≤ (r : ℤ) • B := by
    intro P
    rw [hI k F] at hzMem
    have h := (P.upperTail_iff_of_ne_zero hzNeZero).mp (hzMem P)
    rw [Finsupp.sub_apply, principal_divisor_apply2 hDataZ hzNeZero]
    rw [Finsupp.sub_apply] at h
    linarith
  have h3 := hS k F _ _ hle
  have h1 := hS k F _ _ hELeA
  have h4 := finrank_sub_principal_le hM hDataZ hF hI A hzNeZero
  rw [Divisor2.degree_sub, Divisor2.degree_sub, hFibre k F z hzNeZero, hSmulWeight] at h3
  rw [Divisor2.degree_sub] at h1
  have := hc r
  have hFinrankLe : (Module.finrank k (riemannRochSpace2 k (A - principalDivisor k z)) : ℤ) ≤ Module.finrank k (riemannRochSpace2 k A) := by
    exact_mod_cast h4
  linarith

end ArithmeticCore.ValuedFunctionFields
