/- Reading edition
Constructs functions with a single pole at a given place and uses tower degree
multiplicativity to prove that ramification indices of places above a base place sum to
the extension degree.
-/

import P.Arithmetic.A.AdelicRiemannRochRoadmap

namespace ArithmeticCore.ValuedFunctionFields

open scoped Classical

namespace PlaceExtensionSum

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

omit [IsCurveFunctionField k F] in
private theorem poleDegree_eq_sum_over_cover (D : Divisor2 k F) (T : Finset (Place5 k F))
    (hT : ∀ Q, D Q < 0 → Q ∈ T) : D.poleDegree = ∑ Q ∈ T, max 0 (-D Q) := by
  unfold Divisor2.poleDegree Finsupp.sum
  rw [← Finset.sum_filter_of_ne (p := fun Q => D Q < 0) (fun Q _ h => by
      by_contra h'; exact h (max_eq_left (by omega))),
    ← Finset.sum_filter_of_ne (s := T) (p := fun Q => D Q < 0) (fun Q _ h => by
      by_contra h'; exact h (max_eq_left (by omega)))]
  congr 1
  ext Q
  simp only [Finset.mem_filter, Finsupp.mem_support_iff]
  exact ⟨fun h => ⟨hT Q h.2, h.2⟩, fun h => ⟨by omega, h.2⟩⟩

omit [IsCurveFunctionField k F] in
private theorem ne_zero_of_nonconstant {t : F} (ht : ∀ c : k, t ≠ algebraMap k F c) : t ≠ 0 := by
  simpa using ht 0

private theorem exists_other_zero_place (hX : NonconstantHasZero) (hM : OrderMul) {t : F}
    (ht : ∀ c : k, t ≠ algebraMap k F c) (P : Place5 k F) :
    ∃ P' : Place5 k F, ∃ s : F, P' ≠ P ∧ (∀ c : k, s ≠ algebraMap k F c) ∧ 0 < P'.order3 s := by
  obtain ⟨P₁, h₁⟩ := hX k F t ht
  by_cases hP : P₁ = P
  · have hti : ∀ c : k, t⁻¹ ≠ algebraMap k F c := by
      intro c hc
      apply ht c⁻¹
      rw [map_inv₀, ← hc, inv_inv]
    obtain ⟨P₂, h₂⟩ := hX k F t⁻¹ hti
    refine ⟨P₂, t⁻¹, ?_, hti, h₂⟩
    rintro rfl
    subst hP
    rw [P₁.valuation_order_inv hM (ne_zero_of_nonconstant ht)] at h₂
    omega
  · exact ⟨P₁, t, hP, ht, h₁⟩

private theorem exists_function_single_pole (hS : strongApproximation) (hN : regularEverywhereConst) (hX : NonconstantHasZero)
    (hM : OrderMul) (hA : upperTailAdd) (hC : orderConstZero) (P : Place5 k F) :
    ∃ x : F, (∀ c : k, x ≠ algebraMap k F c) ∧ P.order3 x < 0 ∧
      ∀ P' : Place5 k F, P' ≠ P → P'.OrderAtLeast3 0 x := by
  obtain ⟨t, ht, -⟩ := IsCurveFunctionField.exists_transcendental5 (k := k) (F := F)
  have htc : ∀ c : k, t ≠ algebraMap k F c := fun c h => ht (h ▸ isAlgebraic_algebraMap c)
  obtain ⟨P', s, hP', hsProp, hs⟩ := exists_other_zero_place hX hM htc P
  have hs0 := ne_zero_of_nonconstant hsProp
  obtain ⟨f, hf₁, hf₂⟩ := hS k F {P'} P (fun _ => s) (fun _ => P'.order3 s + 1)
    (by simpa using hP'.symm)
  have hFOne : P'.OrderAtLeast3 (P'.order3 s + 1) (f - s) := hf₁ P' (Finset.mem_singleton_self P')
  have hfm : P'.OrderAtLeast3 (P'.order3 s) f := by
    have := hA k F P' (P'.order3 s) (f - s) s (P'.bounded_mono232 (by omega) hFOne) (Or.inr le_rfl)
    simpa using this
  have hfc : ∀ c : k, f ≠ algebraMap k F c := by
    intro c hc
    have hc0 : c = 0 := P'.eq_zero_of_const_upperTail_one hC (hc ▸ P'.bounded_mono232 (by omega) hfm)
    subst hc0
    rw [map_zero] at hc
    rw [hc, zero_sub] at hFOne
    have := P'.bounded_neg7 hM hFOne
    rw [neg_neg, P'.upperTail_iff_of_ne_zero hs0] at this
    omega
  have hreg : ∀ Q : Place5 k F, Q ≠ P → Q.OrderAtLeast3 0 f := by
    intro Q hQ
    by_cases hQ' : Q = P'
    · subst hQ'
      exact Q.bounded_mono232 (by omega) hfm
    · exact hf₂ Q (by simpa using hQ') hQ
  refine ⟨f, hfc, ?_, hreg⟩
  by_contra hlt
  obtain ⟨c, hc⟩ := hN k F f fun Q => by
    by_cases hQ : Q = P
    · subst hQ
      exact Or.inr (by omega)
    · exact hreg Q hQ
  exact hfc c hc

omit [IsCurveFunctionField k F] in
private theorem finrank_adjoin_tower {E : Type} [Field E] [Algebra k E] [Algebra F E]
    [IsScalarTower k F E] (x : F) :
    Module.finrank (IntermediateField.adjoin k {algebraMap F E x}) E =
      Module.finrank F E * Module.finrank (IntermediateField.adjoin k {x}) F := by
  set K := IntermediateField.adjoin k {x}
  let f := IsScalarTower.toAlgHom k F E
  have hL : K.map f = IntermediateField.adjoin k {algebraMap F E x} := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]
    rfl
  rw [← hL]
  rw [← Algebra.finrank_eq_of_equiv_equiv (IntermediateField.equivMap K f).toRingEquiv
    (RingEquiv.refl E) (by ext; rfl), ← Module.finrank_mul_finrank K F E, mul_comm]

end PlaceExtensionSum

open PlaceExtensionSum in
theorem places_above_degree_sum : FundamentalIdentityStep := by
  intro hR hD hS hHyp hN hX hM hA hC hExtra k F E _ _ _ _ _ _ _ _ _ _ P
  obtain ⟨x, hxc, hxP, hxr⟩ := exists_function_single_pole hS hN hX hM hA hC P
  have hx0 := ne_zero_of_nonconstant hxc
  set x' := algebraMap F E x with hx'
  have hNotConst : ∀ c : k, x' ≠ algebraMap k E c := by
    intro c h
    apply hxc c
    apply (algebraMap F E).injective
    rw [← hx', h, IsScalarTower.algebraMap_apply k F E]
  have hTranscendental := ne_zero_of_nonconstant hNotConst
  have hPoleIff : ∀ Q : Place5 k E, Q.le_ack_five_factorial_add F = P ↔ Q.order3 x' < 0 := by
    intro Q
    constructor
    · intro hQ
      have hxR : x ∉ P.R := by
        rw [hExtra k F P x, P.upperTail_iff_of_ne_zero hx0]
        omega
      have hNotMem : x' ∉ Q.R := by
        intro h
        apply hxR
        rw [← hQ]
        exact ValuationSubring.mem_comap.mpr h
      rw [hExtra k E Q x', Q.upperTail_iff_of_ne_zero hTranscendental] at hNotMem
      omega
    · intro hQ
      rw [hR k F E Q x hx0] at hQ
      by_contra hNonzero
      have h1 := ((Q.le_ack_five_factorial_add F).upperTail_iff_of_ne_zero hx0).mp (hxr _ hNonzero)
      have h2 : (0 : ℤ) ≤ (Q.ramificationIndex F : ℤ) * (Q.le_ack_five_factorial_add F).order3 x := by positivity
      omega
  have hfin : {Q : Place5 k E | Q.order3 x' < 0}.Finite :=
    (hHyp k E x' hTranscendental).subset fun Q hQ => ne_of_lt hQ
  refine ⟨hfin.toFinset, fun Q => by simp [hPoleIff], ?_⟩
  obtain ⟨-, hPoleX⟩ := hD k F x hxc
  obtain ⟨-, hPoleXPrime⟩ := hD k E x' hNotConst
  have hPoleDegX : (principalDivisor k x).poleDegree = -P.order3 x := by
    rw [poleDegree_eq_sum_over_cover _ {P} fun Q hQ => ?_]
    · rw [Finset.sum_singleton, principal_divisor_apply2 hHyp hx0]
      omega
    · rw [principal_divisor_apply2 hHyp hx0] at hQ
      by_contra hNonzero
      have := (Q.upperTail_iff_of_ne_zero hx0).mp (hxr Q (by simpa using hNonzero))
      omega
  have hPoleDegXPrime : (principalDivisor k x').poleDegree = (∑ Q ∈ hfin.toFinset, (Q.ramificationIndex F : ℤ)) * -P.order3 x := by
    rw [poleDegree_eq_sum_over_cover _ hfin.toFinset fun Q hQ => by
      rw [principal_divisor_apply2 hHyp hTranscendental] at hQ; simpa using hQ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun Q hQ => ?_
    have hQ' : Q.order3 x' < 0 := by simpa using hQ
    have hb : Q.le_ack_five_factorial_add F = P := (hPoleIff Q).mpr hQ'
    have h := hR k F E Q x hx0
    rw [hb, ← hx'] at h
    rw [principal_divisor_apply2 hHyp hTranscendental, h]
    rw [h] at hQ'
    rw [max_eq_right (by linarith)]
    ring
  have hm : (0 : ℤ) < -P.order3 x := by omega
  have h := hPoleDegXPrime
  have hfr := finrank_adjoin_tower (k := k) (E := E) x
  rw [← hx'] at hfr
  rw [hPoleXPrime, hfr, Nat.cast_mul, ← hPoleX, hPoleDegX] at h
  have key : ((∑ Q ∈ hfin.toFinset, Q.ramificationIndex F : ℕ) : ℤ) = (Module.finrank F E : ℤ) := by
    push_cast
    exact (mul_right_cancel₀ hm.ne' h).symm
  exact_mod_cast key

end ArithmeticCore.ValuedFunctionFields
