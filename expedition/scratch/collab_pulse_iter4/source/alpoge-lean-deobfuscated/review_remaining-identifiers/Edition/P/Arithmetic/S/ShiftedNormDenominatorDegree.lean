/- Reading edition
Derives a lower bound on the denominator degree of a shifted derivative norm using sums
over fibers and polynomial root multiplicities.
-/

import P.Arithmetic.P.PlaneCurveModelsAndGenusZeroReductions
import P.AdditionalResults.C.CanonicalDifferentialDimensions
import P.AdditionalResults.F.FiberSeparatorsAndDerivativeBounds
import P.AdditionalResults.P.PlacesOfASimpleFunctionField
import P.AdditionalResults.D.DifferentialDivisorsAndLocalOrders

noncomputable section
namespace ArithmeticCore.EffectiveDiophantineBounds
open NumberField Polynomial IntermediateField Module WithZero D
open PlaneModel2 (AlgNumbers FunctionFieldPlace Genus2 SaturatedFiltration)
open coordinateData.V FunctionFields

private theorem push_apply_eq_sum_preimage {K Ω : Type} [Field K] [Algebra AlgNumbers K] [hasGraphSizeBound AlgNumbers K] [Field Ω] [Algebra AlgNumbers Ω]
    [hasGraphSizeBound AlgNumbers Ω] (m : FunctionFieldMorphism AlgNumbers K AlgNumbers Ω) (D : Divisor3 AlgNumbers Ω) (P : Place2 AlgNumbers K) :
    m.push D P = ∑ Q ∈ (m.finite_preimage P).toFinset, D Q := by
  classical
  rw [FunctionFieldMorphism.push, Finsupp.lmapDomain_apply, Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
  simp only [Finsupp.single_apply, ← Finset.sum_filter]
  exact Finset.sum_subset (fun Q h => by simpa using (Finset.mem_filter.1 h).2) fun Q h h' =>
    by_contra fun c => h' (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 c, by simpa using h⟩)

private theorem sum_root_powers_le_nat_degree (S : Finset AlgNumbers) (k : AlgNumbers → ℕ) {p : AlgNumbers[X]} (hp : p ≠ 0)
    (h : ∀ b ∈ S, (X - C b) ^ k b ∣ p) : ∑ b ∈ S, k b ≤ p.natDegree := by
  have hd : ∏ b ∈ S, (X - C b) ^ k b ∣ p :=
    Finset.prod_dvd_of_coprime (fun b _ b' _ hNe =>
      (pairwise_coprime_X_sub_C (s := id) Function.injective_id hNe).pow) h
  have := natDegree_le_of_dvd hd hp
  rw [natDegree_prod_of_monic _ _ fun b _ => (monic_X_sub_C _).pow _] at this
  simpa using this

theorem shifted_norm_denominator_bound : ShiftedDerivativeNormDenominatorBound := by
  intro Ω _ _ additionLaw g n s S hgen hPoleCard hg hDegBound hS
  classical
  have : hasGraphSizeBound AlgNumbers Ω := ⟨⟨additionLaw.t, additionLaw.transcendental, additionLaw.finite⟩⟩
  have := additionLaw.finite
  set t := additionLaw.t with htDef
  have hsep : IsSeparatingElement AlgNumbers t := ⟨additionLaw.transcendental, inferInstance⟩
  have htne : ∀ b : AlgNumbers, t - algebraMap AlgNumbers Ω b ≠ 0 := fun b h => additionLaw.transcendental (by
    rw [show additionLaw.t = algebraMap AlgNumbers Ω b from sub_eq_zero.1 h]
    exact isAlgebraic_algebraMap b)
  have hgg : g = genus2 AlgNumbers Ω := by
    obtain ⟨N, hN⟩ := hgen
    refine coordinateData.V.Genus2.eq ⟨N, fun D hD => ?_⟩
    refine Eq.trans ?_ (hN D hD)
    congr 2
    exact congrArg (fun M : Submodule AlgNumbers Ω => finrank AlgNumbers M) (Submodule.span_eq (coordinateData.V.riemannRochSpace D)).symm
  have hmem : ∀ Q : Place2 AlgNumbers Ω, Q ∈ (principalDivisorOfFunction AlgNumbers t)⁻.support ↔ Q.ord2 t < 0 := fun Q => by
    rw [Finsupp.mem_support_iff, show (principalDivisorOfFunction AlgNumbers t)⁻ Q = (principalDivisorOfFunction AlgNumbers t Q)⁻ from rfl, principal_divisor_apply, Ne, negPart_eq_zero, not_le]
  have hcard : (principalDivisorOfFunction AlgNumbers t)⁻.support.card = n := by
    have h : {v : Place2 AlgNumbers Ω | 1 < v.1 t} = ((principalDivisorOfFunction AlgNumbers t)⁻.support : Set (Place2 AlgNumbers Ω)) := Set.ext fun Q => by
      rw [Finset.mem_coe, hmem, ← not_le, Q.order_nonneg_iff_valuation_le_one2, not_le]; rfl
    have h' : {v : Place2 AlgNumbers Ω | 1 < v.1 t}.encard = n := hPoleCard
    rw [h, Set.encard_coe_eq_coe_finsetCard] at h'
    exact_mod_cast h'
  have hnN : (n : ℤ) ≤ additionLaw.coveringDegree := by
    have hIndexWeightEq := degree_pole_divisor_eq_finrank additionLaw.transcendental
    rw [Finsupp.degree_apply] at hIndexWeightEq
    have h1 : (principalDivisorOfFunction AlgNumbers t)⁻.support.card • (1 : ℤ) ≤ ∑ Q ∈ (principalDivisorOfFunction AlgNumbers t)⁻.support, (principalDivisorOfFunction AlgNumbers t)⁻ Q :=
      Finset.card_nsmul_le_sum _ _ _ fun Q hQ => by
        have h0 := Finsupp.mem_support_iff.1 hQ
        have h1 : 0 ≤ (principalDivisorOfFunction AlgNumbers t)⁻ Q := negPart_nonneg (principalDivisorOfFunction AlgNumbers _ Q)
        omega
    rw [hcard, nsmul_eq_mul, mul_one] at h1
    exact h1.trans hIndexWeightEq.le
  set I : Divisor3 AlgNumbers Ω := ∑ Q ∈ (principalDivisorOfFunction AlgNumbers t)⁻.support, Finsupp.single Q 1 with hI
  have hIndicator : ∀ Q : Place2 AlgNumbers Ω, I Q = if Q.ord2 t < 0 then 1 else 0 := fun Q => by
    rw [hI, Finsupp.finset_sum_apply]
    simp only [Finsupp.single_apply, Finset.sum_ite_eq', hmem]
  have hId : I.degree = n := by
    rw [hI, map_sum]
    simp [hcard]
  have hn2 : 2 ≤ additionLaw.coveringDegree := by
    have hpos : 0 < additionLaw.coveringDegree := Module.finrank_pos
    by_contra hlt
    have htop : AlgNumbers⟮t⟯ = ⊤ := by
      have hb : (⊤ : IntermediateField AlgNumbers⟮t⟯ Ω) = ⊥ :=
        IntermediateField.finrank_eq_one_iff.1 (by
          rw [IntermediateField.finrank_top']
          change additionLaw.coveringDegree = 1
          omega)
      refine eq_top_iff.2 fun y _ => ?_
      have hy : y ∈ (⊥ : IntermediateField AlgNumbers⟮t⟯ Ω) := hb ▸ IntermediateField.mem_top
      obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.1 hy
      exact a.2
    have := genus_eq_zero_of_adjoin_eq_top htop
    omega
  set R : Divisor3 AlgNumbers Ω := differentialDivisor AlgNumbers t + (principalDivisorOfFunction AlgNumbers t)⁻ + I with hR
  have hRZeroOfOrderNeg : ∀ Q : Place2 AlgNumbers Ω, Q.ord2 t < 0 → R Q = 0 := by
    intro Q hQ
    have hScalarCondition : t ≠ 0 := fun e => by simp [e, Place2.ord2] at hQ
    obtain ⟨-, h3⟩ := valuation_derivative_eq_sub_one Q hScalarCondition (Int.cast_ne_zero.2 hQ.ne)
    rw [hR, Finsupp.add_apply, Finsupp.add_apply, differentialDivisor_apply hsep, differentialOrder, h3,
      show (principalDivisorOfFunction AlgNumbers t)⁻ Q = (principalDivisorOfFunction AlgNumbers t Q)⁻ from rfl, principal_divisor_apply, negPart_eq_neg.2 hQ.le, hIndicator, if_pos hQ]
    ring
  have hOrderPosAux : ∀ (Q : Place2 AlgNumbers Ω) (b : AlgNumbers), 0 < Q.ord2 (t - algebraMap AlgNumbers Ω b) →
      R Q = Q.ord2 (t - algebraMap AlgNumbers Ω b) - 1 := by
    intro Q b hQ
    have hOrderTNonneg : 0 ≤ Q.ord2 t := by
      rw [Place2.order_nonneg_iff_valuation_le_one2]
      have := ((Q.order_pos_iff_valuation_lt_one (htne b)).1 hQ).le
      rw [← sub_add_cancel t (algebraMap AlgNumbers Ω b)]
      exact Q.1.map_add_le this (valuation_constant_le_one Q b)
    obtain ⟨-, h3⟩ := valuation_derivative_eq_sub_one Q (htne b) (Int.cast_ne_zero.2 hQ.ne')
    have hd : derivativeWrt AlgNumbers Q.u (t - algebraMap AlgNumbers Ω b) = derivativeWrt AlgNumbers Q.u t := by
      rw [map_sub, Derivation.map_algebraMap, sub_zero]
    rw [hR, Finsupp.add_apply, Finsupp.add_apply, differentialDivisor_apply hsep, differentialOrder, ← hd, h3,
      show (principalDivisorOfFunction AlgNumbers t)⁻ Q = (principalDivisorOfFunction AlgNumbers t Q)⁻ from rfl, principal_divisor_apply, negPart_eq_zero.2 hOrderTNonneg, hIndicator, if_neg (not_lt.2 hOrderTNonneg)]
    ring
  have hRDegree : R.degree = 2 * (g : ℤ) - 2 + additionLaw.coveringDegree + n := by
    rw [hR, map_add, map_add, (degree_and_dimension_differentialDivisor hsep).1, degree_pole_divisor_eq_finrank additionLaw.transcendental, hgg, hId]
    rfl
  have hfin : ∀ Q : Place2 AlgNumbers Ω, 0 ≤ Q.ord2 t → 0 < Q.ord2 (t - algebraMap AlgNumbers Ω (Q.ev t)) := fun Q hQ =>
    (Q.order_pos_iff_valuation_lt_one (htne _)).2 (Q.valuation_sub_ev_lt_one ((Q.order_nonneg_iff_valuation_le_one2 t).1 hQ))
  have hOrderGeTwoAux : ∀ (Q : Place2 AlgNumbers Ω) (b : AlgNumbers), 2 ≤ Q.ord2 (t - algebraMap AlgNumbers Ω b) →
      b ∈ S ∧ Q.1 (additionLaw.d s) = exp (Q.ord2 (t - algebraMap AlgNumbers Ω b) - 1) := by
    intro Q b hQ
    have hOver : additionLaw.Over Q b (Q.ord2 (t - algebraMap AlgNumbers Ω b)).toNat := by
      refine ⟨by omega, ?_⟩
      rw [Int.toNat_of_nonneg (by omega), Q.v_eq_sum_V (htne b)]
    have h2 : 2 ≤ (Q.ord2 (t - algebraMap AlgNumbers Ω b)).toNat := by omega
    refine ⟨hS Q b _ hOver h2, ?_⟩
    have hWitness := hDegBound.2.2 Q b _ hOver h2
    rwa [Int.toNat_of_nonneg (by omega)] at hWitness
  let T : AlgNumbers → Finset (Place2 AlgNumbers Ω) := fun b => (principalDivisorOfFunction AlgNumbers (t - algebraMap AlgNumbers Ω b))⁺.support
  have hT : ∀ b Q, Q ∈ T b ↔ 0 < Q.ord2 (t - algebraMap AlgNumbers Ω b) := by
    intro b Q
    simp only [T, Finsupp.mem_support_iff,
      show ∀ f : Divisor3 AlgNumbers Ω, f⁺ Q = (f Q)⁺ from fun _ => rfl, principal_divisor_apply]
    rw [Ne, posPart_eq_zero, not_le]
  have hTcard : ∀ b, (T b).card ≤ additionLaw.coveringDegree := by
    intro b
    have hSubTranscendental : Transcendental AlgNumbers (t - algebraMap AlgNumbers Ω b) := fun h =>
      additionLaw.transcendental (by simpa using h.add (isAlgebraic_algebraMap (R := AlgNumbers) (A := Ω) b))
    have hadj : AlgNumbers⟮t - algebraMap AlgNumbers Ω b⟯ = AlgNumbers⟮t⟯ := le_antisymm
      (IntermediateField.adjoin_simple_le_iff.2
        (sub_mem (mem_adjoin_simple_self _ _) (IntermediateField.algebraMap_mem _ _)))
      (IntermediateField.adjoin_simple_le_iff.2 (by
        simpa using add_mem (mem_adjoin_simple_self AlgNumbers (t - algebraMap AlgNumbers Ω b))
          (IntermediateField.algebraMap_mem AlgNumbers⟮t - algebraMap AlgNumbers Ω b⟯ b)))
    have hIndexWeightEq := degree_zero_divisor_eq_finrank hSubTranscendental
    rw [hadj, Finsupp.degree_apply] at hIndexWeightEq
    have h1 : (T b).card • (1 : ℤ) ≤ ∑ Q ∈ T b, (principalDivisorOfFunction AlgNumbers (t - algebraMap AlgNumbers Ω b))⁺ Q :=
      Finset.card_nsmul_le_sum _ _ _ fun Q hQ => by
        have h0 := Finsupp.mem_support_iff.1 hQ
        have h1 : 0 ≤ (principalDivisorOfFunction AlgNumbers (t - algebraMap AlgNumbers Ω b))⁺ Q := posPart_nonneg (principalDivisorOfFunction AlgNumbers _ Q)
        omega
    have h2 : ((T b).card : ℤ) ≤ finrank AlgNumbers⟮t⟯ Ω := by
      simpa using h1.trans hIndexWeightEq.le
    exact_mod_cast h2
  let excludedValues : Finset AlgNumbers := S.biUnion fun b => (T b).image fun Q => -Q.ev (additionLaw.d s)
  have hExcludedCard : excludedValues.card ≤ S.card * additionLaw.coveringDegree := by
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ additionLaw.coveringDegree fun b _ =>
      Finset.card_image_le.trans (hTcard b)).trans ?_)
    simp
  obtain ⟨l', hLMem, hLNotMem⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := excludedValues) (t := (Finset.range (S.card * additionLaw.coveringDegree + 1)).image (Nat.cast : ℕ → AlgNumbers)) (by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      omega)
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hLMem
  refine ⟨hn2, l, Nat.lt_succ_iff.1 (Finset.mem_range.1 hl), ?_⟩
  set x : Ω := (l : Ω) + additionLaw.d s with hx
  have hValNotLtOne : ∀ b ∈ S, ∀ Q : Place2 AlgNumbers Ω, 0 < Q.ord2 (t - algebraMap AlgNumbers Ω b) → ¬ Q.1 x < 1 := by
    intro b hb Q hQ hlt
    apply hLNotMem
    refine Finset.mem_biUnion.2 ⟨b, hb, Finset.mem_image.2 ⟨Q, (hT b Q).2 hQ, ?_⟩⟩
    have : Q.ev (additionLaw.d s) = -(l : AlgNumbers) := Place2.ev_eq_of_residue Q (by
      convert hlt using 2
      rw [map_neg, map_natCast, hx]
      ring)
    rw [this, neg_neg]
  have hOrderGeTwoAux2 : ∀ (Q : Place2 AlgNumbers Ω) (b : AlgNumbers), 2 ≤ Q.ord2 (t - algebraMap AlgNumbers Ω b) →
      b ∈ S ∧ x ≠ 0 ∧ Q.ord2 x = -(Q.ord2 (t - algebraMap AlgNumbers Ω b) - 1) := by
    intro Q b hQ
    obtain ⟨hb, hWitness⟩ := hOrderGeTwoAux Q b hQ
    have hv1 : 1 < Q.1 (additionLaw.d s) := by
      rw [hWitness, ← WithZero.exp_zero, WithZero.exp_lt_exp]
      omega
    have hlv : Q.1 (l : Ω) ≤ 1 := by simpa using valuation_constant_le_one Q (l : AlgNumbers)
    have hxv : Q.1 x = Q.1 (additionLaw.d s) := Q.1.map_add_eq_of_lt_right (hlv.trans_lt hv1)
    refine ⟨hb, fun h => ?_, by rw [Place2.ord2, hxv, hWitness, WithZero.log_exp]⟩
    rw [h, map_zero] at hxv
    exact (zero_lt_one.trans hv1).ne hxv
  intro A B hB hAB
  have := functionField_adjoin_simple hsep
  set m := placeRestriction (k := AlgNumbers) t with hm
  set y := AdjoinSimple.gen AlgNumbers t with hy
  have hex : ∀ b : AlgNumbers, ∃ P : Place2 AlgNumbers AlgNumbers⟮t⟯, P.ord2 (y - algebraMap AlgNumbers AlgNumbers⟮t⟯ b) = 1 := fun b => by
    obtain ⟨P, ⟨-, hP⟩, -⟩ := existsUnique_zero_place hsep b
    exact ⟨P, hP⟩
  choose P' hP' using hex
  have hYSubNeZero : ∀ b, y - algebraMap AlgNumbers AlgNumbers⟮t⟯ b ≠ 0 := fun b h => by
    have := hP' b
    rw [h] at this
    simp [Place2.ord2] at this
  have hyv : ∀ b, (P' b).1 (y - algebraMap AlgNumbers AlgNumbers⟮t⟯ b) = exp (-1) := fun b => by
    rw [(P' b).v_eq_sum_V (hYSubNeZero b), hP' b]
  have hylt : ∀ b, (P' b).1 (y - algebraMap AlgNumbers AlgNumbers⟮t⟯ b) < 1 := fun b =>
    ((P' b).order_pos_iff_valuation_lt_one (hYSubNeZero b)).1 (by rw [hP' b]; norm_num)
  have hFiberMemIff : ∀ b (Q : Place2 AlgNumbers Ω), Q ∈ (m.finite_preimage (P' b)).toFinset ↔
      0 < Q.ord2 (t - algebraMap AlgNumbers Ω b) := fun b Q =>
    (Set.Finite.mem_toFinset _).trans
      (residue_over_zero_place hsep b Q (P' b) (by rw [hP' b]; norm_num))
  have hPushNonneg : ∀ b, 0 ≤ m.push R (P' b) := fun b => by
    rw [push_apply_eq_sum_preimage]
    refine Finset.sum_nonneg fun Q hQ => ?_
    have := (hFiberMemIff b Q).1 hQ
    rw [hOrderPosAux Q b this]
    omega
  have hOrderLeNegPush : ∀ b ∈ S, (P' b).ord2 (m.digitIndex x) ≤ -m.push R (P' b) := by
    intro b hb
    rw [order_norm_eq_sum_fiber, push_apply_eq_sum_preimage, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun Q hQ => ?_
    have hQ' := (hFiberMemIff b Q).1 hQ
    rw [hOrderPosAux Q b hQ']
    rcases lt_or_ge 1 (Q.ord2 (t - algebraMap AlgNumbers Ω b)) with h | h
    · exact ((hOrderGeTwoAux2 Q b h).2.2).le
    · have hx0 : x ≠ 0 := fun h0 => hValNotLtOne b hb Q hQ' (by rw [h0, map_zero]; exact zero_lt_one)
      have : ¬ 0 < Q.ord2 x := fun hpos => hValNotLtOne b hb Q hQ' ((Q.order_pos_iff_valuation_lt_one hx0).1 hpos)
      omega
  have hx0 : x ≠ 0 := by
    have hpos : 0 < R.degree := by rw [hRDegree]; omega
    rw [Finsupp.degree_apply] at hpos
    obtain ⟨Q, -, hQ⟩ := Finset.exists_lt_of_sum_lt (by simpa using hpos :
      ∑ Q ∈ R.support, (0 : ℤ) < ∑ Q ∈ R.support, R Q)
    have hScalarCondition : 0 ≤ Q.ord2 t := by
      by_contra h
      rw [hRZeroOfOrderNeg Q (not_le.1 h)] at hQ
      exact lt_irrefl _ hQ
    have := hOrderPosAux Q (Q.ev t) (hfin Q hScalarCondition)
    exact (hOrderGeTwoAux2 Q (Q.ev t) (by omega)).2.1
  have hAB' : m.digitIndex x * aeval y B = aeval y A := by
    apply (algebraMap AlgNumbers⟮t⟯ Ω).injective
    rw [map_mul, ← aeval_algebraMap_apply, ← aeval_algebraMap_apply, hy,
      AdjoinSimple.algebraMap_gen]
    exact hAB
  have hNormXNeZero : m.digitIndex x ≠ 0 := norm_ne_zero m hx0
  have hB0 : aeval y B ≠ 0 := fun h => hB ((transcendental_iff.1 (gen_isSeparating hsep).1) B h)
  have hdvd : ∀ b ∈ S, (X - C b) ^ (m.push R (P' b)).toNat ∣ B := by
    intro b hb
    refine pow_dvd_of_valuation_le (hyv b) hB ?_
    have hValYLeOne : (P' b).1 y ≤ 1 := by
      rw [← sub_add_cancel y (algebraMap AlgNumbers AlgNumbers⟮t⟯ b)]
      exact (P' b).1.map_add_le (hylt b).le (valuation_constant_le_one _ b)
    have hA : 0 ≤ (P' b).ord2 (aeval y A) := ((P' b).order_nonneg_iff_valuation_le_one2 _).2 (valuation_aeval_le_one4 _ hValYLeOne A)
    have hAevalANeZero : aeval y A ≠ 0 := hAB' ▸ mul_ne_zero hNormXNeZero hB0
    have hmul := (P' b).order_mul3 hNormXNeZero hB0
    rw [hAB'] at hmul
    have := hOrderLeNegPush b hb
    rw [(P' b).v_eq_sum_V hB0, WithZero.exp_le_exp, Int.toNat_of_nonneg (hPushNonneg b)]
    omega
  have hinj : Set.InjOn P' S := by
    intro b₁ _ b₂ _ h
    have e₁ : (P' b₁).ev y = b₁ := Place2.ev_eq_of_residue _ (hylt b₁)
    have e₂ : (P' b₂).ev y = b₂ := Place2.ev_eq_of_residue _ (hylt b₂)
    rw [← e₁, ← e₂, h]
  have hsupp : (m.push R).support ⊆ S.image P' := by
    intro P hP
    rw [Finsupp.mem_support_iff, push_apply_eq_sum_preimage] at hP
    obtain ⟨Q, hQ, hSummandNeZero⟩ := Finset.exists_ne_zero_of_sum_ne_zero hP
    have hScalarCondition : 0 ≤ Q.ord2 t := by
      by_contra h
      exact hSummandNeZero (hRZeroOfOrderNeg Q (not_le.1 h))
    have h1 := hfin Q hScalarCondition
    have h2 := hOrderPosAux Q _ h1
    have h3 : 2 ≤ Q.ord2 (t - algebraMap AlgNumbers Ω (Q.ev t)) := by omega
    have hres := (Set.Finite.mem_toFinset _).1 hQ
    refine Finset.mem_image.2 ⟨Q.ev t, (hOrderGeTwoAux2 Q _ h3).1, ?_⟩
    rw [← hres]
    exact ((residue_over_zero_place hsep (Q.ev t) Q (P' (Q.ev t)) (by rw [hP' _]; norm_num)).2 h1).symm
  have hsum : (m.push R).degree = ∑ b ∈ S, m.push R (P' b) := by
    rw [Finsupp.degree_apply, Finset.sum_subset hsupp fun P _ hP => Finsupp.notMem_support_iff.1 hP,
      Finset.sum_image hinj]
  have hle := sum_root_powers_le_nat_degree S (fun b => (m.push R (P' b)).toNat) hB hdvd
  have hcast : ∑ b ∈ S, ((m.push R (P' b)).toNat : ℤ) ≤ B.natDegree := by exact_mod_cast hle
  rw [Finset.sum_congr rfl fun b _ => Int.toNat_of_nonneg (hPushNonneg b), ← hsum, FunctionFieldMorphism.degree_push,
    hRDegree] at hcast
  omega

end ArithmeticCore.EffectiveDiophantineBounds
