/- Reading edition
Restricts places along field embeddings with ramification indices summing to the extension
degree, proves the product formula Σ ord(u) = 0, and relates heights to degrees of
coordinate ratios and polynomial roots.
-/

import P.AdditionalResults.P.PlacesFromDedekindPrimesAndIntegrality

namespace ArithmeticBackground
open IntermediateField WithZero
noncomputable section
variable {k Φ E L M : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field Φ] [Algebra k Φ] [OneVariableFunctionField k Φ]
  [Field E] [Algebra k E] [OneVariableFunctionField k E] [Field L] [Algebra k L] [OneVariableFunctionField k L] [Field M] [Algebra k M] [OneVariableFunctionField k M]

theorem finite_dimensional_field_range (φ : E →ₐ[k] L) : FiniteDimensional φ.fieldRange L := by
  obtain ⟨t, ht, -⟩ := OneVariableFunctionField.out (k := k) (Φ := E)
  have := finiteDimensional_adjoin_transcendental2 (k := k) (t := φ t) fun h =>
    ht ((isAlgebraic_algHom_iff φ φ.injective).1 h)
  let _ := (inclusion (adjoin_simple_le_iff.2 ⟨t, rfl⟩ : k⟮φ t⟯ ≤ φ.fieldRange)).toAlgebra
  have : IsScalarTower k⟮φ t⟯ φ.fieldRange L := .of_algebraMap_eq fun _ => rfl
  exact Module.Finite.of_restrictScalars_finite k⟮φ t⟯ _ _

theorem exists_place_and_positive_order_factor (φ : E →ₐ[k] L) (w : IndexSet k L) :
    ∃ p : IndexSet k E × ℕ, 0 < p.2 ∧ ∀ u, w.ord2 (φ u) = p.2 * p.1.ord2 u := by
  obtain ⟨v, hWitness⟩ := exists_place (k := k) (w.val.valuationSubring.comap (φ : E →+* L))
    (fun c => w.ordGe_zero_iff.1 (φ.commutes c ▸ w.ordGe_zero_algebraMap c : w.OrderGE (φ (algebraMap k E c)) 0)) fun h0 => by
      have := finite_dimensional_field_range φ
      simpa using (w.ordGe_iff_le_ord (inv_ne_zero w.uniformizer_ne_zero3)).1 (w.ordGe_zero_iff.2 (mem_valuation_subring_of_is_integral3
        (R := φ.fieldRange) w.val.valuationSubring (fun ⟨_, r, hr⟩ => hr ▸ h0.ge (trivial : r ∈ ⊤))
          (IsIntegral.of_finite _ _)))
  have h1 : ∀ u, w.OrderGE (φ u) 0 ↔ v.OrderGE u 0 := fun u => w.ordGe_zero_iff.trans (hWitness u)
  have h2 := (h1 v.uniformizer⁻¹).not.2 (by simp [v.ordGe_iff, v.uniformizer_ne_zero3])
  rw [w.ordGe_iff, not_or, map_inv₀, w.order_inv2] at h2
  refine ⟨(v, (w.ord2 (φ v.uniformizer)).toNat), by omega, fun u => ?_⟩
  rw [Int.toNat_of_nonneg (by omega)]
  exact v.ord_map_eq_mul_of_dominates (φ : E →+* L) w (fun u => (h1 u).2) u


def upper_companion (φ : E →ₐ[k] L) (w : IndexSet k L) : IndexSet k E := (exists_place_and_positive_order_factor φ w).choose.1
def ramificationBound (φ : E →ₐ[k] L) (w : IndexSet k L) : ℕ := (exists_place_and_positive_order_factor φ w).choose.2

theorem ramIndex_pos (φ : E →ₐ[k] L) (w : IndexSet k L) : 0 < ramificationBound φ w := (exists_place_and_positive_order_factor φ w).choose_spec.1
theorem order_map (φ : E →ₐ[k] L) (w : IndexSet k L) (u : E) : w.ord2 (φ u) = ramificationBound φ w * (upper_companion φ w).ord2 u :=
  (exists_place_and_positive_order_factor φ w).choose_spec.2 u

theorem ordGe_map_iff (φ : E →ₐ[k] L) (w : IndexSet k L) (u : E) (n : ℤ) :
    w.OrderGE (φ u) (ramificationBound φ w * n) ↔ (upper_companion φ w).OrderGE u n := by
  rw [IndexSet.ordGe_iff, IndexSet.ordGe_iff, order_map, map_eq_zero,
    mul_le_mul_iff_right₀ (by exact_mod_cast ramIndex_pos φ w)]

theorem ordGe_one_map_iff (φ : E →ₐ[k] L) (w : IndexSet k L) (u : E) : w.OrderGE (φ u) 1 ↔ (upper_companion φ w).OrderGE u 1 := by
  rw [IndexSet.ordGe_iff, IndexSet.ordGe_iff, order_map, map_eq_zero]
  exact or_congr_right (mul_pos_iff_of_pos_left (α := ℤ) (by exact_mod_cast ramIndex_pos φ w))

theorem ordGe_zero_map_iff (φ : E →ₐ[k] L) (w : IndexSet k L) (u : E) : w.OrderGE (φ u) 0 ↔ (upper_companion φ w).OrderGE u 0 := by
  simpa using ordGe_map_iff φ w u 0
theorem ramification_index_comp (φ : E →ₐ[k] L) (ψ : L →ₐ[k] M) (w : IndexSet k M) : upper_companion (ψ.comp φ) w = upper_companion φ (upper_companion ψ w) := IndexSet.eq_of_regular_imp_regular fun u hu =>
  (ordGe_zero_map_iff φ _ u).1 ((ordGe_zero_map_iff ψ w _).1 ((ordGe_zero_map_iff (ψ.comp φ) w u).2 hu))

theorem finiteDimensional_fieldRange (φ : E →ₐ[k] L) : FiniteDimensional φ.fieldRange L := finite_dimensional_field_range φ

theorem extDegree_pos (φ : E →ₐ[k] L) : 0 < growthRate φ := by
  have := finite_dimensional_field_range φ
  exact Module.finrank_pos


open IsDedekindDomain in
theorem exists_places_over_prime (φ : E →ₐ[k] L) {R : Type} [CommRing R] [IsDedekindDomain R] [Algebra R E]
    [IsFractionRing R E] (h : ∀ c : k, algebraMap k E c ∈ (algebraMap R E).range)
    (p : HeightOneSpectrum R) : ∃ T : Finset (IndexSet k L),
      (∀ w, w ∈ T ↔ upper_companion φ w = ofPrime2 h p) ∧ ∑ w ∈ T, ramificationBound φ w = growthRate φ := by
  classical
  let _ : Algebra E L := (φ : E →+* L).toAlgebra
  let _ : Algebra R L := ((φ : E →+* L).comp (algebraMap R E)).toAlgebra
  have : IsScalarTower R E L := .of_algebraMap_eq fun _ => rfl
  have hr : Module.finrank E L = growthRate φ := Algebra.finrank_eq_of_equiv_equiv
    (AlgEquiv.ofInjectiveField φ).toRingEquiv (RingEquiv.refl L) (RingHom.ext fun _ => rfl)
  have : FiniteDimensional E L := Module.finite_of_finrank_pos (hr ▸ extDegree_pos φ)
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  have := integralClosure.isDedekindDomain R E L
  have := integralClosure.isFractionRing_of_finite_extension (A := R) E L
  have := IsIntegralClosure.finite R E L (integralClosure R L)
  have : FaithfulSMul R (integralClosure R L) := (faithfulSMul_iff_algebraMap_injective _ _).2
    fun a b e => IsFractionRing.injective R E (φ.injective (congrArg Subtype.val e))
  have hc : ∀ c : k, ∃ r : R, algebraMap R L r = algebraMap k L c := fun c =>
    let ⟨r, hr⟩ := h c; ⟨r, (congrArg φ hr).trans (φ.commutes c)⟩
  have h' : ∀ c : k, algebraMap k L c ∈ (algebraMap (integralClosure R L) L).range := fun c =>
    let ⟨r, hr⟩ := hc c; ⟨algebraMap R _ r, hr⟩
  have hm : ∀ (P : HeightOneSpectrum (integralClosure R L)) s,
      (ofPrime2 h' P).OrderGE (algebraMap _ L s) 1 ↔ s ∈ P.asIdeal := fun P s =>
    (IndexSet.ordGe_one_iff _).trans (P.valuation_lt_one_iff_mem s)
  have := p.isMaximal
  have hP := fun P => IsDedekindDomain.mem_primesOverFinset_iff p.ne_bot (integralClosure R L) (P := P)
  let f : IsDedekindDomain.primesOverFinset p.asIdeal (integralClosure R L) →
      HeightOneSpectrum (integralClosure R L) := fun P =>
    ⟨P, ((hP P).1 P.2).1, Ideal.ne_bot_of_mem_primesOver p.ne_bot ((hP P).1 P.2)⟩
  have key : ∀ P, upper_companion φ (ofPrime2 h' (f P)) = ofPrime2 h p ∧ ramificationBound φ (ofPrime2 h' (f P)) =
      p.asIdeal.ramificationIdx' P.1 * p.asIdeal.inertiaDeg' P.1 := fun P => by
    have : (f P).asIdeal.LiesOver p.asIdeal := ((hP P).1 P.2).2
    have h1 : ∀ u, (ofPrime2 h' (f P)).ord2 (φ u) =
        p.asIdeal.ramificationIdx' P.1 * (ofPrime2 h p).ord2 u := fun u => by
      change -log ((f P).valuation L (algebraMap E L u)) = _ * -log (p.valuation E u)
      rw [← p.valuation_liesOver L (f P) u, log_pow, nsmul_eq_mul, mul_neg]
    have h2 : upper_companion φ (ofPrime2 h' (f P)) = ofPrime2 h p := (IndexSet.eq_of_regular_imp_regular fun u hu =>
      (ordGe_zero_map_iff φ _ u).1 ((IndexSet.ordGe_iff _).2 (((IndexSet.ordGe_iff _).1 hu).imp (by simp)
        fun h0 => by rw [h1]; positivity))).symm
    have h3 : p.asIdeal.inertiaDeg' (f P).asIdeal = 1 := by
      rw [Ideal.inertiaDeg'_algebraMap]
      refine ((LinearEquiv.ofBijective (Algebra.linearMap _ _) ⟨FaithfulSMul.algebraMap_injective _ _,
        fun x => ?_⟩).finrank_eq.symm).trans (Module.finrank_self _)
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨c, hs⟩ := (ofPrime2 h' (f P)).exists_const_order_sub_ge_one
        ((IndexSet.ordGe_zero_iff _).2 ((f P).valuation_le_one s))
      obtain ⟨r, hr⟩ := hc c
      rw [← hr] at hs
      exact ⟨Ideal.Quotient.mk _ r, (Ideal.Quotient.eq.2 ((hm _ (s - algebraMap R _ r)).1 hs)).symm⟩
    have h4 := (order_map φ _ _).symm.trans (h1 (ofPrime2 h p).uniformizer)
    rw [h2] at h4
    exact ⟨h2, by rw [h3]; simpa using h4⟩
  refine ⟨Finset.univ.image fun P => ofPrime2 h' (f P), fun w => ⟨fun hw => ?_, fun hw => ?_⟩, ?_⟩
  · obtain ⟨P, -, rfl⟩ := Finset.mem_image.1 hw
    exact (key P).1
  · obtain ⟨P, rfl⟩ := w.exists_prime_eq h' fun b => w.ordGe_zero_iff.2 (mem_valuation_subring_of_is_integral3 w.val.valuationSubring
      (fun r : R => w.ordGe_zero_iff.1 ((ordGe_zero_map_iff φ w (algebraMap R E r)).2
        (hw ▸ (IndexSet.ordGe_zero_iff _).2 (p.valuation_le_one r)))) b.2)
    refine Finset.mem_image.2 ⟨⟨P.asIdeal, (hP _).2 ⟨P.isPrime, ⟨Ideal.ext fun r => ?_⟩⟩⟩,
      Finset.mem_univ _, rfl⟩
    refine Iff.trans ?_ ((ordGe_one_map_iff φ _ (algebraMap R E r)).symm.trans (hm P (algebraMap R _ r)))
    rw [hw, IndexSet.ordGe_one_iff]
    exact (p.valuation_lt_one_iff_mem r).symm
  · rw [Finset.sum_image fun P _ Q _ e => Subtype.ext (Ideal.ext fun s =>
      (hm (f P) s).symm.trans ((show ofPrime2 h' (f P) = ofPrime2 h' (f Q) from e) ▸ hm (f Q) s)), ← hr,
      ← Ideal.sum_ramification_inertia (integralClosure R L) E L p.ne_bot, ← Finset.sum_coe_sort
        (IsDedekindDomain.primesOverFinset p.asIdeal (integralClosure R L))]
    exact Finset.sum_congr rfl fun P _ => (key P).2

omit [CharZero k] [OneVariableFunctionField k Φ] in
theorem IndexSet.transcendental_of_ord_ne_zero (v : IndexSet k Φ) {u : Φ} (h : v.ord2 u ≠ 0) : Transcendental k u :=
  transcendental_iff_ne_algebra_map.2 fun c e => h (by simp [e])

theorem exists_fiber_sum_step_index_eq_growth_rate (φ : E →ₐ[k] L) (v : IndexSet k E) : ∃ T : Finset (IndexSet k L),
    (∀ w, w ∈ T ↔ upper_companion φ w = v) ∧ ∑ w ∈ T, ramificationBound φ w = growthRate φ := by
  obtain ⟨_, _, -⟩ := integralClosure_dedekind (v.transcendental_of_ord_ne_zero (u := v.uniformizer) (by simp))
  obtain ⟨p, hp⟩ := v.exists_prime_eq (algebra_map_mem_integral_closure_range v.uniformizer) fun b =>
    v.ordGe_zero_of_integral (v.ordGe_iff.2 (by simp)) b.2
  simpa only [← hp] using exists_places_over_prime φ (algebra_map_mem_integral_closure_range v.uniformizer) p

theorem finite_upper_companion_fiber (φ : E →ₐ[k] L) (v : IndexSet k E) : {w | upper_companion φ w = v}.Finite := let ⟨T, h, _⟩ := exists_fiber_sum_step_index_eq_growth_rate φ v; T.finite_toSet.subset fun w hw => (h w).2 hw


def stableLead (φ : E →ₐ[k] L) (v : IndexSet k E) : Finset (IndexSet k L) := (finite_upper_companion_fiber φ v).toFinset
@[simp] theorem mem_jetLead {φ : E →ₐ[k] L} {v : IndexSet k E} {w : IndexSet k L} : w ∈ stableLead φ v ↔ upper_companion φ w = v := by
  simp [stableLead]

theorem sum_step_index_eq_sum_range (φ : E →ₐ[k] L) (v : IndexSet k E) : ∑ w ∈ stableLead φ v, ramificationBound φ w = growthRate φ := by
  obtain ⟨T, h, h'⟩ := exists_fiber_sum_step_index_eq_growth_rate φ v
  rwa [show stableLead φ v = T from Finset.ext fun w => mem_jetLead.trans (h w).symm]

theorem upper_companion_surjective (φ : E →ₐ[k] L) : Function.Surjective (upper_companion φ) := fun v =>
  let ⟨w, hw, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((sum_step_index_eq_sum_range φ v).trans_ne (extDegree_pos φ).ne')
  ⟨w, mem_jetLead.1 hw⟩


omit [IsAlgClosed k] [CharZero k] [OneVariableFunctionField k Φ] in
theorem of_adjoin_eq_top {t : Φ} (ht : Transcendental k t) (h : k⟮t⟯ = ⊤) : OneVariableFunctionField k Φ :=
  ⟨t, ht, h ▸ Module.finite_of_finrank_eq_succ IntermediateField.finrank_top⟩

open scoped algebraAdjoinAdjoin in
theorem exists_zero_places_sum_eq_degree (u : Φ) : ∃ T : Finset (IndexSet k Φ),
    (∀ v, v ∈ T ↔ 0 < v.ord2 u) ∧ ∑ v ∈ T, v.ord2 u = indexWeight k u := by
  by_cases hu : IsAlgebraic k u
  · refine ⟨∅, fun v => iff_of_false (by simp) fun h => v.transcendental_of_ord_ne_zero h.ne' hu, ?_⟩
    rw [indexWeight, Module.finrank_of_not_finite fun h => ?_]
    · rfl
    obtain ⟨t, ht, -⟩ := OneVariableFunctionField.out (k := k) (Φ := Φ)
    have := adjoin.finiteDimensional hu.isIntegral
    have := Module.Finite.trans (R := k) k⟮u⟯ Φ
    exact ht (IsAlgebraic.of_finite k t)
  have : OneVariableFunctionField k k⟮u⟯ := of_adjoin_eq_top (t := AdjoinSimple.gen k u) (fun h => hu h.algebraMap)
    (lift_injective k⟮u⟯ ((lift_adjoin_simple k k⟮u⟯ _).trans (lift_top k k⟮u⟯).symm))
  have := adjoin_singleton_isPrincipal (k := k) u
  let x : Algebra.adjoin k {u} := ⟨u, Algebra.self_mem_adjoin_singleton k u⟩
  have hx : Prime x := by
    convert (MulEquiv.prime_iff (Polynomial.algEquivOfTranscendental k u hu)).2 Polynomial.prime_X
    exact (Polynomial.aeval_X x).symm
  let p : IsDedekindDomain.HeightOneSpectrum (Algebra.adjoin k {u}) :=
    ⟨Ideal.span {x}, (Ideal.span_singleton_prime hx.ne_zero).2 hx, by simpa using hx.ne_zero⟩
  have h : ∀ c : k, algebraMap k k⟮u⟯ c ∈ (algebraMap (Algebra.adjoin k {u}) k⟮u⟯).range :=
    fun c => ⟨algebraMap k _ c, rfl⟩
  obtain ⟨T, h1, h2⟩ := exists_places_over_prime k⟮u⟯.val h p
  have h3 : ∀ v ∈ T, v.ord2 u = ramificationBound k⟮u⟯.val v := fun v hWitness => by
    refine (order_map k⟮u⟯.val v (algebraMap _ _ x)).trans ?_
    rw [(h1 v).1 hWitness, IndexSet.ord2, show (ofPrime2 h p).val (algebraMap _ _ x) = _ from
      (p.valuation_of_algebraMap x).trans (p.intValuation_singleton hx.ne_zero rfl)]
    simp
  refine ⟨T, fun v => ⟨fun hWitness => h3 v hWitness ▸ Nat.cast_pos.2 (ramIndex_pos _ v), fun hWitness => (h1 v).2 ?_⟩, by
    rw [Finset.sum_congr rfl h3, ← Nat.cast_sum, h2, growthRate, fieldRange_val, indexWeight]⟩
  obtain ⟨P, hP⟩ := (upper_companion k⟮u⟯.val v).exists_prime_eq h fun b => (ordGe_zero_map_iff _ v _).1
    (v.ordGe_zero_of_integral (v.ordGe_iff.2 (Or.inr hWitness.le)) (isIntegral_algebraMap (x := b)))
  have h4 := (ordGe_one_map_iff k⟮u⟯.val v (algebraMap _ _ x)).1 (v.ordGe_iff.2 (Or.inr hWitness))
  rw [hP, IndexSet.ordGe_one_iff] at h4
  rw [hP, IsDedekindDomain.HeightOneSpectrum.ext (p.isMaximal.eq_of_le P.isPrime.ne_top
    ((Ideal.span_singleton_le_iff_mem _).2 ((P.valuation_lt_one_iff_mem x).1 h4)))]

theorem finite_ord_ne_zero (u : Φ) : {v : IndexSet k Φ | v.ord2 u ≠ 0}.Finite := by
  obtain ⟨T, h, -⟩ := exists_zero_places_sum_eq_degree (k := k) u
  obtain ⟨T', h', -⟩ := exists_zero_places_sum_eq_degree (k := k) u⁻¹
  refine (T.finite_toSet.union T'.finite_toSet).subset fun v hWitness => ?_
  simpa [h, h'] using (lt_or_gt_of_ne hWitness).symm

theorem finsum_pos_part_ord_eq_degree (u : Φ) : ∑ᶠ v : IndexSet k Φ, max (v.ord2 u) 0 = indexWeight k u := by
  obtain ⟨T, h, h'⟩ := exists_zero_places_sum_eq_degree (k := k) u
  rw [finsum_eq_sum_of_support_subset (s := T) _ fun v hWitness => (h v).2 (by simpa using hWitness), ← h']
  exact Finset.sum_congr rfl fun v hWitness => max_eq_left ((h v).1 hWitness).le

theorem finsum_neg_part_ord_eq_degree (u : Φ) : ∑ᶠ v : IndexSet k Φ, max (-v.ord2 u) 0 = indexWeight k u := by
  have h : ∀ u : Φ, k⟮u⁻¹⟯ ≤ k⟮u⟯ := fun u =>
    adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self k u))
  have h1 := finsum_pos_part_ord_eq_degree (k := k) u⁻¹
  rw [indexWeight, le_antisymm (h u) (by simpa using h u⁻¹)] at h1
  simpa only [IndexSet.order_inv2, indexWeight] using h1

theorem hasFiniteSupport_pos_part (u : Φ) : Function.HasFiniteSupport fun v : IndexSet k Φ => max (v.ord2 u) 0 :=
  (finite_ord_ne_zero u).subset fun v hWitness h => hWitness (by simp [h])
theorem hasFiniteSupport_neg_part (u : Φ) : Function.HasFiniteSupport fun v : IndexSet k Φ => max (-v.ord2 u) 0 :=
  (finite_ord_ne_zero u).subset fun v hWitness h => hWitness (by simp [h])
theorem finsum_ord_eq_zero (u : Φ) : ∑ᶠ v : IndexSet k Φ, v.ord2 u = 0 := by
  rw [← sub_self (indexWeight k u : ℤ)]
  nth_rw 1 [← finsum_pos_part_ord_eq_degree]
  rw [← finsum_neg_part_ord_eq_degree, ← finsum_sub_distrib (hasFiniteSupport_pos_part u) (hasFiniteSupport_neg_part u)]
  exact finsum_congr fun v => by omega


variable {ι : Type} [Fintype ι]
omit [IsAlgClosed k] [CharZero k] [OneVariableFunctionField k Φ] in
theorem IndexSet.ordGe_minOrd (v : IndexSet k Φ) (y : ι → Φ) (i : ι) : v.OrderGE (y i) (v.placeOrder3 y) := by
  rw [IndexSet.OrderGE, IndexSet.placeOrder3, neg_neg]
  exact (Finset.le_sup (f := fun i => v.val (y i)) (Finset.mem_univ i)).trans le_exp_log

omit [IsAlgClosed k] [CharZero k] [OneVariableFunctionField k Φ] in
theorem IndexSet.exists_coord_attaining_minOrd (v : IndexSet k Φ) {y : ι → Φ} (hy : y ≠ 0) : ∃ i, y i ≠ 0 ∧ v.ord2 (y i) = v.placeOrder3 y := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hy
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup _ ⟨j, Finset.mem_univ j⟩ fun i => v.val (y i)
  refine ⟨i, fun h => hj ?_, by rw [IndexSet.placeOrder3, hi, IndexSet.ord2]⟩
  simpa [h] using (Finset.le_sup (f := fun i => v.val (y i)) (Finset.mem_univ j)).trans_eq hi

omit [IsAlgClosed k] [CharZero k] [OneVariableFunctionField k Φ] in
theorem IndexSet.minOrd_smul (v : IndexSet k Φ) {y : ι → Φ} (hy : y ≠ 0) {c : Φ} (hc : c ≠ 0) :
    v.placeOrder3 (c • y) = v.ord2 c + v.placeOrder3 y := by
  obtain ⟨i, h1, h2⟩ := v.exists_coord_attaining_minOrd hy
  obtain ⟨j, h3, h4⟩ := v.exists_coord_attaining_minOrd (smul_ne_zero hc hy)
  have h5 := (v.ordGe_iff_le_ord (mul_ne_zero hc h1)).1 (v.ordGe_minOrd (c • y) i)
  have hBLe14 := (v.ordGe_iff_le_ord h3).1 ((v.ordGe_ord_self c).mul (v.ordGe_minOrd y j))
  rw [v.order_mul6 hc h1] at h5
  omega

omit [IsAlgClosed k] [CharZero k] [OneVariableFunctionField k Φ] in
theorem minOrd_zero (v : IndexSet k Φ) : v.placeOrder3 (0 : ι → Φ) = 0 := by
  rw [IndexSet.placeOrder3, (Finset.sup_eq_bot_iff (fun i => v.val ((0 : ι → Φ) i)) _).2
    fun i _ => map_zero v.val]
  rfl
theorem finite_minOrd_ne_zero (y : ι → Φ) : {v : IndexSet k Φ | v.placeOrder3 y ≠ 0}.Finite := by
  by_cases hy : y = 0
  · simp [hy, minOrd_zero]
  exact (Set.finite_iUnion fun i => finite_ord_ne_zero (y i)).subset fun v hWitness =>
    let ⟨i, _, h⟩ := v.exists_coord_attaining_minOrd hy; Set.mem_iUnion.2 ⟨i, h.trans_ne hWitness⟩

theorem hasFiniteSupport_ord_sub_minOrd (y : ι → Φ) (c : Φ) : Function.HasFiniteSupport fun v : IndexSet k Φ => v.ord2 c - v.placeOrder3 y :=
  ((finite_ord_ne_zero c).union (finite_minOrd_ne_zero y)).subset (Function.support_sub _ _)
theorem height_eq_finsum_ord_sub (y : ι → Φ) (c : Φ) : ht k y = ∑ᶠ v : IndexSet k Φ, (v.ord2 c - v.placeOrder3 y) := by
  rw [finsum_sub_distrib (finite_ord_ne_zero c) (finite_minOrd_ne_zero y), finsum_ord_eq_zero, ht, finsum_neg_distrib, zero_sub]
theorem height_smul (y : ι → Φ) {c : Φ} (hc : c ≠ 0) : ht k (c • y) = ht k y := by
  by_cases hy : y = 0
  · simp [hy]
  rw [height_eq_finsum_ord_sub _ c, ht]
  exact finsum_congr fun v => by rw [v.minOrd_smul hy hc]; ring

theorem ht_nonneg (y : ι → Φ) : 0 ≤ ht k y := by
  by_cases hy : y = 0
  · simp [hy, ht, minOrd_zero]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  exact height_eq_finsum_ord_sub (k := k) y (y i) ▸ finsum_nonneg fun v => sub_nonneg.2 ((v.ordGe_iff_le_ord hi).1 (v.ordGe_minOrd y i))

theorem hasFiniteSupport_pullback (φ : E →ₐ[k] L) {f : IndexSet k E → ℤ} (hf : Function.HasFiniteSupport f) :
    Function.HasFiniteSupport fun w => ramificationBound φ w * f (upper_companion φ w) :=
  (Set.Finite.preimage' hf fun v _ => finite_upper_companion_fiber φ v).subset fun _ hw => right_ne_zero_of_mul hw
theorem finsum_pullback_eq_mul (φ : E →ₐ[k] L) {f : IndexSet k E → ℤ} (hf : Function.HasFiniteSupport f) :
    ∑ᶠ w, ramificationBound φ w * f (upper_companion φ w) = growthRate φ * ∑ᶠ v, f v := by
  classical
  rw [finsum_eq_sum f hf, finsum_eq_sum_of_support_subset (s := hf.toFinset.biUnion (stableLead φ)) _
    fun w hw => Finset.mem_biUnion.2 ⟨_, hf.mem_toFinset.2 (right_ne_zero_of_mul hw), mem_jetLead.2 rfl⟩,
    Finset.sum_biUnion fun v _ v' _ h =>
      Finset.disjoint_left.2 fun w h1 h2 => h ((mem_jetLead.1 h1).symm.trans (mem_jetLead.1 h2)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← sum_step_index_eq_sum_range φ v, Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun w hw => by rw [mem_jetLead.1 hw]
theorem degree_le_height_of_pole_bound {y : ι → Φ} {u : Φ} {j : ι}
    (h : u ≠ 0 → y j ≠ 0 ∧ ∀ v : IndexSet k Φ, v.ord2 u < 0 → v.placeOrder3 y ≤ v.ord2 (y j) + v.ord2 u) :
    (indexWeight k u : ℤ) ≤ ht k y := by
  rw [← finsum_neg_part_ord_eq_degree]
  by_cases hu : u = 0
  · simpa [hu] using ht_nonneg y
  rw [height_eq_finsum_ord_sub _ (y j)]
  refine finsum_le_finsum (hasFiniteSupport_neg_part u) (hasFiniteSupport_ord_sub_minOrd _ _) fun v => ?_
  have := (h hu).2 v
  have := (v.ordGe_iff_le_ord (h hu).1).1 (v.ordGe_minOrd y j)
  simp only
  omega
theorem ht_map_eq_growth_rate_mul (φ : E →ₐ[k] L) (y : ι → E) : ht k (fun i => φ (y i)) = growthRate φ * ht k y := by
  by_cases hy : y = 0
  · rw [hy, show (fun i => φ ((0 : ι → E) i)) = 0 from funext fun _ => map_zero φ]
    simp [ht, minOrd_zero]
  rw [ht, ht, ← finsum_pullback_eq_mul φ ((finite_minOrd_ne_zero y).subset fun v hWitness => neg_ne_zero.1 hWitness)]
  refine finsum_congr fun w => ?_
  obtain ⟨i, h1, h2⟩ := (upper_companion φ w).exists_coord_attaining_minOrd hy
  obtain ⟨j, h3, h4⟩ := w.exists_coord_attaining_minOrd (y := fun i => φ (y i)) fun h => h1 (by simpa using congrFun h i)
  have h5 := (w.ordGe_iff_le_ord ((map_ne_zero φ).2 h1)).1 (w.ordGe_minOrd (fun i => φ (y i)) i)
  have hBLe14 := (w.ordGe_iff_le_ord h3).1 ((ordGe_map_iff φ w _ _).2 ((upper_companion φ w).ordGe_minOrd y j))
  rw [order_map, h2] at h5
  linarith

theorem degree_ratio_le_height (y : ι → Φ) (i j : ι) : (indexWeight k (y i / y j) : ℤ) ≤ ht k y := degree_le_height_of_pole_bound fun h =>
  let ⟨hi, hj⟩ := div_ne_zero_iff.1 h
  ⟨hj, fun v _ => by simpa [v.order_div2 hi hj] using (v.ordGe_iff_le_ord hi).1 (v.ordGe_minOrd y i)⟩

theorem height_le_sum_degree_ratios (y : ι → Φ) {j : ι} (hj : y j ≠ 0) : ht k y ≤ ∑ i, (indexWeight k (y i / y j) : ℤ) := by
  simp only [← finsum_neg_part_ord_eq_degree]
  rw [height_eq_finsum_ord_sub _ (y j), sum_finsum_comm _ _ fun i _ => hasFiniteSupport_neg_part (y i / y j)]
  refine finsum_le_finsum (hasFiniteSupport_ord_sub_minOrd _ _) ((Set.finite_iUnion fun i => hasFiniteSupport_neg_part (y i / y j)).subset
    fun v hWitness => let ⟨i, _, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hWitness; Set.mem_iUnion.2 ⟨i, h⟩)
    fun v => ?_
  obtain ⟨i, h1, h2⟩ := v.exists_coord_attaining_minOrd (y := y) fun h => hj (congrFun h j)
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => max (-v.ord2 (y i / y j)) 0)
    (fun _ _ => le_max_right _ _) (Finset.mem_univ i))
  simp [v.order_div2 h1 hj, h2]

theorem degree_root_le_height_coeffs {n : ℕ} (a : Fin (n + 1) → Φ) (ha : a ≠ 0) (u : Φ) (h : ∑ i, a i * u ^ (i : ℕ) = 0) :
    (indexWeight k u : ℤ) ≤ ht k a := by
  classical
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.univ.filter (a · ≠ 0)) id
    (let ⟨i, hi⟩ := Function.ne_iff.1 ha; ⟨i, by simpa using hi⟩)
  have a0 := (Finset.mem_filter.1 hj).2
  refine degree_le_height_of_pole_bound fun hu => ⟨a0, fun v hWitness => ?_⟩
  have h1 : v.OrderGE (a j * u ^ (j : ℕ)) (v.placeOrder3 a + ((j : ℕ) - 1) * v.ord2 u) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), add_eq_zero_iff_eq_neg] at h
    refine h ▸ (IndexSet.OrderGE.sum2 fun i hi => ?_).neg2
    by_cases h0 : a i = 0
    · simp [h0]
    have : (i : ℕ) < j := lt_of_le_of_ne (α := Fin (n + 1)) (hmax i (by simpa using h0))
      (Finset.ne_of_mem_erase hi)
    exact ((v.ordGe_minOrd a i).mul ((v.ordGe_ord_self u).pow i)).mono
      (add_le_add le_rfl (mul_le_mul_of_nonpos_right (by omega) hWitness.le))
  rw [v.ordGe_iff_le_ord (mul_ne_zero a0 (pow_ne_zero _ hu)), v.order_mul6 a0 (pow_ne_zero _ hu), v.order_pow_mul] at h1
  linarith

theorem exists_linear_combination_realizing_ht (y : ι → Φ) {b : ι} (hb : y b = 1) : ∃ c : ι → k,
    (∀ v : IndexSet k Φ, v.placeOrder3 y = min (v.ord2 (∑ i, c i • y i)) 0) ∧ (indexWeight k (∑ i, c i • y i) : ℤ) = ht k y := by
  classical
  have := (finite_minOrd_ne_zero (k := k) y).to_subtype
  obtain ⟨c, hc⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun v : {v : IndexSet k Φ | v.placeOrder3 y ≠ 0} => (⟨⟨⟨{u | v.1.OrderGE u (v.1.placeOrder3 y + 1)}, IndexSet.OrderGE.add⟩,
      v.1.order_ge_zero_left _⟩, fun c _ h => h.smul c⟩ : Submodule k Φ).comap (Fintype.linearCombination k y))
    fun v h => by
      obtain ⟨i, h1, h2⟩ := v.1.exists_coord_attaining_minOrd (y := y) fun h => by simpa [hb] using congrFun h b
      have h3 : v.1.OrderGE (Fintype.linearCombination k y (Pi.single i 1)) _ := h.ge trivial
      rw [Fintype.linearCombination_apply_single, one_smul, v.1.ordGe_iff_le_ord h1] at h3
      omega
  have key : ∀ v : IndexSet k Φ, v.placeOrder3 y = min (v.ord2 (∑ i, c i • y i)) 0 := fun v => by
    have h1 := v.ordGe_iff.1 (IndexSet.OrderGE.sum2 (s := Finset.univ) fun i _ => (v.ordGe_minOrd y i).smul (c i))
    have h2 : v.placeOrder3 y ≤ 0 := by simpa [hb, v.ordGe_iff] using v.ordGe_minOrd y b
    by_cases h : v.placeOrder3 y = 0
    · rcases h1 with h1 | h1
      · simp [h, h1]
      · omega
    · have h3 : ¬ v.OrderGE (∑ i, c i • y i) (v.placeOrder3 y + 1) := hc ⟨v, h⟩
      rw [v.ordGe_iff, not_or] at h3
      have := h1.resolve_left h3.1
      omega
  exact ⟨c, key, (finsum_neg_part_ord_eq_degree _).symm.trans (finsum_congr fun v => by rw [key]; omega)⟩


end
end ArithmeticBackground
