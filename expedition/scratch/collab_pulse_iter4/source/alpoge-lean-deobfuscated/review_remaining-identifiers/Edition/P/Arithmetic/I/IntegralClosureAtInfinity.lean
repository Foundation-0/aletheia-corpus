/- Reading edition
Evaluates the polynomial localization at the inverse parameter and identifies regularity
at infinity with integrality over this discrete valuation ring.
-/

module
public import P.Arithmetic.I.IntegralBasisStatements
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Localization.Module

@[expose] public section
noncomputable section

namespace ArithmeticCore.HankelDeterminantsAndCurves
open Polynomial IntermediateField

namespace IntegralClosureAtInfinity

variable {k K : Type} [Field k] [Field K] [Algebra k K]

abbrev originIdeal (k : Type) [Field k] : Ideal k[X] := Ideal.span {X}

instance originIdealIsPrime : (originIdeal k).IsPrime :=
  (Ideal.span_singleton_prime X_ne_zero).mpr prime_X

abbrev originLocalRing (k : Type) [Field k] := Localization.AtPrime (originIdeal k)

instance originLocalRingIsDvr : IsDiscreteValuationRing (originLocalRing k) :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain k[X] (P := originIdeal k) (by simp [originIdeal]) _

theorem mem_origin_compl_iff_const_ne_zero {q : k[X]} : q ∈ (originIdeal k).primeCompl ↔ q.coeff 0 ≠ 0 := by
  rw [Ideal.mem_primeCompl_iff, originIdeal, Ideal.mem_span_singleton, X_dvd_iff]

theorem ne_zero_of_mem_origin_compl {q : k[X]} (hq : q ∈ (originIdeal k).primeCompl) : q ≠ 0 := by
  rintro rfl
  exact mem_origin_compl_iff_const_ne_zero.mp hq (coeff_zero _)

theorem aeval_reflect_inv {x : K} (hx : x ≠ 0) {N : ℕ} {p : k[X]} (hp : p.natDegree ≤ N) :
    aeval x⁻¹ (reflect N p) * x ^ N = aeval x p := by
  let _ := invertibleOfNonzero hx
  simpa only [aeval_def, invOf_eq_inv] using eval₂_reflect_mul_pow (algebraMap k K) x N p hp

theorem coeff_zero_reflect (N : ℕ) (p : k[X]) : (reflect N p).coeff 0 = p.coeff N := by
  rw [coeff_reflect, revAt_le (Nat.zero_le N), Nat.sub_zero]

theorem coeff_bound_reflect (N : ℕ) (p : k[X]) : (reflect N p).coeff N = p.coeff 0 := by
  rw [coeff_reflect, revAt_le le_rfl, Nat.sub_self]

theorem nat_degree_reflect_le_of_le {N : ℕ} {p : k[X]} (hp : p.natDegree ≤ N) :
    (reflect N p).natDegree ≤ N :=
  natDegree_reflect_le.trans (max_le le_rfl hp)

theorem ne_zero_of_transcendental {t : K} (ht : Transcendental k t) : t ≠ 0 := by
  rintro rfl
  exact ht isAlgebraic_zero

theorem transcendental_inv {t : K} (ht : Transcendental k t) : Transcendental k t⁻¹ := by
  rintro ⟨q, hLeadNe14, hq⟩
  have htNeZero13 := ne_zero_of_transcendental ht
  apply ht
  refine ⟨reflect q.natDegree q, by rwa [Ne, reflect_eq_zero_iff], ?_⟩
  have h := aeval_reflect_inv (inv_ne_zero htNeZero13) (le_refl q.natDegree)
  rw [inv_inv, hq] at h
  exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ (inv_ne_zero htNeZero13))

def inverseGenerator (t : K) : k⟮t⟯ := (AdjoinSimple.gen k t)⁻¹

theorem coe_inverse_generator (t : K) : (inverseGenerator (k := k) t : K) = t⁻¹ := by
  simp [inverseGenerator]

theorem coe_aeval_inverse_generator (t : K) (p : k[X]) : ((aeval (inverseGenerator (k := k) t) p : k⟮t⟯) : K) = aeval t⁻¹ p := by
  rw [← coe_inverse_generator (k := k) t]
  exact (aeval_algebraMap_apply K (inverseGenerator (k := k) t) p).symm

theorem is_unit_aeval_inverse_generator {t : K} (ht : Transcendental k t) (q : (originIdeal k).primeCompl) :
    IsUnit (aeval (inverseGenerator (k := k) t) (q : k[X])) := by
  rw [isUnit_iff_ne_zero]
  intro h
  have h' := congrArg (fun z : k⟮t⟯ => (z : K)) h
  simp only [coe_aeval_inverse_generator, ZeroMemClass.coe_zero] at h'
  exact transcendental_inv ht ⟨q, ne_zero_of_mem_origin_compl q.2, h'⟩

def originLocalRingToAdjoin {t : K} (ht : Transcendental k t) : originLocalRing k →+* k⟮t⟯ :=
  IsLocalization.lift (M := (originIdeal k).primeCompl) (g := (aeval (inverseGenerator (k := k) t)).toRingHom)
    (is_unit_aeval_inverse_generator ht)

def originLocalRingToField {t : K} (ht : Transcendental k t) : originLocalRing k →+* K :=
  (algebraMap k⟮t⟯ K).comp (originLocalRingToAdjoin ht)

@[instance_reducible]
def inverseGeneratorAlgebra {t : K} (ht : Transcendental k t) : Algebra (originLocalRing k) k⟮t⟯ :=
  (originLocalRingToAdjoin ht).toAlgebra

theorem coe_eval_localization_mk {t : K} (ht : Transcendental k t) (p : k[X]) (q : (originIdeal k).primeCompl) :
    (originLocalRingToAdjoin ht (IsLocalization.mk' (originLocalRing k) p q) : K) = aeval t⁻¹ p / aeval t⁻¹ (q : k[X]) := by
  have hq := is_unit_aeval_inverse_generator ht q
  have h : originLocalRingToAdjoin ht (IsLocalization.mk' _ p q) = aeval (inverseGenerator (k := k) t) p / aeval (inverseGenerator (k := k) t) (q : k[X]) := by
    rw [originLocalRingToAdjoin, IsLocalization.lift_mk'_spec]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    field_simp [hq.ne_zero]
  rw [h, IntermediateField.coe_div, coe_aeval_inverse_generator, coe_aeval_inverse_generator]

theorem coe_eval_localization_polynomial {t : K} (ht : Transcendental k t) (p : k[X]) :
    (originLocalRingToAdjoin ht (algebraMap k[X] (originLocalRing k) p) : K) = aeval t⁻¹ p := by
  rw [originLocalRingToAdjoin, IsLocalization.lift_eq]
  exact coe_aeval_inverse_generator t p

theorem coe_eval_localization_constant {t : K} (ht : Transcendental k t) (c : k) :
    (originLocalRingToAdjoin ht (algebraMap k[X] (originLocalRing k) (C c)) : K) = algebraMap k K c := by
  rw [coe_eval_localization_polynomial, aeval_C]

theorem exists_aeval_div_of_mem_origin_local_ring {t : K} (ht : Transcendental k t) (r : originLocalRing k) :
    ∃ a b : k[X], b ≠ 0 ∧ a.natDegree ≤ b.natDegree ∧ (originLocalRingToAdjoin ht r : K) = aeval t a / aeval t b := by
  obtain ⟨p, q, rfl⟩ := IsLocalization.exists_mk'_eq (originIdeal k).primeCompl r
  have htNeZero13 := inv_ne_zero (ne_zero_of_transcendental ht)
  set N := max p.natDegree (q : k[X]).natDegree
  have hLeadNe14 : (reflect N (q : k[X])).coeff N ≠ 0 := by
    rw [coeff_bound_reflect]
    exact mem_origin_compl_iff_const_ne_zero.mp q.2
  refine ⟨reflect N p, reflect N q, fun h => hLeadNe14 (by rw [h, coeff_zero]),
    (nat_degree_reflect_le_of_le (le_max_left _ _)).trans (le_natDegree_of_ne_zero hLeadNe14), ?_⟩
  rw [coe_eval_localization_mk, ← aeval_reflect_inv htNeZero13 (le_max_left _ _ : p.natDegree ≤ N),
    ← aeval_reflect_inv htNeZero13 (le_max_right _ _ : (q : k[X]).natDegree ≤ N), inv_inv,
    mul_div_mul_right _ _ (pow_ne_zero _ htNeZero13)]

theorem exists_local_preimage_of_degree_le {t : K} (ht : Transcendental k t) {a b : k[X]} (hb : b ≠ 0)
    (hab : a.natDegree ≤ b.natDegree) :
    ∃ r : originLocalRing k, (originLocalRingToAdjoin ht r : K) = aeval t a / aeval t b := by
  have htNeZero13 := ne_zero_of_transcendental ht
  have hq : reflect b.natDegree b ∈ (originIdeal k).primeCompl := by
    rw [mem_origin_compl_iff_const_ne_zero, coeff_zero_reflect]
    exact leadingCoeff_ne_zero.mpr hb
  refine ⟨IsLocalization.mk' _ (reflect b.natDegree a) ⟨_, hq⟩, ?_⟩
  rw [coe_eval_localization_mk, ← aeval_reflect_inv htNeZero13 hab, ← aeval_reflect_inv htNeZero13 le_rfl]
  exact (mul_div_mul_right _ _ (pow_ne_zero _ htNeZero13)).symm

theorem origin_local_ring_to_adjoin_injective {t : K} (ht : Transcendental k t) : Function.Injective (originLocalRingToAdjoin ht) := by
  rw [injective_iff_map_eq_zero]
  intro r hr
  obtain ⟨p, q, rfl⟩ := IsLocalization.exists_mk'_eq (originIdeal k).primeCompl r
  have h := congrArg (fun z : k⟮t⟯ => (z : K)) hr
  simp only [coe_eval_localization_mk, ZeroMemClass.coe_zero, div_eq_zero_iff] at h
  have hp : p = 0 := by
    by_contra hp
    rcases h with h | h
    · exact transcendental_inv ht ⟨p, hp, h⟩
    · exact transcendental_inv ht ⟨q, ne_zero_of_mem_origin_compl q.2, h⟩
  rw [hp, IsLocalization.mk'_zero]

theorem is_fraction_ring_origin_local_ring {t : K} (ht : Transcendental k t) :
    letI := inverseGeneratorAlgebra ht; IsFractionRing (originLocalRing k) k⟮t⟯ := by
  let _ := inverseGeneratorAlgebra ht
  have htNeZero13 := ne_zero_of_transcendental ht
  have : FaithfulSMul (originLocalRing k) k⟮t⟯ :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (origin_local_ring_to_adjoin_injective ht)
  refine IsFractionRing.of_field _ _ fun z => ?_
  obtain ⟨p, q, hz⟩ := (mem_adjoin_simple_iff k (z : K)).mp z.2
  set N := max p.natDegree q.natDegree
  have hX : (X ^ N : k[X]) ≠ 0 := pow_ne_zero _ X_ne_zero
  obtain ⟨x, hx⟩ := exists_local_preimage_of_degree_le ht (a := p) hX (by rw [natDegree_X_pow]; exact le_max_left _ _)
  obtain ⟨y, hy⟩ := exists_local_preimage_of_degree_le ht (a := q) hX (by rw [natDegree_X_pow]; exact le_max_right _ _)
  refine ⟨x, y, Subtype.ext ?_⟩
  change (z : K) = (originLocalRingToAdjoin ht x : K) / (originLocalRingToAdjoin ht y : K) at *
  rw [hz, hx, hy, map_pow, aeval_X, div_div_div_cancel_right₀ (pow_ne_zero _ htNeZero13)]

theorem is_algebraic_over_adjoin_transcendental (hK : IsOneVarFunctionField k K) {t : K} (ht : Transcendental k t) :
    Algebra.IsAlgebraic k⟮t⟯ K := by
  have hb : IsTranscendenceBasis k (fun _ : Unit => t) :=
    (algebraicIndependent_unique_type_iff.mpr ht).isTranscendenceBasis_of_trdeg_le_of_finite
      (by rw [hK.trdeg]; simp)
  have h := hb.isAlgebraic_field
  rwa [Set.range_const] at h

theorem finite_dimensional_over_parameter4 (hK : IsOneVarFunctionField k K) {t : K} (ht : Transcendental k t) :
    FiniteDimensional k⟮t⟯ K := by
  have := is_algebraic_over_adjoin_transcendental hK ht
  have : Algebra.EssFiniteType k K := fg_top_iff.mp hK.fg
  have : Algebra.EssFiniteType k⟮t⟯ K := Algebra.EssFiniteType.of_comp k k⟮t⟯ K
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

theorem aeval_mem_valuation_subring22 {V : ValuationSubring K} (hk : ContainsConstants k K V) {y : K} (hy : y ∈ V) (p : k[X]) :
    aeval y p ∈ V := by
  rw [aeval_eq_sum_range]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact mul_mem (hk _) (pow_mem hy _)

theorem valuation_algebra_map_eq_one11 {V : ValuationSubring K} (hk : ContainsConstants k K V) {c : k} (hc : c ≠ 0) :
    V.valuation (algebraMap k K c) = 1 := by
  have h1 := (V.valuation_le_one_iff _).mpr (hk c)
  have h2 := (V.valuation_le_one_iff _).mpr (hk c⁻¹)
  have hValNe : V.valuation (algebraMap k K c) ≠ 0 := by simp [hc]
  rw [map_inv₀, map_inv₀] at h2
  exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.mpr hValNe)).mp h2)

theorem eval_mem_of_parameter_not_mem {t : K} (ht : Transcendental k t) {V : ValuationSubring K} (hk : ContainsConstants k K V)
    (htV : t ∉ V) (r : originLocalRing k) : (originLocalRingToAdjoin ht r : K) ∈ V := by
  obtain ⟨p, q, rfl⟩ := IsLocalization.exists_mk'_eq (originIdeal k).primeCompl r
  have hu : t⁻¹ ∈ V := (V.mem_or_inv_mem t).resolve_left htV
  have hvu : V.valuation t⁻¹ < 1 := by
    refine lt_of_le_of_ne ((V.valuation_le_one_iff _).mpr hu) fun h => htV ?_
    rw [← V.valuation_le_one_iff, ← inv_inv t, map_inv₀, h, inv_one]
  have hc := valuation_algebra_map_eq_one11 hk (mem_origin_compl_iff_const_ne_zero.mp q.2)
  have hq : V.valuation (aeval t⁻¹ (q : k[X])) = 1 := by
    rw [← divX_mul_X_add (q : k[X]), map_add, map_mul, aeval_X, aeval_C, add_comm,
      Valuation.map_add_eq_of_lt_left _ ?_, hc]
    rw [hc, map_mul]
    exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).mpr (aeval_mem_valuation_subring22 hk hu _))).trans_lt hvu
  rw [coe_eval_localization_mk, div_eq_mul_inv]
  refine mul_mem (aeval_mem_valuation_subring22 hk hu p) ?_
  rw [← V.valuation_le_one_iff, map_inv₀, hq, inv_one]

theorem mem_all_valuation_subrings_iff_is_integral (s : Set K) (x : K) :
    (∀ V : ValuationSubring K, s ⊆ V → x ∈ V) ↔ IsIntegral (Subring.closure s) x := by
  have h := congrArg (x ∈ ·) (iInf_valuationSubring_superset (s := s))
  simp only [eq_iff_iff, Subring.mem_iInf, Subtype.forall, Subalgebra.mem_toSubring,
    mem_integralClosure_iff] at h
  exact h

theorem integral_closure_range_iff {R : Type} [CommRing R] [Algebra R K]
    (hinj : Function.Injective (algebraMap R K)) (x : K) :
    IsIntegral (Subring.closure (Set.range (algebraMap R K))) x ↔ IsIntegral R x := by
  rw [← RingHom.coe_range, Subring.closure_eq]
  let e := RingEquiv.ofBijective (algebraMap R K).rangeRestrict
    ⟨fun a b h => hinj (congrArg Subtype.val h), (algebraMap R K).rangeRestrict_surjective⟩
  constructor
  · intro h
    exact IsIntegral.map_of_comp_eq e.symm.toRingHom (RingHom.id K)
      (RingHom.ext fun y => congrArg Subtype.val (e.apply_symm_apply y)) h
  · intro h
    exact IsIntegral.map_of_comp_eq (algebraMap R K).rangeRestrict (RingHom.id K) rfl h

theorem mem_of_adjoin_simple_subset (hK : IsOneVarFunctionField k K) {t : K} (ht : Transcendental k t)
    {V : ValuationSubring K} (hV : (k⟮t⟯ : Set K) ⊆ V) (y : K) : y ∈ V := by
  have := is_algebraic_over_adjoin_transcendental hK ht
  have hy : IsIntegral k⟮t⟯ y := (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
  refine (mem_all_valuation_subrings_iff_is_integral _ y).mpr ?_ V hV
  exact IsIntegral.map_of_comp_eq
    ((algebraMap k⟮t⟯ K).codRestrict _ fun z => Subring.subset_closure z.2) (RingHom.id K) rfl hy

theorem adjoin_subset_of_local_image_and_mem {t : K} (ht : Transcendental k t) {V : ValuationSubring K}
    (hV : ∀ r, (originLocalRingToAdjoin ht r : K) ∈ V) (htV : t ∈ V) : (k⟮t⟯ : Set K) ⊆ V := by
  intro z hz
  obtain ⟨p, q, rfl⟩ := (mem_adjoin_simple_iff k z).mp hz
  have hk : ContainsConstants k K V := fun c => by
    simpa only [coe_eval_localization_constant] using hV (algebraMap k[X] _ (C c))
  rw [div_eq_mul_inv]
  refine mul_mem (aeval_mem_valuation_subring22 hk htV p) ?_
  by_cases hq : q = 0
  · simp [hq]
  · obtain ⟨r, hr⟩ := exists_local_preimage_of_degree_le ht (a := 1) hq (by simp)
    rw [map_one, one_div] at hr
    exact hr ▸ hV r

theorem mem_infinity_iff_all_overrings (hK : IsOneVarFunctionField k K) {t : K} (ht : Transcendental k t) (x : K) :
    x ∈ infiniteIntegralRing k K t ↔ ∀ V : ValuationSubring K, Set.range (originLocalRingToField ht) ⊆ V → x ∈ V := by
  simp only [infiniteIntegralRing, Set.mem_ofPred_eq]
  constructor
  · intro hx V hV
    have hV' : ∀ r, (originLocalRingToAdjoin ht r : K) ∈ V := fun r => hV ⟨r, rfl⟩
    by_cases htV : t ∈ V
    · exact mem_of_adjoin_simple_subset hK ht (adjoin_subset_of_local_image_and_mem ht hV' htV) x
    · exact hx V (fun c => by simpa only [coe_eval_localization_constant] using hV' (algebraMap k[X] _ (C c))) htV
  · intro hx O hk hVal
    exact hx O (Set.range_subset_iff.mpr (eval_mem_of_parameter_not_mem ht hk hVal))

end IntegralClosureAtInfinity

open IntegralClosureAtInfinity in
theorem establish_integral_closure_at_infinity : IntegralClosureAtInfinity := by
  intro k K _ _ _ _ hK t ht
  let _ := inverseGeneratorAlgebra ht
  let _ : Algebra (originLocalRing k) K := (originLocalRingToField ht).toAlgebra
  have : IsScalarTower (originLocalRing k) k⟮t⟯ K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have := is_fraction_ring_origin_local_ring ht
  have := finite_dimensional_over_parameter4 hK ht
  have := is_algebraic_over_adjoin_transcendental hK ht
  have : Algebra.IsSeparable k⟮t⟯ K := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Module.IsTorsionFree (originLocalRing k) K := .trans_faithfulSMul (originLocalRing k) k⟮t⟯ K
  have : Module.Free (originLocalRing k) (integralClosure (originLocalRing k) K) :=
    IsIntegralClosure.module_free (originLocalRing k) k⟮t⟯ K _
  have : Module.Finite (originLocalRing k) (integralClosure (originLocalRing k) K) :=
    IsIntegralClosure.finite (originLocalRing k) k⟮t⟯ K _
  have : IsLocalization (Algebra.algebraMapSubmonoid (integralClosure (originLocalRing k) K)
      (nonZeroDivisors (originLocalRing k))) K :=
    IsIntegralClosure.isLocalization (originLocalRing k) k⟮t⟯ K _
  let b := (Module.Free.chooseBasis (originLocalRing k) (integralClosure (originLocalRing k) K)).reindex
    (Fintype.equivFin _)
  let basisK := b.localizationLocalization k⟮t⟯ (nonZeroDivisors (originLocalRing k)) K
  have hBasisEq : ⇑basisK = fun l => (b l : K) := funext fun l => b.localizationLocalization_apply _ _ _ l
  have hinj : Function.Injective (algebraMap (originLocalRing k) K) :=
    (algebraMap k⟮t⟯ K).injective.comp (origin_local_ring_to_adjoin_injective ht)
  refine ⟨_, fun l => (b l : K), hBasisEq ▸ basisK.linearIndependent, hBasisEq ▸ basisK.span_eq, fun x => ?_⟩
  have hmem : x ∈ infiniteIntegralRing k K t ↔ x ∈ integralClosure (originLocalRing k) K := by
    rw [mem_infinity_iff_all_overrings hK ht, mem_all_valuation_subrings_iff_is_integral, mem_integralClosure_iff]
    exact integral_closure_range_iff hinj x
  rw [hmem]
  constructor
  · intro hx
    choose a c hc0 hIndexWeightEq heq using fun l => exists_aeval_div_of_mem_origin_local_ring ht (b.repr ⟨x, hx⟩ l)
    refine ⟨a, c, hc0, hIndexWeightEq, ?_⟩
    refine (congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)).symm.trans ?_
    push_cast
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Algebra.smul_def, ← heq l]
    rfl
  · rintro ⟨a, c, hc0, hIndexWeightEq, rfl⟩
    refine sum_mem fun l _ => ?_
    obtain ⟨r, hr⟩ := exists_local_preimage_of_degree_le ht (hc0 l) (hIndexWeightEq l)
    rw [← hr]
    exact mul_mem (Subalgebra.algebraMap_mem _ r) (b l).2

end ArithmeticCore.HankelDeterminantsAndCurves
