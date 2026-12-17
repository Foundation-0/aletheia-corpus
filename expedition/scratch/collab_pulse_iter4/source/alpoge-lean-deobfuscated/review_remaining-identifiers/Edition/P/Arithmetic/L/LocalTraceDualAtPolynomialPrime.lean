/- Reading edition
Relates integrality at a polynomial prime to valuation subrings and uses a different ideal
bound to characterize the trace dual through the radical of the extended maximal ideal.
-/

module
public import P.Arithmetic.R.RegularDifferentialTraceStatements
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.Localization.AsSubring

@[expose] public section

noncomputable section
namespace ArithmeticCore.HankelDeterminantsAndCurves
namespace LocalTraceDualCriterion
open Polynomial IntermediateField

variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (t : K) (P : k[X])

abbrev parameterPolynomialAlgebra : Algebra k[X] k⟮t⟯ := (aeval (AdjoinSimple.gen k t)).toRingHom.toAlgebra

attribute [local instance] parameterPolynomialAlgebra

theorem coe_polynomial_algebra_map (a : k[X]) : ((algebraMap k[X] k⟮t⟯ a : k⟮t⟯) : K) = aeval t a :=
  AdjoinSimple.coe_aeval_gen_apply k t a

theorem aeval_mem (O : ValuationSubring K) (hk : ContainsConstants k K O) (hO : t ∈ O) (a : k[X]) :
    aeval t a ∈ O := by
  induction a using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n c => rw [aeval_monomial]; exact mul_mem (hk c) (pow_mem hO n)

theorem valuation_eq_one_of_unit (hP : Irreducible P) (O : ValuationSubring K) (hO : TowerMatchesFrame k K t P O)
    (b : k[X]) (hb : ¬ P ∣ b) : O.valuation (aeval t b) = 1 := by
  obtain ⟨u, v, huv⟩ := (hP.coprime_iff_not_dvd).mpr hb
  have h1 : aeval t v * aeval t b = 1 - aeval t u * aeval t P := by
    rw [← map_mul, ← map_mul, eq_sub_iff_add_eq, ← map_add, add_comm, huv, map_one]
  have hlt : O.valuation (aeval t u * aeval t P) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left'
      ((O.valuation_le_one_iff _).mpr (aeval_mem k t O hO.1 hO.2.1 u))) hO.2.2
  have h2 : O.valuation (aeval t v * aeval t b) = 1 := by
    rw [h1, Valuation.map_one_sub_of_lt _ hlt]
  have hValLeOne := (O.valuation_le_one_iff _).mpr (aeval_mem k t O hO.1 hO.2.1 v)
  have hb' := (O.valuation_le_one_iff _).mpr (aeval_mem k t O hO.1 hO.2.1 b)
  rw [map_mul] at h2
  exact le_antisymm hb' (h2 ▸ mul_le_of_le_one_left' hValLeOne)

theorem mem_of_isIntegral4 (R : Type*) [CommRing R] [Algebra R K] (O : ValuationSubring K)
    (hR : ∀ r, algebraMap R K r ∈ O) {x : K} (hx : IsIntegral R x) : x ∈ O := by
  have : IsFractionRing O.toSubring K := inferInstanceAs (IsFractionRing O K)
  have : IsIntegrallyClosedIn O.toSubring K :=
    (isIntegrallyClosed_iff_isIntegrallyClosedIn K).mp inferInstance
  exact (Subring.integralClosure_le_iff (T := O.toSubring)).mpr hR hx


variable [ht : Fact (Transcendental k t)] [hP : Fact (Irreducible P)]

theorem is_fraction_ring_adjoin_simple : IsFractionRing k[X] k⟮t⟯ := by
  have : FaithfulSMul k[X] k⟮t⟯ := by
    rw [faithfulSMul_iff_algebraMap_injective]
    intro a b h
    have := congrArg (fun x : k⟮t⟯ => (x : K)) h
    simp only [coe_polynomial_algebra_map] at this
    exact (transcendental_iff_injective.mp ht.out) this
  refine IsFractionRing.of_field _ _ fun z => ?_
  obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff (F := k) (α := t) (z : K)).mp z.2
  exact ⟨r, s, Subtype.ext (by simpa [coe_polynomial_algebra_map] using hrs)⟩

attribute [local instance] is_fraction_ring_adjoin_simple

include hP in
theorem span_irreducible_is_prime : (Ideal.span {P}).IsPrime :=
  (Ideal.span_singleton_prime hP.out.ne_zero).mpr hP.out.prime

attribute [local instance] span_irreducible_is_prime

theorem prime_compl_le_non_zero_divisors : (Ideal.span {P}).primeCompl ≤ nonZeroDivisors k[X] := fun _ hx =>
  mem_nonZeroDivisors_of_ne_zero (by rintro rfl; exact hx (Ideal.zero_mem _))

abbrev localRing2 : Subalgebra k[X] k⟮t⟯ :=
  Localization.subalgebra.ofField k⟮t⟯ (Ideal.span {P}).primeCompl (prime_compl_le_non_zero_divisors k P)

instance : IsLocalization.AtPrime (localRing2 k t P) (Ideal.span {P}) :=
  Localization.subalgebra.isLocalization_ofField _ _ _

instance : IsFractionRing (localRing2 k t P) k⟮t⟯ :=
  Localization.subalgebra.isFractionRing_ofField _ _ _

instance : IsDiscreteValuationRing (localRing2 k t P) :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain k[X] (P := Ideal.span {P})
    (by rw [Ne, Ideal.span_singleton_eq_bot]; exact hP.out.ne_zero) _

theorem coe_mk2 (c : k[X]) (s : (Ideal.span {P}).primeCompl) :
    (((IsLocalization.mk' (localRing2 k t P) c s : localRing2 k t P) : k⟮t⟯) : K) =
      aeval t c / aeval t (s : k[X]) := by
  have h := IsLocalization.mk'_spec (localRing2 k t P) c s
  have h' := congrArg (fun x : localRing2 k t P => ((x : k⟮t⟯) : K)) h
  simp only [Subalgebra.coe_mul, IntermediateField.coe_mul, Subalgebra.coe_algebraMap] at h'
  have hs : aeval t (s : k[X]) ≠ 0 := by
    intro h0
    exact s.2 (by rw [(transcendental_iff.mp ht.out) _ h0]; exact Ideal.zero_mem _)
  rw [eq_div_iff hs]
  simpa [coe_polynomial_algebra_map] using h'

theorem mem_local_ring_iff_aeval_ratio (x : K) :
    (∃ a : localRing2 k t P, ((a : k⟮t⟯) : K) = x) ↔
      ∃ a b : k[X], ¬ P ∣ b ∧ x = aeval t a / aeval t b := by
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨⟨c, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Ideal.span {P}).primeCompl a
    refine ⟨c, s, fun h => s.2 (Ideal.mem_span_singleton.mpr h), coe_mk2 k t P c s⟩
  · rintro ⟨a, b, hb, rfl⟩
    have hb' : b ∈ (Ideal.span {P}).primeCompl := fun h => hb (Ideal.mem_span_singleton.mp h)
    exact ⟨IsLocalization.mk' _ a ⟨b, hb'⟩, coe_mk2 k t P a _⟩


theorem local_ring_algebra_map_eq_coe (a : localRing2 k t P) :
    algebraMap (localRing2 k t P) K a = ((a : k⟮t⟯) : K) := rfl

theorem local_ring_mem_valuation_subring (O : ValuationSubring K) (hO : TowerMatchesFrame k K t P O) (a : localRing2 k t P) :
    ((a : k⟮t⟯) : K) ∈ O := by
  obtain ⟨c, b, hb, hx⟩ := (mem_local_ring_iff_aeval_ratio k t P _).mp ⟨a, rfl⟩
  rw [hx, div_eq_mul_inv]
  refine mul_mem (aeval_mem k t O hO.1 hO.2.1 c) ((O.valuation_le_one_iff _).mp ?_)
  rw [map_inv₀, valuation_eq_one_of_unit k t P hP.out O hO b hb, inv_one]

theorem lies_over_of_local_ring_and_lt_one (V : ValuationSubring K) (hA : ∀ a : localRing2 k t P, ((a : k⟮t⟯) : K) ∈ V)
    (hlt : V.valuation (aeval t P) < 1) : TowerMatchesFrame k K t P V := by
  have hAevalMem11 : ∀ a : k[X], aeval t a ∈ V := fun a => by
    simpa [coe_polynomial_algebra_map] using hA (algebraMap k[X] _ a)
  exact ⟨fun c => by simpa using hAevalMem11 (C c), by simpa using hAevalMem11 X, hlt⟩


variable [FiniteDimensional k⟮t⟯ K]

theorem mem_prime_lattice_iff_integral (x : K) : x ∈ zeroLocusIntegralRing k K t P ↔ IsIntegral (localRing2 k t P) x := by
  refine ⟨fun hx => ?_, fun hint O hO => mem_of_isIntegral4 _ O (local_ring_mem_valuation_subring k t P O hO) hint⟩
  by_contra hint
  have hxB : x ∉ (integralClosure (localRing2 k t P) K).toSubring := hint
  obtain ⟨V, hIntClosureLe, hxV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hxB
  have hA : ∀ a : localRing2 k t P, ((a : k⟮t⟯) : K) ∈ V := fun a =>
    hIntClosureLe ((integralClosure (localRing2 k t P) K).algebraMap_mem a)
  have hAevalMem11 : ∀ a : k[X], aeval t a ∈ V := fun a => by
    simpa [coe_polynomial_algebra_map] using hA (algebraMap k[X] _ a)
  have hk : ContainsConstants k K V := fun c => by simpa using hAevalMem11 (C c)
  have htV : t ∈ V := by simpa using hAevalMem11 X
  refine hxV (hx V ⟨hk, htV, ?_⟩)
  by_contra hlt
  have h1 : V.valuation (aeval t P) = 1 :=
    le_antisymm ((V.valuation_le_one_iff _).mpr (hAevalMem11 P)) (not_lt.mp hlt)
  refine hxV (mem_of_isIntegral4 k⟮t⟯ V (fun e => ?_) (IsIntegral.of_finite k⟮t⟯ x))
  obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff (F := k) (α := t) (e : K)).mp e.2
  change (e : K) ∈ V
  rw [hrs]
  by_cases hs : s = 0
  · simp [hs]
  obtain ⟨n, b, hb, rfl⟩ := WfDvdMonoid.max_power_factor hs hP.out
  obtain ⟨a, ha⟩ := (mem_local_ring_iff_aeval_ratio k t P (aeval t r / aeval t b)).mpr ⟨r, b, hb, rfl⟩
  rw [map_mul, map_pow, mul_comm, ← div_div, div_eq_mul_inv (aeval t r / aeval t b), ← ha]
  refine mul_mem (hA a) ((V.valuation_le_one_iff _).mp ?_)
  rw [map_inv₀, map_pow, h1, one_pow, inv_one]

variable [CharZero k]

instance : Algebra.IsSeparable k⟮t⟯ K := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : CharZero k⟮t⟯ := charZero_of_injective_algebraMap (algebraMap k k⟮t⟯).injective
  infer_instance

instance : IsDedekindDomain (integralClosure (localRing2 k t P) K) :=
  integralClosure.isDedekindDomain (localRing2 k t P) k⟮t⟯ K

instance : IsFractionRing (integralClosure (localRing2 k t P) K) K :=
  integralClosure.isFractionRing_of_finite_extension k⟮t⟯ K

instance : Module.Finite (localRing2 k t P) (integralClosure (localRing2 k t P) K) :=
  IsIntegralClosure.finite (localRing2 k t P) k⟮t⟯ K _



instance : Module.IsTorsionFree (localRing2 k t P) (integralClosure (localRing2 k t P) K) := by
  refine Module.isTorsionFree_iff_algebraMap_injective.mpr fun a b h => ?_
  have h' := congrArg (fun x : integralClosure (localRing2 k t P) K => (x : K)) h
  exact Subtype.ext (Subtype.ext h')

end LocalTraceDualCriterion

section Dedekind
namespace LocalTraceDualCriterion
open UniqueFactorizationMonoid
variable {R : Type*} [CommRing R] [IsDedekindDomain R] [DecidableEq (Ideal R)]

theorem prime_pow_dvd_iff_le_factor_count {Q I : Ideal R} [hQ : Q.IsPrime] (hQNeBot7 : Q ≠ ⊥) (hI : I ≠ ⊥) (n : ℕ) :
    Q ^ n ∣ I ↔ n ≤ Multiset.count Q (normalizedFactors I) := by
  have hirr : Irreducible Q := (Ideal.prime_of_isPrime hQNeBot7 hQ).irreducible
  rw [pow_dvd_iff_le_emultiplicity, emultiplicity_eq_count_normalizedFactors hirr hI, normalize_eq,
    Nat.cast_le]

theorem ideal_eq_of_prime_factor_counts {I J : Ideal R} (hI : I ≠ ⊥) (hIndexJ : J ≠ ⊥)
    (h : ∀ Q : Ideal R, Q.IsPrime → Q ≠ ⊥ →
      Multiset.count Q (normalizedFactors I) = Multiset.count Q (normalizedFactors J)) : I = J := by
  have hf : normalizedFactors I = normalizedFactors J := by
    ext Q
    by_cases hQ : Q ∈ normalizedFactors I ∨ Q ∈ normalizedFactors J
    · have hp : Prime Q := by
        rcases hQ with hQ | hQ <;> exact prime_of_normalized_factor Q hQ
      exact h Q (Ideal.isPrime_of_prime hp) (by simpa using hp.ne_zero)
    · push Not at hQ
      rw [Multiset.count_eq_zero.mpr hQ.1, Multiset.count_eq_zero.mpr hQ.2]
  exact associated_iff_eq.mp ((prod_normalizedFactors hI).symm.trans
    (hf ▸ prod_normalizedFactors hIndexJ))

omit [DecidableEq (Ideal R)] in
theorem prime_sq_not_dvd_radical {Q I : Ideal R} [hQ : Q.IsPrime] (hQNeBot7 : Q ≠ ⊥) (hI : I ≠ ⊥) :
    ¬ Q ^ 2 ∣ I.radical := by
  rintro ⟨C, hC⟩
  have hR : I.radical ≠ ⊥ := fun h => hI (le_bot_iff.mp (h ▸ Ideal.le_radical))
  have hCNeBot : C ≠ ⊥ := by rintro rfl; exact hR (by rw [hC, Ideal.mul_bot])
  have hle : Q * C ≤ I.radical := by
    intro x hx
    have hx2 : x ^ 2 ∈ I.radical := by
      have := Ideal.pow_mem_pow hx 2
      rw [mul_pow] at this
      rw [hC]
      exact Ideal.mul_mono_right (Ideal.pow_le_self two_ne_zero) this
    have hx' : x ∈ I.radical.radical := ⟨2, hx2⟩
    rwa [Ideal.radical_idem] at hx'
  rw [hC, ← Ideal.dvd_iff_le, pow_two, mul_assoc] at hle
  have hQCNeZero : Q * C ≠ 0 := mul_ne_zero (by simpa using hQNeBot7) (by simpa using hCNeBot)
  have h1 : Q * (Q * C) ∣ 1 * (Q * C) := by rwa [one_mul]
  exact hQ.ne_top (Ideal.isUnit_iff.mp (isUnit_of_dvd_one ((mul_dvd_mul_iff_right hQCNeZero).mp h1)))

end LocalTraceDualCriterion
end Dedekind


namespace LocalTraceDualCriterion
open Polynomial IntermediateField UniqueFactorizationMonoid IsLocalRing nonZeroDivisors

variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (t : K) (P : k[X])
  [Fact (Transcendental k t)] [Fact (Irreducible P)]

attribute [local instance] parameterPolynomialAlgebra is_fraction_ring_adjoin_simple span_irreducible_is_prime

abbrev primeInIntegralClosure : integralClosure (localRing2 k t P) K :=
  algebraMap (localRing2 k t P) _ (algebraMap k[X] (localRing2 k t P) P)

theorem coe_prime_in_integral_closure : (primeInIntegralClosure k t P : K) = aeval t P := by
  change algebraMap (localRing2 k t P) K (algebraMap k[X] _ P) = _
  rw [local_ring_algebra_map_eq_coe, Subalgebra.coe_algebraMap, coe_polynomial_algebra_map]

theorem prime_in_integral_closure_ne_zero : primeInIntegralClosure k t P ≠ 0 := by
  intro h
  have h' := congrArg (fun x : integralClosure (localRing2 k t P) K => (x : K)) h
  simp only [coe_prime_in_integral_closure, ZeroMemClass.coe_zero] at h'
  exact (Fact.out : Irreducible P).ne_zero ((transcendental_iff.mp Fact.out) _ h')

theorem map_maximal_ideal_eq_span_prime :
    (maximalIdeal (localRing2 k t P)).map (algebraMap (localRing2 k t P) (integralClosure (localRing2 k t P) K)) =
      Ideal.span {primeInIntegralClosure k t P} := by
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (Ideal.span {P}) (localRing2 k t P), Ideal.map_span,
    Set.image_singleton, Ideal.map_span, Set.image_singleton]

theorem map_maximal_ideal_le_nonzero_prime (Q : Ideal (integralClosure (localRing2 k t P) K)) [Q.IsPrime] (hQ : Q ≠ ⊥) :
    (maximalIdeal (localRing2 k t P)).map (algebraMap (localRing2 k t P) _) ≤ Q := by
  rw [Ideal.map_le_iff_le_comap]
  have hComapNeBot : Q.comap (algebraMap (localRing2 k t P) (integralClosure (localRing2 k t P) K)) ≠ ⊥ :=
    Ideal.IsIntegral.under_ne_bot (localRing2 k t P) hQ
  have : (Q.comap (algebraMap (localRing2 k t P) (integralClosure (localRing2 k t P) K))).IsMaximal :=
    Ideal.IsPrime.isMaximal inferInstance hComapNeBot
  exact (IsLocalRing.eq_maximalIdeal this).ge

variable [FiniteDimensional k⟮t⟯ K] [CharZero k]

abbrev localRingRatAlgebra : Algebra ℚ (localRing2 k t P) :=
  ((algebraMap k[X] (localRing2 k t P)).comp (C.comp (algebraMap ℚ k))).toAlgebra

theorem different_ideal_ne_bot :
    differentIdeal (localRing2 k t P) (integralClosure (localRing2 k t P) K) ≠ ⊥ := by
  rw [Ne, ← FractionalIdeal.coeIdeal_inj (K := K),
    coeIdeal_differentIdeal (localRing2 k t P) k⟮t⟯ K, FractionalIdeal.coeIdeal_bot]
  simp

theorem different_mul_radical_eq_map (hT : DifferentExponentLtRamification) :
    differentIdeal (localRing2 k t P) (integralClosure (localRing2 k t P) K) *
      ((maximalIdeal (localRing2 k t P)).map (algebraMap (localRing2 k t P) _)).radical =
      (maximalIdeal (localRing2 k t P)).map (algebraMap (localRing2 k t P) _) := by
  classical
  let _ := localRingRatAlgebra k t P
  set I := (maximalIdeal (localRing2 k t P)).map
    (algebraMap (localRing2 k t P) (integralClosure (localRing2 k t P) K)) with hI3
  set D := differentIdeal (localRing2 k t P) (integralClosure (localRing2 k t P) K)
  have hp : maximalIdeal (localRing2 k t P) ≠ ⊥ := IsDiscreteValuationRing.not_a_field _
  have hI : I ≠ ⊥ := by
    rw [hI3, map_maximal_ideal_eq_span_prime, Ne, Ideal.span_singleton_eq_bot]
    exact prime_in_integral_closure_ne_zero k t P
  have hD : D ≠ ⊥ := different_ideal_ne_bot k t P
  have hR : I.radical ≠ ⊥ := fun h => hI (le_bot_iff.mp (h ▸ Ideal.le_radical))
  have hDRadNeBot : D * I.radical ≠ ⊥ := by
    rw [Ne, Ideal.mul_eq_bot]
    tauto
  refine ideal_eq_of_prime_factor_counts hDRadNeBot hI fun Q hQ hQNeBot7 => ?_
  rw [normalizedFactors_mul hD hR, Multiset.count_add]
  have hILeQ : I ≤ Q := map_maximal_ideal_le_nonzero_prime k t P Q hQNeBot7
  set e := Multiset.count Q (normalizedFactors I)
  have he1 : 1 ≤ e := (prime_pow_dvd_iff_le_factor_count hQNeBot7 hI 1).mp (by rw [pow_one]; exact Ideal.dvd_iff_le.mpr hILeQ)
  have hdvd : Q ^ e ∣ I := (prime_pow_dvd_iff_le_factor_count hQNeBot7 hI e).mpr le_rfl
  have hNotDvd : ¬ Q ^ (e + 1) ∣ I := fun h => by
    have := (prime_pow_dvd_iff_le_factor_count hQNeBot7 hI _).mp h
    omega
  have hD1 : e - 1 ≤ Multiset.count Q (normalizedFactors D) :=
    (prime_pow_dvd_iff_le_factor_count hQNeBot7 hD _).mp (pow_sub_one_dvd_differentIdeal_aux (localRing2 k t P) k⟮t⟯ K Q
      (by omega) hp hdvd)
  have hCountD : Multiset.count Q (normalizedFactors D) < e := by
    by_contra h
    exact hT _ _ _ Q e hp (by omega) hdvd hNotDvd ((prime_pow_dvd_iff_le_factor_count hQNeBot7 hD e).mpr (by omega))
  have hR1 : 1 ≤ Multiset.count Q (normalizedFactors I.radical) :=
    (prime_pow_dvd_iff_le_factor_count hQNeBot7 hR 1).mp (by rw [pow_one, Ideal.dvd_iff_le]; exact hQ.radical_le_iff.mpr hILeQ)
  have hCountRad : Multiset.count Q (normalizedFactors I.radical) < 2 := by
    by_contra h
    exact prime_sq_not_dvd_radical hQNeBot7 hI ((prime_pow_dvd_iff_le_factor_count hQNeBot7 hR 2).mpr (by omega))
  omega


omit [CharZero k] in
theorem mem_radical_iff_valuation_lt_one (y : K) :
    (∃ r ∈ ((maximalIdeal (localRing2 k t P)).map
        (algebraMap (localRing2 k t P) (integralClosure (localRing2 k t P) K))).radical, (r : K) = y) ↔
      ∀ O : ValuationSubring K, TowerMatchesFrame k K t P O → y ∈ O ∧ O.valuation y < 1 := by
  rw [map_maximal_ideal_eq_span_prime]
  constructor
  · rintro ⟨r, ⟨n, hn⟩, rfl⟩ O hO
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hn
    have hrMem : (r : K) ∈ O := (mem_prime_lattice_iff_integral k t P _).mpr r.2 O hO
    have hcMem : (c : K) ∈ O := (mem_prime_lattice_iff_integral k t P _).mpr c.2 O hO
    refine ⟨hrMem, lt_of_not_ge fun hOneLeVal => ?_⟩
    have h1 : O.valuation r = 1 := le_antisymm ((O.valuation_le_one_iff _).mpr hrMem) hOneLeVal
    have h2 := congrArg (fun x : integralClosure (localRing2 k t P) K => O.valuation (x : K)) hc
    simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, coe_prime_in_integral_closure, map_mul, map_pow, h1,
      one_pow] at h2
    have h3 : O.valuation (c : K) * O.valuation (aeval t P) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).mpr hcMem)) hO.2.2
    exact h3.ne h2
  · intro h
    have hyIntegral : IsIntegral (localRing2 k t P) y := (mem_prime_lattice_iff_integral k t P y).mp fun O hO => (h O hO).1
    refine ⟨⟨y, hyIntegral⟩, ?_, rfl⟩
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro Q ⟨hIQ, hQ⟩
    by_contra hQAux24
    let intClosureRing := (integralClosure (localRing2 k t P) K).toSubring
    let Q' : Ideal intClosureRing := Q
    have : Q'.IsPrime := hQ
    obtain ⟨V, hV⟩ := LocalSubring.exists_le_valuationSubring (LocalSubring.ofPrime intClosureRing Q')
    obtain ⟨hsub, hloc⟩ := LocalSubring.le_def.mp hV
    have hIntClosureLe : ∀ x ∈ integralClosure (localRing2 k t P) K, x ∈ V := fun x hx =>
      hsub (LocalSubring.le_ofPrime intClosureRing Q' (show x ∈ intClosureRing from hx))
    have hPQ : primeInIntegralClosure k t P ∈ Q := hIQ (Ideal.mem_span_singleton_self _)
    have hmax := (IsLocalization.AtPrime.to_map_mem_maximal_iff
      (LocalSubring.ofPrime intClosureRing Q').toSubring Q' (primeInIntegralClosure k t P : intClosureRing)).mpr hPQ
    have hValLtOne : V.valuation (aeval t P) < 1 := by
      rw [← coe_prime_in_integral_closure]
      refine (V.valuation_lt_one_iff ⟨_, hIntClosureLe _ (primeInIntegralClosure k t P).2⟩).mp fun hu => ?_
      exact hmax (hloc.map_nonunit _ hu)
    have hO := lies_over_of_local_ring_and_lt_one k t P V (fun a => hIntClosureLe _ ((integralClosure _ K).algebraMap_mem a)) hValLtOne
    have hunit := IsLocalization.map_units (LocalSubring.ofPrime intClosureRing Q').toSubring
      (⟨(⟨y, hyIntegral⟩ : intClosureRing), hQAux24⟩ : Q'.primeCompl)
    have hyUnit : IsUnit (⟨y, hIntClosureLe _ hyIntegral⟩ : V) := hunit.map (Subring.inclusion hsub)
    exact ((V.valuation_eq_one_iff _).mp hyUnit).not_lt (h V hO).2


theorem mem_trace_dual_iff_mul_mem_radical (hT : DifferentExponentLtRamification) (s : K) :
    s ∈ FractionalIdeal.dual (localRing2 k t P) k⟮t⟯
        (1 : FractionalIdeal (integralClosure (localRing2 k t P) K)⁰ K) ↔
      ∃ r ∈ ((maximalIdeal (localRing2 k t P)).map
        (algebraMap (localRing2 k t P) (integralClosure (localRing2 k t P) K))).radical,
          (r : K) = s * aeval t P := by
  set R := ((maximalIdeal (localRing2 k t P)).map
    (algebraMap (localRing2 k t P) (integralClosure (localRing2 k t P) K))).radical
  set D := differentIdeal (localRing2 k t P) (integralClosure (localRing2 k t P) K)
  have hP0 : aeval t P ≠ 0 := by rw [← coe_prime_in_integral_closure]; exact_mod_cast prime_in_integral_closure_ne_zero k t P
  have hDualEq : FractionalIdeal.dual (localRing2 k t P) k⟮t⟯
      (1 : FractionalIdeal (integralClosure (localRing2 k t P) K)⁰ K) = (D : FractionalIdeal _ K)⁻¹ := by
    rw [coeIdeal_differentIdeal (localRing2 k t P) k⟮t⟯ K, inv_inv]
  have hmul : (D : FractionalIdeal (integralClosure (localRing2 k t P) K)⁰ K) * (R : FractionalIdeal _ K) =
      FractionalIdeal.spanSingleton _ (aeval t P) := by
    rw [← FractionalIdeal.coeIdeal_mul, different_mul_radical_eq_map k t P hT, map_maximal_ideal_eq_span_prime,
      FractionalIdeal.coeIdeal_span_singleton, ← coe_prime_in_integral_closure]
    rfl
  have hinv : (D : FractionalIdeal (integralClosure (localRing2 k t P) K)⁰ K)⁻¹ =
      FractionalIdeal.spanSingleton _ (aeval t P)⁻¹ * (R : FractionalIdeal _ K) := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [mul_left_comm, hmul, FractionalIdeal.spanSingleton_mul_spanSingleton, inv_mul_cancel₀ hP0,
      FractionalIdeal.spanSingleton_one]
  rw [hDualEq, hinv, FractionalIdeal.mem_singleton_mul]
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨r, hr, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hz
    exact ⟨r, hr, by rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hP0, one_mul]; rfl⟩
  · rintro ⟨r, hr, hrs⟩
    refine ⟨r, (FractionalIdeal.mem_coeIdeal _).mpr ⟨r, hr, rfl⟩, ?_⟩
    change s = (aeval t P)⁻¹ * (r : K)
    rw [hrs, mul_comm s, ← mul_assoc, inv_mul_cancel₀ hP0, one_mul]

end LocalTraceDualCriterion

open Polynomial IntermediateField nonZeroDivisors LocalTraceDualCriterion in
theorem establish_local_trace_dual_criterion : LocalTraceDualCriterion := by
  intro hT hU k K _ _ _ _ t P ht hfd hP s
  have : Fact (Transcendental k t) := ⟨ht⟩
  have : Fact (Irreducible P) := ⟨hP⟩
  let _ := parameterPolynomialAlgebra k t
  have hL : (∀ x ∈ zeroLocusIntegralRing k K t P, ∃ a b : k[X], ¬ P ∣ b ∧
      (Algebra.trace k⟮t⟯ K (s * x) : K) = aeval t a / aeval t b) ↔
      s ∈ FractionalIdeal.dual (localRing2 k t P) k⟮t⟯
        (1 : FractionalIdeal (integralClosure (localRing2 k t P) K)⁰ K) := by
    rw [FractionalIdeal.mem_dual one_ne_zero]
    constructor
    · intro h a ha
      obtain ⟨b, rfl⟩ := (FractionalIdeal.mem_one_iff _).mp ha
      obtain ⟨c, hc⟩ := (mem_local_ring_iff_aeval_ratio k t P _).mpr
        (h b ((mem_prime_lattice_iff_integral k t P _).mpr b.2))
      exact ⟨c, Subtype.ext hc⟩
    · intro h x hx
      obtain ⟨c, hc⟩ := h (algebraMap (integralClosure (localRing2 k t P) K) K
        ⟨x, (mem_prime_lattice_iff_integral k t P x).mp hx⟩) ((FractionalIdeal.mem_one_iff _).mpr ⟨_, rfl⟩)
      exact (mem_local_ring_iff_aeval_ratio k t P _).mp ⟨c, congrArg (fun e : k⟮t⟯ => (e : K)) hc⟩
  rw [hL, mem_trace_dual_iff_mul_mem_radical k t P hT s, mem_radical_iff_valuation_lt_one k t P]
  refine forall₂_congr fun O hO => ⟨fun ⟨hy, hlt⟩ π hπ => ?_, fun h => ?_⟩
  · obtain ⟨z, hz, hyz⟩ := (hπ.2.2 _ hy).mp hlt
    rwa [hyz, mul_div_cancel_left₀ _ hπ.2.1]
  · have hP0 : aeval t P ≠ 0 := fun h0 => hP.ne_zero ((transcendental_iff.mp ht) _ h0)
    have hout : (aeval t P)⁻¹ ∉ O := fun hInvMem => by
      have h1 := mul_le_of_le_one_left' (b := O.valuation (aeval t P)⁻¹)
        (a := O.valuation (aeval t P)) ((O.valuation_le_one_iff _).mpr hInvMem)
      rw [← map_mul, inv_mul_cancel₀ hP0, map_one] at h1
      exact (lt_of_le_of_lt h1 hO.2.2).false
    obtain ⟨π, hπ⟩ := hU k K t ht hfd O hO.1 ⟨_, hout⟩
    have h1 := h π hπ
    have hy : s * aeval t P = π * (s * aeval t P / π) := (mul_div_cancel₀ _ hπ.2.1).symm
    have hMemO : s * aeval t P ∈ O := hy ▸ mul_mem hπ.1 h1
    exact ⟨hMemO, (hπ.2.2 _ hMemO).mpr ⟨_, h1, hy⟩⟩

end ArithmeticCore.HankelDeterminantsAndCurves
