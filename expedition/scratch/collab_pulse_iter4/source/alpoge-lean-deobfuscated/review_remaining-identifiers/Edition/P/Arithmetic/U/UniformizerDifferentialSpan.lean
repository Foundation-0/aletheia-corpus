/- Reading edition
Uses residue field separability and essential finite type to show that differentials of
valuation ring elements lie in the span of the uniformizer differential.
-/

module
public import P.Arithmetic.R.RegularDifferentialViaUniformizer
public import P.Arithmetic.F.FiniteChartIntegralBasis
public import Mathlib.RingTheory.Unramified.LocalRing

@[expose] public section

noncomputable section
namespace ArithmeticCore.HankelDeterminantsAndCurves
namespace UniformizerDifferentialGeneration

open Polynomial IntermediateField IsLocalRing
open scoped IntermediateField.algebraAdjoinAdjoin

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem is_algebraic_over_adjoin_transcendental2 (hAlg21 : Algebra.trdeg k K = 1) {π : K} (hπ : Transcendental k π) :
    Algebra.IsAlgebraic k⟮π⟯ K := by
  have hb : IsTranscendenceBasis k ![π] :=
    (algebraicIndependent_iff_transcendental.mpr hπ).isTranscendenceBasis_of_trdeg_le_of_finite
      (by rw [hAlg21]; simp)
  have halg := hb.isAlgebraic_field
  have hr : Set.range ![π] = {π} := by simp
  rw [hr] at halg
  exact halg

theorem ess_finite_type_adjoin_singleton (t : K) : Algebra.EssFiniteType k k⟮t⟯ := by
  have : Algebra.FiniteType k (Algebra.adjoin k ({t} : Set K)) :=
    ⟨(Subalgebra.fg_top _).2 ⟨{t}, by simp⟩⟩
  have : Algebra.EssFiniteType (Algebra.adjoin k ({t} : Set K)) k⟮t⟯ :=
    .of_isLocalization k⟮t⟯ (nonZeroDivisors _)
  exact .comp k (Algebra.adjoin k ({t} : Set K)) k⟮t⟯

theorem finite_dimensional_adjoin_transcendental2 {t π : K} (ht : Transcendental k t) (hfin : FiniteDimensional k⟮t⟯ K)
    (hπ : Transcendental k π) : FiniteDimensional k⟮π⟯ K := by
  have := is_algebraic_over_adjoin_transcendental2 (RegularDifferentialCriterion.trdeg_eq_one_of_finite_dimensional_adjoin3 t ht hfin) hπ
  have := ess_finite_type_adjoin_singleton (k := k) t
  have : Algebra.EssFiniteType k K := .comp k k⟮t⟯ K
  have : Algebra.EssFiniteType k⟮π⟯ K := .of_comp k k⟮π⟯ K
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

variable (k) in
abbrev restrictedValuationSubring (O : ValuationSubring K) (π : K) : ValuationSubring k⟮π⟯ := O.comap (algebraMap k⟮π⟯ K)

variable (k) in
def restrictedValuationInclusion (O : ValuationSubring K) (π : K) : restrictedValuationSubring k O π →+* O where
  toFun r := ⟨algebraMap k⟮π⟯ K r, ValuationSubring.mem_comap.1 r.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' _ _ := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' _ _ := Subtype.ext (by simp)

instance (O : ValuationSubring K) (π : K) : Algebra (restrictedValuationSubring k O π) O := (restrictedValuationInclusion k O π).toAlgebra

variable {O : ValuationSubring K} {π : K}

instance : IsLocalHom (algebraMap (restrictedValuationSubring k O π) O) := by
  refine ⟨fun r hr => ?_⟩
  obtain ⟨w, hw⟩ := hr.exists_left_inv
  have hK : (w : K) * algebraMap k⟮π⟯ K r = 1 := congrArg Subtype.val hw
  have hr0 : (r : k⟮π⟯) ≠ 0 := by
    rintro h
    rw [h, map_zero, mul_zero] at hK
    exact zero_ne_one hK
  have hinv : (r : k⟮π⟯)⁻¹ ∈ restrictedValuationSubring k O π := by
    rw [ValuationSubring.mem_comap, map_inv₀, ← eq_inv_of_mul_eq_one_left hK]
    exact w.2
  exact IsUnit.of_mul_eq_one (b := ⟨_, hinv⟩) (Subtype.ext (mul_inv_cancel₀ hr0))

theorem valuation_uniformizer_lt_one2 (hπ : IsUniformizer K O π) : O.valuation π < 1 :=
  (hπ.2.2 π hπ.1).2 ⟨1, O.one_mem, (mul_one π).symm⟩

theorem map_maximal_ideal_of_uniformizer (hπ : IsUniformizer K O π) :
    (maximalIdeal (restrictedValuationSubring k O π)).map (algebraMap (restrictedValuationSubring k O π) O) = maximalIdeal O := by
  let piElem : restrictedValuationSubring k O π := ⟨⟨π, mem_adjoin_simple_self k π⟩, ValuationSubring.mem_comap.2 hπ.1⟩
  have hPiMaxIdeal : piElem ∈ maximalIdeal (restrictedValuationSubring k O π) := by
    intro hu
    have hm : algebraMap (restrictedValuationSubring k O π) O piElem ∈ maximalIdeal O :=
      (ValuationSubring.valuation_lt_one_iff O _).2 (valuation_uniformizer_lt_one2 hπ)
    exact hm (hu.map _)
  refine le_antisymm (Ideal.map_le_iff_le_comap.2 fun x hx => map_nonunit _ x hx) fun x hx => ?_
  rw [ValuationSubring.valuation_lt_one_iff] at hx
  obtain ⟨y, hy, hxy⟩ := (hπ.2.2 x x.2).1 hx
  have : x = algebraMap (restrictedValuationSubring k O π) O piElem * ⟨y, hy⟩ := Subtype.ext hxy
  rw [this]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hPiMaxIdeal)

theorem char_zero_restricted_residue_field [CharZero k] (hO : ContainsConstants k K O) :
    CharZero (ResidueField (restrictedValuationSubring k O π)) := by
  let f : k →+* restrictedValuationSubring k O π := (algebraMap k k⟮π⟯).codRestrict (restrictedValuationSubring k O π) fun c => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact hO c
  exact charZero_of_injective_ringHom ((residue _).comp f).injective

theorem residue_algebraic_over_restriction (halg : Algebra.IsAlgebraic k⟮π⟯ K) (u : O) :
    IsAlgebraic (ResidueField (restrictedValuationSubring k O π)) (residue O u) := by
  obtain ⟨p, hp0, hpu⟩ := halg.isAlgebraic (u : K)
  obtain ⟨i, hi, hmax⟩ := p.support.exists_max_image
    (fun j => O.valuation (algebraMap k⟮π⟯ K (p.coeff j))) (nonempty_support_iff.2 hp0)
  have hc : p.coeff i ≠ 0 := mem_support_iff.1 hi
  set q := p * C (p.coeff i)⁻¹ with hq
  have hqc : ∀ n, q.coeff n ∈ restrictedValuationSubring k O π := by
    intro n
    rw [ValuationSubring.mem_comap, hq, coeff_mul_C]
    apply ValuationSubring.mem_of_valuation_le_one
    rw [map_mul, map_mul, map_inv₀, map_inv₀]
    by_cases hn : n ∈ p.support
    · exact mul_inv_le_one_of_le₀ (hmax n hn) zero_le
    · rw [notMem_support_iff.1 hn]
      simp
  obtain ⟨q', hq'⟩ := (mem_lifts (f := (restrictedValuationSubring k O π).subtype) q).1 ((lifts_iff_coeff_lifts q).2 fun n => ⟨⟨_, hqc n⟩, rfl⟩)
  have hCoeffOne : q'.coeff i = 1 := by
    apply Subtype.ext
    have h := congrArg (coeff · i) hq'
    simpa [coeff_map, hq, coeff_mul_C, hc] using h
  refine ⟨q'.map (residue _), fun h => ?_, ?_⟩
  · have h' := congrArg (coeff · i) h
    simp [coeff_map, hCoeffOne] at h'
  · have h1 : (algebraMap (ResidueField (restrictedValuationSubring k O π)) (ResidueField O)).comp (residue _) =
        (residue O).comp (algebraMap (restrictedValuationSubring k O π) O) := RingHom.ext fun x => by simp
    have h2 : O.subtype.comp (algebraMap (restrictedValuationSubring k O π) O) =
        (algebraMap k⟮π⟯ K).comp (restrictedValuationSubring k O π).subtype := RingHom.ext fun _ => rfl
    have h3 : q'.eval₂ (algebraMap (restrictedValuationSubring k O π) O) u = 0 := by
      apply Subtype.ext
      have h := Polynomial.hom_eval₂ q' (algebraMap (restrictedValuationSubring k O π) O) O.subtype u
      rw [h2, ← eval₂_map, hq'] at h
      rw [ZeroMemClass.coe_zero]
      refine h.trans ?_
      rw [← aeval_def]
      change aeval (u : K) q = 0
      rw [hq, aeval_mul, hpu, zero_mul]
    rw [aeval_def, eval₂_map, h1, ← Polynomial.hom_eval₂, h3, map_zero]

theorem is_separable_residue_field_extension [CharZero k] (hO : ContainsConstants k K O) (halg : Algebra.IsAlgebraic k⟮π⟯ K) :
    Algebra.IsSeparable (ResidueField (restrictedValuationSubring k O π)) (ResidueField O) := by
  have := char_zero_restricted_residue_field (π := π) hO
  have : Algebra.IsAlgebraic (ResidueField (restrictedValuationSubring k O π)) (ResidueField O) :=
    ⟨fun x => by
      obtain ⟨u, rfl⟩ := residue_surjective x
      exact residue_algebraic_over_restriction halg u⟩
  exact Algebra.IsAlgebraic.isSeparable_of_perfectField

variable (k) in
abbrev uniformizerDifferentialSpan (O : ValuationSubring K) (π : K) : Submodule O Ω[K⁄k] :=
  Submodule.span O {KaehlerDifferential.D k K π}

theorem smul_mem_uniformizer_span {a : K} (ha : a ∈ O) {w : Ω[K⁄k]} (hw : w ∈ uniformizerDifferentialSpan k O π) :
    a • w ∈ uniformizerDifferentialSpan k O π := by
  have h := Submodule.smul_mem _ (⟨a, ha⟩ : O) hw
  rwa [← algebraMap_smul K] at h

theorem mem_uniformizer_span_iff {w : Ω[K⁄k]} :
    w ∈ uniformizerDifferentialSpan k O π ↔ ∃ a ∈ O, w = a • KaehlerDifferential.D k K π := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, (algebraMap_smul K a _).symm⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, (algebraMap_smul K (⟨a, ha⟩ : O) _).symm⟩

theorem d_mul_mem_uniformizer_span {a b : K} (ha : a ∈ O) (hb : b ∈ O)
    (hDa : KaehlerDifferential.D k K a ∈ uniformizerDifferentialSpan k O π)
    (hDb : KaehlerDifferential.D k K b ∈ uniformizerDifferentialSpan k O π) :
    KaehlerDifferential.D k K (a * b) ∈ uniformizerDifferentialSpan k O π := by
  rw [Derivation.leibniz]
  exact add_mem (smul_mem_uniformizer_span ha hDb) (smul_mem_uniformizer_span hb hDa)

theorem d_inv_mem_uniformizer_span {a : K} (ha : a⁻¹ ∈ O) (hDa : KaehlerDifferential.D k K a ∈ uniformizerDifferentialSpan k O π) :
    KaehlerDifferential.D k K a⁻¹ ∈ uniformizerDifferentialSpan k O π := by
  rw [Derivation.leibniz_inv]
  exact smul_mem_uniformizer_span (neg_mem (pow_mem ha 2)) hDa

theorem aeval_mem (hO : ContainsConstants k K O) (hPiMem : π ∈ O) (p : k[X]) : aeval π p ∈ O := by
  let A : Subalgebra k K := { O.toSubring with algebraMap_mem' := hO }
  have h := (aeval (⟨π, hPiMem⟩ : A) p).2
  rw [aeval_subalgebra_coe] at h
  exact h

theorem d_aeval_mem_uniformizer_span (hO : ContainsConstants k K O) (hPiMem : π ∈ O) (p : k[X]) :
    KaehlerDifferential.D k K (aeval π p) ∈ uniformizerDifferentialSpan k O π := by
  rw [Derivation.map_aeval]
  exact smul_mem_uniformizer_span (aeval_mem hO hPiMem _) (Submodule.subset_span rfl)

theorem valuation_algebra_map_eq_one12 (hO : ContainsConstants k K O) {c : k} (hc : c ≠ 0) :
    O.valuation (algebraMap k K c) = 1 := by
  have hu : IsUnit (⟨_, hO c⟩ : O) := IsUnit.of_mul_eq_one (b := ⟨_, hO c⁻¹⟩)
    (Subtype.ext (by simp [hc]))
  exact (O.valuation_eq_one_iff _).1 hu

theorem valuation_aeval_eq_one (hO : ContainsConstants k K O) (hπ : IsUniformizer K O π) {f : k[X]}
    (hf : f.coeff 0 ≠ 0) : O.valuation (aeval π f) = 1 := by
  obtain ⟨g, hg⟩ := X_dvd_sub_C (p := f)
  have hf' : aeval π f = algebraMap k K (f.coeff 0) + π * aeval π g := by
    have h := congrArg (aeval π) hg
    rw [map_sub, aeval_C, map_mul, aeval_X] at h
    rw [← h]
    ring
  have hc := valuation_algebra_map_eq_one12 hO hf
  rw [hf', Valuation.map_add_eq_of_lt_left, hc]
  rw [hc, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' (O.valuation_le_one ⟨_, aeval_mem hO hπ.1 g⟩))
    (valuation_uniformizer_lt_one2 hπ)

theorem d_adjoin_simple_mem_uniformizer_span (hO : ContainsConstants k K O) (hπ : IsUniformizer K O π) (r : k⟮π⟯)
    (hr : (r : K) ∈ O) : KaehlerDifferential.D k K (r : K) ∈ uniformizerDifferentialSpan k O π := by
  obtain ⟨p, q, hpq⟩ := (mem_adjoin_simple_iff k (r : K)).1 r.2
  by_cases hp : p = 0
  · rw [hpq, hp, map_zero, zero_div, map_zero]
    exact zero_mem _
  by_cases hq : q = 0
  · rw [hpq, hq, map_zero, div_zero, map_zero]
    exact zero_mem _
  obtain ⟨p₀, hp₀, hpX⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp 0
  obtain ⟨q₀, hq₀, hqX⟩ := q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hq 0
  rw [map_zero, sub_zero] at hp₀ hpX hq₀ hqX
  have hPEval := valuation_aeval_eq_one hO hπ (fun h => hpX (X_dvd_iff.2 h))
  have hQEval := valuation_aeval_eq_one hO hπ (fun h => hqX (X_dvd_iff.2 h))
  have hQ0EvalNe : aeval π q₀ ≠ 0 := fun h => by
    rw [h, map_zero] at hQEval
    exact zero_ne_one hQEval
  have hPiNe : π ≠ 0 := hπ.2.1
  set b := p.rootMultiplicity 0
  set a := q.rootMultiplicity 0
  have hr' : (r : K) * (π ^ a * aeval π q₀) = π ^ b * aeval π p₀ := by
    rw [hpq, hp₀, hq₀, map_mul, map_mul, map_pow, map_pow, aeval_X]
    field_simp
  have hab : a ≤ b := by
    have hValEq := congrArg O.valuation hr'
    simp only [map_mul, map_pow, hPEval, hQEval, mul_one] at hValEq
    have hle : O.valuation π ^ b ≤ O.valuation π ^ a := by
      rw [← hValEq]
      exact mul_le_of_le_one_left' (O.valuation_le_one ⟨_, hr⟩)
    exact (pow_le_pow_iff_right_of_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hPiNe))
      (valuation_uniformizer_lt_one2 hπ)).1 hle
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hab
  have hRExpr : (r : K) = aeval π (X ^ c * p₀) * (aeval π q₀)⁻¹ := by
    rw [hc, pow_add] at hr'
    have h1 : (r : K) * aeval π q₀ = π ^ c * aeval π p₀ :=
      mul_left_cancel₀ (pow_ne_zero a hPiNe) (by linear_combination hr')
    rw [map_mul, map_pow, aeval_X, eq_mul_inv_iff_mul_eq₀ hQ0EvalNe]
    exact h1
  rw [hRExpr]
  have hinv : (aeval π q₀)⁻¹ ∈ O := O.mem_of_valuation_le_one _ (by rw [map_inv₀, hQEval, inv_one])
  exact d_mul_mem_uniformizer_span (aeval_mem hO hπ.1 _) hinv (d_aeval_mem_uniformizer_span hO hπ.1 _)
    (d_inv_mem_uniformizer_span hinv (d_aeval_mem_uniformizer_span hO hπ.1 _))

theorem exists_integral_unit_denominator2 [CharZero k] (hO : ContainsConstants k K O) (hPiMem : π ∈ O) (hPiTranscendental : Transcendental k π)
    [FiniteDimensional k⟮π⟯ K] (u : K) (hu : u ∈ O) :
    ∃ b ∈ integralClosure (Algebra.adjoin k ({π} : Set K)) K,
      ∃ c ∈ integralClosure (Algebra.adjoin k ({π} : Set K)) K, O.valuation c = 1 ∧ u * c = b := by
  have := FiniteChartIntegralBasis.isPrincipalIdealRing_adjoin_transcendental hPiTranscendental
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  set A := Algebra.adjoin k ({π} : Set K)
  set C := integralClosure A K
  have : IsDedekindDomain C := integralClosure.isDedekindDomain A k⟮π⟯ K
  have : IsFractionRing C K := IsIntegralClosure.isFractionRing_of_finite_extension A k⟮π⟯ K C
  have hConstMem6 : ∀ c : C, (c : K) ∈ O := fun c => (FiniteChartIntegralBasis.mem_finite_chart_iff_expansion π c).2 c.2 O hO hPiMem
  let J : FractionalIdeal (nonZeroDivisors C) K := 1 ⊔ FractionalIdeal.spanSingleton _ u
  have hJSpan : (J : Submodule C K) = 1 ⊔ Submodule.span C {u} := by
    simp [J, FractionalIdeal.coe_spanSingleton]
  have hOneMem : (1 : K) ∈ J := by
    rw [← FractionalIdeal.mem_coe, hJSpan]
    exact Submodule.mem_sup_left (Submodule.mem_one.2 ⟨1, map_one _⟩)
  have hUMem : u ∈ J := by
    rw [← FractionalIdeal.mem_coe, hJSpan]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self u)
  have hJNe : J ≠ 0 := fun h => by
    rw [h, FractionalIdeal.mem_zero_iff] at hOneMem
    exact one_ne_zero hOneMem
  have hJLeO : ∀ y ∈ J, y ∈ O := by
    intro y hy
    rw [← FractionalIdeal.mem_coe, hJSpan, Submodule.mem_sup] at hy
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := hy
    obtain ⟨c₁, rfl⟩ := Submodule.mem_one.1 hy₁
    obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.1 hy₂
    refine add_mem (hConstMem6 c₁) ?_
    rw [Algebra.smul_def]
    exact mul_mem (hConstMem6 c₂) hu
  have key : ∃ x ∈ J⁻¹, ¬ O.valuation x < 1 := by
    by_contra! imported_bound_spec
    have h1 : (1 : K) ∈ J * J⁻¹ := by
      rw [mul_inv_cancel₀ hJNe]
      exact FractionalIdeal.one_mem_one _
    have : O.valuation (1 : K) < 1 := by
      refine FractionalIdeal.mul_induction_on h1 (fun i hi j hj => ?_) (fun x y hx hy => ?_)
      · rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (O.valuation_le_one ⟨i, hJLeO i hi⟩)) (imported_bound_spec j hj)
      · exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hx hy)
    rw [map_one] at this
    exact lt_irrefl _ this
  obtain ⟨x, hx, hxv⟩ := key
  rw [FractionalIdeal.mem_inv_iff hJNe] at hx
  obtain ⟨c, hc⟩ := (FractionalIdeal.mem_one_iff _).1 (hx 1 hOneMem)
  obtain ⟨b, hb⟩ := (FractionalIdeal.mem_one_iff _).1 (hx u hUMem)
  rw [mul_one] at hc
  refine ⟨b, b.2, c, c.2, ?_, ?_⟩
  · have hc' : (c : K) = x := hc
    rw [hc']
    exact le_antisymm (O.valuation_le_one ⟨x, hc' ▸ hConstMem6 c⟩) (not_lt.1 hxv)
  · have hc' : (c : K) = x := hc
    have hb' : (b : K) = x * u := hb
    rw [hc', hb', mul_comm]

theorem ess_finite_type_over_restriction [CharZero k] (hO : ContainsConstants k K O) (hPiMem : π ∈ O)
    (hPiTranscendental : Transcendental k π) [FiniteDimensional k⟮π⟯ K] : Algebra.EssFiniteType (restrictedValuationSubring k O π) O := by
  have := FiniteChartIntegralBasis.isPrincipalIdealRing_adjoin_transcendental hPiTranscendental
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  set A := Algebra.adjoin k ({π} : Set K)
  set C := integralClosure A K
  have : Module.Finite A C := IsIntegralClosure.finite A k⟮π⟯ K C
  have hConstMem6 : ∀ c : C, (c : K) ∈ O := fun c => (FiniteChartIntegralBasis.mem_finite_chart_iff_expansion π c).2 c.2 O hO hPiMem
  obtain ⟨g, hg⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra A C).FG)
  let toCoordPolynomial : C → O := fun c => ⟨c, hConstMem6 c⟩
  classical
  have hmem : ∀ c : C, toCoordPolynomial c ∈ Algebra.adjoin (restrictedValuationSubring k O π) ((g.image toCoordPolynomial : Finset O) : Set O) := by
    intro c
    have hc : c ∈ Algebra.adjoin A (g : Set C) := hg ▸ Algebra.mem_top
    induction hc using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hx))
    | algebraMap a =>
      let r : restrictedValuationSubring k O π := ⟨⟨(a : K), IntermediateField.algebra_adjoin_le_adjoin k _ a.2⟩,
        ValuationSubring.mem_comap.2 (hConstMem6 (algebraMap A C a))⟩
      have : toCoordPolynomial (algebraMap A C a) = algebraMap (restrictedValuationSubring k O π) O r := rfl
      rw [this]
      exact Subalgebra.algebraMap_mem _ r
    | add x y _ _ hx hy =>
      have : toCoordPolynomial (x + y) = toCoordPolynomial x + toCoordPolynomial y := rfl
      rw [this]
      exact add_mem hx hy
    | mul x y _ _ hx hy =>
      have : toCoordPolynomial (x * y) = toCoordPolynomial x * toCoordPolynomial y := rfl
      rw [this]
      exact mul_mem hx hy
  rw [Algebra.essFiniteType_iff]
  refine ⟨g.image toCoordPolynomial, fun u => ?_⟩
  obtain ⟨b, hb, c, hc, hvc, hbc⟩ := exists_integral_unit_denominator2 hO hPiMem hPiTranscendental u u.2
  refine ⟨toCoordPolynomial ⟨c, hc⟩, hmem _, (O.valuation_eq_one_iff _).2 hvc, ?_⟩
  have : u * toCoordPolynomial ⟨c, hc⟩ = toCoordPolynomial ⟨b, hb⟩ := Subtype.ext hbc
  rw [this]
  exact hmem _

end UniformizerDifferentialGeneration

open UniformizerDifferentialGeneration in
theorem d_mem_uniformizer_span : UniformizerDifferentialGeneration := by
  intro k K _ _ _ _ t ht hfin O π hO hπ u hu
  have hPiTranscendental := RegularDifferentialCriterion.uniformizer_transcendental3 hO hπ
  have hAlg21 := RegularDifferentialCriterion.trdeg_eq_one_of_finite_dimensional_adjoin3 t ht hfin
  have halg := is_algebraic_over_adjoin_transcendental2 hAlg21 hPiTranscendental
  have := finite_dimensional_adjoin_transcendental2 ht hfin hPiTranscendental
  obtain ⟨bas, hBas⟩ := DifferentialsRankOne.exists_pair_det_eq_vanishingProduct hAlg21 π hPiTranscendental
  have hDPiNe : KaehlerDifferential.D k K π ≠ 0 := hBas ▸ bas.ne_zero ()
  have := ess_finite_type_over_restriction hO hπ.1 hPiTranscendental
  have := is_separable_residue_field_extension (π := π) hO halg
  have : Algebra.FormallyUnramified (restrictedValuationSubring k O π) O := .of_map_maximalIdeal (map_maximal_ideal_of_uniformizer hπ)
  have imported_bound_spec : ∀ w : Ω[O⁄ℤ], KaehlerDifferential.map ℤ k O K w ∈ uniformizerDifferentialSpan k O π := by
    intro w
    obtain ⟨x, rfl⟩ := (KaehlerDifferential.exact_mapBaseChange_map ℤ (restrictedValuationSubring k O π) O w).1
      (Subsingleton.elim _ _)
    induction x using TensorProduct.inductionOn with
    | add x y hx hy =>
      rw [map_add, map_add]
      exact add_mem hx hy
    | tmul o w' =>
      rw [KaehlerDifferential.mapBaseChange_tmul, map_smul]
      refine Submodule.smul_mem _ o ?_
      have hw' : w' ∈ Submodule.span (restrictedValuationSubring k O π) (Set.range (KaehlerDifferential.D ℤ (restrictedValuationSubring k O π))) := by
        rw [KaehlerDifferential.span_range_derivation]
        trivial
      induction hw' using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨r, rfl⟩ := hw
        rw [KaehlerDifferential.map_D, KaehlerDifferential.map_D]
        exact d_adjoin_simple_mem_uniformizer_span hO hπ r.1 (ValuationSubring.mem_comap.1 r.2)
      | zero => simp
      | add x y _ _ hx hy =>
        rw [map_add, map_add]
        exact add_mem hx hy
      | smul r x _ hx =>
        rw [map_smul, ← algebraMap_smul O r, map_smul]
        exact Submodule.smul_mem _ _ hx
  obtain ⟨a, ha, hAEq⟩ := mem_uniformizer_span_iff.1 (by simpa using imported_bound_spec (KaehlerDifferential.D ℤ O ⟨u, hu⟩))
  have hD := RegularDifferentialCriterion.d_eq_directional_derivative_smul ⟨a, hAEq⟩
  have h0 : (differentialRatio k K π u - a) • KaehlerDifferential.D k K π = 0 := by
    rw [sub_smul, ← hD, ← hAEq, sub_self]
  rw [sub_eq_zero.1 ((smul_eq_zero.1 h0).resolve_right hDPiNe)]
  exact ha

end ArithmeticCore.HankelDeterminantsAndCurves
