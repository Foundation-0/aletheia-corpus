module

public import AbcConjecture.NumberFields.Polarised.Hull.Minkowski.Statements

@[expose] public section

noncomputable section
namespace AbcNumberFields.Polarised.Hull
open NumberField IsDedekindDomain Real
open scoped nonZeroDivisors

namespace IdealOfExponents

variable {K : Type} [Field K] [NumberField K]

theorem valuation_eq_exp_neg_count (v : HeightOneSpectrum (𝓞 K)) {u : K} (hu : u ≠ 0) :
    v.valuation K u =
      WithZero.exp (-FractionalIdeal.count K v (FractionalIdeal.spanSingleton (𝓞 K)⁰ u)) := by
  classical
  obtain ⟨⟨n, d⟩, rfl⟩ := IsLocalization.mk'_surjective (𝓞 K)⁰ u
  have hn : n ≠ 0 := by
    rintro rfl
    simp at hu
  have hspan : FractionalIdeal.spanSingleton (𝓞 K)⁰ (IsLocalization.mk' K n d) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ ((algebraMap (𝓞 K) K) d)⁻¹ *
        ((Ideal.span {n} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
    rw [FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.spanSingleton_mul_spanSingleton]
    apply congr_arg
    rw [IsFractionRing.mk'_eq_div, div_eq_mul_inv, mul_comm]
  rw [FractionalIdeal.count_well_defined K v
      (by rw [ne_eq, FractionalIdeal.spanSingleton_eq_zero_iff]; exact hu) hspan,
    HeightOneSpectrum.valuation_of_mk', HeightOneSpectrum.intValuation_if_neg _ hn,
    HeightOneSpectrum.intValuation_if_neg _ (nonZeroDivisors.coe_ne_zero d), ← WithZero.exp_sub]
  congr 1
  ring

theorem apply_eq_zpow (w : FinitePlace K) {a : K} (ha : a ≠ 0) :
    w a = placeNorm w ^ (-FractionalIdeal.count K w.maximalIdeal
      (FractionalIdeal.spanSingleton (𝓞 K)⁰ a)) := by
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding', valuation_eq_exp_neg_count _ ha,
    WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
  have hlog : ∀ n : ℤ, Multiplicative.toAdd (WithZero.unzero (WithZero.exp_ne_zero (a := n))) = n :=
    fun _ => rfl
  rw [hlog]
  simp [placeNorm]

theorem le_one_of_count_nonneg {X : FractionalIdeal (𝓞 K)⁰ K} (hX : X ≠ 0)
    (h : ∀ v : HeightOneSpectrum (𝓞 K), 0 ≤ FractionalIdeal.count K v X) : X ≤ 1 := by
  rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' K hX]
  have hpow : ∀ v : HeightOneSpectrum (𝓞 K),
      (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ FractionalIdeal.count K v X =
        ((v.asIdeal ^ (FractionalIdeal.count K v X).toNat : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
    intro v
    rw [FractionalIdeal.coeIdeal_pow, ← zpow_natCast, Int.toNat_of_nonneg (h v)]
  simp_rw [hpow]
  rw [← FractionalIdeal.coeIdeal_finprod (𝓞 K)⁰ K (le_refl _)]
  exact FractionalIdeal.coeIdeal_le_one

theorem mem_iff_count_le {J : FractionalIdeal (𝓞 K)⁰ K} (hJ : J ≠ 0) {a : K} (ha : a ≠ 0) :
    a ∈ J ↔ ∀ v : HeightOneSpectrum (𝓞 K),
      FractionalIdeal.count K v J ≤ FractionalIdeal.count K v (FractionalIdeal.spanSingleton (𝓞 K)⁰ a) := by
  have hA : FractionalIdeal.spanSingleton (𝓞 K)⁰ a ≠ 0 := by
    rwa [ne_eq, FractionalIdeal.spanSingleton_eq_zero_iff]
  rw [← FractionalIdeal.spanSingleton_le_iff_mem]
  refine ⟨fun h v => FractionalIdeal.count_mono K v hA h, fun h => ?_⟩
  have hX : FractionalIdeal.spanSingleton (𝓞 K)⁰ a * J⁻¹ ≠ 0 := mul_ne_zero hA (inv_ne_zero hJ)
  have hle := le_one_of_count_nonneg hX fun v => by
    rw [FractionalIdeal.count_mul K v hA (inv_ne_zero hJ), FractionalIdeal.count_inv]
    linarith [h v]
  calc FractionalIdeal.spanSingleton (𝓞 K)⁰ a = FractionalIdeal.spanSingleton (𝓞 K)⁰ a * J⁻¹ * J := by
        rw [inv_mul_cancel_right₀ hJ]
    _ ≤ 1 * J := mul_le_mul_left hle J
    _ = J := one_mul J

def primeProduct (T : Finset (FinitePlace K)) (e : FinitePlace K → ℤ) : (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  ∏ w ∈ T, Units.mk0 (w.maximalIdeal.asIdeal : FractionalIdeal (𝓞 K)⁰ K)
    (FractionalIdeal.coeIdeal_ne_zero.mpr w.maximalIdeal.ne_bot) ^ e w


open Classical in
theorem count_primeProduct (T : Finset (FinitePlace K)) (e : FinitePlace K → ℤ) (w₀ : FinitePlace K) :
    FractionalIdeal.count K w₀.maximalIdeal (primeProduct T e : FractionalIdeal (𝓞 K)⁰ K) =
      if w₀ ∈ T then e w₀ else 0 := by
  classical
  rw [primeProduct, Units.coe_prod, FractionalIdeal.count_prod K _ _ _ fun w _ => by
    rw [Units.val_zpow_eq_zpow_val]
    exact zpow_ne_zero _ (Units.ne_zero _)]
  simp_rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, FractionalIdeal.count_zpow,
    FractionalIdeal.count_maximal, FinitePlace.maximalIdeal_inj]
  simp

theorem absNorm_primeProduct (T : Finset (FinitePlace K)) (e : FinitePlace K → ℤ) :
    (FractionalIdeal.absNorm (primeProduct T e : FractionalIdeal (𝓞 K)⁰ K) : ℝ) =
      ∏ w ∈ T, placeNorm w ^ e w := by
  rw [primeProduct, Units.coe_prod, map_prod, Rat.cast_prod]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [Units.val_zpow_eq_zpow_val, map_zpow₀, Units.val_mk0, FractionalIdeal.coeIdeal_absNorm,
    Rat.cast_zpow, Rat.cast_natCast, placeNorm]

theorem one_lt_placeNorm (w : FinitePlace K) : 1 < placeNorm w := by
  rw [placeNorm]
  exact_mod_cast HeightOneSpectrum.one_lt_absNorm w.maximalIdeal

end IdealOfExponents

open IdealOfExponents in
theorem idealOfExponents : IdealOfExponents := by
  intro K _ _ e he
  classical
  have hcount : ∀ w, FractionalIdeal.count K w.maximalIdeal
      (primeProduct he.toFinset e : FractionalIdeal (𝓞 K)⁰ K) = e w := by
    intro w
    rw [count_primeProduct]
    split_ifs with h
    · rfl
    · exact (by simpa using h : e w = 0).symm
  refine ⟨primeProduct he.toFinset e, fun a => ?_, ?_⟩
  · change _ ↔ ∀ w : FinitePlace K, w a ≤ placeNorm w ^ (-e w)
    rcases eq_or_ne a 0 with rfl | ha
    · simp only [FractionalIdeal.zero_mem, map_zero, true_iff]
      exact fun w => (zpow_pos ((zero_lt_one).trans (one_lt_placeNorm w)) _).le
    rw [mem_iff_count_le (Units.ne_zero _) ha]
    have key : ∀ w : FinitePlace K, w a ≤ placeNorm w ^ (-e w) ↔
        FractionalIdeal.count K w.maximalIdeal (primeProduct he.toFinset e : FractionalIdeal (𝓞 K)⁰ K) ≤
          FractionalIdeal.count K w.maximalIdeal (FractionalIdeal.spanSingleton (𝓞 K)⁰ a) := by
      intro w
      rw [apply_eq_zpow w ha, zpow_le_zpow_iff_right₀ (one_lt_placeNorm w), hcount, neg_le_neg_iff]
    simp_rw [key]
    refine ⟨fun h w => h _, fun h v => ?_⟩
    have hv := h (FinitePlace.mk v)
    rwa [FinitePlace.maximalIdeal_mk] at hv
  · rw [absNorm_primeProduct, finsum_eq_sum_of_support_subset _ (s := he.toFinset) fun w hw => by
      simp only [Function.mem_support, ne_eq, mul_eq_zero, Int.cast_eq_zero, not_or] at hw
      simpa using hw.1, Real.exp_sum]
    refine Finset.prod_congr rfl fun w _ => ?_
    have hpos : 0 < placeNorm w := (zero_lt_one).trans (one_lt_placeNorm w)
    rw [mul_comm, ← Real.rpow_def_of_pos hpos, Real.rpow_intCast]

end AbcNumberFields.Polarised.Hull
