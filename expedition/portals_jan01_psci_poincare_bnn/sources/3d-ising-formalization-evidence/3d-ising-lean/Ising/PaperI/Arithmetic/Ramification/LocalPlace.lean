import Ising.PaperI.Arithmetic.Ramification.LocalPlaceLemmas

/-!
# Stage L1 of `lem:local`: the place of a finite separable extension of `𝔽₂((1/x))`

Interfaces for the proof of Lemma `lem:local` (tex l.1899-1907, proof l.3172-3221) along the
characteristic-two `p`-basis route of `CombRDLocHasse.lean`. `E` is a finite separable
extension of `𝕃 = 𝔽₂((w))`, `w = 1/x`, `O_E = combRD_OE E` the integral closure of
`𝕆 = 𝔽₂[[w]]`.

Locked statements:
* `combRD_loc_unique_place`: `O_E` has exactly one height-one prime (the place of `E`);
* `combRD_loc_val_w`: `v_P(w) = exp(-e)`, i.e. `ord_P(w) = e`;
* `combRD_loc_eta_nonneg`: `e ≤ δ + 1` (`η ≥ 0`);
* `combRD_loc_exists_uniformizer`: some `t ∈ E` has `v_P(t) = exp(-1)`;
* `combRD_loc_pbasis`: for such `t`, every `g ∈ E` is `a² + b² t` (`E = E² ⊕ E² t`);
* `combRD_loc_val_pbasis`: `v_P(a² + b² t) = max(v_P(a)², v_P(b)² v_P(t))` (no cancellation,
  the two summands have valuations of different parity);
* `combRD_loc_w_not_sq`: `w` is not a square in `E` (separability).

Route. Unique place: `𝕆` is complete; `O_E` is finite free over `𝕆`, hence `w`-adically
complete; a second maximal ideal would give a nontrivial idempotent of `O_E/wO_E` (Chinese
remainder), which lifts to `O_E` (Mathlib `Mathlib/RingTheory/Idempotents.lean`, nilpotent
lifting at each level `O_E/w^k O_E`, then completeness); `O_E` is a domain. Alternatively via
`Mathlib/Analysis/Normed/Unbundled/SpectralNorm.lean` (`spectralNorm_unique`). `val_w`: Mathlib
`Ideal.ramificationIdx_eq_multiplicity` and `HeightOneSpectrum.valuation_of_algebraMap`.
`eta_nonneg`: `pow_sub_one_dvd_differentIdeal`. `pbasis`: `E/𝕃` separable gives
`E = 𝕃(E²)` (`IntermediateField.adjoin_simple_eq_adjoin_pow_expChar_pow_of_isSeparable` on a
primitive element), `𝕃 = 𝕃² ⊕ 𝕃² w` (even/odd parts of a Laurent series), so `E = E² + E² w`,
`[E : E²] = 2` (Frobenius), and `t ∉ E²` (odd valuation). `w_not_sq`: `𝕃(√w)/𝕃` would be
purely inseparable of degree 2 inside `E`.
Status: all seven statements are proved; the helpers (completeness of `O_E` via Mathlib's
`AdicCompletion` API, Henselian idempotent lifting, the even/odd split of Laurent series, the
primitive-element argument) are in `CombRDLocPlaceAux.lean`.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

local notation "𝕃" => LaurentSeries (ZMod 2)
local notation "𝕆" => PowerSeries (ZMod 2)

open IsDedekindDomain

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

variable (E : Type*) [Field E] [Algebra 𝕃 E] [Algebra 𝕆 E] [IsScalarTower 𝕆 𝕃 E]
  [FiniteDimensional 𝕃 E] [Algebra.IsSeparable 𝕃 E]

/-- **The place of `E`** (l.1902, "with integral valuation `v`"): the valuation ring `O_E` has
exactly one height-one prime. -/
theorem combRD_loc_unique_place :
    ∃ P : HeightOneSpectrum ↥(combRD_OE E), ∀ Q : HeightOneSpectrum ↥(combRD_OE E), Q = P := by
  have hinj : Function.Injective (algebraMap 𝕆 ↥(combRD_OE E)) :=
    FaithfulSMul.algebraMap_injective _ _
  obtain ⟨M, hM, hMu⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := ↥(combRD_OE E))
    (IsLocalRing.maximalIdeal 𝕆) (by rw [(RingHom.injective_iff_ker_eq_bot _).1 hinj]; exact bot_le)
  have hM0 : M ≠ ⊥ := by
    rintro rfl
    apply IsDiscreteValuationRing.not_a_field 𝕆
    rw [← hMu]
    exact Ideal.comap_bot_of_injective _ hinj
  have hI : (IsLocalRing.maximalIdeal 𝕆).map (algebraMap 𝕆 ↥(combRD_OE E)) ≠ ⊥ :=
    (Ideal.map_eq_bot_iff_of_injective hinj).not.2 (IsDiscreteValuationRing.not_a_field 𝕆)
  have := combRD_locPlace_henselian E
  refine ⟨⟨M, hM.isPrime, hM0⟩, fun Q ↦ HeightOneSpectrum.ext ?_⟩
  exact combRD_locPlace_eq_of_henselian _ hI Q.asIdeal M
    (Ideal.map_le_iff_le_comap.2 (combRD_locPlace_under Q).ge)
    (Ideal.map_le_iff_le_comap.2 hMu.ge)

/-- The ramification index is the valuation of `w = 1/x`: `v_P(w) = exp(-e)`. -/
theorem combRD_loc_val_w (P : HeightOneSpectrum ↥(combRD_OE E)) :
    P.valuation E (algebraMap 𝕃 E combRD_ww) = WithZero.exp (-(combRD_locE E P : ℤ)) := by
  let v : HeightOneSpectrum 𝕆 :=
    ⟨IsLocalRing.maximalIdeal 𝕆, inferInstance, IsDiscreteValuationRing.not_a_field 𝕆⟩
  have : P.asIdeal.LiesOver v.asIdeal := ⟨(combRD_locPlace_under P).symm⟩
  have hw : combRD_ww = algebraMap 𝕆 𝕃 PowerSeries.X := (HahnSeries.ofPowerSeries_X).symm
  rw [← HeightOneSpectrum.valuation_liesOver E v P, hw, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_singleton v PowerSeries.X_ne_zero combRD_locPlace_maximalIdeal,
    combRD_locE, ← WithZero.exp_nsmul]
  congr 1
  simp

/-- `η = δ + 1 - e ≥ 0` (Stichtenoth Thm. 3.5.1, `δ ≥ e - 1`). -/
theorem combRD_loc_eta_nonneg (P : HeightOneSpectrum ↥(combRD_OE E)) :
    0 ≤ combRD_locEta E P := by
  have := combRD_locPlace_fracSep E
  have := combRD_locPlace_finite E
  have hinj : Function.Injective (algebraMap 𝕆 ↥(combRD_OE E)) :=
    FaithfulSMul.algebraMap_injective _ _
  have : P.asIdeal.LiesOver (IsLocalRing.maximalIdeal 𝕆) := ⟨(combRD_locPlace_under P).symm⟩
  have hI : (IsLocalRing.maximalIdeal 𝕆).map (algebraMap 𝕆 ↥(combRD_OE E)) ≠ ⊥ :=
    (Ideal.map_eq_bot_iff_of_injective hinj).not.2 (IsDiscreteValuationRing.not_a_field 𝕆)
  have hdvd : P.asIdeal ^ combRD_locE E P ∣
      (IsLocalRing.maximalIdeal 𝕆).map (algebraMap 𝕆 ↥(combRD_OE E)) := by
    rw [combRD_locE, Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity _ _ hI]
    exact pow_multiplicity_dvd _ _
  have h2 := pow_sub_one_dvd_differentIdeal 𝕆 P.asIdeal (combRD_locE E P)
    (IsDiscreteValuationRing.not_a_field 𝕆) hdvd
  have hfm : FiniteMultiplicity P.asIdeal (differentIdeal 𝕆 ↥(combRD_OE E)) :=
    FiniteMultiplicity.of_prime_left P.prime differentIdeal_ne_bot
  have h3 := hfm.pow_dvd_iff_le_multiplicity.1 h2
  unfold combRD_locEta combRD_locDelta combRD_diffExp
  omega

/-- A uniformiser `t` of the place exists. -/
theorem combRD_loc_exists_uniformizer (P : HeightOneSpectrum ↥(combRD_OE E)) :
    ∃ t : E, P.valuation E t = WithZero.exp (-1) :=
  P.valuation_exists_uniformizer E

/-- **`p`-basis.** For a uniformiser `t`, every element of `E` is `a² + b² t`. -/
theorem combRD_loc_pbasis (P : HeightOneSpectrum ↥(combRD_OE E)) {t : E}
    (ht : P.valuation E t = WithZero.exp (-1)) (g : E) : ∃ a b : E, g = a ^ 2 + b ^ 2 * t := by
  have h2 := combRD_locPlace_two_eq_zero E
  have hw : ∀ f : 𝕃, ∃ a b : E,
      algebraMap 𝕃 E f = a ^ 2 + b ^ 2 * algebraMap 𝕃 E combRD_ww := by
    intro f
    obtain ⟨A, B, rfl⟩ := combRD_locPlace_laurent_decomp f
    exact ⟨algebraMap 𝕃 E A, algebraMap 𝕃 E B, by simp⟩
  obtain ⟨c, d, hcd⟩ := combRD_locPlace_pbasis_of_base E _ hw t
  have hd : d ≠ 0 := by
    rintro rfl
    apply combRD_locPlace_sq_ne (x := P.valuation E c) (y := 1) (Or.inr one_ne_zero)
    rw [one_pow, one_mul, ← ht, hcd, zero_pow two_ne_zero, zero_mul, add_zero, map_pow]
  have hdd : d⁻¹ * d = 1 := inv_mul_cancel₀ hd
  have hwt : algebraMap 𝕃 E combRD_ww = (c * d⁻¹) ^ 2 + d⁻¹ ^ 2 * t := by
    rw [hcd]
    linear_combination (-(c ^ 2 * d⁻¹ ^ 2)) * h2 +
      (-(algebraMap 𝕃 E combRD_ww * (1 + d⁻¹ * d))) * hdd
  apply combRD_locPlace_pbasis_of_base E t _ g
  intro f
  obtain ⟨a, b, hab⟩ := hw f
  refine ⟨a + b * c * d⁻¹, b * d⁻¹, ?_⟩
  rw [hab, hwt]
  linear_combination (-(a * b * c * d⁻¹)) * h2

/-- **No cancellation in the `p`-basis decomposition**:
`v_P(a² + b² t) = max(v_P(a)², v_P(b)² v_P(t))`. -/
theorem combRD_loc_val_pbasis (P : HeightOneSpectrum ↥(combRD_OE E)) {t : E}
    (ht : P.valuation E t = WithZero.exp (-1)) (a b : E) :
    P.valuation E (a ^ 2 + b ^ 2 * t) =
      max (P.valuation E a ^ 2) (P.valuation E b ^ 2 * P.valuation E t) := by
  by_cases hab : a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := hab
    simp
  have hne : P.valuation E a ^ 2 ≠ P.valuation E b ^ 2 * P.valuation E t := by
    rw [ht]
    apply combRD_locPlace_sq_ne
    rcases not_and_or.1 hab with h | h
    · exact Or.inl ((Valuation.ne_zero_iff _).2 h)
    · exact Or.inr ((Valuation.ne_zero_iff _).2 h)
  rw [← map_pow, ← map_pow, ← map_mul] at hne ⊢
  exact Valuation.map_add_of_distinct_val _ hne

set_option linter.unusedSectionVars false in
/-- `w = 1/x` is not a square in `E` (`E/𝔽₂((w))` is separable). -/
theorem combRD_loc_w_not_sq (c : E) : c ^ 2 ≠ algebraMap 𝕃 E combRD_ww := by
  intro hc
  have := modTwo_laurent_charP
  have : ExpChar 𝕃 2 := ExpChar.prime Nat.prime_two
  have hadj := IntermediateField.adjoin_simple_eq_adjoin_pow_expChar_pow_of_isSeparable 𝕃 E
    (Algebra.IsSeparable.isSeparable 𝕃 c) 2 1
  rw [pow_one, hc] at hadj
  have hmem : c ∈ (⊥ : IntermediateField 𝕃 E) := by
    rw [← IntermediateField.adjoin_simple_eq_bot_iff.2 (IntermediateField.algebraMap_mem _ _),
      ← hadj]
    exact IntermediateField.mem_adjoin_simple_self 𝕃 c
  obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.1 hmem
  rw [← map_pow] at hc
  have ha := (algebraMap 𝕃 E).injective hc
  have h0 := combI_laurent_sq_add (A := a) (B := 1) (by
    rw [ha, one_pow, mul_one, combRD_ww]
    exact CharTwo.add_self_eq_zero _)
  exact one_ne_zero h0.2

end

end Ising3D
