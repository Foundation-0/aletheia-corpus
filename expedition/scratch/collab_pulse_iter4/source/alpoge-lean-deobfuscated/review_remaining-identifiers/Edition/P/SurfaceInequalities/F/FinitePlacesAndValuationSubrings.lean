/- Reading edition
Matches the finite places of a number field with its nontrivial valuation subrings.
Membership in a place's subring means |a|ᵥ ≤ 1, ring integers lie in every valuation
subring, and each nontrivial subring comes from a place.
-/

import P.SurfaceInequalities.A.ArithmeticCurveInputPropositions

noncomputable section
namespace ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2
open NumberField

namespace finite_places_valuation_correspondence

set_option linter.unusedSectionVars false

variable {E : Type} [Field E] [NumberField E]

theorem mem_valuation_subring_iff_le_one2 (v : FinitePlace E) (a : E) : a ∈ placeValuationSubring v ↔ v a ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding', NNReal.coe_le_one,
    WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal _)]
  rfl

theorem valuationSubring_ne_top (v : FinitePlace E) : placeValuationSubring v ≠ ⊤ := by
  intro h
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.maximalIdeal.ne_bot
  have h1 : v (algebraMap (𝓞 E) E x) < 1 := by
    rw [← FinitePlace.norm_embedding_eq]
    exact (FinitePlace.norm_lt_one_iff_mem (K := E) (v := v.maximalIdeal) x).mpr hx
  have hNonzero : algebraMap (𝓞 E) E x ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 E) E)).mpr hx0
  have h2 : (algebraMap (𝓞 E) E x)⁻¹ ∈ placeValuationSubring v := by rw [h]; trivial
  rw [mem_valuation_subring_iff_le_one2, map_inv₀, inv_le_one₀ (FinitePlace.pos_iff.mpr hNonzero)] at h2
  exact absurd h1 (not_lt.mpr h2)

theorem integers_mem_valuationSubring (O : ValuationSubring E) (x : 𝓞 E) : (x : E) ∈ O := by
  have hWitness := Valuation.valuationSubring.integers (v := O.valuation)
  have hi : IsIntegral O.valuation.valuationSubring (x : E) :=
    (RingOfIntegers.isIntegral_coe x).tower_top
  exact O.mem_of_valuation_le_one _ (hWitness.mem_of_integral hi)

theorem inv_mem_of_not_mem_maximal_ideal2 (O : ValuationSubring E) (y : O) (hy : y ∉ IsLocalRing.maximalIdeal O) :
    (y : E)⁻¹ ∈ O := by
  have hu : IsUnit y := by simpa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] using hy
  have h1 : O.valuation (y : E) = 1 := (O.valuation_eq_one_iff y).mp hu
  apply O.mem_of_valuation_le_one
  rw [map_inv₀, h1, inv_one]

theorem exists_finite_place_of_ne_top (O : ValuationSubring E) (hO : O ≠ ⊤) : ∃ v : FinitePlace E, placeValuationSubring v = O := by
  let f : 𝓞 E →+* O := (algebraMap (𝓞 E) E).codRestrict O (fun x => integers_mem_valuationSubring O x)
  let P' : Ideal (𝓞 E) := Ideal.comap f (IsLocalRing.maximalIdeal O)
  have hP' : P' ≠ ⊥ := by
    intro hbot
    apply hO
    rw [eq_top_iff]
    intro x _
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 E) x
    have hbNe : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have hfbNotMem : f b ∉ IsLocalRing.maximalIdeal O := by
      intro hm
      have hbMem : b ∈ P' := hm
      rw [hbot] at hbMem
      exact hbNe ((Submodule.mem_bot _).mp hbMem)
    rw [div_eq_mul_inv]
    exact O.mul_mem _ _ (integers_mem_valuationSubring O a) (inv_mem_of_not_mem_maximal_ideal2 O (f b) hfbNotMem)
  let P : IsDedekindDomain.HeightOneSpectrum (𝓞 E) := ⟨P', inferInstance, hP'⟩
  refine ⟨FinitePlace.mk P, ?_⟩
  have hball : placeValuationSubring (FinitePlace.mk P) = (P.valuation E).valuationSubring := by
    simp only [placeValuationSubring, FinitePlace.maximalIdeal_mk]
  rw [hball, ← IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
  refine ValuationSubring.eq_of_le_of_ne_top _ ?_ hO
  intro y hy
  rw [IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring] at hy
  obtain ⟨n, d, hnd⟩ :=
    IsDedekindDomain.HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer P y hy
  have hd : f d ∉ IsLocalRing.maximalIdeal O := d.2
  have hdNe : (d : 𝓞 E) ≠ 0 := fun h => d.2 (h ▸ P.asIdeal.zero_mem)
  have hNonzero : algebraMap (𝓞 E) E d ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 E) E)).mpr hdNe
  have hy' : y = algebraMap (𝓞 E) E n * (algebraMap (𝓞 E) E d)⁻¹ := by
    rw [← hnd, mul_inv_cancel_right₀ hNonzero]
  rw [hy']
  exact O.mul_mem _ _ (integers_mem_valuationSubring O n) (inv_mem_of_not_mem_maximal_ideal2 O (f d) hd)

end finite_places_valuation_correspondence

theorem finite_places_valuation_correspondence : FinitePlaceValuationsInput := fun _ _ _ =>
  ⟨finite_places_valuation_correspondence.mem_valuation_subring_iff_le_one2, fun O => ⟨finite_places_valuation_correspondence.exists_finite_place_of_ne_top O, fun ⟨v, hWitness⟩ => hWitness ▸ finite_places_valuation_correspondence.valuationSubring_ne_top v⟩⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2
