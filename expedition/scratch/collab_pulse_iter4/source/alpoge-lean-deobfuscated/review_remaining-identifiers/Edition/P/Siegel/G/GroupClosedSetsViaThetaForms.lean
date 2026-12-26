/- Reading edition
Shows that a set is closed for the forms attached to a subgroup containing the level M
principal subgroup exactly when it is closed for level M theta forms and invariant under
that subgroup.
-/

import Mathlib
import P.Siegel.Z.ZilberPinkFromThetaAndCountingInputs
import P.Siegel.M.ModularFormPowersAsThetaForms
set_option autoImplicit false

open Matrix Complex MvPolynomial

namespace Siegel2
variable {g : ℕ}

private lemma arithmeticAction_mem_siegel (hL : GramDeterminantBounds) (γ : SubFamily g) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) :
    act2 γ.1 τ ∈ siegelProof g := by
  obtain ⟨h1, h2, -, h4⟩ := hL g
  rw [h1]
  exact ((h4 _ (h2 γ).1).2 τ hτ).1

private lemma arithmeticAction_one9 (hL : GramDeterminantBounds) (τ : CoordinateFamily g) : act2 (1 : SubFamily g).1 τ = τ := by
  obtain ⟨h1, -, h3, -⟩ := hL g
  rw [h1]
  have h : intToRat (1 : SubFamily g).1 = 1 := by simp [intToRat]
  rw [h]
  exact (h3 τ).1

private lemma arithmeticAction_mul3 (hL : GramDeterminantBounds) (a b : SubFamily g) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) :
    act2 (a * b).1 τ = act2 a.1 (act2 b.1 τ) := by
  obtain ⟨h1, h2, -, h4⟩ := hL g
  rw [h1, h1, h1]
  have hm : intToRat (a * b).1 = intToRat a.1 * intToRat b.1 := Matrix.map_mul (f := Int.castRingHom ℚ)
  rw [hm]
  exact ((h4 _ (h2 b).1).2 τ hτ).2.2 _ (h2 a).1

private lemma closed_of_common_zeros {ι : Type*} {𝓕 : Set (CoordinateFamily g → ℂ)} (T : Set ι)
    (Z : ι → Set (CoordinateFamily g)) (h : ∀ i ∈ T, Closed2 𝓕 (Z i)) :
    Closed2 𝓕 {τ ∈ siegelProof g | ∀ i ∈ T, τ ∈ Z i} := by
  choose S hS hDataZ using h
  refine ⟨⋃ i, ⋃ hi : i ∈ T, S i hi, ?_, ?_⟩
  · simp only [Set.iUnion_subset_iff]
    exact hS
  · ext τ
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨hτ, hTauProperty⟩
      refine ⟨hτ, ?_⟩
      rintro f ⟨i, hi, hf⟩
      have h' := hTauProperty i hi
      rw [hDataZ i hi] at h'
      exact h'.2 f hf
    · rintro ⟨hτ, hf⟩
      refine ⟨hτ, fun i hi => ?_⟩
      rw [hDataZ i hi]
      exact ⟨hτ, fun f hf' => hf f ⟨i, hi, hf'⟩⟩

private lemma exists_finset_range_rep {α β : Type*} [Nonempty α] (f : α → β)
    (h : (Set.range f).Finite) : ∃ s : Finset α, ∀ a, ∃ b ∈ s, f b = f a := by
  classical
  exact ⟨h.toFinset.image (Function.invFun f),
    fun a => ⟨Function.invFun f (f a), by simp, Function.invFun_eq ⟨a, rfl⟩⟩⟩

end Siegel2

theorem Siegel2.AnalyticInputs2.closed_iff_level_closed_invariant : Siegel2.GramDeterminantBounds → Siegel2.SecondAuxIndex → Siegel2.F.ProductExpansionNormBounds → Siegel2.ReductionTheoryFacts → Siegel2.ThetaBoundAboveImaginaryFloor → Siegel2.BoundedThetaFormZeroLocusClosed → Siegel2.integralFractionGeneratorBounds → ∀ g M 𝒯, GradingRep g M 𝒯 →
    ∀ Γ : Subgroup (SubFamily g), diagonal_equalizer_stable g M ≤ Γ → ∀ W, Closed2 (forms2 Γ) W ↔ Closed2 (thetaForms M) W ∧ orbitSet Γ W = W := by
  intro hL2 hA2 hThree hSeventhPowerBound hTH hSheafEq hFracGen g M 𝒯 hYSpec Γ hΓ W
  obtain ⟨e, he, hESpec, hfb⟩ := exists_power_bounded_theta_form hL2 hSeventhPowerBound hA2 hTH g M 𝒯 hYSpec
  obtain ⟨hstab, -, hfin, -, -, -, -, hAuxProperty⟩ := hA2 g M 𝒯 hYSpec
  constructor
  · rintro ⟨T, hT, rfl⟩
    refine ⟨?_, ?_⟩
    · have hZeroSetEq : {τ ∈ Siegel2.siegelProof g | ∀ f ∈ T, f τ = 0} =
          {τ ∈ Siegel2.siegelProof g | ∀ f ∈ T, τ ∈ {τ ∈ Siegel2.siegelProof g | f τ ^ e = 0}} := by
        ext τ
        simp only [Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hτ, h⟩
          exact ⟨hτ, fun f hf => ⟨hτ, by rw [h f hf]; exact zero_pow he.ne'⟩⟩
        · rintro ⟨hτ, h⟩
          exact ⟨hτ, fun f hf => (pow_eq_zero_iff he.ne').mp (h f hf).2⟩
      rw [hZeroSetEq]
      refine Siegel2.closed_of_common_zeros T _ fun f hf => ?_
      obtain ⟨k, hk⟩ := hT hf
      exact hSheafEq g M 𝒯 hYSpec (2 * e * k) (fun τ => f τ ^ e) (hESpec Γ k f hΓ hk)
    · ext τ
      constructor
      · rintro ⟨γ, hγ, τ', ⟨hτ', h0⟩, rfl⟩
        refine ⟨Siegel2.arithmeticAction_mem_siegel hL2 γ hτ', fun f hf => ?_⟩
        obtain ⟨k, hk⟩ := hT hf
        rw [hk.inv γ hγ τ' hτ', h0 f hf, mul_zero]
      · intro hτ
        exact ⟨1, Γ.one_mem, τ, hτ, (Siegel2.arithmeticAction_one9 hL2 τ).symm⟩
  · rintro ⟨hW, hWProperty⟩
    have hWs : W ⊆ Siegel2.siegelProof g := by
      obtain ⟨T, -, rfl⟩ := hW
      exact fun τ hτ => hτ.1
    have := hfin
    obtain ⟨s, hs⟩ := Siegel2.exists_finset_range_rep
      (fun γ : Γ => (QuotientGroup.mk ((γ : Siegel2.SubFamily g)⁻¹) : Siegel2.SubFamily g ⧸ Siegel2.diagonal_equalizer_stable g M)) (Set.toFinite _)
    refine ⟨{f ∈ Siegel2.forms2 Γ | ∀ τ ∈ W, f τ = 0}, fun f hf => hf.1, ?_⟩
    ext τ₀
    refine ⟨fun h => ⟨hWs h, fun f hf => hf.2 τ₀ h⟩, ?_⟩
    rintro ⟨hTauMem, hVanish⟩
    by_contra hFalse
    obtain ⟨-, -, hav⟩ := (hThree (Siegel2.CoordinateFamily g) (Siegel2.LayeredIndex g M) (Siegel2.siegelProof g) (Siegel2.thetaConstantAtLevel M)).1 W hW
    obtain ⟨f, ⟨k, P, hP, -, rfl⟩, hFZeroOnW, hfE⟩ :=
      hav (s.image fun γ : Γ => Siegel2.act2 (γ : Siegel2.SubFamily g).1 τ₀) (by
        intro τ hτ
        obtain ⟨γ, -, rfl⟩ := Finset.mem_image.mp hτ
        refine ⟨Siegel2.arithmeticAction_mem_siegel hL2 _ hTauMem, fun hZero => hFalse ?_⟩
        rw [← hWProperty]
        exact ⟨(γ : Siegel2.SubFamily g)⁻¹, Γ.inv_mem γ.2, _, hZero, by
          rw [← Siegel2.arithmeticAction_mul3 hL2 _ _ hTauMem, inv_mul_cancel, Siegel2.arithmeticAction_one9 hL2]⟩)
    obtain ⟨F, hF, hFZeroIff⟩ := hFracGen g Γ (Siegel2.diagonal_equalizer_stable g M) (e * k) _ hfin (hfb k P hP)
    have hFVanishingOnW : ∀ τ ∈ W, F τ = 0 := fun τ hτ => (hFZeroIff τ (hWs hτ)).mpr ⟨1, Γ.one_mem, by
      rw [Siegel2.arithmeticAction_one9 hL2]
      exact (pow_eq_zero_iff (by omega)).mpr (hFZeroOnW τ hτ)⟩
    obtain ⟨γ, hγ, h0⟩ := (hFZeroIff τ₀ hTauMem).mp (hVanish F ⟨hF, hFVanishingOnW⟩)
    have hBaseZero := (pow_eq_zero_iff (by omega)).mp h0
    obtain ⟨γ', hGammaPrimeMem, hq⟩ := hs ⟨γ, hγ⟩
    have ht : γ * (γ' : Siegel2.SubFamily g)⁻¹ ∈ Siegel2.diagonal_equalizer_stable g M := by
      have h' := QuotientGroup.eq.mp hq
      simpa using (Siegel2.diagonal_equalizer_stable g M).inv_mem h'
    have hx := Siegel2.arithmeticAction_mem_siegel hL2 γ' hTauMem
    have hActionFactor : Siegel2.act2 γ.1 τ₀ = Siegel2.act2 (γ * (γ' : Siegel2.SubFamily g)⁻¹).1 (Siegel2.act2 (γ' : Siegel2.SubFamily g).1 τ₀) := by
      rw [← Siegel2.arithmeticAction_mul3 hL2 _ _ hTauMem, inv_mul_cancel_right]
    obtain ⟨c, hc0, hc⟩ := (hstab _).mp ht _ hx
    have hinv := (hAuxProperty k P hP).inv _ hx _ (Siegel2.arithmeticAction_mem_siegel hL2 _ hx) c hc
    have hFAtRepresentative := hfE _ (Finset.mem_image_of_mem _ hGammaPrimeMem)
    beta_reduce at hinv hFAtRepresentative
    rw [hActionFactor, hinv] at hBaseZero
    exact hFAtRepresentative ((mul_eq_zero.mp hBaseZero).resolve_left (pow_ne_zero k hc0))
