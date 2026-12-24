/- Reading edition
Assembles group-action lemmas, saturation identities and finiteness of translates with
many structural inputs to transfer finiteness statements from theta-closed saturated sets
to sets cut out by modular forms.
-/

import Mathlib
import P.Siegel.Z.ZilberPinkFromThetaAndCountingInputs
import P.Siegel.R.ReductionAndMetricComparisonStatements
set_option autoImplicit false

open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace Siegel2.AnalyticInputs2

variable {g : ℕ}

private theorem castRat_mul (A B : MatrixFamily g ℤ) : intToRat (A * B) = intToRat A * intToRat B := by
  simpa [intToRat] using Matrix.map_mul (L := A) (M := B) (f := Int.castRingHom ℚ)

private theorem action_one5 (hL2 : GramDeterminantBounds) (τ : CoordinateFamily g) : act2 (1 : SubFamily g).1 τ = τ := by
  rw [(hL2 g).1, show intToRat ((1 : SubFamily g) : MatrixFamily g ℤ) = 1 by simp [intToRat]]
  exact ((hL2 g).2.2.1 τ).1

private theorem action_mem (hL2 : GramDeterminantBounds) (γ : SubFamily g) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) :
    act2 γ.1 τ ∈ siegelProof g := by
  obtain ⟨hq, hDeg16, -, hα⟩ := hL2 g
  rw [hq]
  exact ((hα _ (hDeg16 γ).1).2 τ hτ).1

private theorem action_mul8 (hL2 : GramDeterminantBounds) (δ γ : SubFamily g) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) :
    act2 (δ * γ).1 τ = act2 δ.1 (act2 γ.1 τ) := by
  obtain ⟨hq, hDeg16, -, hα⟩ := hL2 g
  simp only [hq]
  rw [show (δ * γ).1 = δ.1 * γ.1 from rfl, castRat_mul]
  exact ((hα _ (hDeg16 γ).1).2 τ hτ).2.2 _ (hDeg16 δ).1

private theorem action_neg4 (hL2 : GramDeterminantBounds) (γ : SubFamily g) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) :
    act2 (-γ.1) τ = act2 γ.1 τ := by
  obtain ⟨hq, hDeg16, h1, hα⟩ := hL2 g
  have hm : (-1 : MatrixFamily g ℚ) ∈ symplecticGroup (Fin g) ℚ :=
    SymplecticGroup.neg_mem (one_mem _)
  have e : intToRat (-γ.1) = -1 * intToRat γ.1 := by
    rw [neg_one_mul]
    exact Matrix.map_neg _ Int.cast_neg _
  rw [hq, hq, e, ((hα _ (hDeg16 γ).1).2 τ hτ).2.2 _ hm]
  exact (h1 _).2

private theorem saturation_saturation_sub2 (hL2 : GramDeterminantBounds) {M : ℕ} {𝒯 : Finset (Finset (LayeredIndex g M))} (hl : GradingRep g M 𝒯)
    {Γ : Subgroup (SubFamily g)} (hΓ : Over Γ M) {D : Set (CoordinateFamily g)} (hD : D ⊆ siegelProof g) :
    orbitSet Γ (orbitSet (diagonal_equalizer_stable g M) D) = orbitSet Γ D := by
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := hl
  have h2 : (M : ℤ) ∣ ((2 * M : ℕ) : ℤ) := ⟨2, by push_cast; ring⟩
  ext τ
  constructor
  · rintro ⟨γ, hγ, τ₁, ⟨s, hs, τ', hτ', rfl⟩, rfl⟩
    rcases hB.hLiftCongr s hs with h | h
    · refine ⟨γ * s, Γ.mul_mem hγ (hΓ s fun i j => h2.trans (h i j)), τ', hτ', ?_⟩
      exact (action_mul8 hL2 γ s (hD hτ')).symm
    · let t : SubFamily g := ⟨-s.1, SymplecticGroup.neg_mem s.2⟩
      have ht : t ∈ Γ := hΓ t fun i j => by
        have e : (t.1 - 1) i j = -((s.1 - -1) i j) := by
          show (-s.1 - 1) i j = -((s.1 - -1) i j)
          simp only [Matrix.sub_apply, Matrix.neg_apply]
          ring
        rw [e]
        exact dvd_neg.2 (h2.trans (h i j))
      refine ⟨γ * t, Γ.mul_mem hγ ht, τ', hτ', ?_⟩
      rw [action_mul8 hL2 γ t (hD hτ')]
      exact congrArg (act2 γ.1) (action_neg4 hL2 s (hD hτ')).symm
  · rintro ⟨γ, hγ, τ', hτ', rfl⟩
    exact ⟨γ, hγ, τ', ⟨1, (diagonal_equalizer_stable g M).one_mem, τ', hτ', (action_one5 hL2 τ').symm⟩, rfl⟩

private theorem finite_orbit_images (hL2 : GramDeterminantBounds) {M : ℕ} (hst : (diagonal_equalizer_stable g M).FiniteIndex)
    (hinv : ∀ W, Closed2 (thetaForms M) W → orbitSet (diagonal_equalizer_stable g M) W = W) (Γ : Subgroup (SubFamily g))
    {W : Set (CoordinateFamily g)} (hW : Closed2 (thetaForms M) W) :
    {Y | ∃ γ ∈ Γ, Y = (fun τ => act2 γ.1 τ) '' W}.Finite := by
  have hWs : W ⊆ siegelProof g := by
    obtain ⟨T, -, rfl⟩ := hW
    exact fun τ h => h.1
  have sub : ∀ s ∈ diagonal_equalizer_stable g M, (fun τ => act2 s.1 τ) '' W ⊆ W := by
    rintro s hs _ ⟨τ, hτ, rfl⟩
    rw [← hinv W hW]
    exact ⟨s, hs, τ, hτ, rfl⟩
  have eq : ∀ s ∈ diagonal_equalizer_stable g M, (fun τ => act2 s.1 τ) '' W = W := by
    intro s hs
    refine subset_antisymm (sub s hs) fun τ hτ =>
      ⟨act2 (s⁻¹).1 τ, sub _ (inv_mem hs) ⟨τ, hτ, rfl⟩, ?_⟩
    show act2 s.1 (act2 (s⁻¹).1 τ) = τ
    rw [← action_mul8 hL2 s s⁻¹ (hWs hτ), mul_inv_cancel, action_one5 hL2]
  have := hst
  refine (Set.finite_range fun q : SubFamily g ⧸ diagonal_equalizer_stable g M => (fun τ => act2 q.out.1 τ) '' W).subset ?_
  rintro _ ⟨γ, -, rfl⟩
  obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul (diagonal_equalizer_stable g M) γ
  refine ⟨(γ : SubFamily g ⧸ diagonal_equalizer_stable g M), ?_⟩
  simp only [hs]
  conv_rhs => rw [← eq s s.2]
  rw [Set.image_image]
  exact Set.image_congr fun τ hτ => action_mul8 hL2 γ s (hWs hτ)

private theorem heightLeftTail_iff_exists_saturation2 (hL2 : GramDeterminantBounds) {M : ℕ} {𝒯 : Finset (Finset (LayeredIndex g M))}
    (hl : GradingRep g M 𝒯) {Γ : Subgroup (SubFamily g)} (hΓ : Over Γ M) (S' : Set (CoordinateFamily g)) :
    IsSpecialSet Γ S' ↔ ∃ S, IsSpecialSet (diagonal_equalizer_stable g M) S ∧ S' = F.hom_isSaturated (fun (γ : SubFamily g) τ => act2 γ.1 τ) Γ S := by
  have hdom : ∀ 𝔥 : Lie g, domain2 𝔥 ⊆ siegelProof g := fun _ _ h => h.1
  constructor
  · rintro ⟨𝔥, hNonzero, rfl⟩
    exact ⟨orbitSet (diagonal_equalizer_stable g M) (domain2 𝔥), ⟨𝔥, hNonzero, rfl⟩, (saturation_saturation_sub2 hL2 hl hΓ (hdom 𝔥)).symm⟩
  · rintro ⟨_, ⟨𝔥, hNonzero, rfl⟩, rfl⟩
    exact ⟨𝔥, hNonzero, saturation_saturation_sub2 hL2 hl hΓ (hdom 𝔥)⟩

end Siegel2.AnalyticInputs2

theorem Siegel2.AnalyticInputs2.finiteness_transfer_to_modular_forms : Siegel2.coefficientNorm2 → Siegel2.GramDeterminantBounds → Siegel2.BlockLieProducts → Siegel2.SecondAuxIndex → Siegel2.DefiningMatrixHeightBound → Siegel2.LieDomainAlgebraicityAndIrreducibility → Siegel2.F.ModelDimensionFormula → Siegel2.F.hNPos4 → Siegel2.F.ApproximateQuadraticFormPrinciple → Siegel2.F.QuotientByGroupTransfer → Siegel2.LevelThreeSpecialSetDescription → Siegel2.ModularClosedIffThetaClosedSaturated → Siegel2.FinitenessTransferToModularForms := by
  intro hLBound hL2 hLBoundAux hA2 hDefHeight hModular hCastEq hN1 hN2 hQ hHeightSplitAux hSiegel g M 𝒯 hl Γ hΓ hS0 hOSpec
  obtain ⟨-, -, hfin, -, hAdmissible, hinv, -, -⟩ := hA2 g M 𝒯 hl
  have hFamilyProp : F.NoetherianClosedSystem (siegelProof g) (thetaForms M : Set (CoordinateFamily g → ℂ)) :=
    (hCastEq _ _ _ _ _ (hDefHeight g M 𝒯 hl)).1
  obtain ⟨hChoice3, hsub, hQProp, hQBound, hTransfer17⟩ :=
    hQ (CoordinateFamily g) (SubFamily g) (fun γ τ => act2 γ.1 τ) Γ (siegelProof g) (thetaForms M) (forms2 Γ)
      (IsSpecialSet (diagonal_equalizer_stable g M)) (IsSpecialSet Γ) hFamilyProp
      (fun τ hτ => ⟨action_one5 hL2 τ, fun γ _ => ⟨action_mem hL2 γ hτ, fun δ _ => action_mul8 hL2 δ γ hτ⟩⟩)
      (fun W hW => ⟨finite_orbit_images hL2 hfin hinv Γ hW, fun γ _ => hAdmissible γ W hW⟩)
      (fun W => hSiegel g M 𝒯 hl Γ hΓ W)
      (fun S hS γ _ => (hHeightSplitAux g M 𝒯 hl).2.1 S hS γ)
      (heightLeftTail_iff_exists_saturation2 hL2 hl hΓ) hS0
  have hThetaAux11 := (hModular g M 𝒯 hl).1
  refine ⟨⟨?_, hQBound.1, ?_, hQBound.2⟩, hTransfer17 hOSpec,
    hN2 (CoordinateFamily g) (siegelProof g) (forms2 Γ) (IsSpecialSet Γ) hChoice3 hQBound (hTransfer17 hOSpec)⟩
  · intro τ hτ
    obtain ⟨hAdmissible53, hws, -⟩ := (hLBoundAux g τ).2.2.2 hτ
    have h := hsub _ (hThetaAux11 ⊥ τ hAdmissible53).1
    rw [hws] at h
    have e : {τ' | ∃ γ ∈ Γ, τ' = act2 γ.1 τ} = orbitSet Γ (orbitSet (diagonal_equalizer_stable g M) {τ}) := by
      rw [saturation_saturation_sub2 hL2 hl hΓ (Set.singleton_subset_iff.2 hτ)]
      ext x
      simp [orbitSet]
    rw [e]
    exact h
  · obtain ⟨τ₀, hTauZero⟩ := (hLBound g).2.2.2
    obtain ⟨-, -, 𝔰, hadm, hdom, hSchemeSpec⟩ := (hLBoundAux g τ₀).2.2.2 hTauZero
    obtain ⟨hAdmissible53, hAdmissible15, -⟩ := (hLBoundAux g τ₀).2.1 𝔰 hadm
    obtain ⟨hRankWitness, hdim⟩ := hThetaAux11 𝔰 τ₀ hAdmissible53
    have hRelfinrankEq : orbitSet (diagonal_equalizer_stable g M) (lieLocus 𝔰 τ₀) = siegelProof g := by
      rw [← hAdmissible15, hdom]
      ext τ
      constructor
      · rintro ⟨γ, -, τ', hτ', rfl⟩
        exact action_mem hL2 γ hτ'
      · intro hτ
        exact ⟨1, (diagonal_equalizer_stable g M).one_mem, τ, hτ, (action_one5 hL2 τ).symm⟩
    rw [hRelfinrankEq] at hRankWitness hdim
    have hDimFormula : F.dim (siegelProof g) (thetaForms M) (siegelProof g) = g * (g + 1) / 2 := hdim.trans hSchemeSpec
    have hg := ((hN1 _ _ _ hFamilyProp).2.2.2.2 _ hRankWitness).1
    rw [hDimFormula] at hg
    show IsGreatest (F.chains2 (siegelProof g) (forms2 Γ) (siegelProof g)) _
    rw [hQProp]
    exact hg
