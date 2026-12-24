/- Reading edition
Proves that saturations are stable under group elements, normal conjugation and coset
representatives, and that theta polynomial evaluations are continuous. These facts combine
with many inputs to establish the specification of theta special sets.
-/

import Mathlib
import P.Siegel.Z.ZilberPinkFromThetaAndCountingInputs
import P.Siegel.R.ReductionAndMetricComparisonStatements
set_option autoImplicit false

noncomputable section
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace Siegel2.AnalyticInputs2
variable {g : ℕ}

private theorem action_mem4 (hL2 : GramDeterminantBounds) (γ : SubFamily g) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) :
    act2 γ.1 τ ∈ siegelProof g := by
  obtain ⟨h1, h2, -, h4⟩ := hL2 g
  rw [h1]
  exact ((h4 _ (h2 γ).1).2 τ hτ).1

private theorem action_mul10 (hL2 : GramDeterminantBounds) (a b : SubFamily g) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) :
    act2 (a * b).1 τ = act2 a.1 (act2 b.1 τ) := by
  obtain ⟨h1, h2, -, h4⟩ := hL2 g
  have hq : intToRat (a * b).1 = intToRat a.1 * intToRat b.1 := by
    show (a.1 * b.1).map (Int.castRingHom ℚ) = a.1.map (Int.castRingHom ℚ) * b.1.map (Int.castRingHom ℚ)
    exact Matrix.map_mul
  rw [h1, h1, h1, hq, ((h4 _ (h2 b).1).2 τ hτ).2.2 _ (h2 a).1]

private theorem action_one6 (hL2 : GramDeterminantBounds) (τ : CoordinateFamily g) : act2 (1 : SubFamily g).1 τ = τ := by
  obtain ⟨h1, -, h3, -⟩ := hL2 g
  have hq : intToRat (1 : SubFamily g).1 = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [h1, hq, (h3 τ).1]

private theorem act_image_saturation_eq (hL2 : GramDeterminantBounds) {Γ : Subgroup (SubFamily g)} {δ : SubFamily g} (hδ : δ ∈ Γ)
    {D : Set (CoordinateFamily g)} (hD : D ⊆ siegelProof g) : act2 δ.1 '' orbitSet Γ D = orbitSet Γ D := by
  ext x
  constructor
  · rintro ⟨_, ⟨η, hη, y, hy, rfl⟩, rfl⟩
    exact ⟨δ * η, Γ.mul_mem hδ hη, y, hy, (action_mul10 hL2 δ η (hD hy)).symm⟩
  · rintro ⟨η, hη, y, hy, rfl⟩
    refine ⟨act2 (δ⁻¹ * η).1 y, ⟨δ⁻¹ * η, Γ.mul_mem (Γ.inv_mem hδ) hη, y, hy, rfl⟩, ?_⟩
    rw [← action_mul10 hL2 _ _ (hD hy), mul_inv_cancel_left]

private theorem saturation_conj_normal (hL2 : GramDeterminantBounds) {Γ : Subgroup (SubFamily g)} (hΓ : Γ.Normal) (γ : SubFamily g)
    {D : Set (CoordinateFamily g)} (hD : D ⊆ siegelProof g) : orbitSet Γ D = act2 γ⁻¹.1 '' orbitSet Γ (act2 γ.1 '' D) := by
  ext x
  constructor
  · rintro ⟨η, hη, y, hy, rfl⟩
    refine ⟨act2 (γ * η * γ⁻¹).1 (act2 γ.1 y),
      ⟨γ * η * γ⁻¹, hΓ.conj_mem η hη γ, act2 γ.1 y, ⟨y, hy, rfl⟩, rfl⟩, ?_⟩
    rw [← action_mul10 hL2 _ _ (hD hy), ← action_mul10 hL2 _ _ (hD hy)]
    congr 2
    group
  · rintro ⟨_, ⟨η, hη, _, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
    refine ⟨γ⁻¹ * η * γ, by simpa using hΓ.conj_mem η hη γ⁻¹, y, hy, ?_⟩
    rw [← action_mul10 hL2 _ _ (hD hy), ← action_mul10 hL2 _ _ (hD hy), mul_assoc]

private theorem act_image_saturation_coset_eq (hL2 : GramDeterminantBounds) {Γ : Subgroup (SubFamily g)} {ρ ρ' : SubFamily g}
    (h : (QuotientGroup.mk ρ : SubFamily g ⧸ Γ) = QuotientGroup.mk ρ') {D : Set (CoordinateFamily g)} (hD : D ⊆ siegelProof g) :
    act2 ρ.1 '' orbitSet Γ D = act2 ρ'.1 '' orbitSet Γ D := by
  have hδ : ρ⁻¹ * ρ' ∈ Γ := QuotientGroup.eq.1 h
  have hO : orbitSet Γ D ⊆ siegelProof g := by
    rintro _ ⟨η, -, y, hy, rfl⟩
    exact action_mem4 hL2 η (hD hy)
  calc act2 ρ.1 '' orbitSet Γ D = act2 ρ.1 '' (act2 (ρ⁻¹ * ρ').1 '' orbitSet Γ D) := by
        rw [act_image_saturation_eq hL2 hδ hD]
    _ = act2 (ρ * (ρ⁻¹ * ρ')).1 '' orbitSet Γ D := by
        rw [Set.image_image]
        exact Set.image_congr fun x hx => (action_mul10 hL2 _ _ (hO hx)).symm
    _ = act2 ρ'.1 '' orbitSet Γ D := by rw [mul_inv_cancel_left]

private theorem continuousOn_theta_poly_eval {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (LayeredIndex g M))}
    (hB : Base g M c 𝒯) (P : MvPolynomial (LayeredIndex g M) ℂ) :
    ContinuousOn (fun τ : CoordinateFamily g => eval (thetaConstantAtLevel M τ) P) (siegelProof g) := by
  have h : ContinuousOn (fun τ : CoordinateFamily g => thetaConstantAtLevel M τ) (siegelProof g) :=
    continuousOn_pi.2 fun i => (hB.holomorphic i).continuousOn
  exact (MvPolynomial.continuous_eval P).comp_continuousOn h

end Siegel2.AnalyticInputs2

open Siegel2 Siegel2.AnalyticInputs2

theorem Siegel2.AnalyticInputs2.theta_special_set_specification : Siegel2.coefficientNorm2 → Siegel2.GramDeterminantBounds → Siegel2.SubvarietyBasicProperties → Siegel2.BlockLieProducts → Siegel2.LieDomainTransportByIsomorphism → Siegel2.SpecialPointCountabilityAndDensity → Siegel2.FiniteCompatibleSubspacesAtLevel → Siegel2.SecondAuxIndex → Siegel2.LieDomainAlgebraicityAndIrreducibility → Siegel2.F.ProductExpansionNormBounds → Siegel2.GaloisTransportOfLieDomains → Siegel2.ThetaGaloisTransportAndAlgebraicity → Siegel2.LevelThreeSpecialSetDescription → Siegel2.ThetaSpecialSetSpecification := by
  intro hLBoundAux hL2 _ hLBound hTwelveLe hDominated hBoundG2 hA2 hModular hThree hScaleBound20 hTBound hHeightSplit g M 𝒯 hl hGalois
  obtain ⟨hM, -, c, c', -, hc', hcc, -, hCBound, -, hB⟩ := id hl
  obtain ⟨hstab, hnormal, hNormalAux, hPowNeZero, -, hStabAux, -, -⟩ := hA2 g M 𝒯 hl
  obtain ⟨h1, h2, -, h4⟩ := hL2 g
  have hSubset10 : ∀ 𝔥 : Lie g, domain2 𝔥 ⊆ siegelProof g := fun _ _ hx => hx.1
  have hSubmodule : ∀ 𝔥 : Lie g, F.idealDefinedOver (thetaConstantAtLevel M) F.AlgNumbers (orbitSet (diagonal_equalizer_stable g M) (domain2 𝔥)) := by
    intro 𝔥
    refine (hThree (CoordinateFamily g) (LayeredIndex g M) (siegelProof g) (thetaConstantAtLevel M)).2 F.AlgNumbers _ {x ∈ orbitSet (diagonal_equalizer_stable g M) (domain2 𝔥) | IsSpecialPoint x}
      (fun x hx => hx.1) (fun x hx => ⟨hPowNeZero x hx.2.1, fun c₀ c => (hTBound g M hM hGalois).2 x hx.2 c₀ c⟩) ?_
    rintro f ⟨k, P, -, -, rfl⟩ hf _ ⟨γ, hγ, τ', hτ', rfl⟩
    obtain ⟨hTauSpec8, hTauMem17, hdom⟩ := (hLBound g τ').1 𝔥 hτ'
    have hDom := hDominated g hTauSpec8 τ' hTauMem17
    rw [hdom] at hDom
    have hact : act2 γ.1 = rationalSymplecticAction (intToRat γ.1) := funext (h1 γ.1)
    have hcont : ContinuousOn (fun x => eval (thetaConstantAtLevel M (act2 γ.1 x)) P) (siegelProof g) := by
      rw [hact]
      exact (Siegel2.AnalyticInputs2.continuousOn_theta_poly_eval hB P).comp ((h4 _ (h2 γ).1).1)
        fun x hx => ((h4 _ (h2 γ).1).2 x hx).1
    have hSubset : {x ∈ domain2 𝔥 | IsSpecialPoint x} ⊆ siegelProof g := fun x hx => hx.1.1
    have hmem := ContinuousWithinAt.mem_closure_image ((hcont τ' (hSubset10 𝔥 hτ')).mono hSubset) hDom
    have hsub : (fun x => eval (thetaConstantAtLevel M (act2 γ.1 x)) P) '' {x ∈ domain2 𝔥 | IsSpecialPoint x} ⊆ {0} := by
      rintro _ ⟨x, ⟨hx, hNotMem15⟩, rfl⟩
      refine hf (act2 γ.1 x) ⟨⟨γ, hγ, x, hx, rfl⟩, ?_⟩
      rw [hact]
      exact ((hTwelveLe g _ (h2 γ).1).2.1 x hx.1).2.2 hNotMem15
    have h0 := closure_mono hsub hmem
    rw [closure_singleton] at h0
    exact h0
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  ·
    obtain ⟨τ₀, hTauZeroMem⟩ := ((hLBoundAux g).2.2.2 : (siegelProof g).Nonempty)
    obtain ⟨𝔰, -, hdom, -⟩ := ((hLBound g τ₀).2.2.2 hTauZeroMem).2.2
    refine ⟨𝔰, hdom ▸ ⟨τ₀, hTauZeroMem⟩, ?_⟩
    rw [hdom]
    exact (hStabAux _ ⟨∅, Set.empty_subset _, by ext τ; simp⟩).symm
  · rintro _ ⟨𝔥, ⟨τ₀, hTauZeroMem⟩, rfl⟩
    refine ⟨?_, hSubmodule 𝔥⟩
    obtain ⟨hPrime7, hTauMem17, hdom⟩ := (hLBound g τ₀).1 𝔥 hTauZeroMem
    obtain ⟨hTauZero, hws, -⟩ := (hLBound g τ₀).2.1 hPrime7 hTauMem17
    have h := ((hModular g M 𝒯 hl).1 hPrime7 τ₀ hTauZero).1
    rw [← hws, hdom] at h
    exact h
  · exact fun p hp => ((hHeightSplit g M 𝒯 hl).2.2 p hp).1
  · intro σ hσ p hp
    obtain ⟨p', u, hPMem, hconj⟩ := (hTBound g M hM hGalois).1 σ hσ p hp
    refine ⟨p', hconj, ?_⟩
    show dim (thetaForms M) (pointSpecialClosure M p') = dim (thetaForms M) (pointSpecialClosure M p)
    rw [((hHeightSplit g M 𝒯 hl).2.2 p' hPMem.tgt).2.1, ((hHeightSplit g M 𝒯 hl).2.2 p hp).2.1]
    exact (hScaleBound20 g σ p p' u hPMem).1
  · intro N
    have hc : 0 < c := lt_of_lt_of_le hc' hcc
    have := hNormalAux
    let T : Lie g → SubFamily g ⧸ diagonal_equalizer_stable g M → Set (Set (CoordinateFamily g)) := fun 𝔩 q =>
      {S | ∃ ρ : SubFamily g, (QuotientGroup.mk ρ : SubFamily g ⧸ diagonal_equalizer_stable g M) = q ∧ S = act2 ρ.1 '' orbitSet (diagonal_equalizer_stable g M) (domain2 𝔩)}
    have hT : ∀ 𝔩 q, (T 𝔩 q).Finite := by
      refine fun 𝔩 q => Set.Subsingleton.finite ?_
      rintro _ ⟨ρ, hρ, rfl⟩ _ ⟨ρ', hRhoEq, rfl⟩
      exact Siegel2.AnalyticInputs2.act_image_saturation_coset_eq hL2 (hρ.trans hRhoEq.symm) (hSubset10 𝔩)
    refine ((hBoundG2 g c N hc).biUnion fun 𝔩 _ => Set.finite_iUnion fun q => hT 𝔩 q).subset ?_
    rintro _ ⟨-, 𝔥, τ, hTauMem17, hTauEq, rfl⟩
    obtain ⟨γ, hγ⟩ := hCBound τ hTauMem17.1
    have hα := (h2 γ).1
    obtain ⟨hPrime7, hHMem⟩ := (hTwelveLe g _ hα).1 𝔥
    obtain ⟨-, hTauSpec, hτ⟩ := (hTwelveLe g _ hα).2.2 𝔥 hPrime7 hHMem
    obtain ⟨-, -, hPrimeAux5, hPrime, -⟩ := hτ τ hTauMem17.1
    have hPrimeAux5 := hPrimeAux5 hTauMem17
    obtain ⟨hDomAux, hRest, -⟩ := (hLBound g _).2.1 hPrime7 hPrimeAux5
    have hws := ((hLBound g τ).2.1 𝔥 hTauMem17).2.1
    have hact : act2 γ.1 = rationalSymplecticAction (intToRat γ.1) := funext (h1 γ.1)
    have hImage : domain2 hPrime7 = act2 γ.1 '' domain2 𝔥 := by rw [hRest, ← hPrime, hws, hact]
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨hPrime7, ⟨hTauSpec γ rfl N hTauEq, _, by rw [← h1]; exact hγ, hDomAux⟩, _, γ⁻¹, rfl, ?_⟩
    rw [hImage]
    exact Siegel2.AnalyticInputs2.saturation_conj_normal hL2 hnormal γ (hSubset10 𝔥)
