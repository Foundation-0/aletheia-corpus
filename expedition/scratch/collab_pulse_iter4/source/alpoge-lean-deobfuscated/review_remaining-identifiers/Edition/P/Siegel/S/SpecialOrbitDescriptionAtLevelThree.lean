/- Reading edition
Describes orbit-closed special sets as group orbits of domains attached to admissible
rational Lie subalgebras, proving action compatibility with orbits, domain monotonicity,
and that every point admits an admissible representative.
-/

import Mathlib
import P.Siegel.Z.ZilberPinkFromThetaAndCountingInputs
import P.Siegel.R.ReductionAndMetricComparisonStatements
set_option autoImplicit false

noncomputable section
namespace Siegel2
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

private theorem intToRat_mul4 (A B : MatrixFamily g ℤ) : intToRat (A * B) = intToRat A * intToRat B :=
  Matrix.map_mul (f := Int.castRingHom ℚ)

private theorem intToRat_one2 : intToRat (1 : MatrixFamily g ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

private theorem arithmeticAction_mul8 (hL2 : GramDeterminantBounds) (γ δ : SubFamily g) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) :
    act2 (γ * δ).1 τ = act2 γ.1 (act2 δ.1 τ) := by
  obtain ⟨hact, hActMem4, -, hQ⟩ := hL2 g
  simp only [hact]
  rw [show (γ * δ).1 = γ.1 * δ.1 from rfl, intToRat_mul4]
  exact ((hQ _ (hActMem4 δ).1).2 τ hτ).2.2 _ (hActMem4 γ).1

private theorem arithmeticAction_one (hL2 : GramDeterminantBounds) (τ : CoordinateFamily g) : act2 (1 : SubFamily g).1 τ = τ := by
  obtain ⟨hact, -, hAct, -⟩ := hL2 g
  rw [hact, show (1 : SubFamily g).1 = 1 from rfl, intToRat_one2]
  exact (hAct τ).1

private theorem saturation_mono3 {Γ : Subgroup (SubFamily g)} {X Y : Set (CoordinateFamily g)} (h : X ⊆ Y) : orbitSet Γ X ⊆ orbitSet Γ Y :=
  fun _ ⟨s, hs, x, hx, e⟩ => ⟨s, hs, x, h hx, e⟩

private theorem action_image_orbit_normal (hL2 : GramDeterminantBounds) {Γ : Subgroup (SubFamily g)} (hΓ : Γ.Normal) (γ : SubFamily g)
    {X : Set (CoordinateFamily g)} (hX : X ⊆ siegelProof g) : act2 γ.1 '' orbitSet Γ X = orbitSet Γ (act2 γ.1 '' X) := by
  ext τ
  constructor
  · rintro ⟨_, ⟨s, hs, x, hx, rfl⟩, rfl⟩
    refine ⟨γ * s * γ⁻¹, hΓ.conj_mem s hs γ, act2 γ.1 x, ⟨x, hx, rfl⟩, ?_⟩
    rw [← arithmeticAction_mul8 hL2 γ s (hX hx), ← arithmeticAction_mul8 hL2 (γ * s * γ⁻¹) γ (hX hx),
      inv_mul_cancel_right]
  · rintro ⟨s, hs, _, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨act2 (γ⁻¹ * s * γ).1 x, ⟨γ⁻¹ * s * γ, by simpa using hΓ.conj_mem s hs γ⁻¹, x, hx, rfl⟩, ?_⟩
    rw [← arithmeticAction_mul8 hL2 γ _ (hX hx), ← arithmeticAction_mul8 hL2 s γ (hX hx),
      show γ * (γ⁻¹ * s * γ) = s * γ by group]

private theorem orbit_image_of_mem (hL2 : GramDeterminantBounds) {Γ : Subgroup (SubFamily g)} {s : SubFamily g} (hs : s ∈ Γ)
    {X : Set (CoordinateFamily g)} (hX : X ⊆ siegelProof g) : orbitSet Γ (act2 s.1 '' X) = orbitSet Γ X := by
  ext τ
  constructor
  · rintro ⟨t, ht, _, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨t * s, Γ.mul_mem ht hs, x, hx, (arithmeticAction_mul8 hL2 t s (hX hx)).symm⟩
  · rintro ⟨t, ht, x, hx, rfl⟩
    refine ⟨t * s⁻¹, Γ.mul_mem ht (Γ.inv_mem hs), act2 s.1 x, ⟨x, hx, rfl⟩, ?_⟩
    rw [← arithmeticAction_mul8 hL2 _ _ (hX hx), inv_mul_cancel_right]

private theorem domain_subset_siegel (𝔥 : Lie g) : domain2 𝔥 ⊆ siegelProof g := fun _ hx => hx.1

private theorem realSpan_mono {𝔥 hPrime7 : Lie g} (h : 𝔥 ≤ hPrime7) : project2 𝔥 ≤ project2 hPrime7 :=
  Submodule.span_mono (Set.image_mono fun _ hx => h hx)

private theorem domain_mono {𝔥 hPrime7 : Lie g} (h : 𝔥 ≤ hPrime7) : domain2 𝔥 ⊆ domain2 hPrime7 :=
  fun _ ⟨hτ, J, hJ, hc⟩ => ⟨hτ, J, realSpan_mono h hJ, hc⟩

private theorem isSpecialOrbit_iff {Γ : Subgroup (SubFamily g)} {S : Set (CoordinateFamily g)} :
    IsSpecialSet Γ S ↔ ∃ 𝔥 : Lie g, (domain2 𝔥).Nonempty ∧ S = orbitSet Γ (domain2 𝔥) :=
  Iff.rfl

private theorem exists_admissible_of_action (hL2 : GramDeterminantBounds) (hBlockLie5 : BlockLieProducts) (lieTransport : LieDomainTransportByIsomorphism) (γ : SubFamily g) {𝔥 : Lie g}
    {τ : CoordinateFamily g} (h : IsAdmissibleExtension 𝔥 τ) : ∃ hPrime7 : Lie g, IsAdmissibleExtension hPrime7 (act2 γ.1 τ) ∧ act2 γ.1 '' domain2 𝔥 = domain2 hPrime7 ∧
      ∀ N, PrimePowerOrbitLocalSpec (𝔥 : Set (MatrixFamily g ℚ)) N → PrimePowerOrbitLocalSpec (hPrime7 : Set (MatrixFamily g ℚ)) N := by
  obtain ⟨hact, hActMem4, -, -⟩ := hL2 g
  obtain ⟨hcj, -, hT⟩ := lieTransport g _ (hActMem4 γ).1
  obtain ⟨hPrime7, h'⟩ := hcj 𝔥
  obtain ⟨-, hden, hT'⟩ := hT 𝔥 hPrime7 h'
  obtain ⟨-, -, hadm, hws, -⟩ := hT' τ h.1
  have e : act2 γ.1 = rationalSymplecticAction (intToRat γ.1) := funext (hact γ.1)
  rw [e]
  refine ⟨hPrime7, hadm h, ?_, hden γ rfl⟩
  rw [((hBlockLie5 g τ).2.1 𝔥 h).2.1, ((hBlockLie5 g _).2.1 hPrime7 (hadm h)).2.1, hws]

private theorem exists_admissible_at_point (hL2 : GramDeterminantBounds) (hBlockLie5 : BlockLieProducts) (lieTransport : LieDomainTransportByIsomorphism) {Γ : Subgroup (SubFamily g)}
    {𝔥 : Lie g} {τ₀ p : CoordinateFamily g} (h : IsAdmissibleExtension 𝔥 τ₀) (hp : p ∈ orbitSet Γ (domain2 𝔥)) :
    ∃ hPrime7 : Lie g, IsAdmissibleExtension hPrime7 p ∧ orbitSet Γ (domain2 𝔥) = orbitSet Γ (domain2 hPrime7) ∧
      ∀ N, PrimePowerOrbitLocalSpec (𝔥 : Set (MatrixFamily g ℚ)) N → PrimePowerOrbitLocalSpec (hPrime7 : Set (MatrixFamily g ℚ)) N := by
  obtain ⟨s, hs, τ, hτ, rfl⟩ := hp
  obtain ⟨hPrime7, h', hDenomBound5, hden⟩ :=
    exists_admissible_of_action hL2 hBlockLie5 lieTransport s ((((hBlockLie5 g τ₀).2.1 𝔥 h).2.2.2.1 τ).1 hτ)
  refine ⟨hPrime7, h', ?_, hden⟩
  rw [← hDenomBound5, orbit_image_of_mem hL2 hs (domain_subset_siegel 𝔥)]

private theorem exists_admissible_rep (hL2 : GramDeterminantBounds) (hBlockLie5 : BlockLieProducts) (lieTransport : LieDomainTransportByIsomorphism) {Γ : Subgroup (SubFamily g)}
    {S : Set (CoordinateFamily g)} (hS : IsSpecialSet Γ S) {p : CoordinateFamily g} (hp : p ∈ S) :
    ∃ 𝔥 : Lie g, IsAdmissibleExtension 𝔥 p ∧ S = orbitSet Γ (domain2 𝔥) := by
  obtain ⟨𝔥, -, rfl⟩ := isSpecialOrbit_iff.1 hS
  obtain ⟨s, hs, τ, hτ, rfl⟩ := hp
  obtain ⟨hLevel26, h₁, e⟩ := (hBlockLie5 g τ).1 𝔥 hτ
  obtain ⟨hPrime7, h', he, -⟩ := exists_admissible_at_point hL2 hBlockLie5 lieTransport (Γ := Γ) h₁
    ⟨s, hs, τ, by rw [e]; exact hτ, rfl⟩
  exact ⟨hPrime7, h', by rw [← he, e]⟩

end Siegel2

open Siegel2 in
theorem Siegel2.AnalyticInputs2.level_three_special_set_description2 : Siegel2.GramDeterminantBounds → Siegel2.LocalUniformization → Siegel2.SubvarietyBasicProperties → Siegel2.BlockLieProducts → Siegel2.LieDomainTransportByIsomorphism → Siegel2.SecondAuxIndex → Siegel2.LieDomainAlgebraicityAndIrreducibility → Siegel2.LevelThreeSpecialSetDescription := by
  intro hL2 hFourthLe hAux hBlockLie5 lieTransport hA2 hMatHeight g M 𝒯 hl
  have hΓ : (diagonal_equalizer_stable g M).Normal := (hA2 g M 𝒯 hl).2.1
  have hModule : LieDomainAlgebraicityAtLevel g M := (hMatHeight g M 𝒯 hl).1
  have hdom : ∀ {𝔥 : Lie g} {τ : CoordinateFamily g}, IsAdmissibleExtension 𝔥 τ → domain2 𝔥 = lieLocus 𝔥 τ :=
    fun h => ((hBlockLie5 g _).2.1 _ h).2.1
  have hmem : ∀ {𝔥 : Lie g} {τ : CoordinateFamily g}, IsAdmissibleExtension 𝔥 τ → τ ∈ domain2 𝔥 :=
    fun h => (((hBlockLie5 g _).2.1 _ h).2.2.2.1 _).2 h
  have hdim : ∀ {𝔥 : Lie g} {τ : CoordinateFamily g}, IsAdmissibleExtension 𝔥 τ →
      dim (thetaForms M) (orbitSet (diagonal_equalizer_stable g M) (domain2 𝔥)) = hFinMod 𝔥 τ := fun h => by
    rw [hdom h]
    exact (hModule _ _ ((hBlockLie5 g _).2.1 _ h).1).2
  refine ⟨fun S => ⟨fun hS => ?_, fun ⟨𝔥, τ, h, hS⟩ => ?_⟩, fun S hS γ => ?_, fun p hp => ?_⟩
  · obtain ⟨𝔥, ⟨τ, hτ⟩, rfl⟩ := isSpecialOrbit_iff.1 hS
    obtain ⟨hLevel26, h₁, e⟩ := (hBlockLie5 g τ).1 𝔥 hτ
    exact ⟨hLevel26, τ, h₁, by rw [← e, hdom h₁]⟩
  · exact isSpecialOrbit_iff.2 ⟨𝔥, ⟨τ, hmem h⟩, by rw [hS, hdom h]⟩
  · obtain ⟨𝔥, ⟨τ, hτ⟩, rfl⟩ := isSpecialOrbit_iff.1 hS
    obtain ⟨hLevel26, h₁, e⟩ := (hBlockLie5 g τ).1 𝔥 hτ
    obtain ⟨hOne, h₂, hDenomBound5, -⟩ := exists_admissible_of_action hL2 hBlockLie5 lieTransport γ h₁
    refine isSpecialOrbit_iff.2 ⟨hOne, ⟨_, hmem h₂⟩, ?_⟩
    rw [← e, action_image_orbit_normal hL2 hΓ γ (domain_subset_siegel hLevel26), hDenomBound5]
  · have hmt : IsAdmissibleExtension (partner p) p := ((hFourthLe g).2.2.2.2 p hp).1
    have hMinimal : ∀ 𝔥 : Lie g, IsAdmissibleExtension 𝔥 p → partner p ≤ 𝔥 := fun 𝔥 h => ((hFourthLe g).2.2.2.2 p hp).2 𝔥 h.2.2
    have hpS : p ∈ pointSpecialClosure M p := ⟨1, (diagonal_equalizer_stable g M).one_mem, p, hmem hmt, (arithmeticAction_one hL2 p).symm⟩
    have hDim : dim (thetaForms M) (pointSpecialClosure M p) = sd p := hdim hmt
    refine ⟨⟨⟨isSpecialOrbit_iff.2 ⟨partner p, ⟨p, hmem hmt⟩, rfl⟩, hpS⟩, ?_⟩, hDim, fun N => ⟨?_, ?_⟩⟩
    · intro S ⟨hS, hSub8⟩
      obtain ⟨𝔥, h, rfl⟩ := exists_admissible_rep hL2 hBlockLie5 lieTransport hS hSub8
      exact saturation_mono3 (domain_mono (hMinimal 𝔥 h))
    · rintro ⟨𝔥, τ, h, hN, hS⟩
      rw [hS] at hpS
      obtain ⟨hPrime7, h', he, hden⟩ := exists_admissible_at_point hL2 hBlockLie5 lieTransport h hpS
      refine ⟨hPrime7, h', ?_, hden N hN⟩
      rw [← hdim h', ← he, ← hS, hDim]
    · rintro ⟨𝔥, h, hTau, hN⟩
      refine ⟨𝔥, p, h, hN, ?_⟩
      have hws : lieLocus (partner p) p = lieLocus 𝔥 p :=
        (((hAux g (partner p) p ((hBlockLie5 g p).2.1 _ hmt).1).2.2.2.1 𝔥 ((hBlockLie5 g p).2.1 _ h).1).2
          (fun τ hτ => ⟨hτ.1, realSpan_mono (hMinimal 𝔥 h) hτ.2⟩)).2 hTau.le
      show orbitSet _ (domain2 (partner p)) = _
      rw [hdom hmt, hws, ← hdom h]
