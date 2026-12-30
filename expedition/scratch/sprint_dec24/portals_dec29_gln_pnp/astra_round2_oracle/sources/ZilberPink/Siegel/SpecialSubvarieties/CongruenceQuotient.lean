import Mathlib
import ZilberPink.Siegel.ModularFormStatements
import ZilberPink.Siegel.AuxiliaryStatements
set_option autoImplicit false

open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace SiegelZilberPink.WeaklySpecialDomains

variable {g : ℕ}

private theorem toQ_mul (A B : Mat g ℤ) : toQ (A * B) = toQ A * toQ B := by
  simpa [toQ] using Matrix.map_mul (L := A) (M := B) (f := Int.castRingHom ℚ)

private theorem act_one_eq (hL2 : L2) (τ : Pt g) : act (1 : Sp g).1 τ = τ := by
  rw [(hL2 g).1, show toQ ((1 : Sp g) : Mat g ℤ) = 1 by simp [toQ]]
  exact ((hL2 g).2.2.1 τ).1

private theorem act_mem (hL2 : L2) (γ : Sp g) {τ : Pt g} (hτ : τ ∈ siegel g) :
    act γ.1 τ ∈ siegel g := by
  obtain ⟨hq, hsp, -, hα⟩ := hL2 g
  rw [hq]
  exact ((hα _ (hsp γ).1).2 τ hτ).1

private theorem act_mul_eq (hL2 : L2) (δ γ : Sp g) {τ : Pt g} (hτ : τ ∈ siegel g) :
    act (δ * γ).1 τ = act δ.1 (act γ.1 τ) := by
  obtain ⟨hq, hsp, -, hα⟩ := hL2 g
  simp only [hq]
  rw [show (δ * γ).1 = δ.1 * γ.1 from rfl, toQ_mul]
  exact ((hα _ (hsp γ).1).2 τ hτ).2.2 _ (hsp δ).1

private theorem act_neg_eq (hL2 : L2) (γ : Sp g) {τ : Pt g} (hτ : τ ∈ siegel g) :
    act (-γ.1) τ = act γ.1 τ := by
  obtain ⟨hq, hsp, h1, hα⟩ := hL2 g
  have hm : (-1 : Mat g ℚ) ∈ symplecticGroup (Fin g) ℚ :=
    SymplecticGroup.neg_mem (one_mem _)
  have e : toQ (-γ.1) = -1 * toQ γ.1 := by
    rw [neg_one_mul]
    exact Matrix.map_neg _ Int.cast_neg _
  rw [hq, hq, e, ((hα _ (hsp γ).1).2 τ hτ).2.2 _ hm]
  exact (h1 _).2

private theorem orb_orb_stab (hL2 : L2) {M : ℕ} {𝒯 : Finset (Finset (LevelCharacteristic g M))} (hl : Lvl g M 𝒯)
    {Γ : Subgroup (Sp g)} (hΓ : Over Γ M) {D : Set (Pt g)} (hD : D ⊆ siegel g) :
    orb Γ (orb (stab g M) D) = orb Γ D := by
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := hl
  have h2 : (M : ℤ) ∣ ((2 * M : ℕ) : ℤ) := ⟨2, by push_cast; ring⟩
  ext τ
  constructor
  · rintro ⟨γ, hγ, τ₁, ⟨s, hs, τ', hτ', rfl⟩, rfl⟩
    rcases hB.cong s hs with h | h
    · refine ⟨γ * s, Γ.mul_mem hγ (hΓ s fun i j => h2.trans (h i j)), τ', hτ', ?_⟩
      exact (act_mul_eq hL2 γ s (hD hτ')).symm
    · let t : Sp g := ⟨-s.1, SymplecticGroup.neg_mem s.2⟩
      have ht : t ∈ Γ := hΓ t fun i j => by
        have e : (t.1 - 1) i j = -((s.1 - -1) i j) := by
          show (-s.1 - 1) i j = -((s.1 - -1) i j)
          simp only [Matrix.sub_apply, Matrix.neg_apply]
          ring
        rw [e]
        exact dvd_neg.2 (h2.trans (h i j))
      refine ⟨γ * t, Γ.mul_mem hγ ht, τ', hτ', ?_⟩
      rw [act_mul_eq hL2 γ t (hD hτ')]
      exact congrArg (act γ.1) (act_neg_eq hL2 s (hD hτ')).symm
  · rintro ⟨γ, hγ, τ', hτ', rfl⟩
    exact ⟨γ, hγ, τ', ⟨1, (stab g M).one_mem, τ', hτ', (act_one_eq hL2 τ').symm⟩, rfl⟩

private theorem finite_translates (hL2 : L2) {M : ℕ} (hst : (stab g M).FiniteIndex)
    (hinv : ∀ W, Closed (thForms M) W → orb (stab g M) W = W) (Γ : Subgroup (Sp g))
    {W : Set (Pt g)} (hW : Closed (thForms M) W) :
    {Y | ∃ γ ∈ Γ, Y = (fun τ => act γ.1 τ) '' W}.Finite := by
  have hWs : W ⊆ siegel g := by
    obtain ⟨T, -, rfl⟩ := hW
    exact fun τ h => h.1
  have sub : ∀ s ∈ stab g M, (fun τ => act s.1 τ) '' W ⊆ W := by
    rintro s hs _ ⟨τ, hτ, rfl⟩
    rw [← hinv W hW]
    exact ⟨s, hs, τ, hτ, rfl⟩
  have eq : ∀ s ∈ stab g M, (fun τ => act s.1 τ) '' W = W := by
    intro s hs
    refine subset_antisymm (sub s hs) fun τ hτ =>
      ⟨act (s⁻¹).1 τ, sub _ (inv_mem hs) ⟨τ, hτ, rfl⟩, ?_⟩
    show act s.1 (act (s⁻¹).1 τ) = τ
    rw [← act_mul_eq hL2 s s⁻¹ (hWs hτ), mul_inv_cancel, act_one_eq hL2]
  have := hst
  refine (Set.finite_range fun q : Sp g ⧸ stab g M => (fun τ => act q.out.1 τ) '' W).subset ?_
  rintro _ ⟨γ, -, rfl⟩
  obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul (stab g M) γ
  refine ⟨(γ : Sp g ⧸ stab g M), ?_⟩
  simp only [hs]
  conv_rhs => rw [← eq s s.2]
  rw [Set.image_image]
  exact Set.image_congr fun τ hτ => act_mul_eq hL2 γ s (hWs hτ)

private theorem special_iff_sat (hL2 : L2) {M : ℕ} {𝒯 : Finset (Finset (LevelCharacteristic g M))}
    (hl : Lvl g M 𝒯) {Γ : Subgroup (Sp g)} (hΓ : Over Γ M) (S' : Set (Pt g)) :
    Special Γ S' ↔ ∃ S, Special (stab g M) S ∧ S' = F.sat (fun (γ : Sp g) τ => act γ.1 τ) Γ S := by
  have hdom : ∀ 𝔥 : Lie g, domain 𝔥 ⊆ siegel g := fun _ _ h => h.1
  constructor
  · rintro ⟨𝔥, hne, rfl⟩
    exact ⟨orb (stab g M) (domain 𝔥), ⟨𝔥, hne, rfl⟩, (orb_orb_stab hL2 hl hΓ (hdom 𝔥)).symm⟩
  · rintro ⟨_, ⟨𝔥, hne, rfl⟩, rfl⟩
    exact ⟨𝔥, hne, orb_orb_stab hL2 hl hΓ (hdom 𝔥)⟩

end SiegelZilberPink.WeaklySpecialDomains

theorem SiegelZilberPink.WeaklySpecialDomains.modularFormModelSound_of : SiegelZilberPink.L1 → SiegelZilberPink.L2 → SiegelZilberPink.SpecialDomainsAdmissible → SiegelZilberPink.A2 → SiegelZilberPink.MOD → SiegelZilberPink.WeaklySpecialAlgebraicity → SiegelZilberPink.F.KrullDimensionRank → SiegelZilberPink.F.N1 → SiegelZilberPink.F.N2 → SiegelZilberPink.F.FiniteOrbitQuotient → SiegelZilberPink.T0s → SiegelZilberPink.ClosedSetFormsComparison → SiegelZilberPink.ModularFormModelSound := by
  intro hL1 hL2 specialDomainsAdmissible₃ hA2 hMOD hALG hKR hN1 hN2 hQ hT0s hST3 g M 𝒯 hl Γ hΓ hS0 hOpt
  obtain ⟨-, -, hfin, -, hcl, hinv, -, -⟩ := hA2 g M 𝒯 hl
  have hNoeth : F.Noeth (siegel g) (thForms M : Set (Pt g → ℂ)) :=
    (hKR _ _ _ _ _ (hMOD g M 𝒯 hl)).1
  obtain ⟨hNoeth', hsub, hchains, hS0', hOptI⟩ :=
    hQ (Pt g) (Sp g) (fun γ τ => act γ.1 τ) Γ (siegel g) (thForms M) (forms Γ)
      (Special (stab g M)) (Special Γ) hNoeth
      (fun τ hτ => ⟨act_one_eq hL2 τ, fun γ _ => ⟨act_mem hL2 γ hτ, fun δ _ => act_mul_eq hL2 δ γ hτ⟩⟩)
      (fun W hW => ⟨finite_translates hL2 hfin hinv Γ hW, fun γ _ => hcl γ W hW⟩)
      (fun W => hST3 g M 𝒯 hl Γ hΓ W)
      (fun S hS γ _ => (hT0s g M 𝒯 hl).2.1 S hS γ)
      (special_iff_sat hL2 hl hΓ) hS0
  have hWeaklySpecialAlgebraicAt := (hALG g M 𝒯 hl).1
  refine ⟨⟨?_, hS0'.1, ?_, hS0'.2⟩, hOptI hOpt,
    hN2 (Pt g) (siegel g) (forms Γ) (Special Γ) hNoeth' hS0' (hOptI hOpt)⟩
  · intro τ hτ
    obtain ⟨hnor, hws, -⟩ := (specialDomainsAdmissible₃ g τ).2.2.2 hτ
    have h := hsub _ (hWeaklySpecialAlgebraicAt ⊥ τ hnor).1
    rw [hws] at h
    have e : {τ' | ∃ γ ∈ Γ, τ' = act γ.1 τ} = orb Γ (orb (stab g M) {τ}) := by
      rw [orb_orb_stab hL2 hl hΓ (Set.singleton_subset_iff.2 hτ)]
      ext x
      simp [orb]
    rw [e]
    exact h
  · obtain ⟨τ₀, hτ₀⟩ := (hL1 g).2.2.2
    obtain ⟨-, -, 𝔰, hadm, hdom, hmd⟩ := (specialDomainsAdmissible₃ g τ₀).2.2.2 hτ₀
    obtain ⟨hnor, hdws, -⟩ := (specialDomainsAdmissible₃ g τ₀).2.1 𝔰 hadm
    obtain ⟨hsv, hdim⟩ := hWeaklySpecialAlgebraicAt 𝔰 τ₀ hnor
    have hall : orb (stab g M) (ws 𝔰 τ₀) = siegel g := by
      rw [← hdws, hdom]
      ext τ
      constructor
      · rintro ⟨γ, -, τ', hτ', rfl⟩
        exact act_mem hL2 γ hτ'
      · intro hτ
        exact ⟨1, (stab g M).one_mem, τ, hτ, (act_one_eq hL2 τ).symm⟩
    rw [hall] at hsv hdim
    have hdim' : F.dim (siegel g) (thForms M) (siegel g) = g * (g + 1) / 2 := hdim.trans hmd
    have hg := ((hN1 _ _ _ hNoeth).2.2.2.2 _ hsv).1
    rw [hdim'] at hg
    show IsGreatest (F.chains (siegel g) (forms Γ) (siegel g)) _
    rw [hchains]
    exact hg
