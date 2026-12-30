import Mathlib
import ZilberPink.Siegel.ModularFormStatements
import ZilberPink.Siegel.AuxiliaryStatements
set_option autoImplicit false

noncomputable section
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace SiegelZilberPink.WeaklySpecialDomains
variable {g : ℕ}

private theorem act_mem_siegel (hL2 : L2) (γ : Sp g) {τ : Pt g} (hτ : τ ∈ siegel g) :
    act γ.1 τ ∈ siegel g := by
  obtain ⟨h1, h2, -, h4⟩ := hL2 g
  rw [h1]
  exact ((h4 _ (h2 γ).1).2 τ hτ).1

private theorem act_mul_apply (hL2 : L2) (a b : Sp g) {τ : Pt g} (hτ : τ ∈ siegel g) :
    act (a * b).1 τ = act a.1 (act b.1 τ) := by
  obtain ⟨h1, h2, -, h4⟩ := hL2 g
  have hq : toQ (a * b).1 = toQ a.1 * toQ b.1 := by
    show (a.1 * b.1).map (Int.castRingHom ℚ) = a.1.map (Int.castRingHom ℚ) * b.1.map (Int.castRingHom ℚ)
    exact Matrix.map_mul
  rw [h1, h1, h1, hq, ((h4 _ (h2 b).1).2 τ hτ).2.2 _ (h2 a).1]

private theorem act_one_apply (hL2 : L2) (τ : Pt g) : act (1 : Sp g).1 τ = τ := by
  obtain ⟨h1, -, h3, -⟩ := hL2 g
  have hq : toQ (1 : Sp g).1 = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [h1, hq, (h3 τ).1]

private theorem image_act_orb (hL2 : L2) {Γ : Subgroup (Sp g)} {δ : Sp g} (hδ : δ ∈ Γ)
    {D : Set (Pt g)} (hD : D ⊆ siegel g) : act δ.1 '' orb Γ D = orb Γ D := by
  ext x
  constructor
  · rintro ⟨_, ⟨η, hη, y, hy, rfl⟩, rfl⟩
    exact ⟨δ * η, Γ.mul_mem hδ hη, y, hy, (act_mul_apply hL2 δ η (hD hy)).symm⟩
  · rintro ⟨η, hη, y, hy, rfl⟩
    refine ⟨act (δ⁻¹ * η).1 y, ⟨δ⁻¹ * η, Γ.mul_mem (Γ.inv_mem hδ) hη, y, hy, rfl⟩, ?_⟩
    rw [← act_mul_apply hL2 _ _ (hD hy), mul_inv_cancel_left]

private theorem orb_eq_image_act_inv (hL2 : L2) {Γ : Subgroup (Sp g)} (hΓ : Γ.Normal) (γ : Sp g)
    {D : Set (Pt g)} (hD : D ⊆ siegel g) : orb Γ D = act γ⁻¹.1 '' orb Γ (act γ.1 '' D) := by
  ext x
  constructor
  · rintro ⟨η, hη, y, hy, rfl⟩
    refine ⟨act (γ * η * γ⁻¹).1 (act γ.1 y),
      ⟨γ * η * γ⁻¹, hΓ.conj_mem η hη γ, act γ.1 y, ⟨y, hy, rfl⟩, rfl⟩, ?_⟩
    rw [← act_mul_apply hL2 _ _ (hD hy), ← act_mul_apply hL2 _ _ (hD hy)]
    congr 2
    group
  · rintro ⟨_, ⟨η, hη, _, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
    refine ⟨γ⁻¹ * η * γ, by simpa using hΓ.conj_mem η hη γ⁻¹, y, hy, ?_⟩
    rw [← act_mul_apply hL2 _ _ (hD hy), ← act_mul_apply hL2 _ _ (hD hy), mul_assoc]

private theorem image_act_orb_of_mk_eq (hL2 : L2) {Γ : Subgroup (Sp g)} {ρ ρ' : Sp g}
    (h : (QuotientGroup.mk ρ : Sp g ⧸ Γ) = QuotientGroup.mk ρ') {D : Set (Pt g)} (hD : D ⊆ siegel g) :
    act ρ.1 '' orb Γ D = act ρ'.1 '' orb Γ D := by
  have hδ : ρ⁻¹ * ρ' ∈ Γ := QuotientGroup.eq.1 h
  have hO : orb Γ D ⊆ siegel g := by
    rintro _ ⟨η, -, y, hy, rfl⟩
    exact act_mem_siegel hL2 η (hD hy)
  calc act ρ.1 '' orb Γ D = act ρ.1 '' (act (ρ⁻¹ * ρ').1 '' orb Γ D) := by
        rw [image_act_orb hL2 hδ hD]
    _ = act (ρ * (ρ⁻¹ * ρ')).1 '' orb Γ D := by
        rw [Set.image_image]
        exact Set.image_congr fun x hx => (act_mul_apply hL2 _ _ (hO hx)).symm
    _ = act ρ'.1 '' orb Γ D := by rw [mul_inv_cancel_left]

private theorem continuousOn_eval_thetaNull {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (LevelCharacteristic g M))}
    (hB : Base g M c 𝒯) (P : MvPolynomial (LevelCharacteristic g M) ℂ) :
    ContinuousOn (fun τ : Pt g => eval (thetaNull₂ M τ) P) (siegel g) := by
  have h : ContinuousOn (fun τ : Pt g => thetaNull₂ M τ) (siegel g) :=
    continuousOn_pi.2 fun i => (hB.hol i).continuousOn
  exact (MvPolynomial.continuous_eval P).comp_continuousOn h

end SiegelZilberPink.WeaklySpecialDomains

open SiegelZilberPink SiegelZilberPink.WeaklySpecialDomains

theorem SiegelZilberPink.WeaklySpecialDomains.goodLevelSpecialSets_of_parts : SiegelZilberPink.L1 → SiegelZilberPink.L2 → SiegelZilberPink.L9 → SiegelZilberPink.SpecialDomainsAdmissible → SiegelZilberPink.LieTransportOfStructure → SiegelZilberPink.CMPointsDense → SiegelZilberPink.FiniteBoundedDenominatorAlgebras → SiegelZilberPink.A2 → SiegelZilberPink.WeaklySpecialAlgebraicity → SiegelZilberPink.F.K3 → SiegelZilberPink.WeaklySpecialConjugate → SiegelZilberPink.T0 → SiegelZilberPink.T0s → SiegelZilberPink.CMPointsDenseAlgebraic := by
  intro hL1 hL2 _ specialDomainsAdmissible₃ lieTransportOfStructure₃ hL15 hFIN hA2 hALG hK3 weaklySpecialConjugate₂ hT0 hT0s g M 𝒯 hl hgal
  obtain ⟨hM, -, c, c', -, hc', hcc, -, hred, -, hB⟩ := id hl
  obtain ⟨hstab, hnormal, hindex, hne, -, horb, -, -⟩ := hA2 g M 𝒯 hl
  obtain ⟨h1, h2, -, h4⟩ := hL2 g
  have hdomain : ∀ 𝔥 : Lie g, domain 𝔥 ⊆ siegel g := fun _ _ hx => hx.1
  have hdef : ∀ 𝔥 : Lie g, F.DefOver (thetaNull₂ M) F.Qb (orb (stab g M) (domain 𝔥)) := by
    intro 𝔥
    refine (hK3 (Pt g) (LevelCharacteristic g M) (siegel g) (thetaNull₂ M)).2 F.Qb _ {x ∈ orb (stab g M) (domain 𝔥) | IsCMPoint₂ x}
      (fun x hx => hx.1) (fun x hx => ⟨hne x hx.2.1, fun c₀ c => (hT0 g M hM hgal).2 x hx.2 c₀ c⟩) ?_
    rintro f ⟨k, P, -, -, rfl⟩ hf _ ⟨γ, hγ, τ', hτ', rfl⟩
    obtain ⟨𝔥'', hAdm, hdom⟩ := (specialDomainsAdmissible₃ g τ').1 𝔥 hτ'
    have hclos := hL15 g 𝔥'' τ' hAdm
    rw [hdom] at hclos
    have hact : act γ.1 = rationalSiegelAction (toQ γ.1) := funext (h1 γ.1)
    have hcont : ContinuousOn (fun x => eval (thetaNull₂ M (act γ.1 x)) P) (siegel g) := by
      rw [hact]
      exact (SiegelZilberPink.WeaklySpecialDomains.continuousOn_eval_thetaNull hB P).comp ((h4 _ (h2 γ).1).1)
        fun x hx => ((h4 _ (h2 γ).1).2 x hx).1
    have hZ : {x ∈ domain 𝔥 | IsCMPoint₂ x} ⊆ siegel g := fun x hx => hx.1.1
    have hmem := ContinuousWithinAt.mem_closure_image ((hcont τ' (hdomain 𝔥 hτ')).mono hZ) hclos
    have hsub : (fun x => eval (thetaNull₂ M (act γ.1 x)) P) '' {x ∈ domain 𝔥 | IsCMPoint₂ x} ⊆ {0} := by
      rintro _ ⟨x, ⟨hx, hxCM⟩, rfl⟩
      refine hf (act γ.1 x) ⟨⟨γ, hγ, x, hx, rfl⟩, ?_⟩
      rw [hact]
      exact ((lieTransportOfStructure₃ g _ (h2 γ).1).2.1 x hx.1).2.2 hxCM
    have h0 := closure_mono hsub hmem
    rw [closure_singleton] at h0
    exact h0
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  ·
    obtain ⟨τ₀, hτ₀⟩ := ((hL1 g).2.2.2 : (siegel g).Nonempty)
    obtain ⟨𝔰, -, hdom, -⟩ := ((specialDomainsAdmissible₃ g τ₀).2.2.2 hτ₀).2.2
    refine ⟨𝔰, hdom ▸ ⟨τ₀, hτ₀⟩, ?_⟩
    rw [hdom]
    exact (horb _ ⟨∅, Set.empty_subset _, by ext τ; simp⟩).symm
  · rintro _ ⟨𝔥, ⟨τ₀, hτ₀⟩, rfl⟩
    refine ⟨?_, hdef 𝔥⟩
    obtain ⟨𝔥', hAdm, hdom⟩ := (specialDomainsAdmissible₃ g τ₀).1 𝔥 hτ₀
    obtain ⟨hNor, hws, -⟩ := (specialDomainsAdmissible₃ g τ₀).2.1 𝔥' hAdm
    have h := ((hALG g M 𝒯 hl).1 𝔥' τ₀ hNor).1
    rw [← hws, hdom] at h
    exact h
  · exact fun p hp => ((hT0s g M 𝒯 hl).2.2 p hp).1
  · intro σ hσ p hp
    obtain ⟨p', u, hmark, hconj⟩ := (hT0 g M hM hgal).1 σ hσ p hp
    refine ⟨p', hconj, ?_⟩
    show dim (thForms M) (spA M p') = dim (thForms M) (spA M p)
    rw [((hT0s g M 𝒯 hl).2.2 p' hmark.tgt).2.1, ((hT0s g M 𝒯 hl).2.2 p hp).2.1]
    exact (weaklySpecialConjugate₂ g σ p p' u hmark).1
  · intro N
    have hc : 0 < c := lt_of_lt_of_le hc' hcc
    have := hindex
    let T : Lie g → Sp g ⧸ stab g M → Set (Set (Pt g)) := fun 𝔩 q =>
      {S | ∃ ρ : Sp g, (QuotientGroup.mk ρ : Sp g ⧸ stab g M) = q ∧ S = act ρ.1 '' orb (stab g M) (domain 𝔩)}
    have hT : ∀ 𝔩 q, (T 𝔩 q).Finite := by
      refine fun 𝔩 q => Set.Subsingleton.finite ?_
      rintro _ ⟨ρ, hρ, rfl⟩ _ ⟨ρ', hρ', rfl⟩
      exact SiegelZilberPink.WeaklySpecialDomains.image_act_orb_of_mk_eq hL2 (hρ.trans hρ'.symm) (hdomain 𝔩)
    refine ((hFIN g c N hc).biUnion fun 𝔩 _ => Set.finite_iUnion fun q => hT 𝔩 q).subset ?_
    rintro _ ⟨-, 𝔥, τ, hAdm, hDen, rfl⟩
    obtain ⟨γ, hγ⟩ := hred τ hAdm.1
    have hα := (h2 γ).1
    obtain ⟨𝔥', hCj⟩ := (lieTransportOfStructure₃ g _ hα).1 𝔥
    obtain ⟨-, hDen', hτ⟩ := (lieTransportOfStructure₃ g _ hα).2.2 𝔥 𝔥' hCj
    obtain ⟨-, -, hAdm', hImg, -⟩ := hτ τ hAdm.1
    have hAdm' := hAdm' hAdm
    obtain ⟨hNor', hws', -⟩ := (specialDomainsAdmissible₃ g _).2.1 𝔥' hAdm'
    have hws := ((specialDomainsAdmissible₃ g τ).2.1 𝔥 hAdm).2.1
    have hact : act γ.1 = rationalSiegelAction (toQ γ.1) := funext (h1 γ.1)
    have hdom' : domain 𝔥' = act γ.1 '' domain 𝔥 := by rw [hws', ← hImg, hws, hact]
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨𝔥', ⟨hDen' γ rfl N hDen, _, by rw [← h1]; exact hγ, hNor'⟩, _, γ⁻¹, rfl, ?_⟩
    rw [hdom']
    exact SiegelZilberPink.WeaklySpecialDomains.orb_eq_image_act_inv hL2 hnormal γ (hdomain 𝔥)
