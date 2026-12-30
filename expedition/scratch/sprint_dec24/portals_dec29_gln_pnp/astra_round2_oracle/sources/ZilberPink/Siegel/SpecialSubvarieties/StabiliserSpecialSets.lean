import Mathlib
import ZilberPink.Siegel.ModularFormStatements
import ZilberPink.Siegel.AuxiliaryStatements
set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

private theorem toQ_mul (A B : Mat g ℤ) : toQ (A * B) = toQ A * toQ B :=
  Matrix.map_mul (f := Int.castRingHom ℚ)

private theorem toQ_one : toQ (1 : Mat g ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

private theorem act_mul_of_mem (hL2 : L2) (γ δ : Sp g) {τ : Pt g} (hτ : τ ∈ siegel g) :
    act (γ * δ).1 τ = act γ.1 (act δ.1 τ) := by
  obtain ⟨hact, hsp, -, hQ⟩ := hL2 g
  simp only [hact]
  rw [show (γ * δ).1 = γ.1 * δ.1 from rfl, toQ_mul]
  exact ((hQ _ (hsp δ).1).2 τ hτ).2.2 _ (hsp γ).1

private theorem act_one_eq (hL2 : L2) (τ : Pt g) : act (1 : Sp g).1 τ = τ := by
  obtain ⟨hact, -, hone, -⟩ := hL2 g
  rw [hact, show (1 : Sp g).1 = 1 from rfl, toQ_one]
  exact (hone τ).1

private theorem orb_mono {Γ : Subgroup (Sp g)} {X Y : Set (Pt g)} (h : X ⊆ Y) : orb Γ X ⊆ orb Γ Y :=
  fun _ ⟨s, hs, x, hx, e⟩ => ⟨s, hs, x, h hx, e⟩

private theorem image_orb (hL2 : L2) {Γ : Subgroup (Sp g)} (hΓ : Γ.Normal) (γ : Sp g)
    {X : Set (Pt g)} (hX : X ⊆ siegel g) : act γ.1 '' orb Γ X = orb Γ (act γ.1 '' X) := by
  ext τ
  constructor
  · rintro ⟨_, ⟨s, hs, x, hx, rfl⟩, rfl⟩
    refine ⟨γ * s * γ⁻¹, hΓ.conj_mem s hs γ, act γ.1 x, ⟨x, hx, rfl⟩, ?_⟩
    rw [← act_mul_of_mem hL2 γ s (hX hx), ← act_mul_of_mem hL2 (γ * s * γ⁻¹) γ (hX hx),
      inv_mul_cancel_right]
  · rintro ⟨s, hs, _, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨act (γ⁻¹ * s * γ).1 x, ⟨γ⁻¹ * s * γ, by simpa using hΓ.conj_mem s hs γ⁻¹, x, hx, rfl⟩, ?_⟩
    rw [← act_mul_of_mem hL2 γ _ (hX hx), ← act_mul_of_mem hL2 s γ (hX hx),
      show γ * (γ⁻¹ * s * γ) = s * γ by group]

private theorem orb_image_of_mem (hL2 : L2) {Γ : Subgroup (Sp g)} {s : Sp g} (hs : s ∈ Γ)
    {X : Set (Pt g)} (hX : X ⊆ siegel g) : orb Γ (act s.1 '' X) = orb Γ X := by
  ext τ
  constructor
  · rintro ⟨t, ht, _, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨t * s, Γ.mul_mem ht hs, x, hx, (act_mul_of_mem hL2 t s (hX hx)).symm⟩
  · rintro ⟨t, ht, x, hx, rfl⟩
    refine ⟨t * s⁻¹, Γ.mul_mem ht (Γ.inv_mem hs), act s.1 x, ⟨x, hx, rfl⟩, ?_⟩
    rw [← act_mul_of_mem hL2 _ _ (hX hx), inv_mul_cancel_right]

private theorem domain_subset_siegel (𝔥 : Lie g) : domain 𝔥 ⊆ siegel g := fun _ hx => hx.1

private theorem realSpan_mono {𝔥 𝔥' : Lie g} (h : 𝔥 ≤ 𝔥') : rs 𝔥 ≤ rs 𝔥' :=
  Submodule.span_mono (Set.image_mono fun _ hx => h hx)

private theorem domain_mono {𝔥 𝔥' : Lie g} (h : 𝔥 ≤ 𝔥') : domain 𝔥 ⊆ domain 𝔥' :=
  fun _ ⟨hτ, J, hJ, hc⟩ => ⟨hτ, J, realSpan_mono h hJ, hc⟩

private theorem special_iff {Γ : Subgroup (Sp g)} {S : Set (Pt g)} :
    Special Γ S ↔ ∃ 𝔥 : Lie g, (domain 𝔥).Nonempty ∧ S = orb Γ (domain 𝔥) :=
  Iff.rfl

private theorem exists_adm_image (hL2 : L2) (specialDomainsAdmissible₃ : SpecialDomainsAdmissible) (lieTransportOfStructure₃ : LieTransportOfStructure) (γ : Sp g) {𝔥 : Lie g}
    {τ : Pt g} (h : Adm 𝔥 τ) : ∃ 𝔥' : Lie g, Adm 𝔥' (act γ.1 τ) ∧ act γ.1 '' domain 𝔥 = domain 𝔥' ∧
      ∀ N, Den (𝔥 : Set (Mat g ℚ)) N → Den (𝔥' : Set (Mat g ℚ)) N := by
  obtain ⟨hact, hsp, -, -⟩ := hL2 g
  obtain ⟨hcj, -, hT⟩ := lieTransportOfStructure₃ g _ (hsp γ).1
  obtain ⟨𝔥', h'⟩ := hcj 𝔥
  obtain ⟨-, hden, hT'⟩ := hT 𝔥 𝔥' h'
  obtain ⟨-, -, hadm, hws, -⟩ := hT' τ h.1
  have e : act γ.1 = rationalSiegelAction (toQ γ.1) := funext (hact γ.1)
  rw [e]
  refine ⟨𝔥', hadm h, ?_, hden γ rfl⟩
  rw [((specialDomainsAdmissible₃ g τ).2.1 𝔥 h).2.1, ((specialDomainsAdmissible₃ g _).2.1 𝔥' (hadm h)).2.1, hws]

private theorem exists_adm_of_mem_orb (hL2 : L2) (specialDomainsAdmissible₃ : SpecialDomainsAdmissible) (lieTransportOfStructure₃ : LieTransportOfStructure) {Γ : Subgroup (Sp g)}
    {𝔥 : Lie g} {τ₀ p : Pt g} (h : Adm 𝔥 τ₀) (hp : p ∈ orb Γ (domain 𝔥)) :
    ∃ 𝔥' : Lie g, Adm 𝔥' p ∧ orb Γ (domain 𝔥) = orb Γ (domain 𝔥') ∧
      ∀ N, Den (𝔥 : Set (Mat g ℚ)) N → Den (𝔥' : Set (Mat g ℚ)) N := by
  obtain ⟨s, hs, τ, hτ, rfl⟩ := hp
  obtain ⟨𝔥', h', himg, hden⟩ :=
    exists_adm_image hL2 specialDomainsAdmissible₃ lieTransportOfStructure₃ s ((((specialDomainsAdmissible₃ g τ₀).2.1 𝔥 h).2.2.2.1 τ).1 hτ)
  refine ⟨𝔥', h', ?_, hden⟩
  rw [← himg, orb_image_of_mem hL2 hs (domain_subset_siegel 𝔥)]

private theorem exists_adm_of_special (hL2 : L2) (specialDomainsAdmissible₃ : SpecialDomainsAdmissible) (lieTransportOfStructure₃ : LieTransportOfStructure) {Γ : Subgroup (Sp g)}
    {S : Set (Pt g)} (hS : Special Γ S) {p : Pt g} (hp : p ∈ S) :
    ∃ 𝔥 : Lie g, Adm 𝔥 p ∧ S = orb Γ (domain 𝔥) := by
  obtain ⟨𝔥, -, rfl⟩ := special_iff.1 hS
  obtain ⟨s, hs, τ, hτ, rfl⟩ := hp
  obtain ⟨𝔥₁, h₁, e⟩ := (specialDomainsAdmissible₃ g τ).1 𝔥 hτ
  obtain ⟨𝔥', h', he, -⟩ := exists_adm_of_mem_orb hL2 specialDomainsAdmissible₃ lieTransportOfStructure₃ (Γ := Γ) h₁
    ⟨s, hs, τ, by rw [e]; exact hτ, rfl⟩
  exact ⟨𝔥', h', by rw [← he, e]⟩

end SiegelZilberPink

open SiegelZilberPink in
theorem SiegelZilberPink.WeaklySpecialDomains.theta_stabiliser_special_sets_of : SiegelZilberPink.L2 → SiegelZilberPink.L4 → SiegelZilberPink.L9 → SiegelZilberPink.SpecialDomainsAdmissible → SiegelZilberPink.LieTransportOfStructure → SiegelZilberPink.A2 → SiegelZilberPink.WeaklySpecialAlgebraicity → SiegelZilberPink.T0s := by
  intro hL2 hL4 hL9 specialDomainsAdmissible₃ lieTransportOfStructure₃ hA2 hWeaklySpecialAlgebraicity g M 𝒯 hl
  have hΓ : (stab g M).Normal := (hA2 g M 𝒯 hl).2.1
  have hALG : WeaklySpecialAlgebraicAt g M := (hWeaklySpecialAlgebraicity g M 𝒯 hl).1
  have hdom : ∀ {𝔥 : Lie g} {τ : Pt g}, Adm 𝔥 τ → domain 𝔥 = ws 𝔥 τ :=
    fun h => ((specialDomainsAdmissible₃ g _).2.1 _ h).2.1
  have hmem : ∀ {𝔥 : Lie g} {τ : Pt g}, Adm 𝔥 τ → τ ∈ domain 𝔥 :=
    fun h => (((specialDomainsAdmissible₃ g _).2.1 _ h).2.2.2.1 _).2 h
  have hdim : ∀ {𝔥 : Lie g} {τ : Pt g}, Adm 𝔥 τ →
      dim (thForms M) (orb (stab g M) (domain 𝔥)) = md 𝔥 τ := fun h => by
    rw [hdom h]
    exact (hALG _ _ ((specialDomainsAdmissible₃ g _).2.1 _ h).1).2
  refine ⟨fun S => ⟨fun hS => ?_, fun ⟨𝔥, τ, h, hS⟩ => ?_⟩, fun S hS γ => ?_, fun p hp => ?_⟩
  · obtain ⟨𝔥, ⟨τ, hτ⟩, rfl⟩ := special_iff.1 hS
    obtain ⟨𝔥₁, h₁, e⟩ := (specialDomainsAdmissible₃ g τ).1 𝔥 hτ
    exact ⟨𝔥₁, τ, h₁, by rw [← e, hdom h₁]⟩
  · exact special_iff.2 ⟨𝔥, ⟨τ, hmem h⟩, by rw [hS, hdom h]⟩
  · obtain ⟨𝔥, ⟨τ, hτ⟩, rfl⟩ := special_iff.1 hS
    obtain ⟨𝔥₁, h₁, e⟩ := (specialDomainsAdmissible₃ g τ).1 𝔥 hτ
    obtain ⟨𝔥₂, h₂, himg, -⟩ := exists_adm_image hL2 specialDomainsAdmissible₃ lieTransportOfStructure₃ γ h₁
    refine special_iff.2 ⟨𝔥₂, ⟨_, hmem h₂⟩, ?_⟩
    rw [← e, image_orb hL2 hΓ γ (domain_subset_siegel 𝔥₁), himg]
  · have hmt : Adm (mt p) p := ((hL4 g).2.2.2.2 p hp).1
    have hleast : ∀ 𝔥 : Lie g, Adm 𝔥 p → mt p ≤ 𝔥 := fun 𝔥 h => ((hL4 g).2.2.2.2 p hp).2 𝔥 h.2.2
    have hpS : p ∈ spA M p := ⟨1, (stab g M).one_mem, p, hmem hmt, (act_one_eq hL2 p).symm⟩
    have hdimS : dim (thForms M) (spA M p) = sd p := hdim hmt
    refine ⟨⟨⟨special_iff.2 ⟨mt p, ⟨p, hmem hmt⟩, rfl⟩, hpS⟩, ?_⟩, hdimS, fun N => ⟨?_, ?_⟩⟩
    · intro S ⟨hS, hpS'⟩
      obtain ⟨𝔥, h, rfl⟩ := exists_adm_of_special hL2 specialDomainsAdmissible₃ lieTransportOfStructure₃ hS hpS'
      exact orb_mono (domain_mono (hleast 𝔥 h))
    · rintro ⟨𝔥, τ, h, hN, hS⟩
      rw [hS] at hpS
      obtain ⟨𝔥', h', he, hden⟩ := exists_adm_of_mem_orb hL2 specialDomainsAdmissible₃ lieTransportOfStructure₃ h hpS
      refine ⟨𝔥', h', ?_, hden N hN⟩
      rw [← hdim h', ← he, ← hS, hdimS]
    · rintro ⟨𝔥, h, hmd, hN⟩
      refine ⟨𝔥, p, h, hN, ?_⟩
      have hws : ws (mt p) p = ws 𝔥 p :=
        (((hL9 g (mt p) p ((specialDomainsAdmissible₃ g p).2.1 _ hmt).1).2.2.2.1 𝔥 ((specialDomainsAdmissible₃ g p).2.1 _ h).1).2
          (fun τ hτ => ⟨hτ.1, realSpan_mono (hleast 𝔥 h) hτ.2⟩)).2 hmd.le
      show orb _ (domain (mt p)) = _
      rw [hdom hmt, hws, ← hdom h]
