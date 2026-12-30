import Mathlib
import ZilberPink.Siegel.ModularFormStatements
import ZilberPink.Siegel.AuxiliaryStatements
set_option autoImplicit false

open Matrix Complex MvPolynomial

namespace SiegelZilberPink
variable {g : ℕ}

private lemma act_mem_siegel (hL : L2) (γ : Sp g) {τ : Pt g} (hτ : τ ∈ siegel g) :
    act γ.1 τ ∈ siegel g := by
  obtain ⟨h1, h2, -, h4⟩ := hL g
  rw [h1]
  exact ((h4 _ (h2 γ).1).2 τ hτ).1

private lemma act_one_apply (hL : L2) (τ : Pt g) : act (1 : Sp g).1 τ = τ := by
  obtain ⟨h1, -, h3, -⟩ := hL g
  rw [h1]
  have h : toQ (1 : Sp g).1 = 1 := by simp [toQ]
  rw [h]
  exact (h3 τ).1

private lemma act_mul_apply (hL : L2) (a b : Sp g) {τ : Pt g} (hτ : τ ∈ siegel g) :
    act (a * b).1 τ = act a.1 (act b.1 τ) := by
  obtain ⟨h1, h2, -, h4⟩ := hL g
  rw [h1, h1, h1]
  have hm : toQ (a * b).1 = toQ a.1 * toQ b.1 := Matrix.map_mul (f := Int.castRingHom ℚ)
  rw [hm]
  exact ((h4 _ (h2 b).1).2 τ hτ).2.2 _ (h2 a).1

private lemma closed_setOf_forall_mem {ι : Type*} {𝓕 : Set (Pt g → ℂ)} (T : Set ι)
    (Z : ι → Set (Pt g)) (h : ∀ i ∈ T, Closed 𝓕 (Z i)) :
    Closed 𝓕 {τ ∈ siegel g | ∀ i ∈ T, τ ∈ Z i} := by
  choose S hS hZ using h
  refine ⟨⋃ i, ⋃ hi : i ∈ T, S i hi, ?_, ?_⟩
  · simp only [Set.iUnion_subset_iff]
    exact hS
  · ext τ
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨hτ, hZτ⟩
      refine ⟨hτ, ?_⟩
      rintro f ⟨i, hi, hf⟩
      have h' := hZτ i hi
      rw [hZ i hi] at h'
      exact h'.2 f hf
    · rintro ⟨hτ, hf⟩
      refine ⟨hτ, fun i hi => ?_⟩
      rw [hZ i hi]
      exact ⟨hτ, fun f hf' => hf f ⟨i, hi, hf'⟩⟩

private lemma exists_finset_forall_exists_eq {α β : Type*} [Nonempty α] (f : α → β)
    (h : (Set.range f).Finite) : ∃ s : Finset α, ∀ a, ∃ b ∈ s, f b = f a := by
  classical
  exact ⟨h.toFinset.image (Function.invFun f),
    fun a => ⟨Function.invFun f (f a), by simp, Function.invFun_eq ⟨a, rfl⟩⟩⟩

end SiegelZilberPink

theorem SiegelZilberPink.WeaklySpecialDomains.closedSetFormsComparison_of : SiegelZilberPink.L2 → SiegelZilberPink.A2 → SiegelZilberPink.F.K3 → SiegelZilberPink.FormPowerStabiliserInvariant → SiegelZilberPink.FormZeroSetThetaClosed → SiegelZilberPink.ModularFormNorm → SiegelZilberPink.ClosedSetFormsComparison := by
  intro hL2 hA2 hK3 hST1 hST2 hyp225 g M 𝒯 hLvl Γ hΓ W
  obtain ⟨e, he, hfa, hfb⟩ := hST1 g M 𝒯 hLvl
  obtain ⟨hstab, -, hfin, -, -, -, -, haform⟩ := hA2 g M 𝒯 hLvl
  constructor
  · rintro ⟨T, hT, rfl⟩
    refine ⟨?_, ?_⟩
    · have hset : {τ ∈ SiegelZilberPink.siegel g | ∀ f ∈ T, f τ = 0} =
          {τ ∈ SiegelZilberPink.siegel g | ∀ f ∈ T, τ ∈ {τ ∈ SiegelZilberPink.siegel g | f τ ^ e = 0}} := by
        ext τ
        simp only [Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hτ, h⟩
          exact ⟨hτ, fun f hf => ⟨hτ, by rw [h f hf]; exact zero_pow he.ne'⟩⟩
        · rintro ⟨hτ, h⟩
          exact ⟨hτ, fun f hf => (pow_eq_zero_iff he.ne').mp (h f hf).2⟩
      rw [hset]
      refine SiegelZilberPink.closed_setOf_forall_mem T _ fun f hf => ?_
      obtain ⟨k, hk⟩ := hT hf
      exact hST2 g M 𝒯 hLvl (2 * e * k) (fun τ => f τ ^ e) (hfa Γ k f hΓ hk)
    · ext τ
      constructor
      · rintro ⟨γ, hγ, τ', ⟨hτ', h0⟩, rfl⟩
        refine ⟨SiegelZilberPink.act_mem_siegel hL2 γ hτ', fun f hf => ?_⟩
        obtain ⟨k, hk⟩ := hT hf
        rw [hk.inv γ hγ τ' hτ', h0 f hf, mul_zero]
      · intro hτ
        exact ⟨1, Γ.one_mem, τ, hτ, (SiegelZilberPink.act_one_apply hL2 τ).symm⟩
  · rintro ⟨hW, hWΓ⟩
    have hWs : W ⊆ SiegelZilberPink.siegel g := by
      obtain ⟨T, -, rfl⟩ := hW
      exact fun τ hτ => hτ.1
    have := hfin
    obtain ⟨s, hs⟩ := SiegelZilberPink.exists_finset_forall_exists_eq
      (fun γ : Γ => (QuotientGroup.mk ((γ : SiegelZilberPink.Sp g)⁻¹) : SiegelZilberPink.Sp g ⧸ SiegelZilberPink.stab g M)) (Set.toFinite _)
    refine ⟨{f ∈ SiegelZilberPink.forms Γ | ∀ τ ∈ W, f τ = 0}, fun f hf => hf.1, ?_⟩
    ext τ₀
    refine ⟨fun h => ⟨hWs h, fun f hf => hf.2 τ₀ h⟩, ?_⟩
    rintro ⟨hτ₀, hall⟩
    by_contra hτW
    obtain ⟨-, -, hav⟩ := (hK3 (SiegelZilberPink.Pt g) (SiegelZilberPink.LevelCharacteristic g M) (SiegelZilberPink.siegel g) (SiegelZilberPink.thetaNull₂ M)).1 W hW
    obtain ⟨f, ⟨k, P, hP, -, rfl⟩, hfW, hfE⟩ :=
      hav (s.image fun γ : Γ => SiegelZilberPink.act (γ : SiegelZilberPink.Sp g).1 τ₀) (by
        intro τ hτ
        obtain ⟨γ, -, rfl⟩ := Finset.mem_image.mp hτ
        refine ⟨SiegelZilberPink.act_mem_siegel hL2 _ hτ₀, fun hγW => hτW ?_⟩
        rw [← hWΓ]
        exact ⟨(γ : SiegelZilberPink.Sp g)⁻¹, Γ.inv_mem γ.2, _, hγW, by
          rw [← SiegelZilberPink.act_mul_apply hL2 _ _ hτ₀, inv_mul_cancel, SiegelZilberPink.act_one_apply hL2]⟩)
    obtain ⟨F, hF, hFz⟩ := hyp225 g Γ (SiegelZilberPink.stab g M) (e * k) _ hfin (hfb k P hP)
    have hFW : ∀ τ ∈ W, F τ = 0 := fun τ hτ => (hFz τ (hWs hτ)).mpr ⟨1, Γ.one_mem, by
      rw [SiegelZilberPink.act_one_apply hL2]
      exact (pow_eq_zero_iff (by omega)).mpr (hfW τ hτ)⟩
    obtain ⟨γ, hγ, h0⟩ := (hFz τ₀ hτ₀).mp (hall F ⟨hF, hFW⟩)
    have h0' := (pow_eq_zero_iff (by omega)).mp h0
    obtain ⟨γ', hγ's, hq⟩ := hs ⟨γ, hγ⟩
    have ht : γ * (γ' : SiegelZilberPink.Sp g)⁻¹ ∈ SiegelZilberPink.stab g M := by
      have h' := QuotientGroup.eq.mp hq
      simpa using (SiegelZilberPink.stab g M).inv_mem h'
    have hx := SiegelZilberPink.act_mem_siegel hL2 γ' hτ₀
    have hγeq : SiegelZilberPink.act γ.1 τ₀ = SiegelZilberPink.act (γ * (γ' : SiegelZilberPink.Sp g)⁻¹).1 (SiegelZilberPink.act (γ' : SiegelZilberPink.Sp g).1 τ₀) := by
      rw [← SiegelZilberPink.act_mul_apply hL2 _ _ hτ₀, inv_mul_cancel_right]
    obtain ⟨c, hc0, hc⟩ := (hstab _).mp ht _ hx
    have hinv := (haform k P hP).inv _ hx _ (SiegelZilberPink.act_mem_siegel hL2 _ hx) c hc
    have hne := hfE _ (Finset.mem_image_of_mem _ hγ's)
    beta_reduce at hinv hne
    rw [hγeq, hinv] at h0'
    exact hne ((mul_eq_zero.mp h0').resolve_left (pow_ne_zero k hc0))
