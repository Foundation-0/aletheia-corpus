import Mathlib
import ZilberPink.Siegel.ModularFormStatements
import ZilberPink.Siegel.AuxiliaryStatements
set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink.WeaklySpecialDomains

variable {g : ℕ}

private theorem toQ_mul (A B : Mat g ℤ) : toQ (A * B) = toQ A * toQ B :=
  show (A * B).map (Int.castRingHom ℚ) = A.map (Int.castRingHom ℚ) * B.map (Int.castRingHom ℚ) from
    Matrix.map_mul

private theorem act_mem (hL : L2) (δ : Sp g) {τ : Pt g} (hτ : τ ∈ siegel g) : act δ.1 τ ∈ siegel g := by
  rw [(hL g).1]
  exact (((hL g).2.2.2 _ ((hL g).2.1 δ).1).2 τ hτ).1

private theorem act_act (hL : L2) (δ ε : Sp g) {τ : Pt g} (hτ : τ ∈ siegel g) :
    act ε.1 (act δ.1 τ) = act (ε * δ).1 τ := by
  rw [(hL g).1 δ.1, (hL g).1 ε.1, (hL g).1 (ε * δ).1,
    ← (((hL g).2.2.2 _ ((hL g).2.1 δ).1).2 τ hτ).2.2 _ ((hL g).2.1 ε).1]
  exact congrArg (fun α => rationalSiegelAction α τ) (toQ_mul ε.1 δ.1).symm

private theorem act_inv_act (hL : L2) (δ : Sp g) {τ : Pt g} (hτ : τ ∈ siegel g) :
    act δ⁻¹.1 (act δ.1 τ) = τ := by
  rw [act_act hL δ δ⁻¹ hτ, inv_mul_cancel, (hL g).1]
  have h1 : toQ ((1 : Sp g).1) = 1 :=
    show (1 : Mat g ℤ).map (Int.castRingHom ℚ) = 1 from Matrix.map_one _ (map_zero _) (map_one _)
  rw [h1]
  exact ((hL g).2.2.1 τ).1

private theorem act_act_inv (hL : L2) (δ : Sp g) {τ : Pt g} (hτ : τ ∈ siegel g) :
    act δ.1 (act δ⁻¹.1 τ) = τ := by
  simpa using act_inv_act hL δ⁻¹ hτ

private theorem image_subset_siegel (hL : L2) (δ : Sp g) {S : Set (Pt g)} (hS : S ⊆ siegel g) :
    act δ.1 '' S ⊆ siegel g := by
  rintro _ ⟨σ, hσ, rfl⟩
  exact act_mem hL δ (hS hσ)

private theorem image_inv_image (hL : L2) (δ : Sp g) {S : Set (Pt g)} (hS : S ⊆ siegel g) :
    act δ⁻¹.1 '' (act δ.1 '' S) = S := by
  ext τ
  constructor
  · rintro ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩
    rwa [act_inv_act hL δ (hS hσ)]
  · intro hτ
    exact ⟨_, ⟨τ, hτ, rfl⟩, act_inv_act hL δ (hS hτ)⟩

private theorem image_image_inv (hL : L2) (δ : Sp g) {S : Set (Pt g)} (hS : S ⊆ siegel g) :
    act δ.1 '' (act δ⁻¹.1 '' S) = S := by
  simpa using image_inv_image hL δ⁻¹ hS

private theorem closed_subset {𝓕 : Set (Pt g → ℂ)} {W : Set (Pt g)} (h : Closed 𝓕 W) :
    W ⊆ siegel g := by
  obtain ⟨T, -, rfl⟩ := h
  exact fun τ hτ => hτ.1

private theorem special_subset (hL : L2) {Γ : Subgroup (Sp g)} {S : Set (Pt g)} (h : Special Γ S) :
    S ⊆ siegel g := by
  obtain ⟨𝔥, -, rfl⟩ := h
  rintro _ ⟨γ, -, τ, hτ, rfl⟩
  exact act_mem hL γ hτ.1

section
variable {M : ℕ} (hL : L2)
  (hA : ∀ (γ : Sp g) W, Closed (thForms M) W → Closed (thForms M) (act γ.1 '' W))
include hL hA

private theorem subvariety_image (δ : Sp g) {W : Set (Pt g)} (hW : Subvariety (thForms M) W) :
    Subvariety (thForms M) (act δ.1 '' W) := by
  obtain ⟨hc, hne, hirr⟩ := hW
  refine ⟨hA δ W hc, hne.image _, fun A B hAc hBc hsub => ?_⟩
  have hWs := closed_subset hc
  have hcov : W ⊆ act δ⁻¹.1 '' A ∪ act δ⁻¹.1 '' B := by
    intro τ hτ
    rcases hsub ⟨τ, hτ, rfl⟩ with h | h
    · exact Or.inl ⟨_, h, act_inv_act hL δ (hWs hτ)⟩
    · exact Or.inr ⟨_, h, act_inv_act hL δ (hWs hτ)⟩
  rcases hirr _ _ (hA _ _ hAc) (hA _ _ hBc) hcov with h | h
  · left
    calc act δ.1 '' W ⊆ act δ.1 '' (act δ⁻¹.1 '' A) := Set.image_mono h
      _ = A := image_image_inv hL δ (closed_subset hAc)
  · right
    calc act δ.1 '' W ⊆ act δ.1 '' (act δ⁻¹.1 '' B) := Set.image_mono h
      _ = B := image_image_inv hL δ (closed_subset hBc)

private theorem chains_subset_image (δ : Sp g) {W : Set (Pt g)} (hW : W ⊆ siegel g) :
    chains (thForms M) W ⊆ chains (thForms M) (act δ.1 '' W) := by
  rintro n ⟨c, hc, hsub⟩
  refine ⟨fun i => act δ.1 '' c i, fun i j hij => ?_,
    fun i => ⟨subvariety_image hL hA δ (hsub i).1, Set.image_mono (hsub i).2⟩⟩
  have h := hc hij
  have hs : ∀ k, c k ⊆ siegel g := fun k => (hsub k).2.trans hW
  show act δ.1 '' c i < act δ.1 '' c j
  refine lt_of_le_of_ne (Set.image_mono h.le) fun heq => h.ne ?_
  rw [← image_inv_image hL δ (hs i), heq, image_inv_image hL δ (hs j)]

private theorem dim_image (δ : Sp g) {W : Set (Pt g)} (hW : W ⊆ siegel g) :
    dim (thForms M) (act δ.1 '' W) = dim (thForms M) W := by
  unfold dim
  congr 1
  refine Set.Subset.antisymm ?_ (chains_subset_image hL hA δ hW)
  calc chains (thForms M) (act δ.1 '' W)
      ⊆ chains (thForms M) (act δ⁻¹.1 '' (act δ.1 '' W)) :=
        chains_subset_image hL hA δ⁻¹ (image_subset_siegel hL δ hW)
    _ = chains (thForms M) W := by rw [image_inv_image hL δ hW]

private theorem dim_spA_act
    (hs : ∀ S, Special (stab g M) S → ∀ γ : Sp g, Special (stab g M) (act γ.1 '' S))
    (hl : ∀ p ∈ siegel g, IsLeast {S | Special (stab g M) S ∧ p ∈ S} (spA M p))
    (γ : Sp g) {τ : Pt g} (hτ : τ ∈ siegel g) :
    dim (thForms M) (spA M (act γ.1 τ)) = dim (thForms M) (spA M τ) := by
  have h1 := hl τ hτ
  have h2 := hl _ (act_mem hL γ hτ)
  have heq : spA M (act γ.1 τ) = act γ.1 '' spA M τ := by
    refine Set.Subset.antisymm (h2.2 ⟨hs _ h1.1.1 γ, τ, h1.1.2, rfl⟩) ?_
    have hsub : spA M τ ⊆ act γ⁻¹.1 '' spA M (act γ.1 τ) :=
      h1.2 ⟨hs _ h2.1.1 γ⁻¹, _, h2.1.2, act_inv_act hL γ hτ⟩
    calc act γ.1 '' spA M τ ⊆ act γ.1 '' (act γ⁻¹.1 '' spA M (act γ.1 τ)) := Set.image_mono hsub
      _ = spA M (act γ.1 τ) := image_image_inv hL γ (special_subset hL h2.1.1)
  rw [heq, dim_image hL hA γ (special_subset hL h1.1.1)]

end

end SiegelZilberPink.WeaklySpecialDomains

open SiegelZilberPink SiegelZilberPink.WeaklySpecialDomains

theorem SiegelZilberPink.WeaklySpecialDomains.T3_of : SiegelZilberPink.L2 → SiegelZilberPink.LieTransportOfStructure → SiegelZilberPink.A2 → SiegelZilberPink.F.ZeroSetTransport → SiegelZilberPink.T0s → SiegelZilberPink.T3 := by
  intro hL _ hA _ hT g M 𝒯 hl γ V p hV hp hJ
  obtain ⟨-, -, -, -, hcl, -⟩ := hA g M 𝒯 hl
  obtain ⟨-, hs, hsp⟩ := hT g M 𝒯 hl
  have hleast := fun q hq => (hsp q hq).1
  obtain ⟨W', hW', hpW', hW'V, hdim, hjump⟩ := hJ
  have hW's : W' ⊆ siegel g := closed_subset hW'.1
  have hdimW : dim (thForms M) (act γ⁻¹.1 '' W') = dim (thForms M) W' := dim_image hL hcl γ⁻¹ hW's
  refine ⟨act γ⁻¹.1 '' W', subvariety_image hL hcl γ⁻¹ hW', ⟨_, hpW', act_inv_act hL γ hp⟩, ?_,
    hdim.trans_eq hdimW.symm, ?_⟩
  · rintro _ ⟨τ', hτ', rfl⟩
    obtain ⟨v, hv, rfl⟩ := hW'V hτ'
    rwa [act_inv_act hL γ (hV hv)]
  · rintro _ ⟨τ', hτ', rfl⟩
    have hτ := act_mem hL γ⁻¹ (hW's hτ')
    calc dim (thForms M) (spA M (act γ⁻¹.1 τ')) = dim (thForms M) (spA M τ') := by
          rw [← dim_spA_act hL hcl hs hleast γ hτ, act_act_inv hL γ (hW's hτ')]
      _ ≤ dim (thForms M) (spA M (act γ.1 p)) + dim (thForms M) W' := hjump τ' hτ'
      _ = dim (thForms M) (spA M p) + dim (thForms M) (act γ⁻¹.1 '' W') := by
          rw [dim_spA_act hL hcl hs hleast γ hp, hdimW]
