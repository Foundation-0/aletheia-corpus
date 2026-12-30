import Mathlib
import ZilberPink.Siegel.CommutativeAlgebraStatements
set_option autoImplicit false

namespace SiegelZilberPink.F

variable {A : Type} {X : Set A} {𝓕 : Set (A → ℂ)} {Spc : Set A → Prop}

private theorem defect_le_of_subset_special {W T : Set A} (hT : Spc T) (hWT : W ⊆ T) :
    defect X 𝓕 Spc W ≤ (dim X 𝓕 T : ℤ) - dim X 𝓕 W := by
  unfold defect
  have h : sInf {n | ∃ S, Spc S ∧ W ⊆ S ∧ dim X 𝓕 S = n} ≤ dim X 𝓕 T :=
    Nat.sInf_le ⟨T, hT, hWT, rfl⟩
  omega

private theorem exists_least_special_defect_eq
    (hmono : ∀ W W', W ⊆ W' → dim X 𝓕 W ≤ dim X 𝓕 W')
    (hleast : ∀ W, Subvariety X 𝓕 W → ∃ S, IsLeast {S | Spc S ∧ W ⊆ S} S) {W : Set A}
    (hW : Subvariety X 𝓕 W) :
    ∃ T, Spc T ∧ W ⊆ T ∧ (∀ T', Spc T' → W ⊆ T' → T ⊆ T') ∧
      defect X 𝓕 Spc W = (dim X 𝓕 T : ℤ) - dim X 𝓕 W := by
  obtain ⟨T, ⟨hT, hWT⟩, hlow⟩ := hleast W hW
  refine ⟨T, hT, hWT, fun T' h₁ h₂ => hlow ⟨h₁, h₂⟩, ?_⟩
  unfold defect
  have hne : ({n | ∃ S, Spc S ∧ W ⊆ S ∧ dim X 𝓕 S = n} : Set ℕ).Nonempty :=
    ⟨_, T, hT, hWT, rfl⟩
  obtain ⟨S, hS, hWS, hSn⟩ := Nat.sInf_mem hne
  have h₁ : sInf {n | ∃ S, Spc S ∧ W ⊆ S ∧ dim X 𝓕 S = n} ≤ dim X 𝓕 T :=
    Nat.sInf_le ⟨T, hT, hWT, rfl⟩
  have h₂ : dim X 𝓕 T ≤ dim X 𝓕 S := hmono _ _ (hlow ⟨hS, hWS⟩)
  have h₃ : sInf {n | ∃ S, Spc S ∧ W ⊆ S ∧ dim X 𝓕 S = n} = dim X 𝓕 T := by omega
  rw [h₃]

theorem N2_of : N1 → N2 := by
  intro h1 A X 𝓕 Spc hN hS0 hOpt S V hS hV hVS
  obtain ⟨-, -, -, hmono, hsv⟩ := h1 A X 𝓕 hN
  have hlt : ∀ W W', Subvariety X 𝓕 W → Subvariety X 𝓕 W' → W ⊂ W' →
      dim X 𝓕 W < dim X 𝓕 W' := fun W W' hW hW' h => (hsv W hW).2 W' hW' h
  refine ⟨{Q | Optimal X 𝓕 Spc V Q ∧ Atypical X 𝓕 Spc S V Q},
    (hOpt V hV).subset fun Q hQ => hQ.1, fun Q hQ => hQ.2, ?_⟩
  rintro W ⟨T, hT, -, hWmax, hdim⟩
  have hW : Subvariety X 𝓕 W := hWmax.prop.1
  have hWV : W ⊆ V := fun x hx => (hWmax.prop.2 hx).1
  have hWT : W ⊆ T := fun x hx => (hWmax.prop.2 hx).2
  have hδW : defect X 𝓕 Spc W < (dim X 𝓕 S : ℤ) - dim X 𝓕 V := by
    have := defect_le_of_subset_special (X := X) (𝓕 := 𝓕) hT hWT
    omega
  set D : Set ℕ := {d | ∃ W', Subvariety X 𝓕 W' ∧ W ⊆ W' ∧ W' ⊆ V ∧
    defect X 𝓕 Spc W' ≤ defect X 𝓕 Spc W ∧ dim X 𝓕 W' = d}
  have hDne : D.Nonempty := ⟨_, W, hW, subset_rfl, hWV, le_rfl, rfl⟩
  have hDbdd : BddAbove D := ⟨dim X 𝓕 V, by
    rintro _ ⟨W', -, -, hW'V, -, rfl⟩
    exact hmono _ _ hW'V⟩
  obtain ⟨U, hU, hWU, hUV, hδU, hdU⟩ := Nat.sSup_mem hDne hDbdd
  have hopt : Optimal X 𝓕 Spc V U := by
    refine ⟨hU, hUV, fun U' hU' hUU' hU'V => ?_⟩
    by_contra hcon
    rw [not_lt] at hcon
    have hmem : dim X 𝓕 U' ∈ D := ⟨U', hU', hWU.trans hUU'.subset, hU'V, hcon.trans hδU, rfl⟩
    have h₁ := le_csSup hDbdd hmem
    have h₂ := hlt _ _ hU hU' hUU'
    omega
  obtain ⟨T', hT', hUT', hleast, hδT'⟩ := exists_least_special_defect_eq hmono hS0.2 hU
  refine ⟨U, ⟨hopt, T', hT', hleast S hS (hUV.trans hVS),
    ⟨⟨hU, Set.subset_inter hUV hUT'⟩, ?_⟩, ?_⟩, hWU⟩
  · rintro Y ⟨hY, hYVT⟩ hUY
    by_contra hYU
    have hss : U ⊂ Y := ⟨hUY, hYU⟩
    have h₁ := hopt.2.2 Y hY hss (hYVT.trans Set.inter_subset_left)
    have h₂ := defect_le_of_subset_special (X := X) (𝓕 := 𝓕) hT'
      (hYVT.trans Set.inter_subset_right)
    have h₃ := hlt _ _ hU hY hss
    omega
  · omega

end SiegelZilberPink.F
