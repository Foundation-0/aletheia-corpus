/- Reading edition
Combines elementary theta transformations along finite chains of forward steps and
establishes first jet translation laws and nonvanishing modulo the half lattice.
-/

import P.Periods.T.ThetaNormsUnderPeriodReduction
import P.Periods.C.CompositionOfThetaCharacteristicChanges
import P.AdditionalResults.L.LevelTwoThetaNondegeneracy

namespace PeriodLatticeRealization

open Transcendence.K Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω W : Matrix ν ν ℂ}

theorem exists_compatible_of_bijective_transformation (T : ShiftCompatibleCorrespondence ν) {f : Matrix ν ν ℂ → Matrix ν ν ℂ} (h₁ : ∀ Z, CellAssignment Z → CellAssignment (f Z))
    (h₂ : ∀ Z, CellAssignment Z → ∃ Y, CellAssignment Y ∧ f Y = Z) (h₃ : ∀ Z, CellAssignment Z → ∃ κ, T.IsThetaTransformation Z (f Z) κ) (h : CellAssignment Ω) :
    ∃ γ : ThetaCharTransformation ν, γ.IsBiTotal ∧ γ.AffineCompatible Ω (f Ω) := by
  obtain ⟨γ, hγ⟩ := T.exists_affineCompatible_transformation
  have k : ∀ Z, CellAssignment Z → γ.AffineCompatible Z (f Z) := fun Z hDataZ => (h₃ Z hDataZ).elim fun κ => hγ _ _ κ hDataZ (h₁ Z hDataZ)
  refine ⟨γ, ⟨fun Z hDataZ => ⟨_, h₁ Z hDataZ, k Z hDataZ⟩, fun Z hDataZ => ?_⟩, k Ω h⟩
  obtain ⟨Y, hY, rfl⟩ := h₂ Z hDataZ
  exact ⟨Y, hY, k Y hY⟩

theorem ForwardStep.exists_affineCompatible_transformation (s : ForwardStep Ω W) (h : CellAssignment Ω) : ∃ γ : ThetaCharTransformation ν, γ.IsBiTotal ∧ γ.AffineCompatible Ω W := by
  cases s with
  | translate S hS =>
    obtain ⟨T, hT⟩ := exists_thetaTransformation_translate hS
    have := exists_compatible_of_bijective_transformation T (f := fun Z => Z + S.map (Int.cast : ℤ → ℂ)) (fun _ k => siegel_add_intSymm k hS)
      (fun _ k => exists_siegel_add_intSymm_eq k hS) (fun Z k => ⟨_, hT Z k⟩) h
    exact this
  | rotate U hU =>
    obtain ⟨T, hT⟩ := exists_thetaTransformation_congr hU
    have := exists_compatible_of_bijective_transformation T (f := fun Z => (U.map (Int.cast : ℤ → ℂ))ᵀ * Z * U.map (Int.cast : ℤ → ℂ))
      (fun _ k => siegel_congr k hU) (fun _ k => exists_siegel_congr_eq k hU) (fun Z k => ⟨_, hT Z k⟩) h
    exact this
  | invert i =>
    exact exists_compatible_of_bijective_transformation _ (fun _ k => siegel_partialInversion k i)
      (fun _ k => partialInversion_surjective k i) (fun Z k => ⟨_, isThetaTransformation_partialInversion k i⟩) h

theorem siegel_of_reflTransGen (c : Relation.ReflTransGen ForwardStep Ω W) (h : CellAssignment Ω) : CellAssignment W := by
  induction c with
  | refl => exact h
  | tail _ s ih => exact s.siegelProof ih

theorem exists_change_of_forward_steps : ThetaTransformationAlongForwardSteps := by
  intro g Ω W h c
  induction c with
  | refl =>
    obtain ⟨γ, hγ⟩ := ThetaCharTransformation.exists_identity_change (ν := Fin g)
    exact ⟨γ, ⟨fun Z k => ⟨Z, k, hγ Z⟩, fun Z k => ⟨Z, k, hγ Z⟩⟩, hγ Ω⟩
  | tail c s ih =>
    obtain ⟨γ, γ₁, γ₂⟩ := ih
    obtain ⟨δ, δ₁, δ₂⟩ := s.exists_affineCompatible_transformation (siegel_of_reflTransGen c h)
    obtain ⟨ε, hε⟩ := γ.exists_composite_change δ
    refine ⟨ε, ⟨fun X hX => ?_, fun Z hDataZ => ?_⟩, hε _ _ _ γ₂ δ₂⟩
    · obtain ⟨Y, hY, k⟩ := γ₁.1 X hX
      obtain ⟨Z, hDataZ, k'⟩ := δ₁.1 Y hY
      exact ⟨Z, hDataZ, hε _ _ _ k k'⟩
    · obtain ⟨Y, hY, k'⟩ := δ₁.2 Z hDataZ
      obtain ⟨X, hX, k⟩ := γ₁.2 Y hY
      exact ⟨X, hX, hε _ _ _ k k'⟩

theorem theta_first_jet_translation_law : ThetaJetTranslationLaws := fun _ _ h a =>
  ⟨jets_none_eq_theta h.1 a, fun m j => by rw [jets_translate_lattice, add_comm]⟩

theorem exists_nonzero_theta_level_two : ThetaNonvanishingModuloHalfLattice := by
  intro g Ω h q
  obtain ⟨b, hb⟩ := Function.ne_iff.1 (h.thetaTorsion_ne_zero (m := 2) even_two two_ne_zero ((2 : ℝ)⁻¹ • q))
  refine ⟨q + point2 b, ⟨(fun i => (b.1 i : ℕ), fun i => (b.2 i : ℕ)), ?_⟩, fun e => hb ?_⟩
  · ext i <;> simp [point2, scaledShiftPoint, localShiftPoint, div_eq_inv_mul]
  · simp [Transcendence.K.scaledTranslatedThetaChar, translateWitt, smul_smul, e]

end PeriodLatticeRealization
