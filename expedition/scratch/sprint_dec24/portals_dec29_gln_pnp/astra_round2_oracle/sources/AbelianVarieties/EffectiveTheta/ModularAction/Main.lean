import AbelianVarieties.EffectiveTheta.ModularAction.Generators
import AbelianVarieties.EffectiveTheta.ModularAction.Composition
import AbelianVarieties.ThetaFunctions.ThetaSeries.ProjectiveMap

namespace ThetaBound

open AnalyticThetaSeries.K Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω W : Matrix ν ν ℂ}

theorem exists_move_of_governs (T : Change ν) {f : Matrix ν ν ℂ → Matrix ν ν ℂ} (h₁ : ∀ Z, InSiegelHalfSpace₂ Z → InSiegelHalfSpace₂ (f Z))
    (h₂ : ∀ Z, InSiegelHalfSpace₂ Z → ∃ Y, InSiegelHalfSpace₂ Y ∧ f Y = Z) (h₃ : ∀ Z, InSiegelHalfSpace₂ Z → ∃ κ, T.Governs Z (f Z) κ) (h : InSiegelHalfSpace₂ Ω) :
    ∃ γ : Move ν, γ.Modular ∧ γ.Carries Ω (f Ω) := by
  obtain ⟨γ, hγ⟩ := T.exists_move
  have k : ∀ Z, InSiegelHalfSpace₂ Z → γ.Carries Z (f Z) := fun Z hZ => (h₃ Z hZ).elim fun κ => hγ _ _ κ hZ (h₁ Z hZ)
  refine ⟨γ, ⟨fun Z hZ => ⟨_, h₁ Z hZ, k Z hZ⟩, fun Z hZ => ?_⟩, k Ω h⟩
  obtain ⟨Y, hY, rfl⟩ := h₂ Z hZ
  exact ⟨Y, hY, k Y hY⟩

theorem Step.exists_move (s : Step Ω W) (h : InSiegelHalfSpace₂ Ω) : ∃ γ : Move ν, γ.Modular ∧ γ.Carries Ω W := by
  cases s with
  | translate S hS =>
    obtain ⟨T, hT⟩ := exists_governs_translate hS
    have := exists_move_of_governs T (f := fun Z => Z + S.map (Int.cast : ℤ → ℂ)) (fun _ k => siegel_translate k hS)
      (fun _ k => exists_translate_eq k hS) (fun Z k => ⟨_, hT Z k⟩) h
    exact this
  | rotate U hU =>
    obtain ⟨T, hT⟩ := exists_governs_rotate hU
    have := exists_move_of_governs T (f := fun Z => (U.map (Int.cast : ℤ → ℂ))ᵀ * Z * U.map (Int.cast : ℤ → ℂ))
      (fun _ k => siegel_rotate k hU) (fun _ k => exists_rotate_eq k hU) (fun Z k => ⟨_, hT Z k⟩) h
    exact this
  | invert i =>
    exact exists_move_of_governs _ (fun _ k => siegel_partialInversion k i)
      (fun _ k => exists_partialInversion_eq k i) (fun Z k => ⟨_, governs_invert k i⟩) h

theorem siegel_of_steps (c : Relation.ReflTransGen Step Ω W) (h : InSiegelHalfSpace₂ Ω) : InSiegelHalfSpace₂ W := by
  induction c with
  | refl => exact h
  | tail _ s ih => exact s.siegel ih

theorem modularAction : ModularAction := by
  intro g Ω W h c
  induction c with
  | refl =>
    obtain ⟨γ, hγ⟩ := Move.exists_refl (ν := Fin g)
    exact ⟨γ, ⟨fun Z k => ⟨Z, k, hγ Z⟩, fun Z k => ⟨Z, k, hγ Z⟩⟩, hγ Ω⟩
  | tail c s ih =>
    obtain ⟨γ, γ₁, γ₂⟩ := ih
    obtain ⟨δ, δ₁, δ₂⟩ := s.exists_move (siegel_of_steps c h)
    obtain ⟨ε, hε⟩ := γ.exists_trans δ
    refine ⟨ε, ⟨fun X hX => ?_, fun Z hZ => ?_⟩, hε _ _ _ γ₂ δ₂⟩
    · obtain ⟨Y, hY, k⟩ := γ₁.1 X hX
      obtain ⟨Z, hZ, k'⟩ := δ₁.1 Y hY
      exact ⟨Z, hZ, hε _ _ _ k k'⟩
    · obtain ⟨Y, hY, k'⟩ := δ₁.2 Z hZ
      obtain ⟨X, hX, k⟩ := γ₁.2 Y hY
      exact ⟨X, hX, hε _ _ _ k k'⟩

theorem jetPeriodic : JetPeriodic := fun _ _ h a =>
  ⟨jet_none h.1 a, fun m j => by rw [jet_add_lat, add_comm]⟩

theorem nullInClass : NullInClass := by
  intro g Ω h q
  obtain ⟨b, hb⟩ := Function.ne_iff.1 (h.vec_ne (m := 2) even_two two_ne_zero ((2 : ℝ)⁻¹ • q))
  refine ⟨q + pt b, ⟨(fun i => (b.1 i : ℕ), fun i => (b.2 i : ℕ)), ?_⟩, fun e => hb ?_⟩
  · ext i <;> simp [pt, torsion, lat, div_eq_inv_mul]
  · simp [AnalyticThetaSeries.K.vec, tr, smul_smul, e]

end ThetaBound
