module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.NullSquare
import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.ThetaSeries.NoCommonZero
import AbcConjecture.NumberFields.ThetaHeights.FaltingsNormBounds.ThetaAnalytic
import AbcConjecture.NumberFields.ThetaHeights.FaltingsNormBounds.ThetaFunctionNonzero
import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.Transformation.SiegelSymplecticAction

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex Filter Topology

private lemma thetaFunction_zero_char {g M : ℕ} (hM : 0 < M) (σ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ) :
    thetaFunction M σ z ((fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) : Characteristic g M) =
      thetaSeries σ 0 0 z := by
  rw [thetaFunction_eq_thetaSeries]
  have h0 : residueVector M (fun _ : Fin g => (⟨0, hM⟩ : Fin M)) = 0 := by
    funext j; simp [residueVector]
  simp only [h0]

theorem thetaCommonFactorNull_of_stages (hL : ThetaCommonFactorLinear)
    (hS : ThetaNullSquareCongruence) : ThetaCommonFactorNull := by
  intro g
  obtain ⟨K₁, hK₁, hL'⟩ := hL g
  obtain ⟨K₂, hK₂, hS'⟩ := hS g
  refine ⟨2 * K₁ * K₂, by positivity, fun M hM hdiv γ hγ hcong τ hτ A h hθ => ?_⟩
  obtain ⟨-, rfl⟩ := hL' M hM (dvd_trans ⟨2 * K₂, by ring⟩ hdiv) γ hγ hcong τ hτ A h hθ
  have hcong₂ : CongruentOne K₂ γ := fun i j =>
    dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_trans ⟨2 * K₁, by ring⟩ hdiv)) (hcong i j)
  have h2M : 2 ∣ M := dvd_trans ⟨K₁ * K₂, by ring⟩ hdiv
  have hsq := hS' γ hγ hcong₂ τ hτ
  have hτ' : Siegel (siegelAction γ τ) := (symplecticActionSiegel_holds g γ hγ τ hτ).2.1
  set P := (siegelActionDenom γ τ)⁻¹ᵀ with hP
  set d := (siegelActionDenom γ τ).det with hd
  set E : (Fin g → ℂ) → ℂ := fun z => exp (2 * Real.pi * I * (z ⬝ᵥ
    ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ᵀ * P) *ᵥ z)) with hE
  set c₀ : Characteristic g M := (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) with hc₀
  have k0 : ∀ z, (h z ^ 2 - d * E z) * thetaSeries τ 0 0 z ^ 2 = 0 := by
    intro z
    have e := hθ z c₀
    rw [hc₀, thetaFunction_zero_char, thetaFunction_zero_char] at e
    have e2 := hsq z
    rw [e] at e2
    simp only [hE]
    linear_combination e2
  obtain ⟨c₁, hc₁⟩ := thetaNoCommonZero_holds g M h2M hM τ hτ
  set Φ : (Fin g → ℂ) → ℂ := fun z => thetaFunction M (siegelAction γ τ) (P *ᵥ z) c₁ ^ 2 -
    d * E z * thetaFunction M τ z c₁ ^ 2 with hΦ
  have hΦθ : ∀ z, Φ z * thetaSeries τ 0 0 z ^ 2 = 0 := by
    intro z
    simp only [hΦ]
    rw [hθ z c₁]
    linear_combination thetaFunction M τ z c₁ ^ 2 * k0 z
  have hΦc : Continuous Φ := by
    have h1 : Continuous fun w => thetaFunction M (siegelAction γ τ) w c₁ :=
      continuousOn_univ.mp (thetaAnalytic_holds g M _ hτ' c₁).continuousOn
    have h2 : Continuous fun w => thetaFunction M τ w c₁ :=
      continuousOn_univ.mp (thetaAnalytic_holds g M _ hτ c₁).continuousOn
    have h3 : Continuous E := by
      simp only [hE]
      exact Complex.continuous_exp.comp (continuous_const.mul
        (continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)))
    exact ((h1.comp (continuous_const.matrix_mulVec continuous_id)).pow 2).sub
      ((continuous_const.mul h3).mul (h2.pow 2))
  have hfreq : ∃ᶠ z in 𝓝 (0 : Fin g → ℂ), thetaSeries τ 0 0 z ≠ 0 := by
    by_contra hne
    rw [Filter.not_frequently] at hne
    have hev : (fun z => thetaFunction M τ z c₀) =ᶠ[𝓝 0] 0 :=
      hne.mono fun z hz => by simpa [hc₀, thetaFunction_zero_char] using hz
    have hzero := (thetaAnalytic_holds g M τ hτ c₀).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ 0) hev
    obtain ⟨z, hz⟩ := thetaFunctionNonzero_holds g M τ hτ c₀
    exact hz (hzero (Set.mem_univ z))
  have hΦ0 : Φ 0 = 0 := by
    by_contra hne
    have hev : ∀ᶠ z in 𝓝 (0 : Fin g → ℂ), Φ z ≠ 0 := hΦc.continuousAt.eventually_ne hne
    obtain ⟨z, hz₁, hz₂⟩ := (hfreq.and_eventually hev).exists
    exact mul_ne_zero hz₂ (pow_ne_zero 2 hz₁) (hΦθ z)
  have hE0 : E 0 = 1 := by simp [hE]
  have e1 := hθ 0 c₁
  rw [mulVec_zero] at e1
  simp only [hΦ, hE0, mulVec_zero, mul_one] at hΦ0
  have hc₁' : thetaFunction M τ 0 c₁ ≠ 0 := hc₁
  have key : (h 0 ^ 2 - d) * thetaFunction M τ 0 c₁ ^ 2 = 0 := by
    linear_combination hΦ0 -
      (thetaFunction M (siegelAction γ τ) 0 c₁ + h 0 * thetaFunction M τ 0 c₁) * e1
  rcases mul_eq_zero.mp key with h' | h'
  · exact sub_eq_zero.mp h'
  · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h') hc₁'

end AbcNumberFields.ThetaHeights
