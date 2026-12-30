module

public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.LocalParameters
public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.Bicone.ThetaFunctionSmooth
public import AbcConjecture.NumberFields.ThetaHeights.SiegelReduction.Defs

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

variable {g : ℕ}

private theorem thetaFunction_continuousOn (M : ℕ) (c : Characteristic g M) :
    ContinuousOn (fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) => thetaFunction M p.1 p.2 c)
      {p | Siegel p.1} := by
  rintro ⟨τ₀, z₀⟩ hτ₀
  obtain ⟨ε, hε, -, hC⟩ := thetaFunctionSmooth_holds g M τ₀ hτ₀
  have hF := ((hC c).continuousOn).continuousAt (x := ((0 : SiegelIndex g → ℂ), z₀))
    (prod_mem_nhds (Metric.ball_mem_nhds 0 hε) Filter.univ_mem)
  have hφ : Continuous fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) =>
      (siegelCoords (p.1 - τ₀), p.2) := by
    refine Continuous.prodMk (continuous_pi fun q => ?_) continuous_snd
    simp only [siegelCoords, Matrix.sub_apply]
    split_ifs <;> fun_prop
  have h0 : (siegelCoords (τ₀ - τ₀), z₀) = ((0 : SiegelIndex g → ℂ), z₀) := by
    congr 1
    funext q
    simp [siegelCoords]
  refine ((hF.comp_of_eq hφ.continuousAt h0).continuousWithinAt).congr (fun p hp => ?_) ?_
  · change thetaFunction M p.1 p.2 c =
      thetaFunction M (τ₀ + siegelMatrix (siegelCoords (p.1 - τ₀))) p.2 c
    rw [siegelMatrix_siegelCoords (hp.1.sub hτ₀.1), add_sub_cancel]
  · change thetaFunction M τ₀ z₀ c =
      thetaFunction M (τ₀ + siegelMatrix (siegelCoords (τ₀ - τ₀))) z₀ c
    rw [siegelMatrix_siegelCoords (hτ₀.1.sub hτ₀.1), add_sub_cancel]

theorem biconeScaledContinuousOn_holds : BiconeScaledContinuousOn := by
  intro g M
  have hθ : ∀ c : Characteristic g M, ContinuousOn
      (fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ => thetaFunction M p.1 p.2.1 c)
      {p | Siegel p.1} := fun c =>
    (thetaFunction_continuousOn M c).comp (f := fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ => (p.1, p.2.1))
      (s := {p | Siegel p.1}) (by fun_prop : Continuous _).continuousOn fun _ hp => hp
  have hθ₀ : ∀ c : Characteristic g M, ContinuousOn
      (fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ => thetaFunction M p.1 0 c)
      {p | Siegel p.1} := fun c =>
    (thetaFunction_continuousOn M c).comp (f := fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ => (p.1, (0 : Fin g → ℂ)))
      (s := {p | Siegel p.1}) (by fun_prop : Continuous _).continuousOn fun _ hp => hp
  have hs : Continuous fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ => p.2.2.1 := by
    fun_prop
  have hr : Continuous fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ => p.2.2.2 := by
    fun_prop
  refine continuousOn_pi.2 fun x => ?_
  rcases x with c | c
  · exact (hs.continuousOn.mul (hθ₀ c)).congr fun p _ => by
      simp [biconeScaled, thetaVector, thetaConstant]
  · exact (hr.continuousOn.mul (hθ c)).congr fun p _ => by simp [biconeScaled]

end AbcNumberFields.ThetaHeights
