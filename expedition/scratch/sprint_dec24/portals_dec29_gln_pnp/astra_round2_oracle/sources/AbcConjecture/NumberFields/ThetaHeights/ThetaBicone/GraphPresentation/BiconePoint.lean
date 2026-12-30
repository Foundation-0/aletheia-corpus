module

public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.SmoothPoint

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial

variable {g : ℕ}

private theorem thetaBicone_subset_zeroLocus (g M : ℕ) :
    thetaBicone g M ⊆ zeroLocus ℂ (thetaBiconeIdeal g M) :=
  fun x hx _ hp => (mem_vanishingIdeal_iff.1 hp) x hx

private theorem biconeChart_base (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ) :
    biconeChart M τ (0, z₀, 1, 1) = biconeValue M τ z₀ := by
  have h0 : siegelChart τ 0 = τ := by simp [siegelChart]
  simp only [biconeChart, biconeScaled, h0, one_smul]
  rfl

private theorem eval_chi_mul_X {M : ℕ} (T : Finset (Characteristic g M)) (c : Characteristic g M)
    (x : Characteristic g M ⊕ Characteristic g M → ℂ) :
    eval x (rename Sum.inl (chiProduct T) * X (Sum.inr c)) =
      eval (fun c' => x (Sum.inl c')) (chiProduct T) * x (Sum.inr c) := by
  rw [eval_mul, eval_rename, eval_X]
  rfl

theorem graphPresentationAtPointOf_holds : GraphPresentationAtPointOf := by
  intro hChi hDegreeOnePlacePrimes hImm hCov hSmooth g
  obtain ⟨M₁, hM₁, hI⟩ := hImm g
  obtain ⟨M₂, hM₂, hC⟩ := hCov g
  refine ⟨4 * M₁ * M₂, by positivity, fun M hM hdvd τ z₀ hτ hz₀ => ?_⟩
  have h4 : 4 ∣ M := ((dvd_mul_right 4 M₁).mul_right M₂).trans hdvd
  have h1 : M₁ ∣ M := ((dvd_mul_left M₁ 4).mul_right M₂).trans hdvd
  have h2 : M₂ ∣ M := (dvd_mul_left M₂ (4 * M₁)).trans hdvd
  obtain ⟨T, hT, hχ⟩ := hChi g M hM h4 τ hτ
  obtain ⟨c, hc⟩ := hz₀
  have hp : biconeValue M τ z₀ ∈ zeroLocus ℂ (thetaBiconeIdeal g M) := by
    refine thetaBicone_subset_zeroLocus g M ⟨τ, hτ, z₀, 1, 1, ?_⟩
    simp only [one_smul]
    rfl
  have hhp : eval (biconeValue M τ z₀) (rename Sum.inl (chiProduct T) * X (Sum.inr c)) ≠ 0 := by
    rw [eval_chi_mul_X]
    exact mul_ne_zero hχ hc
  obtain ⟨ε, hε, hS, hsmooth, hinj⟩ := hI M hM h1 τ z₀ hτ
  have hV : IsOpen (Metric.ball (0 : SiegelIndex g → ℂ) ε ×ˢ
      (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ))) :=
    Metric.isOpen_ball.prod isOpen_univ
  have hw₀ : ((0, z₀, 1, 1) : (SiegelIndex g → ℂ) × (Fin g → ℂ) × ℂ × ℂ) ∈
      Metric.ball (0 : SiegelIndex g → ℂ) ε ×ˢ (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ)) :=
    ⟨Metric.mem_ball_self hε, trivial⟩
  have hmaps : ∀ w ∈ Metric.ball (0 : SiegelIndex g → ℂ) ε ×ˢ
      (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ)),
      biconeChart M τ w ∈ zeroLocus ℂ (thetaBiconeIdeal g M) := fun w hw =>
    thetaBicone_subset_zeroLocus g M
      ⟨siegelChart τ w.1, hS w.1 (mem_ball_zero_iff.1 hw.1), w.2.1, w.2.2.1, w.2.2.2, rfl⟩
  obtain ⟨d, 𝒢, h𝒢, hD⟩ := hSmooth _ (thetaBiconeIdeal g M) (hDegreeOnePlacePrimes g M hM)
    (rename Sum.inl (chiProduct T) * X (Sum.inr c)) (biconeValue M τ z₀) hp hhp _
    (biconeChart M τ) _ _ hV hw₀ hsmooth hinj (biconeChart_base M τ z₀) hmaps
    (hC M hM h2 τ z₀ hτ ⟨c, hc⟩)
  refine ⟨d, 𝒢, rename Sum.inl (chiProduct T) * X (Sum.inr c), h𝒢, fun x hx hxh => ?_, hD⟩
  rw [eval_chi_mul_X] at hxh
  exact ⟨hx, ⟨T, hT, left_ne_zero_of_mul hxh⟩, ⟨c, right_ne_zero_of_mul hxh⟩⟩

end AbcNumberFields.ThetaHeights
