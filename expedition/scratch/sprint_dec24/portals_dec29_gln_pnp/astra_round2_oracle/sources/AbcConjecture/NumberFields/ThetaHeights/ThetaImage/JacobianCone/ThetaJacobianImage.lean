module

public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.JacobianCone.Statement

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex MvPolynomial

private theorem siegel_I_smul_one (g : ℕ) : Siegel (I • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
  refine ⟨(Matrix.isSymm_one).smul I, ?_⟩
  have h : (I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  rw [h]
  exact Matrix.PosDef.one

private theorem thetaFrameValue_mem_jacobianCone {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel τ) : thetaFrameValue M τ ∈ jacobianCone g M := by
  refine ⟨τ, hτ, 1, ?_⟩
  funext y
  cases y <;> simp [thetaFrameValue]

private theorem eval_rename_chiProduct {g M : ℕ} (T : Finset (Characteristic g M))
    (x : Characteristic g M ⊕ Frame g M → ℂ) :
    eval x (rename Sum.inl (chiProduct T)) = eval (fun c => x (Sum.inl c)) (chiProduct T) := by
  rw [eval_rename]
  rfl

theorem thetaJacobianImageOf_holds : ThetaJacobianImageOf := by
  intro hImg hChi g
  obtain ⟨M₀, hM₀, hM⟩ := hImg g
  refine ⟨4 * M₀, by omega, fun M hMpos hdvd => ?_⟩
  have h4 : 4 ∣ M := dvd_trans (dvd_mul_right 4 M₀) hdvd
  have hM₀M : M₀ ∣ M := dvd_trans (dvd_mul_left M₀ 4) hdvd
  obtain ⟨T, hT, hTne⟩ := hChi g M hMpos h4 _ (siegel_I_smul_one g)
  refine ⟨rename Sum.inl (chiProduct T), ⟨_, siegel_I_smul_one g, ?_⟩, fun x hx hxh => ?_⟩
  · rw [eval_rename_chiProduct]
    exact hTne
  · have hz : x ∈ zeroLocus ℂ (jacobianConeIdeal g M) := by
      intro p hp
      change eval x p = 0
      exact hx p fun τ hτ => hp _ (thetaFrameValue_mem_jacobianCone (M := M) hτ)
    rw [eval_rename_chiProduct] at hxh
    obtain ⟨τ, hτ, s, hs⟩ := hM M hMpos hM₀M x hz ⟨T, hT, hxh⟩
    exact ⟨τ, hτ, s, hs⟩

end AbcNumberFields.ThetaHeights
