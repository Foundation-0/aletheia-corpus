module
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.StabilizerOrbits

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

private lemma eps_eq_of_proportional {g N M : ℕ} {τ τ' : Matrix (Fin g) (Fin g) ℂ}
    {ε : Characteristic g M → ℂ} {κ lam : ℂ} (hκ : κ ≠ 0)
    (hcls : ∀ c c', SameClass M N c c' → ε c = ε c')
    (hnz : ∀ c, ∃ c', SameClass M N c c' ∧ thetaConstant M τ c' ≠ 0)
    (hform : ∀ c, thetaConstant M τ' c = κ * ε c * thetaConstant M τ c)
    (hprop : thetaConstant M τ' = lam • thetaConstant M τ) (c : Characteristic g M) :
    ε c = lam / κ := by
  obtain ⟨c', hcc', hne⟩ := hnz c
  have h1 := hform c'
  rw [hprop, Pi.smul_apply, smul_eq_mul] at h1
  have h2 : lam = κ * ε c' := mul_right_cancel₀ hne h1
  rw [hcls c c' hcc', h2, mul_div_cancel_left₀ _ hκ]

theorem congruentThetaNullsScalarOf_holds : CongruentThetaNullsScalarOf := by
  intro hform hnz g N hN
  obtain ⟨K, hK, hKM⟩ := hform g N hN
  refine ⟨K, hK, fun M hM hKdvd hNdvd γ τ hγ hcong hτ hprop => ?_⟩
  obtain ⟨ε, -, hcls, hκ⟩ := hKM M hM hKdvd hNdvd γ hγ hcong
  obtain ⟨lam, hlam, hlamτ⟩ := hprop
  obtain ⟨κ, hκ0, hκτ⟩ := hκ τ hτ
  have heps : ∀ c, ε c = lam / κ := eps_eq_of_proportional hκ0 hcls
    (fun c => hnz g N M τ c hN hM hNdvd hτ) hκτ hlamτ
  refine ⟨hγ, fun σ hσ => ?_⟩
  obtain ⟨κσ, hκσ0, hκσ⟩ := hκ σ hσ
  refine ⟨κσ * (lam / κ), mul_ne_zero hκσ0 (div_ne_zero hlam hκ0), ?_⟩
  funext c
  rw [hκσ c, heps c, Pi.smul_apply, smul_eq_mul]

end AbcNumberFields.ThetaHeights
