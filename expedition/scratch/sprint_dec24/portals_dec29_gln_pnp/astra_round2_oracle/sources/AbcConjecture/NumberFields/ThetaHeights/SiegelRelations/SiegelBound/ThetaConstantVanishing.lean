module
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.Statements.SiegelBound

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex MvPolynomial

private theorem isWeightedHomogeneous_rename_inl {g M k : ℕ}
    {G : MvPolynomial (Characteristic g M) ℂ} (hG : G.IsHomogeneous k) :
    (rename (Sum.inl : Characteristic g M → Characteristic g M ⊕ Frame g M)
      G).IsWeightedHomogeneous (thetaFrameWeight g M) k := by
  intro d hd
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ _ _ hd
  have h := hG hu
  simp only [Finsupp.weight_apply, Pi.one_apply] at h
  rw [Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (h := fun i c => c • thetaFrameWeight g M i)
    (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
  simpa [thetaFrameWeight] using h

private theorem aeval_elim_rename_inl {g M : ℕ} (G : MvPolynomial (Characteristic g M) ℂ)
    (u : Characteristic g M → ℂ) (v : Frame g M → ℂ) :
    aeval (Sum.elim u v) (rename Sum.inl G) = eval u G := by
  rw [aeval_rename]
  rfl

theorem nullSiegelVanishingOfFull_holds : NullSiegelVanishingOfFull := by
  intro hV g M hM hM0 L hL
  obtain ⟨ρ, hρ⟩ := hV g M hM hM0 L hL
  refine ⟨ρ, fun k G hk hG hF τ hτ => ?_⟩
  have key := hρ k (rename Sum.inl G) hk (isWeightedHomogeneous_rename_inl hG) (fun σ ζ hζ => by
    obtain ⟨a, ha, hs⟩ := hF σ ζ hζ
    exact ⟨a, ha, fun τ hτ => by rw [aeval_elim_rename_inl]; exact hs τ hτ⟩) τ hτ
  rwa [thetaFrameValue, aeval_elim_rename_inl] at key

end AbcNumberFields.ThetaHeights
