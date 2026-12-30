module
public import AbcConjecture.NumberFields.ThetaHeights.Torus.Statement

@[expose] public section

namespace AbcNumberFields.ThetaHeights

open Matrix

theorem nullMapCongruentTwoOf_holds : NullMapCongruentTwoOf := by
  intro hB hE hLift hInj hJ g
  obtain ⟨K, hK, hE'⟩ := hE g
  refine ⟨K, hK, fun M hM hdiv τ τ' hτ hτ' hprop => ?_⟩
  have h2 : 2 ∣ M := dvd_trans ⟨K, rfl⟩ hdiv
  have hKM : K ∣ M := dvd_trans ⟨2, by ring⟩ hdiv
  have htors := fun p q => hB g 2 M τ τ' p q hM h2 hτ.1 hτ'.1 hprop
  obtain ⟨R, b, hF'⟩ := hLift g τ τ' hτ hτ' (hE' M hM hKM τ τ' hτ hτ' htors)
  have hlab : ∀ p q, ∃ p' q' : Fin g → ℤ, R *ᵥ torsionPoint τ M p q + b =
      torsionPoint τ' M p q + ((2 : ℕ) : ℂ) • latticePoint τ' p' q' := by
    intro p q
    obtain ⟨κ₁, hκ₁, e₁⟩ := hF' (torsionPoint τ M p q)
    obtain ⟨κ₂, hκ₂, e₂⟩ := htors p q
    rw [Nat.cast_ofNat]
    refine hInj g τ' _ _ hτ' ⟨κ₁ / κ₂, div_ne_zero hκ₁ hκ₂, ?_⟩
    rw [e₁, e₂, smul_smul, div_mul_cancel₀ _ hκ₂]
  exact hJ g M τ τ' R b hM h2 hτ hτ' hF' hlab

end AbcNumberFields.ThetaHeights
