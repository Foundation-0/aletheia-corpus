module

public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.Statements.SiegelBound

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex MvPolynomial

private lemma siegelHolomorphic_const_mul {g : ℕ} (a : ℂ) {F : Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : SiegelHolomorphic F) : SiegelHolomorphic (fun τ => a * F τ) :=
  fun τ hτ D => (hF τ hτ D).const_mul a

private lemma siegel_mem_siegelDomain {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) :
    τ ∈ siegelDomain g := by
  have hT : τᵀ = τ := hτ.1
  have h : (τ + τᵀ).map Complex.im = τ.map Complex.im + τ.map Complex.im := by
    rw [hT]
    ext i j
    simp
  show ((τ + τᵀ).map Complex.im).PosDef
  rw [h]
  exact hτ.2.add hτ.2

private lemma twistValue_regular (hG : GeneratorsRegular) {g M : ℕ}
    (σ : Characteristic g M ≃ Characteristic g M) (ζ : Characteristic g M → ℂ)
    (s : Characteristic g M ⊕ Frame g M) :
    SiegelHolomorphic (fun τ => twistValue σ ζ τ s) ∧
      ContinuousOn (fun τ => twistValue σ ζ τ s) (siegelDomain g) := by
  rcases s with c | f
  · obtain ⟨h₁, h₂⟩ := (hG g M).1 (σ c)
    exact ⟨siegelHolomorphic_const_mul (ζ c) h₁, continuousOn_const.mul h₂⟩
  · obtain ⟨h₁, h₂⟩ := (hG g M).2 (fun s => σ (f s))
    exact ⟨siegelHolomorphic_const_mul (∏ s, ζ (f s)) h₁, continuousOn_const.mul h₂⟩

theorem twistContinuousOf_holds : TwistContinuousOf := by
  intro hG hP g M σ ζ G
  have h := (hP g (Characteristic g M ⊕ Frame g M) (fun s τ => twistValue σ ζ τ s)
    (twistValue_regular hG σ ζ) G).2
  exact h.mono fun τ hτ => siegel_mem_siegelDomain hτ

end AbcNumberFields.ThetaHeights
