import AbcConjecture.NumberFields.Calculus.Defs

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.BlockC
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial
open AbcFoundations.WittJets (LatticeWord relativeFinrank)

theorem one_le_sizeBound (k : ℕ) : 1 ≤ szC k := Nat.one_le_two_pow

def UniformCalculusStatement (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) : Prop :=
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
    ∃ 𝒯 : List Template, (∀ T ∈ 𝒯, T.IsWellFormedTemplate ∧ k < T.k ∧ T.k ≤ szC k) ∧
      ∀ (Q : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
        (τ : ι → ℝ) (γ : ℕ → ℝ), (((Q + 1) * szC k : ℕ) : ℝ) ≤ J → CalcHyp s k ((Q + 1) * szC k) J z ρ u g τ γ →
        ∃ T ∈ 𝒯, ∃ y : T.V → T.ι → ℤ, T.Val Q J y ∧
          ∀ (p : ℕ) [Fact p.Prime] (N : ℝ), T.k < p → T.k ≤ N → N ^ 3 ≤ p →
            T.RulesAt p N y (fun v l => lp (y v l) / J) → CalculusConclusionAtPrime n s k p z ρ u g τ γ

theorem calcOf_of (h : ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), UniformCalculusStatement ι κ φ n s k) :
    CalcOf szC := by
  intro ι κ φ _ _ _ n s k h1 h2 h3 h4 h5 h6
  obtain ⟨𝒯, hwf, hread⟩ := h ι κ φ n s k h1 h2 h3 h4 h5 h6
  refine ⟨𝒯, fun T hT => ⟨(hwf T hT).1, (hwf T hT).2.2⟩, fun J₀ Q hH => ?_⟩
  intro J z ρ u g τ γ M hJ hz hρ hu hM hMl
  have h1k := one_le_sizeBound k
  have hJ0n : J₀ ≤ (J₀ + Q + 1) * szC k := by
    have := Nat.le_mul_of_pos_right (J₀ + Q + 1) h1k
    omega
  have hJQn : (Q + 1) * szC k ≤ (J₀ + Q + 1) * szC k := Nat.mul_le_mul_right _ (by omega)
  have hJ0 : (J₀ : ℝ) ≤ J := le_trans (by exact_mod_cast hJ0n) hJ
  have hJQ : (((Q + 1) * szC k : ℕ) : ℝ) ≤ J := le_trans (by exact_mod_cast hJQn) hJ
  have hJnn : (0 : ℝ) ≤ J := le_trans (by positivity) hJQ
  obtain ⟨T, hT, y, hV, hK⟩ := hread Q J z ρ u g τ γ hJQ ⟨hz, hρ, hu⟩
  obtain ⟨_, hkT, _⟩ := hwf T hT
  have hMl' : lp M ≤ T.k * J :=
    le_trans hMl (mul_le_mul_of_nonneg_right (by exact_mod_cast hkT.le) hJnn)
  obtain ⟨p, hp, N, hpM, hTp, hN, hN3, hr⟩ := hH T hT J hJ0 y hV M hM hMl'
  exact ⟨p, hp, hpM, lt_trans hkT hTp, hK p N hTp hN hN3 hr⟩

end AbcNumberFields.BlockC
