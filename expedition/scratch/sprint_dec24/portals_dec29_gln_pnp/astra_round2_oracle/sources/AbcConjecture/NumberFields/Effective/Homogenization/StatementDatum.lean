import AbcConjecture.NumberFields.Effective.Homogenization.Defs

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Homog
open AbcFoundations MvPolynomial

def HShape : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  Fintype.card (Tw' ι φ s) ≤ kH k ∧ Fintype.card (Rl' κ φ s) ≤ kH k ∧ Fintype.card φ ≤ kH k ∧ n ≤ kH k ∧ s ≤ kH k ∧
    k < kH k ∧ 1 ≤ k

def HomogenisedDatumHypotheses : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (Qc : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ), 0 < J → BlockC.CalcHyp s k Qc J z ρ u g τ γ → M ≠ 0 → lp M ≤ k * J →
  (∀ l, 0 ≤ tau' (s := s) n k τ u l ∧ tau' (s := s) n k τ u l ≤ 1 / 4) ∧
  (∀ j < s, (∀ f, g j f ≤ kH k ∧ 0 < eval z (u j f) ∧ eval z (u j f) ∣ M' s z u M ∧
      lp (eval z (u j f)) ≤ (scH k * J) / 4) ∧
    Pairwise (fun f f' => IsCoprime (eval z (u j f)) (eval z (u j f'))) ∧ 0 ≤ gam' k γ j ∧
    gam' k γ j + 1 / (kH k : ℝ) ≤ ∑ f, g j f * (lp (eval z (u j f)) / (scH k * J))) ∧
  M' s z u M ≠ 0 ∧ lp (M' s z u M) ≤ (kH k : ℝ) * (scH k * J)

def HVa : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (Qc Q' : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (q : ℕ), ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 : ℕ) ≤ J → Q' + 1 ≤ Qc →
    BlockC.CalcHyp s k Qc J z ρ u g τ γ → q.Prime → (q : ℝ) ≤ 2 * (scH k * J) ^ 10 →
  ∀ l : Tw' ι φ s, e' n k q J τ z u l * Real.log q ≤ tau' n k τ u l * (scH k * J) ∧
    Q' * (lp (y' n k q J z u l) - e' n k q J τ z u l * Real.log q) ≤ scH k * J

def HVb : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (Qc Q' : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (q : ℕ), ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 : ℕ) ≤ J → Q' + 1 ≤ Qc →
    BlockC.CalcHyp s k Qc J z ρ u g τ γ → q.Prime → (q : ℝ) ≤ 2 * (scH k * J) ^ 10 →
  (∀ i : Rl' κ φ s, Slow (kH k) Q' (scH k * J) (rho' n k τ ρ u i) ∧
    aeval (fun l => (y' n k q J z u l : ℚ) / (q : ℚ) ^ e' n k q J τ z u l) (rho' n k τ ρ u i) = 0) ∧
  ∀ j < s, ∀ f, y' n k q J z u (pl' s j f) = eval z (u j f)

def HKill : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (Qc : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (q : ℕ), 0 < J → BlockC.CalcHyp s k Qc J z ρ u g τ γ →
    ∀ (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ q →
    (∀ z', Reps q ((p : ℤ) ^ n) (y' n k q J z u) (e' n k q J τ z u) z' →
      BlockC.CalculusConclusionAtPrime n s (kH k) p z' (rho' n k τ ρ u) (fun j f => X (pl' s j f)) g (tau' n k τ u) (gam' k γ)) →
    BlockC.CalculusConclusionAtPrime n s k p z ρ u g τ γ

end AbcNumberFields.E.Homog
