import AbcConjecture.NumberFields.Foundations.UniformReduction

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.BlockC
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial
open AbcFoundations.WittJets (LatticeWord relativeFinrank)

def szC (k : ℕ) : ℕ := 2 ^ 2 ^ 2 ^ (k + 4)

def iteratedQuadraticBound : ℕ → ℕ → ℕ
  | 0, _ => 0
  | l + 1, M => 2 * M + iteratedQuadraticBound l (8 * (2 * M + 1) ^ 2)

def gridSizeBound (d n M : ℕ) : ℕ := iteratedQuadraticBound (n * d) M

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ]

def CalcHyp (s k Q : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  (∀ l, lp (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) ∧
  (∀ i, Slow k Q J (ρ i) ∧ eval z (ρ i) = 0) ∧
  (∀ j < s, (∀ f, Slow k Q J (u j f) ∧ g j f ≤ k ∧ 0 < eval z (u j f) ∧
        lp (eval z (u j f)) ≤ J / 4) ∧ Pairwise (fun f f' => IsCoprime (eval z (u j f)) (eval z (u j f'))) ∧
      0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f, g j f * (lp (eval z (u j f)) / J))

def CalculusConclusionAtPrime (n s k p : ℕ) [Fact p.Prime] (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  ∀ F ∈ null p (JetTheory.Kb p) n k (fun i => aeval (uni p (fun _ : ι => n) (JetTheory.Kb p)) (ρ i)) τ γ
        (fun j f => bar p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f) s,
        ev (JetTheory.Kb p) (fun _ : ι => n) (auxiliaryPoint p (JetTheory.Kb p) z) F = 0
end

section
variable {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ) (y : V → ι → ℤ)

def LetterAnnihilatedPolynomials : Letter ι V → Submodule (JetTheory.Kb p) (PolynomialsDegreeLT p dep (JetTheory.Kb p) N)
  | .t z T θ => (indGt dep _ (auxiliaryPoint p _ (y z)) (towerIndicator T) (θ * N)).comap (PolynomialsDegreeLT p dep (JetTheory.Kb p) N).subtype
  | .c ω γ => (weightedDegreeLT p dep _ (fun l => (ω l : ℝ)) (γ * N)).comap (PolynomialsDegreeLT p dep (JetTheory.Kb p) N).subtype

def WordSpace₂ : LatticeWord (Letter ι V) → Submodule (JetTheory.Kb p) (PolynomialsDegreeLT p dep (JetTheory.Kb p) N)
  | .atom a => LetterAnnihilatedPolynomials p dep N y a
  | .sup x x' => WordSpace₂ x ⊓ WordSpace₂ x'
  | .inf x x' => WordSpace₂ x ⊔ WordSpace₂ x'
end

end AbcNumberFields.BlockC
