module
public import AbcConjecture.NumberFields.Vojta.TripleExponential.Descent

@[expose] public section

noncomputable section
namespace AbcNumberFields.Extra.Towers.Descent
open MvPolynomial AbcVojtaHyperbolicity Height AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.Four AbcNumberFields.TorusTowers
open Fintype (card)

def TangentQuotients : Prop := Leaf TangentQuot

def InitialLocus : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ)
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (x : σ ⊕ Fin r → ℚ) (v : σ → σ ⊕ Fin r → ℚ),
  (∀ i, Bounded g (ρ i)) → (∀ l, x l ≠ 0) → Tangent ρ x v →
    ∃ (𝓛 : Locus σ r) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ), 𝓛.Size g ∧ 𝓛.At x (Matrix.of v) A ∧
      𝓛.s = card σ ∧ 𝓛.height = 1 ∧ ∀ i, 𝓛.ρ i = rename .inr (ρ i)

def DescentRatios : Prop := ∀ M K : ℕ, 10 ≤ M → ∃ (B : ℕ → ℝ) (Q : ℕ → ℕ), B 0 ≤ 2 ^ M ^ (2 * K + 2) ∧
  (∀ k ≤ K, (M : ℝ) < B k) ∧ ∀ k < K, ((Q k : ℝ) + 2) ^ M * (1 + 2 ^ M) ≤ B k ∧
    (1 + M * 2 ^ M) / B k + M / ((Q k : ℝ) + 1) ≤ 1 / B (k + 1)

def DescentStep : Prop := ∀ (a : ℕ) (G : ℕ → ℕ), IsMonotoneDominating a G → (NormalFields a G fun g => 2 ^ G g) → TorusInequality a G →
  NextLocus a G → ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r K k δ l y g Q : ℕ) (𝓛 : Locus σ r)
  (x : σ ⊕ Fin r → ℚ) (V : Matrix σ (σ ⊕ Fin r) ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ) (H : ℝ),
  0 < r → 0 < 𝓛.s → 0 < k → card σ + r ≤ K →
  (∀ i, ∃ f : MvPolynomial (σ ⊕ Fin r) ℤ, 𝓛.ρ i = rename .inr f ∧ f.totalDegree ≤ 2 ^ δ) →
  (K + 1) * (2 * l + δ + 10 * K + 20) ≤ 2 ^ y → 100 * k * (K + 1) ^ 2 * (y + K + 1) ≤ l → 2 ^ (l + 1) ≤ a →
  𝓛.Size g → 𝓛.At x V A → ∑ i, logHeight₁ (x i) = H → LatticeGain x V (H / k) →
  ((Q : ℝ) + 2) ^ G (G g) * (1 + 2 ^ G g) * 𝓛.height ≤ H →
    Exceptional (2 ^ G g) (x ∘ .inl) ∨ ∃ (𝓛' : Locus σ r) (A' : Matrix (Fin 𝓛'.s) (σ ⊕ Fin r) ℚ),
      𝓛'.Size (G^[3] g) ∧ 𝓛'.At x V A' ∧ 𝓛'.s < 𝓛.s ∧ (∀ i f, 𝓛.ρ i = rename .inr f → 𝓛'.ρ i = rename .inr f) ∧
      𝓛'.height ≤ 𝓛.height + G^[3] g * max (2 ^ G g * 𝓛.height) (H / ((Q : ℝ) + 1))

def ViolatorOfSteps : Prop := InitialLocus → DescentRatios → DescentStep → TorusViolatorOf

end AbcNumberFields.Extra.Towers.Descent
