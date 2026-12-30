import AbcConjecture.NumberFields.Effective.Certificate.Defs
import AbcConjecture.NumberFields.UniformInequality.ExplicitBounds

namespace AbcNumberFields.Elimination

def elimBound (r m N : ℕ) : ℕ := (r * (m + 1) + 2) * N * (r * m).factorial * (N + 1) ^ (r * m)

def gridBound (d n M : ℕ) : ℕ := (n - 1).factorial * (2 * n * d * M + 1) ^ n

def classDegree (s m l : ℕ) : ℕ := elimBound 2 m (2 * (8 * (m + 1) ^ 2 * (l + s)))

def certificateDegree (l : ℕ) : ℕ := classDegree (E.Cert.cA + 2) (E.Cert.mOf l) l

end AbcNumberFields.Elimination

open MvPolynomial
noncomputable section
namespace AbcNumberFields.Elimination
open AbcFoundations.WittJets.WittPolynomials

def GridAt (d : ℕ) : Prop :=
  ∀ (n M p : ℕ) [Fact p.Prime], gridBound d n M < p → ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (θ : ℝ)
    (Q : O K (constDepth d n)), 0 < θ → Q ∈ weightedDegreeLE p _ K 1 (M * θ) →
    (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ gridBound d n M) → Q ∈ indGt _ K (auxiliaryPoint p K ω) 1 θ) → Q = 0

def SpanWith (B : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (d n M : ℕ) (p : ℕ) [Fact p.Prime], B d n M < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Ξ : ι → MvPolynomial (Fin d) ℤ) (e₀ : ℕ) (T : Finset ι) (N θ θ' : ℝ) (Q : O K dep),
      (∀ l, dep l ≤ n) → (∀ l, (Ξ l).totalDegree ≤ e₀) → 0 < θ → e₀ * N ≤ M * θ → Q ∈ weightedDegreeLE p dep K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B d n M) →
        Q ∈ indGt dep K (auxiliaryPoint p K fun l => eval ω (Ξ l)) (towerIndicator T) (θ' + θ)) →
      ∀ z : Fin d → ℤ, Q ∈ indGt dep K (auxiliaryPoint p K fun l => eval z (Ξ l)) (towerIndicator T) θ'

def ElimOver (p : ℕ) [Fact p.Prime] (K : Type) [Field K] : Prop :=
  ∀ (r m N : ℕ) (Q : O K (constDepth r (m + 1))) (γ : ℝ), 1 ≤ N → elimBound r m N < p → Q ≠ 0 → Q ∈ dEq p _ K 1 γ → γ ≤ N →
    ∃ (h : MvPolynomial (Fin r) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ elimBound r m N ∧
      bar p _ K h ∈ DerivativeIdeal₂ p (2 * (r * m) + 1 + r) Q

def Elim : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], ElimOver p K

def ClassNonzero (s m l : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] [CharP K p] (r : ℕ), r < p →
    ∃ P, P ≠ 0 ∧ P ∈ PolynomialClass p K m r l (8 * (m + 1) ^ 2 : ℕ) s

def CertificateOfClassNonzero : Prop := ∀ s m l : ℕ, 0 < s → ClassNonzero s m l → UniformInequality.HasCertificateAt (s + 1) l m (classDegree s m l)

end AbcNumberFields.Elimination
