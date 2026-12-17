/- Reading edition
Defines evaluation maps, size bounds and monic-root bounds for polynomials over algebraic
integers. It states chart integrality and Wronskian Jacobian bound hypotheses and records
their derivation from a reduction bridge.
-/

import P.PureShimura.Z.ZeroLocusIndependenceAndGrowth
import P.PureShimura.I.IntegralLinearCombinationExistence

set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModelValuationsAndHeights.H
open MvPolynomial W V K
open BoundedIntegralClosure (AlgebraicIntegers)
open Siegel2.F (AlgNumbers)

section
variable {κ : Type} [Fintype κ]
abbrev evalAlgebraic (v : κ → ℂ) : MvPolynomial κ AlgebraicIntegers →+* ℂ := eval₂Hom AlgebraicIntegers.subtype v
abbrev evalConjugate (σ : ℂ ≃+* ℂ) (v : κ → ℂ) : MvPolynomial κ AlgebraicIntegers →+* ℂ := eval₂Hom (σ.toRingHom.comp AlgebraicIntegers.subtype) v
def SizeAtMost2 (B : ℝ) (Q : ℕ) (f : MvPolynomial κ AlgebraicIntegers) : Prop := f.totalDegree ≤ Q ∧ ∀ σ v, ‖evalConjugate σ v f‖ ≤ Real.exp B * (1 + ‖v‖) ^ Q
def IntegralRootBound (B : ℝ) (k : ℕ) (a : ℂ) (x : κ → ℂ) : Prop := ∃ P : Polynomial (MvPolynomial κ AlgebraicIntegers), P.Monic ∧ P.eval₂ (evalAlgebraic x) a = 0 ∧
  ∀ σ v t, P.eval₂ (evalConjugate σ v) t = 0 → ‖t‖ ≤ Real.exp B * (1 + ‖v‖) ^ k
end
def EmbeddingValuationEquidistribution : Prop := ∀ e n, ∃ c : ℕ, ∀ (κ Λ : Type) [Fintype κ] [Fintype Λ] (ω : κ → ℂ) (j : Fin e → κ) (Q k k' : ℕ) (B : ℝ)
  (a a' p h : MvPolynomial κ AlgebraicIntegers) (b b' : Λ → MvPolynomial κ AlgebraicIntegers), Fintype.card κ ≤ n → Fintype.card Λ ≤ Q → k ≤ Q → 0 < k → 0 ≤ B →
  AlgebraicIndependent AlgNumbers (ω ∘ j) → (∀ o, firstRadius Q (ω ∘ j) (ω o) ∧ IntegralRootBound B Q (ω o) (ω ∘ j)) → SizeAtMost2 B Q a → SizeAtMost2 B Q a' → evalAlgebraic ω a' ≠ 0 →
  evalAlgebraic ω p ≠ 0 → (∀ l, SizeAtMost2 B Q (b l) ∧ SizeAtMost2 B Q (b' l) ∧ evalAlgebraic ω (b' l) ≠ 0) →
  (∀ i, ∃ l l', evalAlgebraic ω (b l') ≠ 0 ∧ (evalAlgebraic ω (b l') / evalAlgebraic ω (b' l') - evalAlgebraic ω (b l) / evalAlgebraic ω (b' l)) * ω (j i) = evalAlgebraic ω (b l') / evalAlgebraic ω (b' l')) →
  (∀ N₀, ∃ N ≥ N₀, ∃ K ≥ 0, ∀ v ∈ paddedTensor ω, evalAlgebraic v a' ≠ 0 → evalAlgebraic v p ≠ 0 → ∀ ρ : ℝ, 1 ≤ ρ →
    (∀ l, evalAlgebraic v (b' l) ≠ 0 ∧ ‖evalAlgebraic v (b l) / evalAlgebraic v (b' l)‖ ≤ ρ) →
      ‖evalAlgebraic v a / evalAlgebraic v a'‖ ^ N * ‖evalAlgebraic v p‖ ≤ K * ρ ^ (k * N + k') * ‖evalAlgebraic v h‖) →
  ∃ d, d ≠ 0 ∧ IsBoundedAlgebraic ((Q + B + 2) ^ c) d ∧ Le ((Q + B + 2) ^ c) k (d * (evalAlgebraic ω a / evalAlgebraic ω a'))
    fun o : Option Λ => o.elim 1 fun l => evalAlgebraic ω (b l) / evalAlgebraic ω (b' l)
def extendProfiles {e : ℕ} (s : Fin (e + 1) → ℂ) (j : Fin e) : ℂ := s j.succ / s 0
def ChartIntegralityStatement : Prop := forAllCoordinateEmbeddings fun c D _ M w z Δ => ∀ A (M' k : ℕ) a y, IntegralOverCoordinates z A → 0 < M' → M ∣ M' → D.IsAutomorphicForm M' (w * k) a →
  zeroLocus4 D.X (fun x (o : Option _) => o.elim (a x) (linearCoordinates z A x)) y → linearCoordinates z A y 0 ≠ 0 ∧ AlgebraicIndependent AlgNumbers (extendProfiles (linearCoordinates z A y)) ∧
    (IsIntegral (codeBit_closed (extendProfiles (linearCoordinates z A y))) (a y / linearCoordinates z A y 0 ^ k) → firstRadius ((Δ + M' + k + 2) ^ c) (extendProfiles (linearCoordinates z A y)) (a y / linearCoordinates z A y 0 ^ k) ∧
      Int (Set.univ : Set Unit) AlgNumbers k (fun _ => a y / linearCoordinates z A y 0 ^ k) fun _ => (Fin.cons 1 (extendProfiles (linearCoordinates z A y)) : Fin (domainComplexDimension D + 1) → ℂ))
def ChartIntegralityFromBridge : Prop := ModelChartReductionBridge → ChartIntegralityStatement

section
variable {e : ℕ} (q : Fin e → MvPolynomial (Fin e) AlgebraicIntegers) (x : Fin e → ℂ)
def IsRootTuple (f : Fin e → ℂ) : Prop := ∀ j, evalAlgebraic (x + Pi.single j (f j)) (q j) = 0
def HeightBoundedAtRoots (B : ℝ) (w : ℕ) (a : ℂ) : Prop := (∀ O : ValuationSubring ℂ, ∃ f, IsRootTuple q x f ∧ a * (∏ j, f j) ^ w ∈ O) ∧
  ∀ φ : ℂ ≃+* ℂ, ∃ f, IsRootTuple q x f ∧ ‖φ (a * (∏ j, f j) ^ w)‖ ≤ Real.exp B
end
def WronskianJacobianBound : Prop := ∀ (D : Datum2) (M w : ℕ) β (s : Vec2 D.n ℝ → Fin (domainComplexDimension D + 1) → ℂ) a (𝒰 : Set _) (N : ℕ), 0 < M → 3 ∣ M → ExpansionTermIndex D β →
  (∀ j, D.IsAutomorphicForm M w (s · j)) → D.IsAutomorphicForm M w a → IsCoveringMapOn (fun p : D.X × ℂˣ => (p.2 : ℂ) • s p.1) 𝒰 →
  (∀ y ∈ D.X, ∀ l : ℂ, l • s y ∈ 𝒰 → directionalJetDet D β s y ≠ 0) → ∃ K ≥ 0, ∀ y ∈ D.X, ∀ ψ : (Fin (domainComplexDimension D) → ℂ) → Fin (domainComplexDimension D) → ℂ, s y 0 ≠ 0 →
    ψ 0 = extendProfiles (s y) → DifferentiableOn ℂ ψ (Metric.ball 0 1) → (∀ v ∈ Metric.ball 0 1, Fin.cons 1 (ψ v) ∈ 𝒰) →
      ‖a y‖ ^ (N * (domainComplexDimension D + 1)) * ‖s y 0 ^ (domainComplexDimension D + 1) * (fderiv ℂ ψ 0).det‖ ^ (w * (N + 1) * (domainComplexDimension D + 1) + 1) ≤
        K * ‖directionalJetDet D β s y‖ ^ (w * (N + 1) * (domainComplexDimension D + 1))
def WronskianBoundFromBridge : Prop := ModelChartReductionBridge → SubdataAndModularForms.QuotientGrowthBound → ChartBallJacobianDetBound → WronskianJacobianBound

end PureShimura2.ModelValuationsAndHeights.H
