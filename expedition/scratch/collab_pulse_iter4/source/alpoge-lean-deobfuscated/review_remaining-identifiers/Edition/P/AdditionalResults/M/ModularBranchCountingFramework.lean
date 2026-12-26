/- Reading edition
States the framework for counting isogenous points on curves, covering uniqueness and
existence of modular branches, periodicity, zero-count bounds for polynomial evaluations,
curve models, and final assembly implications.
-/

import Mathlib
import P.AdditionalResults.A.AlgebraicFunctionAnalyticEstimates

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EffectiveZilberPink

open Metric Polynomial ModularUnlikelyIntersections ModularUnlikelyIntersections.H

noncomputable section

def InFundamentalDomain (z : ℂ) : Prop := 0 < z.im ∧ |z.re| ≤ 1 / 2 ∧ 1 ≤ ‖z‖
def generatedLieSubmodule : Prop :=
  (∀ z : ℂ, 2 ≤ z.im → 2 * Real.pi * z.im - 10 ≤ Real.log ‖jComplex z‖) ∧
  (∀ z : ℂ, 2 ≤ z.im → ‖jComplex z‖ ≤ ‖deriv jComplex z‖) ∧
  (∀ z ∈ upperHalf, jComplex z ≠ 0 → jComplex z ≠ 1728 → deriv jComplex z ≠ 0) ∧
  (∀ x : ℂ, ∃ z, InFundamentalDomain z ∧ jComplex z = x) ∧
  (∀ z ∈ upperHalf, hBSize z ≠ 0) ∧ DifferentiableOn ℂ hBSize upperHalf ∧ ∀ z ∈ upperHalf, ∀ e : ℤ, hBSize (z + e) = hBSize z
def weightedSimplex (G : ℂ[X][X]) (S : Finset ℂ) : Prop :=
  ∀ t, t ∉ S → (∀ l, G.coeff l ≠ 0 → (G.coeff l).eval t ≠ 0) ∧ evalEval t 0 G ≠ 0 ∧
    evalEval t 1728 G ≠ 0 ∧ ∀ y, evalEval t y G = 0 → evalEval t y (derivative G) ≠ 0
def bivariateToMvPolynomial {n : ℕ} (i k : Fin n) (G : ℂ[X][X]) : MvPolynomial (Fin n) ℂ :=
  G.eval₂ (Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin n) ℂ)).toRingHom (MvPolynomial.X k)
def hWLe3 : Prop :=
  ∀ (n δ : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)) (i k : Fin n), p.IsPrime → BoundedAlgebraicDegree δ p → i ≠ k →
    (∀ a : ℂ, MvPolynomial.X i - MvPolynomial.C a ∉ p) →
    (∀ a : ℂ, MvPolynomial.X k - MvPolynomial.C a ∉ p) →
      ∃ (G : ℂ[X][X]) (S : Finset ℂ), IsBoundedDegreePoly δ G ∧ bivariateToMvPolynomial i k G ∈ p ∧ S.card ≤ 5 * (δ + 1) ^ 2 ∧
        weightedSimplex G S ∧ ∀ t : ℂ, G.map (evalRingHom t) ≠ 0
def hPowDiv2 : Prop :=
  ∀ (Ω : Set ℂ) (Z : ℂ → ℂ → Prop), IsOpen Ω → Convex ℝ Ω →
    (∀ a ∈ Ω, ∃ r > 0, ball a r ⊆ Ω ∧ ∀ u ∈ ball a r, ∀ v, Z u v →
      ∃ s : ℂ → ℂ, DifferentiableOn ℂ s (ball a r) ∧ s u = v ∧ ∀ w ∈ ball a r, Z w (s w)) →
    (∀ (O : Set ℂ) (s s' : ℂ → ℂ), IsOpen O → IsPreconnected O → O ⊆ Ω →
      DifferentiableOn ℂ s O → DifferentiableOn ℂ s' O → (∀ w ∈ O, Z w (s w)) →
      (∀ w ∈ O, Z w (s' w)) → (∃ u ∈ O, s u = s' u) → ∀ w ∈ O, s w = s' w) →
    ∀ u ∈ Ω, ∀ v, Z u v → ∃ s : ℂ → ℂ, DifferentiableOn ℂ s Ω ∧ s u = v ∧ ∀ w ∈ Ω, Z w (s w)
def BranchUniqueness : Prop :=
  ∀ (G : ℂ[X][X]) (S : Finset ℂ) (AdmissibleSubspaceSequence : ℂ → ℂ) (Ω : Set ℂ) (β β' : ℂ → ℂ), weightedSimplex G S → IsOpen Ω →
    IsPreconnected Ω → DifferentiableOn ℂ AdmissibleSubspaceSequence Ω → (∀ u ∈ Ω, AdmissibleSubspaceSequence u ∉ S) → IsModularBranch G AdmissibleSubspaceSequence Ω β →
    IsModularBranch G AdmissibleSubspaceSequence Ω β' →
      ((∃ u ∈ Ω, β u = β' u) → ∀ u ∈ Ω, β u = β' u) ∧
      ((∃ u ∈ Ω, jComplex (β u) = jComplex (β' u)) →
        ∃ γ : Matrix.SpecialLinearGroup (Fin 2) ℤ, ∀ u ∈ Ω, β' u = mobius_action γ (β u))
def BranchExistence : Prop :=
  ∀ (G : ℂ[X][X]) (S : Finset ℂ) (AdmissibleSubspaceSequence : ℂ → ℂ) (Ω : Set ℂ), weightedSimplex G S → IsOpen Ω → Convex ℝ Ω →
    DifferentiableOn ℂ AdmissibleSubspaceSequence Ω → (∀ u ∈ Ω, AdmissibleSubspaceSequence u ∉ S) → ∀ u ∈ Ω, ∀ z ∈ upperHalf,
      evalEval (AdmissibleSubspaceSequence u) (jComplex z) G = 0 → ∃ β, IsModularBranch G AdmissibleSubspaceSequence Ω β ∧ β u = z
def hLtMulDivSucc : Prop :=
  ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)) (i : Fin n) (G : Fin n → ℂ[X][X]) (Ω : Set ℂ)
    (x : ℂ → Fin n → ℂ) (u₀ : ℂ), p.IsPrime → (∀ a : ℂ, MvPolynomial.X i - MvPolynomial.C a ∉ p) →
    (∀ k, k ≠ i → bivariateToMvPolynomial i k (G k) ∈ p) → IsOpen Ω → IsPreconnected Ω → u₀ ∈ Ω →
    (∀ k, DifferentiableOn ℂ (fun u => x u k) Ω) →
    (∀ k, k ≠ i → ∀ u ∈ Ω, evalEval (x u i) (x u k) (G k) = 0) →
    (∀ k, k ≠ i → evalEval (x u₀ i) (x u₀ k) (derivative (G k)) ≠ 0) → x u₀ ∈ complexZeroLocus p →
      ∀ u ∈ Ω, x u ∈ complexZeroLocus p
def HyperbolicDistortionBounds : Prop :=
  (∀ (β : ℂ → ℂ) (c : ℂ) (R : ℝ), 0 < R → DifferentiableOn ℂ β (ball c R) →
    (∀ u ∈ ball c R, β u ∈ upperHalf) → ‖deriv β c‖ ≤ 2 * (β c).im / R ∧
      ∀ u, ‖u - c‖ ≤ R / 2 → ‖β u - β c‖ ≤ 4 * (‖u - c‖ / R) * (β c).im) ∧
  (∀ (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : ℂ), InFundamentalDomain z → ‖mobius_action γ z - z‖ ≤ z.im / 100 →
    ∃ e : ℤ, ∀ w ∈ upperHalf, mobius_action (γ ^ 12) w = w + e) ∧
  ∀ (m : ℕ) (s u₀ : ℂ), 1 ≤ m → ∃ L : ℂ → ℂ,
    DifferentiableOn ℂ L (ball (s + expTwoPiI (m * u₀)) (‖expTwoPiI (m * u₀)‖ / 2)) ∧
    (∀ t ∈ ball (s + expTwoPiI (m * u₀)) (‖expTwoPiI (m * u₀)‖ / 2), s + expTwoPiI (m * L t) = t ∧
      ‖L t - u₀‖ ≤ ‖t - (s + expTwoPiI (m * u₀))‖ / ‖expTwoPiI (m * u₀)‖ / (4 * m)) ∧
    ∀ u, ‖u - u₀‖ ≤ 1 / (64 * m) → L (s + expTwoPiI (m * u)) = u ∧
      ‖expTwoPiI (m * u) - expTwoPiI (m * u₀)‖ ≤ ‖expTwoPiI (m * u₀)‖ / 4
def InBoundedRegion (M : ℕ) (z : ℂ) : Prop := 1 / 2 ≤ z.im ∧ |z.re| ≤ T 3 M
def BranchStaysBounded : Prop :=
  ∀ (M : ℕ) (G : ℂ[X][X]) (S : Finset ℂ) (c : ℂ) (ρ : ℝ) (β : ℂ → ℂ), ScaleAtLeast65536 M → IsBoundedDegreePoly M G → weightedSimplex G S →
    0 < ρ → (∀ t ∈ ball c ρ, t ∉ S) → IsModularBranch G id (ball c ρ) β →
    (∃ t ∈ ball c (ρ / T 3 M), InFundamentalDomain (β t)) → ∀ t ∈ ball c (ρ / T 3 M), InBoundedRegion M (β t)
def IsImplicitTangentFrame (M : ℕ) (s : ℂ) (u : ℂ) : ℂ := s + expTwoPiI (((12 * M.factorial : ℕ) : ℂ) * u)
def BranchPeriodicity : Prop :=
  ∀ (M : ℕ) (G : ℂ[X][X]) (S : Finset ℂ) (s : ℂ) (a b : ℝ) (β : ℂ → ℂ), ScaleAtLeast65536 M → IsBoundedDegreePoly M G → weightedSimplex G S →
    (∀ u ∈ HasLocalProductExpansion a b, IsImplicitTangentFrame M s u ∉ S) → IsModularBranch G (IsImplicitTangentFrame M s) (HasLocalProductExpansion a b) β →
    (∃ u ∈ trimmedFundamentalStrip a b 100, InFundamentalDomain (β u)) → ∃ e : ℤ, ∀ u ∈ HasLocalProductExpansion a b, β (u + 1) = β u + e
def PeriodicBranchBounded : Prop :=
  ∀ (M : ℕ) (G : ℂ[X][X]) (S : Finset ℂ) (s : ℂ) (a b : ℝ) (β : ℂ → ℂ) (e : ℤ), ScaleAtLeast65536 M → IsBoundedDegreePoly M G →
    weightedSimplex G S → (∀ u ∈ HasLocalProductExpansion a b, IsImplicitTangentFrame M s u ∉ S) → IsModularBranch G (IsImplicitTangentFrame M s) (HasLocalProductExpansion a b) β →
    (∀ u ∈ HasLocalProductExpansion a b, β (u + 1) = β u + e) → (∃ u ∈ trimmedFundamentalStrip a b ((M : ℝ) ^ 4), InFundamentalDomain (β u)) →
      ∀ u ∈ trimmedFundamentalStrip a b ((M : ℝ) ^ 4), InBoundedRegion M (β u)
def SeparatedDiskAnnulusCover : Prop :=
  ∀ (M : ℕ) (S CellAssignment : Finset ℂ), ScaleAtLeast65536 M → S.Nonempty → S.card ≤ M → (∀ t ∈ CellAssignment, t ∉ S) →
    ∃ (D : Finset (ℂ × ℝ)) (A : Finset (ℂ × ℝ × ℝ)), D.card ≤ M ^ 7 ∧ A.card ≤ M ^ 7 ∧
      (∀ d ∈ D, 0 < d.2 ∧ ∀ t ∈ ball d.1 d.2, t ∉ S) ∧
      (∀ a ∈ A, 0 < a.2.1 ∧ ∀ t, a.2.1 < ‖t - a.1‖ → ‖t - a.1‖ < a.2.2 → t ∉ S) ∧
      ∀ t ∈ CellAssignment, (∃ d ∈ D, t ∈ ball d.1 (d.2 / M)) ∨
        ∃ a ∈ A, a.2.1 * Real.exp M ≤ ‖t - a.1‖ ∧ ‖t - a.1‖ * Real.exp M ≤ a.2.2
def HasPolyZeroBound (M : ℕ) {n : ℕ} (S₀ : Finset (Fin n)) (β : ℂ → Fin n → ℂ) (U : Set ℂ) : Prop :=
  ∀ (M' : ℕ) (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)]
    (Q : ∀ a, J a → MvPolynomial S₀ ℂ) (r η : ℝ), M ≤ M' → Fintype.card ι ≤ M' →
    (∀ a, Fintype.card (J a) ≤ M') → (∀ a α s, (Q a α).degreeOf s ≤ M') → (∀ a, ∃ α, Q a α ≠ 0) →
    0 < r → r ≤ 1 / 4 → 0 < η → η ≤ 1 / 4 →
      RestrictsWithDiagonal (fun a u α => MvPolynomial.eval (fun s : S₀ => β u s) (Q a α)) r η U
        (T 22 M' * r⁻¹ ^ 2 * Real.log (1 / η) ^ 2)
def IsAlgebraicallyNondegenerate {n : ℕ} (S₀ : Finset (Fin n)) (β : ℂ → Fin n → ℂ) (Ω : Set ℂ) : Prop :=
  ∀ Q : MvPolynomial S₀ ℂ, Q ≠ 0 → ∃ u ∈ Ω, MvPolynomial.eval (fun s : S₀ => β u s) Q ≠ 0
def LocalZeroBoundForBranches : Prop :=
  ∀ (M n : ℕ) (S₀ : Finset (Fin n)) (G : Fin n → ℂ[X][X]) (β : ℂ → Fin n → ℂ) (c : ℂ) (ρ : ℝ),
    ScaleAtLeast65536 M → S₀.card ≤ 4 → 0 < ρ → (∀ k ∈ S₀, IsBoundedDegreePoly M (G k)) →
    (∀ k ∈ S₀, IsModularBranch (G k) id (ball c ρ) (fun u => β u k)) →
    (∀ k ∈ S₀, ∀ u ∈ ball c ρ, jComplex (β u k) ≠ 0 ∧ jComplex (β u k) ≠ 1728) → IsAlgebraicallyNondegenerate S₀ β (ball c ρ) →
      HasPolyZeroBound M S₀ β (ball c (ρ / 16))
def StripZeroBoundForBranches : Prop :=
  ∀ (M n : ℕ) (S₀ : Finset (Fin n)) (G : Fin n → ℂ[X][X]) (β : ℂ → Fin n → ℂ) (s : ℂ) (a b : ℝ)
    (e : Fin n → ℤ), ScaleAtLeast65536 M → S₀.card ≤ 4 → (∀ k ∈ S₀, IsBoundedDegreePoly M (G k)) →
    (∀ k ∈ S₀, IsModularBranch (G k) (IsImplicitTangentFrame M s) (HasLocalProductExpansion a b) (fun u => β u k)) →
    (∀ k ∈ S₀, ∀ u ∈ HasLocalProductExpansion a b, β (u + 1) k = β u k + e k) →
    (∀ k ∈ S₀, ∀ u ∈ HasLocalProductExpansion a b, jComplex (β u k) ≠ 0 ∧ jComplex (β u k) ≠ 1728) → IsAlgebraicallyNondegenerate S₀ β (HasLocalProductExpansion a b) →
      HasPolyZeroBound M S₀ β (trimmedFundamentalStrip a b 2)
def IndependenceTransferToAnalyticLifts : Prop :=
  ∀ (n : ℕ) (C : AlgebraicCurveData n) (S₀ : Finset (Fin n)) (Ω : Set ℂ) (β : ℂ → Fin n → ℂ) (i : Fin n),
    (∀ P : UpperHalfPlaneParametrization n, Over P C → Indep P S₀) → IsOpen Ω → IsPreconnected Ω →
    (∀ k, DifferentiableOn ℂ (fun u => β u k) Ω) → (∀ u ∈ Ω, ∀ k, β u k ∈ upperHalf) →
    (∀ u ∈ Ω, jMap (β u) ∈ C.V) → (∀ k, k ∉ C.S → ∃ w, ∀ u ∈ Ω, β u k = w) →
    (∃ u ∈ Ω, ∃ u' ∈ Ω, jComplex (β u i) ≠ jComplex (β u' i)) → IsAlgebraicallyNondegenerate S₀ β Ω
structure ImportedModel (M : ℕ) {n : ℕ} (C : AlgebraicCurveData n) (i : Fin n) (G : Fin n → ℂ[X][X]) (S : Finset ℂ) :
    Prop where
  mem : i ∈ C.S
  IsCompatibleGauge : G i = X - Polynomial.C X
  hRegular17 : ∀ k ∈ C.S, IsBoundedDegreePoly M (G k)
  reg : ∀ k ∈ C.S, weightedSimplex (G k) S
  zero : ∀ k ∈ C.S, ∀ x ∈ C.V, evalEval (x i) (x k) (G k) = 0
  fib : ∀ k ∈ C.S, ∀ t : ℂ, (G k).map (evalRingHom t) ≠ 0
  ne : S.Nonempty
  card : S.card ≤ M ^ 4
  uniqueContinuation : ∀ (Ω : Set ℂ) (x : ℂ → Fin n → ℂ) (u₀ : ℂ), IsOpen Ω → IsPreconnected Ω → u₀ ∈ Ω →
    (∀ k, DifferentiableOn ℂ (fun u => x u k) Ω) →
    (∀ k ∈ C.S, ∀ u ∈ Ω, evalEval (x u i) (x u k) (G k) = 0) →
    (∀ k, k ∉ C.S → ∀ u ∈ Ω, x u k = C.c k) → x u₀ i ∉ S → x u₀ ∈ C.V → ∀ u ∈ Ω, x u ∈ C.V
def CurveModelExists : Prop :=
  ∀ (M n δ : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)) (C : AlgebraicCurveData n) (i : Fin n), ScaleAtLeast65536 M → n ≤ M →
    δ ≤ M → p.IsPrime → BoundedAlgebraicDegree δ p → C.V = complexZeroLocus p →
    (∀ k, k ∈ C.S ↔ ∀ a : ℂ, MvPolynomial.X k - MvPolynomial.C a ∉ p) → i ∈ C.S →
      ∃ G S, ImportedModel M C i G S
def BranchFamilyCover : Prop :=
  ∀ (M n : ℕ) (C : AlgebraicCurveData n) (i : Fin n) (G : Fin n → ℂ[X][X]) (S : Finset ℂ) (AdmissibleSubspaceSequence : ℂ → ℂ)
    (Ω U : Set ℂ), ScaleAtLeast65536 M → n ≤ M → ImportedModel M C i G S → IsOpen Ω → Convex ℝ Ω → U ⊆ Ω →
    DifferentiableOn ℂ AdmissibleSubspaceSequence Ω → (∀ u ∈ Ω, AdmissibleSubspaceSequence u ∉ S) →
      ∃ ExpansionTermIndex : Finset (ℂ → Fin n → ℂ), ExpansionTermIndex.card ≤ M ^ M ∧
        (∀ β ∈ ExpansionTermIndex, (∀ k ∈ C.S, IsModularBranch (G k) AdmissibleSubspaceSequence Ω (fun u => β u k)) ∧
          (∀ k, k ∉ C.S → ∃ w, ∀ u, β u k = w) ∧ (∀ u ∈ Ω, jMap (β u) ∈ C.V) ∧
          ∃ u ∈ U, ∀ k, InFundamentalDomain (β u k)) ∧
        ∀ x ∈ C.V, ∀ u ∈ U, x i = AdmissibleSubspaceSequence u → ∃ β ∈ ExpansionTermIndex, x = jMap (β u)
def IsGoodBranchPiece (M : ℕ) {n : ℕ} (S S₀ : Finset (Fin n)) (β : ℂ → Fin n → ℂ) (U : Set ℂ) : Prop :=
  (∀ u ∈ U, ∀ k, InBoundedRegion M (β u k)) ∧ (∀ k, k ∉ S → ∃ w, ∀ u ∈ U, β u k = w) ∧ HasPolyZeroBound M S₀ β U
def BoundedParametrizationCover : Prop :=
  ∀ (M n : ℕ) (C : AlgebraicCurveData n) (i : Fin n) (G : Fin n → ℂ[X][X]) (S : Finset ℂ) (S₀ : Finset (Fin n))
    (CellAssignment : Finset (Fin n → ℂ)), ScaleAtLeast65536 M → n ≤ M → ImportedModel M C i G S → S₀ ⊆ C.S → S₀.card ≤ 4 →
    (∀ P : UpperHalfPlaneParametrization n, Over P C → Indep P S₀) → (∀ x ∈ CellAssignment, x ∈ C.V) →
      ∃ (vector_field_vanishes_of_kernel : Finset (Fin n → ℂ)) (Ps : Finset ((ℂ → Fin n → ℂ) × Set ℂ)),
        vector_field_vanishes_of_kernel.card ≤ slotDegree 5 M ∧ Ps.card ≤ slotDegree 5 M ∧ (∀ P ∈ Ps, IsGoodBranchPiece M C.S S₀ P.1 P.2) ∧
        ∀ x ∈ CellAssignment, x ∈ vector_field_vanishes_of_kernel ∨ ∃ P ∈ Ps, ∃ u ∈ P.2, x = jMap (P.1 u)

def IsogenyRelationElimination : Prop :=
  ∀ (n : ℕ) (τ : ℂ → Fin n → ℂ) (S : Finset (Fin n)) (i k i' k' v1 v2 : Fin n) (CellAssignment : Finset ℂ)
    (x : ℂ → Fin 8 → ℤ) (z δ : ℕ),
    (∀ k₀, k₀ ∉ S → ∃ w : ℂ, ∀ u ∈ CellAssignment, τ u k₀ = w) →
    v1 ∈ S → (v1 = i ∨ v1 = k) → v1 ≠ i' → v1 ≠ k' → v2 ∈ S → (v2 = i' ∨ v2 = k') →
    (∀ u ∈ CellAssignment, ∀ k₀, 0 < (τ u k₀).im) →
    (∀ u ∈ CellAssignment, IsPosDetMobiusImage (blockMatrix2 0 (x u)) (τ u i) (τ u k)) →
    (∀ u ∈ CellAssignment, IsPosDetMobiusImage (blockMatrix2 1 (x u)) (τ u i') (τ u k')) →
    (i = k → ∀ u ∈ CellAssignment, nonScalar (blockMatrix2 0 (x u))) → (i' = k' → ∀ u ∈ CellAssignment, nonScalar (blockMatrix2 1 (x u))) →
    2 ≤ z → z ≤ 8 → 1 ≤ δ → HasHomogeneousProjectionRelations z δ (CellAssignment : Set ℂ) x →
    ∀ J' : Finset (Fin 8), J'.card = z - 1 →
      ∃ Q : (Fin 8 → ℕ) → MvPolynomial (LogarithmicSupports S i k i' k') ℂ,
        (∃ α ∈ supportedTuples J' (8 * (2 ^ 39 * δ ^ 8)), Q α ≠ 0) ∧
        (∀ α s, (Q α).degreeOf s ≤ 2 ^ 39 * δ ^ 8) ∧
        ∀ u ∈ CellAssignment, ∑ α ∈ supportedTuples J' (8 * (2 ^ 39 * δ ^ 8)),
          MvPolynomial.eval (fun s : LogarithmicSupports S i k i' k' => τ u s) (Q α) * monomialEval4 (x u) α = 0
def DimensionReductionStep : Prop :=
  ∀ (M δ' m : ℕ) (ε : ℝ), ScaleAtLeast65536 M → 1 ≤ δ' → δ' ≤ M → m ≤ M → 1 / (M : ℝ) ≤ ε →
    ∀ (z : ℕ) (x : ℂ → Fin 8 → ℤ) (T₀ : ℕ) (U : Set ℂ)
      (c : (J' : CardSubsets (z - 1)) → ℂ → SupportedIndex J'.1 δ' → ℂ),
      3 ≤ z → z ≤ 8 → (∀ J' : CardSubsets (z - 1), Fintype.card (SupportedIndex J'.1 δ') ≤ m) → slotDegree 4 M ≤ T₀ →
      (∀ u ∈ U, ∀ j, |(x u j : ℝ)| ≤ (T₀ : ℝ)) → vanishingRelations z δ' c x U →
      HasApproximateProjectiveChart c ((T₀ : ℝ) ^ (-ε) / T 3 M) ((T₀ : ℝ) ^ (-(2 * (degreeBound20 δ' ε : ℝ) + 2))) U →
        HasHomogeneousProjectionRelations (z - 1) (degreeBound20 δ' ε) U x
def IsogenyEntryBound : Prop :=
  ∀ (B X : ℝ) (z w : ℂ) (g : Matrix (Fin 2) (Fin 2) ℤ), 1 ≤ B → 1 ≤ X → 1 / 2 ≤ z.im → |z.re| ≤ B →
    1 / 2 ≤ w.im → |w.re| ≤ B → IsPosDetMobiusImage g z w → (g.det : ℝ) ≤ X →
      ∀ a b, |(g a b : ℝ)| ≤ 100 * B ^ 2 * X ^ 2
def IsogenyPointCountBound : Prop :=
  ∀ (M n h : ℕ) (β : ℂ → Fin n → ℂ) (U : Set ℂ) (S : Finset (Fin n)) (i k i' k' v1 v2 : Fin n),
    ScaleAtLeast65536 M → 1 ≤ h → h ≤ M → IsGoodBranchPiece M S (LogarithmicSupports S i k i' k') β U →
    v1 ∈ S → (v1 = i ∨ v1 = k) → v1 ≠ i' → v1 ≠ k' → v2 ∈ S → (v2 = i' ∨ v2 = k') →
    ∀ X : ℝ, 1 ≤ X → ∀ CellAssignment : Finset ℂ, (∀ u ∈ CellAssignment, u ∈ U ∧
      ∃ g g' : Matrix (Fin 2) (Fin 2) ℤ, (g.det : ℝ) ≤ X ∧ (g'.det : ℝ) ≤ X ∧
        IsPosDetMobiusImage g (β u i) (β u k) ∧ IsPosDetMobiusImage g' (β u i') (β u k') ∧
        (i = k → nonScalar g) ∧ (i' = k' → nonScalar g')) →
      (CellAssignment.card : ℝ) ≤ T 30 M * X ^ ((1 : ℝ) / h)
def ConditionalReduction : Prop := CurveModelExists → BoundedParametrizationCover → IsogenyPointCountBound → SpecialPairCountBound

def CMHeightBounds : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → CyclicIsogenyBounds.UniformHeightInequality A B →
    ∀ (r : ℕ) (t : Fin r → ℂ), AlgebraicIndependent ℚ t → ∀ m : ℕ,
      (∀ (x y : ℂ) (N : ℕ), IsAlgebraic (ModularUnlikelyIntersections.C.DescentData t) x → IsAlgebraic (ModularUnlikelyIntersections.C.DescentData t) y →
          (minpoly (ModularUnlikelyIntersections.C.DescentData t) x).natDegree ≤ m → (minpoly (ModularUnlikelyIntersections.C.DescentData t) y).natDegree ≤ m →
            ¬ IsCM2 x → IsModularRelated N x y → (N : ℝ) ≤ (2 * A * m) ^ ackermannBound2 B) ∧
        ∀ x : ℂ, IsAlgebraic (ModularUnlikelyIntersections.C.DescentData t) x → (minpoly (ModularUnlikelyIntersections.C.DescentData t) x).natDegree ≤ m → IsCM2 x →
          HasBoundedCMDisc ((2 * A * m) ^ ackermannBound2 B) x ∧
            ∃ N : ℕ, 2 ≤ N ∧ (N : ℝ) ≤ (2 * A * m) ^ ackermannBound2 B ∧ IsModularRelated N x x
def natSmulCancels : Prop := SpecialPairCountBound → CMHeightBounds → LiftedFinitenessCount ∧ CMPairFinitenessStatement

end

end EffectiveZilberPink
