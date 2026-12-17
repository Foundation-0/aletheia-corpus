/- Reading edition
States the analytic toolkit for algebraic functions on the disc, including logarithmic
derivative bounds, iterated derivative control, doubling inequalities, modular ODEs, and
exponential polynomial approximation on strips.
-/

import Mathlib
import P.AdditionalResults.E.EffectiveBoundsDefinitions
import P.AdditionalResults.T.TaylorDominanceStatements
import P.AdditionalResults.M.MonomialSpansAndCountingStatements
import P.AdditionalResults.C.CountingToAnalyticArcInterfaces
import P.AdditionalResults.M.ModularZilberPinkReductionInterfaces

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EffectiveZilberPink

open Metric Polynomial ModularUnlikelyIntersections

noncomputable section

def ScaleAtLeast65536 (M : ℕ) : Prop := 65536 ≤ M
def T (k M : ℕ) : ℝ := (slotDegree k M : ℝ)

def IsBoundedDegreePoly (e : ℕ) (P : ℂ[X][X]) : Prop :=
  P ≠ 0 ∧ P.natDegree ≤ e ∧ ∀ l, (P.coeff l).natDegree ≤ e
def HasBoundedAnnihilatingPolynomial (e : ℕ) (g : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ g (ball 0 1) ∧
    ∃ P, IsBoundedDegreePoly e P ∧ ∀ t ∈ ball (0 : ℂ) 1, evalEval t (g t) P = 0
def logDerivConstant (e : ℕ) : ℝ := 2 ^ (10 * (e + 1) ^ 3)
def IsSeparatedFrom (S : Finset ℂ) (d : ℝ) (t : ℂ) : Prop := ∀ s ∈ S, d ≤ ‖t - s‖

def AlgebraicFunctionBasics : Prop :=
  (∀ e e' g, e ≤ e' → HasBoundedAnnihilatingPolynomial e g → HasBoundedAnnihilatingPolynomial e' g) ∧
  (∀ e g g', (∀ t ∈ ball (0 : ℂ) 1, g' t = g t) → HasBoundedAnnihilatingPolynomial e g → HasBoundedAnnihilatingPolynomial e g') ∧
  (∀ c : ℂ, HasBoundedAnnihilatingPolynomial 1 (fun _ => c)) ∧
  (∀ e g (c : ℂ), 1 ≤ e → HasBoundedAnnihilatingPolynomial e g → HasBoundedAnnihilatingPolynomial e (fun t => c * g t)) ∧
  (∀ e g, HasBoundedAnnihilatingPolynomial e g → (∀ t ∈ ball (0 : ℂ) 1, g t ≠ 0) → HasBoundedAnnihilatingPolynomial e (fun t => (g t)⁻¹)) ∧
  ∀ e (P : ℂ[X][X]) (g : ℂ → ℂ) (c : ℂ) (ρ : ℝ), 0 < ρ → IsBoundedDegreePoly e P →
    DifferentiableOn ℂ g (ball c ρ) → (∀ t ∈ ball c ρ, evalEval t (g t) P = 0) →
      HasBoundedAnnihilatingPolynomial e (fun t => g (c + ρ * t))
def AlgebraicFunctionArith : Prop :=
  ∀ e f g, 2 ≤ e → HasBoundedAnnihilatingPolynomial e f → HasBoundedAnnihilatingPolynomial e g →
    HasBoundedAnnihilatingPolynomial (e ^ 7) (fun t => f t + g t) ∧ HasBoundedAnnihilatingPolynomial (e ^ 7) (fun t => f t - g t) ∧
      HasBoundedAnnihilatingPolynomial (e ^ 7) (fun t => f t * g t) ∧ HasBoundedAnnihilatingPolynomial (e ^ 7) (deriv f)
def LocalLogDerivBound : Prop :=
  ∀ e (P : ℂ[X][X]) (g : ℂ → ℂ) (t : ℂ) (d : ℝ), 0 < d → IsBoundedDegreePoly e P →
    DifferentiableOn ℂ g (ball t d) → (∀ w ∈ ball t d, evalEval w (g w) P = 0) →
    (∀ l, P.coeff l ≠ 0 → ∀ w ∈ ball t d, (P.coeff l).eval w ≠ 0) →
      ‖deriv g t‖ ≤ logDerivConstant e / d * ‖g t‖
def GlobalLogDerivBound : Prop :=
  ∀ e g, HasBoundedAnnihilatingPolynomial e g → ∃ S : Finset ℂ, S.card ≤ e * (e + 1) ∧
    ∀ d : ℝ, 0 < d → d ≤ 1 / 8 → ∀ t : ℂ, ‖t‖ ≤ 7 / 8 → IsSeparatedFrom S d t → ‖deriv g t‖ ≤ logDerivConstant e / d * ‖g t‖

def pivotMinors {ι κ : Type} (U : ι → κ → ℂ → ℂ) (i : ι) (j : κ) : ι → κ → ℂ → ℂ :=
  fun a b t => U a b t * U i j t - U a j t * U i b t
def IteratedMinorDerivativeBound {ι κ : Type} (C : ℝ) (t : ℂ) : ℕ → (ι → κ → ℂ → ℂ) → Prop
  | 0, U => ∀ a b, DifferentiableAt ℂ (U a b) t ∧ ‖deriv (U a b) t‖ ≤ C * ‖U a b t‖
  | k + 1, U => (∀ a b, DifferentiableAt ℂ (U a b) t ∧ ‖deriv (U a b) t‖ ≤ C * ‖U a b t‖) ∧
      ∀ i j, IteratedMinorDerivativeBound C t k (pivotMinors U i j)
def OrbitVanishing : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n k : ℕ) (C : ℝ) (t : ℂ) (U : ι → κ → ℂ → ℂ) (d : ι → ℂ),
    0 ≤ C → Fintype.card ι ≤ k → Fintype.card κ ≤ n → IteratedMinorDerivativeBound C t k U →
      ∃ (B₁ : ι → ι → ℂ) (B₂ : κ → κ → ℂ),
        (∀ a, ∑ a', ‖B₁ a a'‖ ≤ ((n : ℝ) + 2) ^ (k + 1) * C) ∧
        (∀ b, ∑ b', ‖B₂ b b'‖ ≤ ((n : ℝ) + 2) ^ (k + 1) * C) ∧
        ∀ a b, d a * deriv (U a b) t =
          ∑ a', B₁ a a' * (d a' * U a' b t) + ∑ b', d a * U a b' t * B₂ b' b
def ExponentialChartBounds : Prop :=
  ∀ (κ : Type) [Fintype κ] (n r : ℕ) (v : ℕ → κ → ℂ → ℂ) (N : κ → κ → ℂ) (t : ℂ) (C : ℝ)
    (h : Fin r → ℂ), Fintype.card κ ≤ n → r ≤ n → 1 ≤ C → (∀ a b, ‖N a b‖ ≤ C) →
    (∀ i < r, ∀ b, v (i + 1) b t = deriv (v i b) t + ∑ a, v i a t * N a b) →
    IteratedMinorDerivativeBound C t r (fun i : Fin r => v i) →
    LinearIndependent ℂ (fun i : Fin r => fun b => v i b t) →
    (∀ b, v r b t = ∑ i, h i * v i b t) →
      ∀ i, ‖h i‖ ≤ (2 ^ (10 * (n + 1) ^ 2) * C) ^ n
def MinorLogDerivControl : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n k e : ℕ) (U : ι → κ → ℂ → ℂ), 2 ≤ e →
    Fintype.card ι ≤ n → Fintype.card κ ≤ n → (∀ a b, HasBoundedAnnihilatingPolynomial e (U a b)) →
      ∃ S : Finset ℂ, S.card ≤ (n ^ 2 + 1) ^ (k + 1) * (e ^ 49 ^ k + 1) ^ 2 ∧
        ∀ d : ℝ, 0 < d → d ≤ 1 / 8 → ∀ t : ℂ, ‖t‖ ≤ 7 / 8 → IsSeparatedFrom S d t →
          IteratedMinorDerivativeBound (logDerivConstant (e ^ 49 ^ k) / d) t k U
def MatchedBasic {κ : Type} [Fintype κ] (N : κ → κ → ℂ → ℂ) (Y : κ → ℂ → ℂ) : Prop :=
  ∀ a, DifferentiableOn ℂ (Y a) (ball 0 1) ∧
    ∀ t ∈ ball (0 : ℂ) 1, deriv (Y a) t = ∑ b, N a b t * Y b t
def IteratedDerivControl (M r : ℕ) (S : Finset ℂ) (f : ℂ → ℂ) : Prop :=
  ∀ d : ℝ, 0 < d → d ≤ 1 / 8 → ∀ t : ℂ, ‖t‖ ≤ 3 / 4 → IsSeparatedFrom S d t →
    ‖iteratedDeriv r f t‖ ≤ ((M : ℝ) / d) ^ M * ∑ i ∈ Finset.range r, ‖iteratedDeriv i f t‖
def IsAlgebraicConnection {κ : Type} [Fintype κ] (M : ℕ) (N : κ → κ → ℂ → ℂ) : Prop :=
  Fintype.card κ ≤ M ∧ (∀ a b, HasBoundedAnnihilatingPolynomial M (N a b)) ∧ ∃ S : Finset ℂ, S.card ≤ M ∧
    ∀ d : ℝ, 0 < d → d ≤ 1 / 8 → ∀ t : ℂ, ‖t‖ ≤ 7 / 8 → IsSeparatedFrom S d t → ∀ a b, ‖N a b t‖ ≤ M / d
def NumberFieldHeights2 : Prop :=
  ∀ (M : ℕ) (κ : Type) [Fintype κ] (N : κ → κ → ℂ → ℂ) (a₀ : κ), ScaleAtLeast65536 M → IsAlgebraicConnection M N →
    ∃ (r : ℕ) (S : Finset ℂ), 1 ≤ r ∧ r ≤ M ∧ S.card ≤ slotDegree 6 M ∧
      ∀ Y, MatchedBasic N Y → IteratedDerivControl (slotDegree 6 M) r S (Y a₀)
def MainResults2 (K q : ℝ) (f : ℂ → ℂ) (c : ℂ) (ρ : ℝ) : Prop :=
  ∀ m : ℝ, (∀ t ∈ closedBall c (ρ / q), ‖f t‖ ≤ m) → ∀ t ∈ closedBall c ρ, ‖f t‖ ≤ K * m
def DoublingFromDerivBound : Prop :=
  ∀ (M r : ℕ) (S : Finset ℂ) (f : ℂ → ℂ), ScaleAtLeast65536 M → 1 ≤ r → r ≤ M → S.card ≤ M →
    DifferentiableOn ℂ f (ball 0 1) → IteratedDerivControl M r S f → MainResults2 (T 3 M) 32 f 0 (1 / 2)
def hBSize (z : ℂ) : ℂ := ModularForm.discriminant (UpperHalfPlane.ofComplex z)
def ApproximateQuadraticFormPrinciple (a b : ℂ) : Fin 2 → Fin 2 → ℂ := ![![0, a], ![-b / 144, a / 3 - b / 2]]
def ModularODESolution : Prop :=
  ∀ β : ℂ → ℂ, DifferentiableOn ℂ β (ball 0 1) → (∀ t ∈ ball (0 : ℂ) 1, β t ∈ upperHalf) →
    (∀ t ∈ ball (0 : ℂ) 1, jComplex (β t) ≠ 0 ∧ jComplex (β t) ≠ 1728) →
      ∃ Y Y' : Fin 2 → ℂ → ℂ,
        MatchedBasic (fun a b t => ApproximateQuadraticFormPrinciple (deriv (fun s => jComplex (β s)) t / jComplex (β t))
          (deriv (fun s => jComplex (β s)) t / (jComplex (β t) - 1728)) a b) Y ∧
        MatchedBasic (fun a b t => ApproximateQuadraticFormPrinciple (deriv (fun s => jComplex (β s)) t / jComplex (β t))
          (deriv (fun s => jComplex (β s)) t / (jComplex (β t) - 1728)) a b) Y' ∧
        ∀ t ∈ ball (0 : ℂ) 1, Y 0 t ^ 12 = hBSize (β t) ∧ Y' 0 t = β t * Y 0 t
def TensorConnectionBound : Prop :=
  ∀ (M : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (N : ι → Fin 2 → Fin 2 → ℂ → ℂ), ScaleAtLeast65536 M →
    Fintype.card ι ≤ M → (∀ j, IsAlgebraicConnection M (N j)) →
      ∃ N' : (ι → Fin 2) → (ι → Fin 2) → ℂ → ℂ, IsAlgebraicConnection (slotDegree 3 M) N' ∧
        ∀ Y : ι → Fin 2 → ℂ → ℂ, (∀ j, MatchedBasic (N j) (Y j)) → MatchedBasic N' (fun a t => ∏ j, Y j (a j) t)
def IsModularBranch (G : ℂ[X][X]) (AdmissibleSubspaceSequence : ℂ → ℂ) (Ω : Set ℂ) (β : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ β Ω ∧ (∀ u ∈ Ω, β u ∈ upperHalf) ∧ ∀ u ∈ Ω, evalEval (AdmissibleSubspaceSequence u) (jComplex (β u)) G = 0
def hFixedSmul {ι : Type} [Fintype ι] (E : ℕ) (Q : MvPolynomial ι ℂ) (β : ι → ℂ → ℂ) (u : ℂ) : ℂ :=
  MvPolynomial.eval (fun k => β k u) Q * ∏ k, hBSize (β k u) ^ E
def ProjectiveImageBounds : Prop :=
  ∀ (M : ℕ) (ι : Type) [Fintype ι] (G : ι → ℂ[X][X]) (β : ι → ℂ → ℂ) (c : ℂ) (ρ : ℝ)
    (Q : MvPolynomial ι ℂ), ScaleAtLeast65536 M → Fintype.card ι ≤ 4 → 0 < ρ → (∀ k, IsBoundedDegreePoly M (G k)) →
    (∀ k, IsModularBranch (G k) id (ball c ρ) (β k)) →
    (∀ k, ∀ t ∈ ball c ρ, jComplex (β k t) ≠ 0 ∧ jComplex (β k t) ≠ 1728) → (∀ k, Q.degreeOf k ≤ M) →
      MainResults2 (T 14 M) 32 (hFixedSmul M Q β) c (ρ / 2)
def LocalDerivativeBoundTransfer : Prop :=
  ∀ (M : ℕ) (f : ℂ → ℂ) (c : ℂ) (ρ : ℝ), ScaleAtLeast65536 M → 0 < ρ → DifferentiableOn ℂ f (ball c (2 * ρ)) →
    (∃ t ∈ closedBall c ρ, f t ≠ 0) → MainResults2 M 4 f c ρ → ModularUnlikelyIntersections.A.IsTaylorDominated M ((M : ℝ) ^ 3) ρ f c

def UniformBoundStatement : Prop :=
  ∀ (M μ : ℕ) (κ : ℝ), ScaleAtLeast65536 M → μ ≤ M → 1 ≤ κ → κ ≤ M →
    ∀ (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)] (c : ∀ a, ℂ → J a → ℂ)
      (zeta7 : ℂ) (ρ r η : ℝ), Fintype.card ι ≤ M → (∀ a, Fintype.card (J a) ≤ M) → 0 < ρ →
      (∀ a α, (∀ z ∈ ball zeta7 (3 * ρ), c a z α = 0) ∨
        ∀ ζ ∈ ball zeta7 (ModularUnlikelyIntersections.A.doubleLowerThreshold μ κ * ρ), ModularUnlikelyIntersections.A.IsTaylorDominated μ κ ρ (fun z => c a z α) ζ) →
      (∀ a, ∃ α, ∃ z ∈ ball zeta7 (3 * ρ), c a z α ≠ 0) →
      0 < r → r ≤ 1 / 4 → 0 < η → η ≤ 1 / 4 →
      RestrictsWithDiagonal c r η (ball zeta7 (ModularUnlikelyIntersections.A.doubleLowerThreshold μ κ * ρ / 2)) (T 3 M * r⁻¹ ^ 2 * Real.log (1 / η))
def ProjectiveCoverProperties : Prop :=
  (∀ (M : ℕ) (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)] (P : ∀ a, J a → ℂ[X])
      (R r η : ℝ), ScaleAtLeast65536 M → Fintype.card ι ≤ M → (∀ a, Fintype.card (J a) ≤ M) →
      (∀ a α, (P a α).natDegree ≤ M) → (∀ a, ∃ α, P a α ≠ 0) →
      0 < r → r ≤ 1 / 4 → 0 < η → η ≤ 1 / 4 →
      RestrictsWithDiagonal (fun a u α => (P a α).eval u) r η (ball 0 R) (T 4 M * r⁻¹ ^ 2 * Real.log (1 / η))) ∧
  (∀ (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)] (c F : ∀ a, ℂ → J a → ℂ)
      (r η N : ℝ) (U : Set ℂ), r ≤ 1 / 4 → 0 ≤ η → η ≤ 1 / 4 →
      (∀ u ∈ U, ∀ a, ∃ l : ℂ, ‖l • c a u - F a u‖ ≤ η / 8 * ‖F a u‖) →
      RestrictsWithDiagonal F r (η / 2) U N → RestrictsWithDiagonal c r η U N) ∧
  ∀ (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)] (c F : ∀ a, ℂ → J a → ℂ)
      (r η N : ℝ) (U : Set ℂ), (∀ u ∈ U, ∀ a, ∃ l : ℂ, F a u = l • c a u) →
      RestrictsWithDiagonal F r η U N → RestrictsWithDiagonal c r η U N
def HasLocalProductExpansion (α β : ℝ) : Set ℂ := {u | α < u.im ∧ u.im < β}
def trimmedFundamentalStrip (α β L : ℝ) : Set ℂ := {u | 0 ≤ u.re ∧ u.re ≤ 1 ∧ α + L ≤ u.im ∧ u.im ≤ β - L}
def PeriodicAnalyticData (α β : ℝ) (φ : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ φ (HasLocalProductExpansion α β) ∧ ∀ u ∈ HasLocalProductExpansion α β, φ (u + 1) = φ u
def toPoint2 (φ : ℂ → ℂ) (y : ℝ) (k : ℤ) : ℂ :=
  ∫ x in (0 : ℝ)..1, φ (x + y * Complex.I) * expTwoPiI (-(k : ℂ) * (x + y * Complex.I))
def StripFourierExpansionAndBounds : Prop :=
  ∀ (α β : ℝ) (φ : ℂ → ℂ), PeriodicAnalyticData α β φ → ∀ y, α < y → y < β →
    (∀ y', α < y' → y' < β → ∀ k, toPoint2 φ y' k = toPoint2 φ y k) ∧
    (∀ u ∈ HasLocalProductExpansion α β, HasSum (fun k : ℤ => toPoint2 φ y k * expTwoPiI ((k : ℂ) * u)) (φ u)) ∧
    ∀ (k : ℤ) (w : ℂ) (m : ℝ), (k ≠ 0 ∨ w = 0) →
      (∀ x : ℝ, 0 ≤ x → x ≤ 1 → ‖φ (x + y * Complex.I) - w‖ ≤ m) →
        ‖toPoint2 φ y k‖ * Real.exp (-2 * Real.pi * k * y) ≤ m
def hRatio6 (d : ℕ) (α β : ℝ) (f : ℂ → ℂ) : Prop :=
  ∃ φ : Fin (d + 1) → ℂ → ℂ, (∀ i, PeriodicAnalyticData α β (φ i)) ∧ ∀ u ∈ HasLocalProductExpansion α β, f u = ∑ i : Fin (d + 1), u ^ (i : ℕ) * φ i u
def HasStripDoubling (M : ℕ) (α β ρ : ℝ) (f : ℂ → ℂ) : Prop :=
  ∀ u : ℂ, α + 1 ≤ u.im → u.im ≤ β - 1 → MainResults2 M 4 f u ρ
def frequencyRange (M : ℕ) : Finset ℤ := Finset.Icc (-((M : ℤ) ^ 3)) ((M : ℤ) ^ 3)
def exponentialPolynomial (M : ℕ) (P : ℤ → ℂ[X]) (u : ℂ) : ℂ := ∑ k ∈ frequencyRange M, (P k).eval u * expTwoPiI ((k : ℂ) * u)
def ExpPolyApproximation : Prop :=
  ∀ (M : ℕ) (α β ρ : ℝ) (f : ℂ → ℂ), ScaleAtLeast65536 M → 1 / (M : ℝ) ≤ ρ → ρ ≤ 1 / 4 → hRatio6 M α β f →
    HasStripDoubling M α β ρ f → ∃ P : ℤ → ℂ[X], (∀ k, (P k).natDegree ≤ M) ∧
      ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ u ∈ trimmedFundamentalStrip α β ((M : ℝ) ^ 5 + Real.log (1 / η)), ∀ m : ℝ,
        (∀ w ∈ closedBall u (ρ / 4), ‖f w‖ ≤ m) →
          ∀ w ∈ closedBall u (ρ / 4), ‖f w - exponentialPolynomial M P w‖ ≤ η * m
def DominantTermExists : Prop :=
  ∀ (M : ℕ) (J : Type) [Fintype J] (P : J → ℤ → ℂ[X]) (η : ℝ), ScaleAtLeast65536 M → Fintype.card J ≤ M →
    (∀ α k, (P α k).natDegree ≤ M) → (∃ α, ∃ k ∈ frequencyRange M, P α k ≠ 0) → 0 < η → η ≤ 1 →
      ∃ Y : Finset ℝ, Y.card ≤ M ^ 8 ∧ ∀ u : ℂ, 0 ≤ u.re → u.re ≤ 1 →
        (∀ y ∈ Y, (M : ℝ) ^ 5 + Real.log (1 / η) ≤ |u.im - y|) →
          ∃ k ∈ frequencyRange M, (fun α => (P α k).eval u) ≠ 0 ∧
            (∀ α, ‖exponentialPolynomial M (P α) u - (P α k).eval u * expTwoPiI ((k : ℂ) * u)‖ ≤
              η * (‖fun α => (P α k).eval u‖ * ‖expTwoPiI ((k : ℂ) * u)‖)) ∧
            ∀ α, ∀ w ∈ closedBall u 1, ‖exponentialPolynomial M (P α) w‖ ≤
              Real.exp ((M : ℝ) ^ 4) * (‖fun α => (P α k).eval u‖ * ‖expTwoPiI ((k : ℂ) * u)‖)
def MainBoundStatement : Prop :=
  ∀ (M : ℕ) (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)] (c : ∀ a, ℂ → J a → ℂ)
    (Ω U : Set ℂ) (z : ℂ) (R ρ r η : ℝ), ScaleAtLeast65536 M → Fintype.card ι ≤ M →
    (∀ a, Fintype.card (J a) ≤ M) → IsOpen Ω → IsPreconnected Ω → 0 < ρ → 0 ≤ R →
    (∀ a α, DifferentiableOn ℂ (fun u => c a u α) Ω) → (∀ a, ∃ α, ∃ u ∈ Ω, c a u α ≠ 0) →
    U ⊆ closedBall z R → (∀ u ∈ U, ball u (3 * ρ) ⊆ Ω) →
    (∀ u ∈ U, ∀ ζ ∈ ball u ρ, ∀ a α, MainResults2 M 4 (fun w => c a w α) ζ ρ) →
    0 < r → r ≤ 1 / 4 → 0 < η → η ≤ 1 / 4 →
      RestrictsWithDiagonal c r η U ((R / ρ + 1) ^ 2 * T 5 M * r⁻¹ ^ 2 * Real.log (1 / η))
def SubgroupDeterminedByData : Prop :=
  ∀ (M : ℕ) (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)] (c : ∀ a, ℂ → J a → ℂ)
    (α β ρ r η : ℝ), ScaleAtLeast65536 M → Fintype.card ι ≤ M → (∀ a, Fintype.card (J a) ≤ M) →
    1 / (M : ℝ) ≤ ρ → ρ ≤ 1 / 4 → (∀ a i, hRatio6 M α β (fun u => c a u i)) →
    (∀ a i, HasStripDoubling M α β ρ (fun u => c a u i)) → (∀ a, ∃ i, ∃ u ∈ HasLocalProductExpansion α β, c a u i ≠ 0) →
    0 < r → r ≤ 1 / 4 → 0 < η → η ≤ 1 / 4 →
      RestrictsWithDiagonal c r η (trimmedFundamentalStrip α β 2) (T 7 M * r⁻¹ ^ 2 * Real.log (1 / η) ^ 2)

end

end EffectiveZilberPink
