/- Reading edition
Defines holomorphic families of smooth canonical complex hypersurface systems, their
infinitesimal variation in an ℓ² space, a volume form, and the condition that vanishing
variation comes from homogeneous vector fields.
-/

import P.Varieties.P.ProjectiveModelFinitenessStatements
import P.Hypersurfaces.H.HypersurfaceReductionFrames

noncomputable section

open MvPolynomial Filter Topology SmoothHypersurfaces2
open scoped InnerProductSpace

namespace ProjectiveVarieties2

variable {N p : ℕ} {J : Type}

def jacobianMinor {A : Type} [CommRing A] {c : ℕ} (G : J → MvPolynomial (Fin N) A) (ι : Fin c → J) (κ : Fin c → Fin N) :
    MvPolynomial (Fin N) A := (Matrix.of fun i j => pderiv (κ j) (G (ι i))).det

def vanishingLocus2 (G : J → ComplexPolynomial N) : Set (Fin N → ℂ) := {x | x ≠ 0 ∧ ∀ j, eval x (G j) = 0}

def IsHolomorphicFamily (U : Set (Fin p → ℂ)) (f : (Fin p → ℂ) → ComplexPolynomial N) : Prop := ∀ α, AnalyticOnNhd ℂ (fun y => (f y).coeff α) U

structure HolomorphicSmoothFamily (n d a b : ℕ) (U : Set (Fin p → ℂ)) (G : (Fin p → ℂ) → J → ComplexPolynomial N) : Prop where
  isOpen : IsOpen U
  holo : ∀ j, IsHolomorphicFamily U fun y => G y j
  form : ∀ y ∈ U, ∀ j, (G y j).IsHomogeneous d
  smooth : ∀ y ∈ U, ∀ x ∈ vanishingLocus2 (G y), ∃ (ι : Fin (N - (n + 1)) → J) (κ : Fin (N - (n + 1)) → Fin N),
    eval x (jacobianMinor (G y) ι κ) ≠ 0 ∧
      ∀ᶠ q in 𝓝 (y, x), (∀ i, eval q.2 (G q.1 (ι i)) = 0) → ∀ j, eval q.2 (G q.1 j) = 0
  canonical : ∃ (e : ℕ) (γ : (Fin p → ℂ) → Fin N → (Fin a → Fin (n + 1) → Fin N) → ComplexPolynomial N),
    (∀ l S, IsHolomorphicFamily U fun y => γ y l S) ∧ ∀ y ∈ U, DeterminantChartData n a b e (Ideal.span (Set.range (G y))) (γ y)

def isVector_sum_elim (d : ℕ) (G : (Fin p → ℂ) → J → ComplexPolynomial N) (y v : Fin p → ℂ) : J → ComplexPolynomial N :=
  fun j => ∑ α ∈ degreeMonomials N d, monomial α (fderiv ℂ (fun y' => (G y' j).coeff α) y v)

def IsLocallyAnalyticOn (Z : Set (Fin N → ℂ)) (f : (Fin N → ℂ) → ℂ) : Prop :=
  ∀ x ∈ Z, ∃ g : (Fin N → ℂ) → ℂ, AnalyticAt ℂ g x ∧ ∀ᶠ x' in 𝓝[Z] x, f x' = g x'

abbrev EllTwo : Type := lp (fun _ : ℕ => ℂ) 2

abbrev MultiplicationOperatorModel (N : ℕ) (J : Type) : Type := (J → ComplexPolynomial N) → (J → ComplexPolynomial N) →ₗ[ℂ] EllTwo

def directionalPairing (d : ℕ) (θ : MultiplicationOperatorModel N J) (G : (Fin p → ℂ) → J → ComplexPolynomial N) (y v : Fin p → ℂ) : EllTwo := θ (G y) (isVector_sum_elim d G y v)

def pairingGramDet (d : ℕ) (θ : MultiplicationOperatorModel N J) (G : (Fin p → ℂ) → J → ComplexPolynomial N) (y : Fin p → ℂ) : ℝ :=
  gramDet fun i => directionalPairing d θ G y (Pi.single i 1)

structure CurvedFormMetric (n d a b : ℕ) (c : ℝ) (θ : MultiplicationOperatorModel N J) : Prop where
  pos : 0 < c
  cont : ∀ (p : ℕ) (U : Set (Fin p → ℂ)) G, HolomorphicSmoothFamily n d a b U G → ∀ v v',
    ContinuousOn (fun y => ⟪directionalPairing d θ G y v, directionalPairing d θ G y v'⟫_ℂ) U
  support : ∀ (p : ℕ) (U : Set (Fin p → ℂ)) G, HolomorphicSmoothFamily n d a b U G → ∀ y ∈ U, 0 < pairingGramDet d θ G y → ∀ v,
    HasLogSupport (fun s => pairingGramDet d θ G (y + s • v)) 0 (c * ‖directionalPairing d θ G y v‖ ^ 2)
  invariant : ∀ (p : ℕ) (U : Set (Fin p → ℂ)) G G' (g : (Fin p → ℂ) → Matrix (Fin N) (Fin N) ℂ),
    HolomorphicSmoothFamily n d a b U G → HolomorphicSmoothFamily n d a b U G' → (∀ i j, AnalyticOnNhd ℂ (fun y => g y i j) U) →
    (∀ y ∈ U, (g y).det ≠ 0 ∧ ∀ x, x ∈ vanishingLocus2 (G' y) ↔ (g y).mulVec x ∈ vanishingLocus2 (G y)) →
      ∀ y ∈ U, ∀ v, ‖directionalPairing d θ G' y v‖ = ‖directionalPairing d θ G y v‖
  bound : ∃ (B : ℝ) (e e' : ℕ), ∀ (p : ℕ) (U : Set (Fin p → ℂ)) G, HolomorphicSmoothFamily n d a b U G → ∀ y ∈ U, ∀ (v) (R ρ : ℝ), 1 ≤ R →
    0 ≤ ρ → (∀ j α, ‖(G y j).coeff α‖ ≤ R ∧ ‖(isVector_sum_elim d G y v j).coeff α‖ ≤ 1) →
    (∀ x ∈ vanishingLocus2 (G y), ‖x‖ = 1 → ∃ (ι : Fin (N - (n + 1)) → J) (κ : Fin (N - (n + 1)) → Fin N),
      ρ ≤ ‖eval x (jacobianMinor (G y) ι κ)‖) → ‖directionalPairing d θ G y v‖ * ρ ^ e' ≤ B * R ^ e

def KernelGivesVectorField (n d a b : ℕ) (θ : MultiplicationOperatorModel N J) : Prop := ∀ (p : ℕ) (U : Set (Fin p → ℂ)) G, HolomorphicSmoothFamily n d a b U G →
  ∀ y ∈ U, ∀ v, directionalPairing d θ G y v = 0 → ∃ Y : Fin N → (Fin N → ℂ) → ℂ, (∀ i, IsLocallyAnalyticOn (vanishingLocus2 (G y)) (Y i)) ∧
    ∀ x ∈ vanishingLocus2 (G y), (∀ i (t : ℂ), t ≠ 0 → Y i (t • x) = t * Y i x) ∧
      ∀ j, ∑ i, eval x (pderiv i (G y j)) * Y i x = eval x (isVector_sum_elim d G y v j)

def ExistsInvariantFormMetric (a b : ℕ) : Prop := ∀ (N n d : ℕ) (J : Type) [Fintype J], ∃ (c : ℝ) (θ : MultiplicationOperatorModel N J),
  CurvedFormMetric n d a b c θ ∧ KernelGivesVectorField n d a b θ

end ProjectiveVarieties2
