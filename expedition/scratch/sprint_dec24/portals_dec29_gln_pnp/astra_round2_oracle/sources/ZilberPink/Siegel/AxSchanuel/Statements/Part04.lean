import Mathlib
import ZilberPink.Siegel.AxSchanuel.Statements.Part03
set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.AxSchanuelOnArc
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def B0 : Prop := ∀ (κ : Type) [Fintype κ] (y : ℂ → κ → ℂ) (A : ℂ → κ → κ → ℂ) (t0 : ℂ),
  (∀ k, AnalyticAt ℂ (fun t => y t k) t0) → (∀ k l, AnalyticAt ℂ (fun t => A t k l) t0) →
    (∀ᶠ t in 𝓝 t0, ∀ k, deriv (fun s => y s k) t = ∑ l, A t k l * y t l) → y t0 = 0 → ∀ᶠ t in 𝓝 t0, y t = 0
def B1a : Prop := ∀ (d n : Type) [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n]
  (c : (d → ℂ) → Matrix n n ℂ) (D : Set (d → ℂ)), IsOpen D → MatrixAnalyticOnNhd ℂ c D → (∀ w ∈ D, (c w).det ≠ 0) →
    (∀ i, MatrixAnalyticOnNhd ℂ (om c i) D) ∧
    (∀ w ∈ D, ∀ i j, entrywiseDirectionalDeriv ℂ (om c j) w (Pi.single i 1) - entrywiseDirectionalDeriv ℂ (om c i) w (Pi.single j 1) =
      om c i w * om c j w - om c j w * om c i w) ∧
    ∀ (a : ℂ → d → ℂ) (u : ℂ), AnalyticAt ℂ a u → a u ∈ D →
      entrywiseDirectionalDeriv ℂ (fun t => c (a t)) u 1 = (∑ i, deriv (fun t => a t i) u • om c i (a u)) * c (a u)
def MaurerCartanImplication : Prop := U1 → U2 → B1a
def B1b : Prop := ∀ (d n : Type) [Fintype d] [Fintype n] (ω : d → (d → ℂ) → Matrix n n ℂ) (a : ℂ → d → ℂ)
  (Δ : Set ℂ) (D : Set (d → ℂ)), ArcIn a Δ D → (∀ i, MatrixAnalyticOnNhd ℂ (ω i) D) → (∀ i p q, Nash D fun w => ω i w p q) →
    ∃ u2 ∈ Δ, ∃ (K : Finset d) (μ : d → K → (d → ℂ) → ℂ), (∀ i k, AnalyticAt ℂ (μ i k) (a u2)) ∧
      ∀ᶠ w in 𝓝 (a u2), LinearIndependent ℂ (fun k : K => ω k.1 w) ∧ ∀ i, ω i w = ∑ k, μ i k w • ω k.1 w
def NashFrameImplication : Prop := U1 → N0 → N1 → B1b
def B1c : Prop := ∀ (d n : Type) [Fintype d] [DecidableEq d] [Fintype n] (ω : d → (d → ℂ) → Matrix n n ℂ)
  (a : ℂ → d → ℂ) (u2 : ℂ) (K : Finset d) (μ : d → K → (d → ℂ) → ℂ), AnalyticAt ℂ a u2 →
    (∀ i, MatrixAnalyticOnNhd ℂ (ω i) {a u2}) → (∀ i k, AnalyticAt ℂ (μ i k) (a u2)) →
    (∀ᶠ w in 𝓝 (a u2), LinearIndependent ℂ (fun k : K => ω k.1 w) ∧ ∀ i, ω i w = ∑ k, μ i k w • ω k.1 w) →
    (∀ᶠ u in 𝓝 u2, ∑ i, deriv (fun t => a t i) u • ω i (a u) = 0 ∧ ∀ j, ∑ i, deriv (fun t => a t i) u •
      (entrywiseDirectionalDeriv ℂ (ω j) (a u) (Pi.single i 1) - entrywiseDirectionalDeriv ℂ (ω i) (a u) (Pi.single j 1)) = 0) →
    ∀ᶠ u in 𝓝 u2, ∀ j, ω j (a u) ∈ Submodule.span ℂ (Set.range fun i => ω i (a u2))
def SpanAlongArcImplication : Prop := B0 → B1c
def B1 : Prop := ∀ (d n : Type) [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n]
  (c : (d → ℂ) → Matrix n n ℂ) (a : ℂ → d → ℂ) (Δ : Set ℂ) (D : Set (d → ℂ)), ArcIn a Δ D → MatrixAnalyticOnNhd ℂ c D →
    (∀ w ∈ D, (c w).det ≠ 0) → (∀ u ∈ Δ, c (a u) = 1) → (∀ i p q, Nash D fun w => om c i w p q) →
    ∃ u2 ∈ Δ, ∑ i, deriv (fun t => a t i) u2 • om c i (a u2) = 0 ∧
      LieCl (Submodule.span ℂ (Set.range fun i => om c i (a u2))) ∧
      ∀ w ∈ D, ∀ j, om c j w ∈ Submodule.span ℂ (Set.range fun i => om c i (a u2))
def B1_of : Prop := N0 → N1 → B1a → B1b → B1c → B1
def B2 : Prop := ∀ (d n : Type) [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n]
  (c : (d → ℂ) → Matrix n n ℂ) (D : Set (d → ℂ)) (𝔥 : Submodule ℂ (Matrix n n ℂ)), IsOpen D → Convex ℝ D →
    MatrixAnalyticOnNhd ℂ c D → (∀ w ∈ D, (c w).det ≠ 0) → (∀ w ∈ D, ∀ j, om c j w ∈ 𝔥) →
    (∃ w1 ∈ D, c w1 = 1) → ∀ w ∈ D, c w ∈ ConjugatingMatrices 𝔥
def B2_of : Prop := U1 → U2 → B0 → B1a → B2
def B3a : Prop := ∀ (g : ℕ) (d : Type) [Fintype d] (gm : (d → ℂ) → Mat g ℂ) (σ : (d → ℂ) → SymmetricCoordinateSpace g) (w z : d → ℂ),
  MatrixAnalyticOnNhd ℂ gm {w} → AnalyticAt ℂ σ w → (∀ᶠ y in 𝓝 w, (gm y).toBlocks₁₂ = sym (σ y) * (gm y).toBlocks₂₂) →
    (gm w).det ≠ 0 → fderiv ℂ σ w z = 0 → ev (sym (σ w)) (entrywiseDirectionalDeriv ℂ gm w z * (gm w)⁻¹) = 0
def B3a_of : Prop := U1 → B3a
def B3b : Prop := ∀ (g : ℕ) (d1 d2 : Type) [Fintype d1] [Fintype d2] (τ : Pt g) (ω : d1 ⊕ d2 → Mat g ℂ)
  (t : d1 ⊕ d2 → ℂ), (∀ i, ev τ (ω (.inr i)) = 0) → ∑ i, t i • ω i = 0 → (∃ i, t (.inl i) ≠ 0) →
    ∃ E : Submodule ℂ (Pt g), Module.finrank ℂ E + 1 ≤ Fintype.card d1 ∧
      ∀ b ∈ Submodule.span ℂ (Set.range ω), ev τ b ∈ E
def T1 : Prop := ∀ (g : ℕ) (m d : Type) [Fintype m] [Fintype d] (U : Unif g m) (v1 : SymmetricCoordinateSpace g) (C : Conn U v1)
  (h : MvPolynomial d ℂ) (S : Set (Tot g d (NN g × NN g))) (Γ : Subgroup (Sp g)) (𝔥 : Submodule ℂ (Mat g ℂ))
  (s : (d → ℂ) → SymmetricCoordinateSpace g) (gm : (d → ℂ) → Mat g ℂ) (w0 : d → ℂ), IsCov h S Γ → IsPreconnected S → Γ ≤ U.Γ →
    (∀ p ∈ S, p.2.1 ∈ U.Ω) → ContinuousAt s w0 → MatrixAnalyticOnNhd ℂ gm {w0} → gm w0 = C.G (s w0) →
    (∀ᶠ w in 𝓝 w0, (w, s w, fun e : NN g × NN g => gm w e.1 e.2) ∈ S ∧ s w ∈ C.W ∧ gm w * (C.G (s w))⁻¹ ∈ ConjugatingMatrices 𝔥) →
    ∀ γ ∈ Γ, Mov 𝔥 (AdR ℂ γ)
def T1_of : Prop := U1 → C2c → T1
def T2 : Prop := ∀ (g : ℕ) (Γ : Subgroup (Sp g)) (𝔥 : Submodule ℂ (Mat g ℂ)) (N : Set (Mat g ℚ)), LieCl 𝔥 →
  (∀ γ ∈ Γ, ∀ b ∈ nrm 𝔥, AdR ℂ γ b - b ∈ 𝔥) → (∀ a ∈ N, AdSpan ℂ Γ a) →
    ∀ z ∈ commutatorSpan (realSpan N : Set (Mat g ℝ)), z.map ofReal ∈ 𝔥
def T3 : Prop := ∀ (g : ℕ) (α : ℂ → SymmetricCoordinateSpace g) (Δ : Set ℂ) (L : Submodule ℝ (Mat g ℝ)), IsPreconnected Δ →
  AnalyticOnNhd ℂ α Δ → Set.MapsTo α Δ (HS g) → ∀ u2 ∈ Δ, Normal (SiegelComplexStructureOfCoords (α u2)) L →
    (∀ a ∈ L, ∀ b ∈ L, a * b - b * a ∈ L) → (∀ᶠ u in 𝓝 u2, SiegelComplexStructureOfCoords (α u) - SiegelComplexStructureOfCoords (α u2) ∈ L) →
    ∀ u ∈ Δ, Normal (SiegelComplexStructureOfCoords (α u)) L ∧ SiegelComplexStructureOfCoords (α u) - SiegelComplexStructureOfCoords (α u2) ∈ L ∧
      Module.finrank ℝ ↥(L ⊓ pp (SiegelComplexStructureOfCoords (α u))) = Module.finrank ℝ ↥(L ⊓ pp (SiegelComplexStructureOfCoords (α u2)))
def T3_of : Prop := J1 → J3 → ProjectionTraceContinuousIntegral → T3
def GraphInOneComponent : Prop := ∀ (g : ℕ) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] [DecidableEq d1]
  [DecidableEq d2] (U : Unif g m) (v1 : SymmetricCoordinateSpace g) (C : Conn U v1) (α : ℂ → SymmetricCoordinateSpace g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ),
    Pre C α ρ a → ∀ X : Chart C α ρ a, ∃ u2 ∈ X.Δ, ∃ (S : Set (Tot g (d1 ⊕ d2) (NN g × NN g)))
      (Γ : Subgroup (Sp g)) (𝔥 : Submodule ℂ (Mat g ℂ)) (E : Submodule ℂ (Pt g)),
      Γ ≤ U.Γ ∧ IsCov X.Q.h S Γ ∧ IsConnected S ∧ (∀ p ∈ S, p.2.1 ∈ U.Ω) ∧
      (∀ w ∈ X.D, (w, X.s w, fun e : NN g × NN g => X.gm w e.1 e.2) ∈ S ∧ ∀ j, om X.c j w ∈ 𝔥) ∧
      𝔥 = Submodule.span ℂ (Set.range fun i => om X.c i (a u2)) ∧ LieCl 𝔥 ∧ (∀ γ ∈ Γ, Mov 𝔥 (AdR ℂ γ)) ∧
      Module.finrank ℂ E + 1 ≤ Fintype.card d1 ∧ ∀ b ∈ 𝔥, ev (sym (α u2)) b ∈ E
def GraphInOneComponentOfParts : Prop := C1 → C2a → N6c → N7 → B1 → B2 → B3a → B3b → T1 → GraphInOneComponent
def T4 : Prop := ∀ (g : ℕ) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] (U : Unif g m) (v1 : SymmetricCoordinateSpace g)
  (C : Conn U v1) (α : ℂ → SymmetricCoordinateSpace g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ), U.Ω ⊆ HS g → Pre C α ρ a → Chart C α ρ a →
    ∃ u2 ∈ ball (0 : ℂ) ρ, ∃ 𝔫 : LieSubalgebra ℚ (Mat g ℚ), (∀ b ∈ 𝔫, InSymplecticLieAlgebra b) ∧
      Normal (SiegelComplexStructureOfCoords (α u2)) (realSpan (𝔫 : Set (Mat g ℚ))) ∧
      (∀ᶠ u in 𝓝 u2, SiegelComplexStructureOfCoords (α u) - SiegelComplexStructureOfCoords (α u2) ∈ realSpan (𝔫 : Set (Mat g ℚ))) ∧
      Module.finrank ℝ ↥(realSpan (𝔫 : Set (Mat g ℚ)) ⊓ pp (SiegelComplexStructureOfCoords (α u2))) + 2 ≤ 2 * Fintype.card d1
def T4_of : Prop := J1 → GraphInOneComponent → MonodromyAlgebraOfCovering → A1c → A1d → A3 → SiegelEvaluationKernelLemma → T2 → T4
def AxSchanuelUniformisationOfParts : Prop := A1d → N5 → N6a → N6b → T3 → T4 → AxSchanuelUniformisation

theorem axSchanuelUniformisation_of_parts (mon : MonodromyAlgebraOfCovering) (u1 : U1) (u2 : U2_of) (j1 : J1) (j2 : J2) (j2g : SymplecticActionOfMatrixCalculus) (j3 : J3_of) (c0 : C0) (c0i : C0i)
    (c1a : C1a_of) (c1b : C1b) (c1c : C1c_of) (c1 : C1_of) (c2a : C2a_of) (c2c : C2c_of) (a1c : A1c) (a1d : A1d)
    (a3 : A3) (a4a : ProjectionTraceContinuousIntegral) (a4b : SiegelEvaluationKernelImplication) (n0 : N0) (n1 : N1) (n2a : NondegenerateRelationImplication) (n2b : AlgebraicRootImplication) (n3a : N3a)
    (n3b : N3b) (n4 : NashDerivativeImplication) (n5 : N5_of) (n6a : N6a_of) (n6b : N6b_of) (n6c : N6c_of) (n7 : N7_of) (b0 : B0)
    (b1a : MaurerCartanImplication) (b1b : NashFrameImplication) (b1c : SpanAlongArcImplication) (b1 : B1_of) (b2 : B2_of) (b3a : B3a_of) (b3b : B3b)
    (t1 : T1_of) (t2 : T2) (t3 : T3_of) (core : GraphInOneComponentOfParts) (t4 : T4_of) (asu : AxSchanuelUniformisationOfParts) : AxSchanuelUniformisation :=
  have j3' := j3 u1 j1 j2
  have a' := c1a c0 c0i
  have na := n2a c0i
  have nb := n2b n0
  have n4' := n4 n0 n3b
  have ba := b1a u1 (u2 u1)
  asu a1d (n5 n1 na nb n3a) (n6a c0 n1 n3b) (n6b u1 c0i) (t3 j1 j3' a4a)
    (t4 j1 (core (c1 (j2g u1) a' (c1c a' c1b)) (c2a (j2g u1)) (n6c n0 n1 na nb n4')
      (n7 u1 (u2 u1) n0 na nb n4') (b1 n0 n1 ba (b1b u1 n0 n1) (b1c b0)) (b2 u1 (u2 u1) b0 ba) (b3a u1) b3b
      (t1 u1 (c2c (j2g u1)))) mon a1c a1d a3 (a4b j1) t2)
end SiegelZilberPink.AxSchanuelOnArc
