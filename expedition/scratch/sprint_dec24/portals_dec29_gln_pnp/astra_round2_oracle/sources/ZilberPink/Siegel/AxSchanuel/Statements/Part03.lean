import Mathlib
import ZilberPink.Siegel.AxSchanuel.Statements.Part02
set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.AxSchanuelOnArc
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def IndOn {E d : Type} (D : Set E) (a : E → d → ℂ) : Prop :=
  ∀ P : MvPolynomial d ℂ, (∀ w ∈ D, MvPolynomial.eval (a w) P = 0) → P = 0
structure ArcIn {d : Type} [Fintype d] (a : ℂ → d → ℂ) (Δ : Set ℂ) (D : Set (d → ℂ)) : Prop where
  openD : IsOpen D
  conv : Convex ℝ D
  isOpen : IsOpen Δ
  ne : Δ.Nonempty
  an : AnalyticOnNhd ℂ a Δ
  maps : Set.MapsTo a Δ D
  ind : ∀ u ∈ Δ, GermAlgebraicallyIndependent u a
def LieCl {n : Type} [Fintype n] (𝔥 : Submodule ℂ (Matrix n n ℂ)) : Prop := ∀ a ∈ 𝔥, ∀ b ∈ 𝔥, a * b - b * a ∈ 𝔥
section
variable {g : ℕ} {m d1 d2 : Type} [Fintype m] [Fintype d1] [Fintype d2] {U : Unif g m} {v1 : SymmetricCoordinateSpace g}
def Conn.G (C : Conn U v1) (v : SymmetricCoordinateSpace g) : Mat g ℂ := (C.μ v)⁻¹ • C.Gt v
structure Pre (C : Conn U v1) (α : ℂ → SymmetricCoordinateSpace g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ) : Prop where
  pos : 0 < ρ
  anα : AnalyticOnNhd ℂ α (ball 0 ρ)
  mem : Set.MapsTo α (ball 0 ρ) C.W
  analyticOnNhdBall : AnalyticOnNhd ℂ a (ball 0 ρ)
  ind : IndOn (ball 0 ρ) a
  ne : Nonempty d1
  algα : ∀ p, AlgOn (ball 0 ρ) (fun u i => a u (.inl i)) (fun u => α u p)
  coordinatesAlgebraicOnBall : ∀ j, AlgOn (ball 0 ρ) (fun u i => a u (.inl i)) (fun u => U.x (α u) j)
  algG : ∀ i j, AlgOn (ball 0 ρ) a (fun u => C.G (α u) i j)
structure Root (C : Conn U v1) (α : ℂ → SymmetricCoordinateSpace g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ) where
  Δ : Set ℂ
  D : Set (d1 ⊕ d2 → ℂ)
  Q : SeparableEquationSystem (d1 ⊕ d2) (m ⊕ NN g × NN g)
  σ : (d1 ⊕ d2 → ℂ) → SymmetricCoordinateSpace g
  ξ : (d1 ⊕ d2 → ℂ) → m → ℂ
  gm : (d1 ⊕ d2 → ℂ) → Mat g ℂ
  arc : ArcIn a Δ D
  sub : Δ ⊆ ball 0 ρ
  existsDerivNeZero : ∀ u ∈ Δ, ∃ i, deriv (fun t => a t (.inl i)) u ≠ 0
  anσ : AnalyticOnNhd ℂ σ D
  anξ : AnalyticOnNhd ℂ ξ D
  matrixAnalytic₂ : MatrixAnalyticOnNhd ℂ gm D
  nashσ : ∀ p, Nash D fun w => σ w p
  eqs : ∀ w ∈ D, MvPolynomial.eval w Q.h ≠ 0 ∧
    ∀ j, evP (Q.P j) w (Sum.elim (ξ w) (fun e : NN g × NN g => gm w e.1 e.2) j) = 0
  val : ∀ u ∈ Δ, σ (a u) = α u ∧ ξ (a u) = U.x (α u) ∧ gm (a u) = C.G (α u)
structure Chart (C : Conn U v1) (α : ℂ → SymmetricCoordinateSpace g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ) extends Root C α ρ a where
  s : (d1 ⊕ d2 → ℂ) → SymmetricCoordinateSpace g
  ans : AnalyticOnNhd ℂ s D
  memAndDetNeZero : ∀ w ∈ D, s w ∈ C.W ∧ (gm w).det ≠ 0 ∧ ∀ p, U.x (s w) (C.f p) = ξ w (C.f p)
  vals : ∀ u ∈ Δ, s (a u) = α u
def Chart.c {C : Conn U v1} {α : ℂ → SymmetricCoordinateSpace g} {ρ : ℝ} {a : ℂ → d1 ⊕ d2 → ℂ} (X : Chart C α ρ a)
    (w : d1 ⊕ d2 → ℂ) : Mat g ℂ := X.gm w * (C.G (X.s w))⁻¹
end

def N0 : Prop := ∀ (E d : Type) (D : Set E) (a : E → d → ℂ),
  (∀ (κ : Type) (φ : E → κ → ℂ) (R : MvPolynomial κ ℂ), (∀ k, AlgOn D a fun w => φ w k) →
    AlgOn D a fun w => MvPolynomial.eval (φ w) R) ∧
  (∀ R : MvPolynomial d ℂ, AlgOn D a fun w => MvPolynomial.eval (a w) R) ∧
  (∀ φ ψ, AlgOn D a φ → AlgOn D a ψ → AlgOn D a (fun w => φ w + ψ w) ∧ AlgOn D a (fun w => φ w * ψ w)) ∧
  (∀ φ, AlgOn D a φ → (∀ w ∈ D, φ w ≠ 0) → AlgOn D a fun w => (φ w)⁻¹) ∧
  (∀ φ (h : MvPolynomial d ℂ), h ≠ 0 → AlgOn D a (fun w => MvPolynomial.eval (a w) h * φ w) → AlgOn D a φ) ∧
  ∀ (κ : Type) (ξ : E → κ → ℂ) (φ : E → ℂ) (R : Polynomial (MvPolynomial κ ℂ)), (∀ k, AlgOn D a fun w => ξ w k) →
    AlgOn D a φ → AlgOn D a fun w => evP R (ξ w) (φ w)
def N1 : Prop := ∀ (d : Type) [Fintype d],
  (∀ (D : Set (d → ℂ)) (δ : (d → ℂ) → ℂ) (a : ℂ → d → ℂ) (u0 : ℂ), IsOpen D → IsPreconnected D →
    AnalyticOnNhd ℂ δ D → Nash D δ → GermAlgebraicallyIndependent u0 a → (∀ᶠ u in 𝓝 u0, a u ∈ D ∧ δ (a u) = 0) → ∀ w ∈ D, δ w = 0) ∧
  ∀ (Δ : Set ℂ) (a : ℂ → d → ℂ), IsPreconnected Δ → AnalyticOnNhd ℂ a Δ → IndOn Δ a → ∀ u ∈ Δ, GermAlgebraicallyIndependent u a
def N2a : Prop := ∀ (κ : Type) [Fintype κ] (W T : Set (κ → ℂ)) (x : (κ → ℂ) → κ → ℂ) (φ : (κ → ℂ) → ℂ),
  IsOpen W → AnalyticOnNhd ℂ x W → (∀ v ∈ W, Function.Injective (fderiv ℂ x v)) → ContinuousOn φ W →
    AlgOn W x φ → T ⊆ W → T.Nonempty → ∃ R : Polynomial (MvPolynomial κ ℂ),
      (∃ v ∈ T, R.map (MvPolynomial.eval (x v)) ≠ 0) ∧ ∀ v ∈ T, evP R (x v) (φ v) = 0
def NondegenerateRelationImplication : Prop := C0i → N2a
def N2b : Prop := ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (d κ : Type) (D : Set E)
  (a : E → d → ℂ) (ξ : E → κ → ℂ) (φ : E → ℂ) (R : Polynomial (MvPolynomial κ ℂ)), IsOpen D → IsPreconnected D →
    (∀ i, AnalyticOnNhd ℂ (fun w => a w i) D) → (∀ k, AnalyticOnNhd ℂ (fun w => ξ w k) D ∧ AlgOn D a fun w => ξ w k) →
    (∃ w ∈ D, R.map (MvPolynomial.eval (ξ w)) ≠ 0) → (∀ w ∈ D, evP R (ξ w) (φ w) = 0) → AlgOn D a φ
def AlgebraicRootImplication : Prop := N0 → N2b
def N3a : Prop := ∀ (E ι : Type) [Fintype ι] (D : Set E) (f : E → ι → ℂ),
  (D.Nonempty → ∃ s : Finset ι, IndOn D (fun w (i : s) => f w i.1) ∧
    ∀ j, AlgOn D (fun w (i : s) => f w i.1) fun w => f w j) ∧
  ∀ (d : Type) (a : E → d → ℂ), IndOn D a → ∃ s : Finset ι,
    IndOn D (fun w => Sum.elim (a w) fun i : s => f w i.1) ∧
      ∀ j, AlgOn D (fun w => Sum.elim (a w) fun i : s => f w i.1) fun w => f w j
def N3b : Prop := ∀ (d ι : Type) [Fintype ι] (P : ι → Polynomial (MvPolynomial d ℂ)), (∀ j, P j ≠ 0) →
  ∃ Q : SeparableEquationSystem d ι, ∀ j, ∃ n, 0 < n ∧ P j ∣ Q.P j ^ n
def N4 : Prop := (∀ (d : Type) [Fintype d] (D : Set (d → ℂ)) (φ : (d → ℂ) → ℂ) (z : d → ℂ), IsOpen D →
    AnalyticOnNhd ℂ φ D → Nash D φ → Nash D fun w => fderiv ℂ φ w z) ∧
  ∀ (d1 d2 : Type) [Fintype d1] [Fintype d2] (D : Set (d1 ⊕ d2 → ℂ)) (φ : (d1 ⊕ d2 → ℂ) → ℂ), IsOpen D →
    AnalyticOnNhd ℂ φ D → AlgOn D (fun w i => w (.inl i)) φ →
      ∀ w ∈ D, ∀ z : d1 ⊕ d2 → ℂ, (∀ i, z (.inl i) = 0) → fderiv ℂ φ w z = 0
def NashDerivativeImplication : Prop := N0 → N3b → N4
def N5 : Prop := ∀ (g : ℕ) (m : Type) [Fintype m] (U : Unif g m) (α : ℂ → SymmetricCoordinateSpace g) (C : Conn U (α 0)),
  AnalyticAt ℂ α 0 → ¬ (∀ᶠ u in 𝓝 (0 : ℂ), α u = α 0) →
    ∃ (s : Finset (UpperTriangleIndex g ⊕ UpperTriangleIndex g)) (t : Finset (NN g × NN g)) (ρ : ℝ) (a : ℂ → s ⊕ t → ℂ), Pre C α ρ a ∧
      GermAlgebraicallyIndependent 0 fun u (i : s) => Sum.elim (α u) (fun p => U.x (α u) (C.f p)) i.1
def N5_of : Prop := N1 → N2a → N2b → N3a → N5
def N6a : Prop := ∀ (g : ℕ) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] (U : Unif g m) (v1 : SymmetricCoordinateSpace g)
  (C : Conn U v1) (α : ℂ → SymmetricCoordinateSpace g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ), Pre C α ρ a → Nonempty (Root C α ρ a)
def N6a_of : Prop := C0 → N1 → N3b → N6a
def N6b : Prop := ∀ (g : ℕ) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] (U : Unif g m) (v1 : SymmetricCoordinateSpace g)
  (C : Conn U v1) (α : ℂ → SymmetricCoordinateSpace g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ), Pre C α ρ a → Root C α ρ a → Nonempty (Chart C α ρ a)
def N6b_of : Prop := U1 → C0i → N6b
def N6c : Prop := ∀ (g : ℕ) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] (U : Unif g m) (v1 : SymmetricCoordinateSpace g)
  (C : Conn U v1) (α : ℂ → SymmetricCoordinateSpace g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ), Pre C α ρ a → ∀ X : Chart C α ρ a, ∀ w ∈ X.D,
    U.x (X.s w) = X.ξ w ∧ (X.gm w).toBlocks₁₂ = sym (X.σ w) * (X.gm w).toBlocks₂₂ ∧
    ∀ z : d1 ⊕ d2 → ℂ, (∀ i, z (.inl i) = 0) → fderiv ℂ X.σ w z = 0 ∧ fderiv ℂ X.s w z = 0
def N6c_of : Prop := N0 → N1 → N2a → N2b → N4 → N6c
def N7 : Prop := ∀ (g : ℕ) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] [DecidableEq d1] [DecidableEq d2]
  (U : Unif g m) (v1 : SymmetricCoordinateSpace g) (C : Conn U v1) (α : ℂ → SymmetricCoordinateSpace g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ) (X : Chart C α ρ a),
    MatrixAnalyticOnNhd ℂ X.c X.D ∧ (∀ w ∈ X.D, (X.c w).det ≠ 0) ∧ (∀ u ∈ X.Δ, X.c (a u) = 1) ∧
    (∀ i p q, Nash X.D fun w => om X.c i w p q) ∧ ∀ w ∈ X.D, ∀ i, fderiv ℂ X.s w (Pi.single i 1) = 0 →
      om X.c i w = entrywiseDirectionalDeriv ℂ X.gm w (Pi.single i 1) * (X.gm w)⁻¹
def N7_of : Prop := U1 → U2 → N0 → N2a → N2b → N4 → N7
end SiegelZilberPink.AxSchanuelOnArc
