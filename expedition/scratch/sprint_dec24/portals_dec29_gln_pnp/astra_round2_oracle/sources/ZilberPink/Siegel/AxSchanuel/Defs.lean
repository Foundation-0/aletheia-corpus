import Mathlib
import ZilberPink.Siegel.Statement

set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.AxSchanuelOnArc
open Matrix Complex Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

abbrev NN (g : ℕ) := Fin g ⊕ Fin g
abbrev UpperTriangleIndex (g : ℕ) := {p : Fin g × Fin g // p.1 ≤ p.2}
abbrev SymmetricCoordinateSpace (g : ℕ) := UpperTriangleIndex g → ℂ
def sym (v : SymmetricCoordinateSpace g) : Pt g :=
  of fun i j => if h : i ≤ j then v ⟨(i, j), h⟩ else v ⟨(j, i), le_of_not_ge h⟩
def upperTriangleCoords (τ : Pt g) : SymmetricCoordinateSpace g := fun p => τ p.1.1 p.1.2
def HS (g : ℕ) : Set (SymmetricCoordinateSpace g) := {v | sym v ∈ siegel g}
def actV (γ : Sp g) (v : SymmetricCoordinateSpace g) : SymmetricCoordinateSpace g := upperTriangleCoords (act γ.1 (sym v))
def SiegelComplexStructure (τ : Pt g) : Mat g ℝ :=
  fromBlocks (τ.map re * (τ.map im)⁻¹) (-(τ.map im + τ.map re * (τ.map im)⁻¹ * τ.map re))
    (τ.map im)⁻¹ (-((τ.map im)⁻¹ * τ.map re))
def SiegelComplexStructureOfCoords (v : SymmetricCoordinateSpace g) : Mat g ℝ := SiegelComplexStructure (sym v)
def InSymplecticLieAlgebra {R : Type} [CommRing R] (a : Mat g R) : Prop :=
  aᵀ * Matrix.J (Fin g) R + Matrix.J (Fin g) R * a = 0
def spR (R : Type) [CommRing R] (γ : Sp g) : Mat g R := γ.1.map (Int.cast : ℤ → R)
def AdR (R : Type) [CommRing R] (γ : Sp g) (b : Mat g R) : Mat g R := spR R γ * b * spR R γ⁻¹
def pp (J : Mat g ℝ) : Submodule ℝ (Mat g ℝ) :=
  LinearMap.ker (LinearMap.mulRight ℝ J + LinearMap.mulLeft ℝ J)
def ev (τ : Pt g) (a : Mat g ℂ) : Pt g := fromCols (1 : Pt g) (-τ) * a * fromRows τ (1 : Pt g)
def IsCompatibleComplexStructure (J : Mat g ℝ) : Prop :=
  J * J = -1 ∧ InSymplecticLieAlgebra J ∧ (-(Matrix.J (Fin g) ℝ * J)).PosDef
def Normal (J : Mat g ℝ) (U : Submodule ℝ (Mat g ℝ)) : Prop := ∀ a ∈ U, J * a - a * J ∈ U
def commutatorSpan {R n : Type} [CommRing R] [Fintype n] (U : Set (Matrix n n R)) : Submodule R (Matrix n n R) :=
  Submodule.span R {c | ∃ a ∈ U, ∃ b ∈ U, c = a * b - b * a}
def AdSpan (R : Type) [Field R] [CharZero R] (Γ : Subgroup (Sp g)) (a : Mat g ℚ) : Prop :=
  ∃ (s : Finset (Sp g)) (c : Sp g → ℚ), (∀ γ ∈ s, γ ∈ Γ) ∧ ∀ b : Mat g R,
    a.map (Rat.cast : ℚ → R) * b - b * a.map (Rat.cast : ℚ → R) = ∑ γ ∈ s, (c γ : R) • (AdR R γ b - b)

section
variable (𝕜 : Type) [RCLike 𝕜] {E m n : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
def MatrixAnalyticOnNhd (f : E → Matrix m n 𝕜) (s : Set E) : Prop := ∀ i j, AnalyticOnNhd 𝕜 (fun x => f x i j) s
def entrywiseDirectionalDeriv (f : E → Matrix m n 𝕜) (x v : E) : Matrix m n 𝕜 := of fun i j => fderiv 𝕜 (fun y => f y i j) x v
end
def lap (f : ℂ → ℝ) (u : ℂ) : ℝ :=
  fderiv ℝ (fun z => fderiv ℝ f z 1) u 1 + fderiv ℝ (fun z => fderiv ℝ f z I) u I
def UpperHalfPlaneSet₃ : Set ℂ := {u | 0 < u.im}
def kap (u : ℂ) : ℝ := ‖u + I‖ ^ 2 / u.im

def polM {p : Type} (Hp : p → p → MvPolynomial (NN g × NN g) ℝ) (J : Mat g ℝ) : Matrix p p ℝ :=
  of fun i j => MvPolynomial.eval (fun e => J e.1 e.2) (Hp i j)
structure HRep (g : ℕ) (p : Type) [Fintype p] [DecidableEq p] where
  ρ : Sp g →* Matrix p p ℤ
  dρ : Mat g ℝ →ₗ[ℝ] Matrix p p ℝ
  Hp : p → p → MvPolynomial (NN g × NN g) ℝ
  pos : ∀ v ∈ HS g, (polM Hp (SiegelComplexStructureOfCoords v)).PosDef
  inv : ∀ γ, ∀ v ∈ HS g, ((ρ γ).map (Int.cast : ℤ → ℝ))ᵀ * polM Hp (SiegelComplexStructureOfCoords (actV γ v)) *
    (ρ γ).map (Int.cast : ℤ → ℝ) = polM Hp (SiegelComplexStructureOfCoords v)
  der : ∀ v ∈ HS g, ∀ w : SymmetricCoordinateSpace g, entrywiseDirectionalDeriv ℝ (fun y => polM Hp (SiegelComplexStructureOfCoords y)) v w = polM Hp (SiegelComplexStructureOfCoords v) * dρ (entrywiseDirectionalDeriv ℝ SiegelComplexStructureOfCoords v (I • w))

structure Unif (g : ℕ) (m : Type) [Fintype m] where
  Γ : Subgroup (Sp g)
  Ω : Set (SymmetricCoordinateSpace g)
  x : SymmetricCoordinateSpace g → m → ℂ
  isOpen : IsOpen Ω
  detDenominatorNeZero : ∀ γ ∈ Γ, ∀ v ∈ Ω, (den γ.1 (sym v)).det ≠ 0
  stable : ∀ γ ∈ Γ, ∀ v ∈ Ω, actV γ v ∈ Ω ∧ x (actV γ v) = x v
  an : AnalyticOnNhd ℂ x Ω
  existsInjectiveFderiv : ∀ v ∈ Ω, ∃ f : UpperTriangleIndex g → m, Function.Injective (fderiv ℂ (fun y p => x y (f p)) v)
  proper : ∀ K : Set (m → ℂ), IsCompact K → ∃ K' ⊆ Ω, IsCompact K' ∧
    ∀ v ∈ Ω, x v ∈ K → ∃ γ ∈ Γ, actV γ v ∈ K'

def evP {d : Type} (P : Polynomial (MvPolynomial d ℂ)) (w : d → ℂ) (y : ℂ) : ℂ :=
  (P.map (MvPolynomial.eval w)).eval y
def AlgOn {E d : Type} (D : Set E) (ξ : E → d → ℂ) (φ : E → ℂ) : Prop :=
  ∃ P : Polynomial (MvPolynomial d ℂ), P ≠ 0 ∧ ∀ w ∈ D, evP P (ξ w) (φ w) = 0
def Nash {d : Type} (D : Set (d → ℂ)) (φ : (d → ℂ) → ℂ) : Prop := AlgOn D id φ
def GermAlgebraicallyIndependent {d : Type} (u0 : ℂ) (a : ℂ → d → ℂ) : Prop :=
  ∀ P : MvPolynomial d ℂ, (∀ᶠ u in 𝓝 u0, MvPolynomial.eval (a u) P = 0) → P = 0

structure Conn {m : Type} [Fintype m] (U : Unif g m) (v1 : SymmetricCoordinateSpace g) where
  Gt : SymmetricCoordinateSpace g → Mat g ℂ
  μ : SymmetricCoordinateSpace g → ℂ
  f : UpperTriangleIndex g → m
  W : Set (SymmetricCoordinateSpace g)
  B : UpperTriangleIndex g → SymmetricCoordinateSpace g → Mat g ℂ
  anG : MatrixAnalyticOnNhd ℂ Gt U.Ω
  equi : ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, ∃ κ : ℂ, κ ≠ 0 ∧ Gt (actV γ v) = κ • (spR ℂ γ * Gt v)
  flag : ∀ v ∈ U.Ω, (Gt v).toBlocks₁₂ = sym v * (Gt v).toBlocks₂₂
  isOpen : IsOpen W
  mem : v1 ∈ W
  sub : W ⊆ U.Ω
  chart : ∀ v ∈ W, Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v)
  anμ : AnalyticOnNhd ℂ μ W
  ne : ∀ v ∈ W, μ v ≠ 0 ∧ (Gt v).det ≠ 0
  anB : ∀ k, MatrixAnalyticOnNhd ℂ (B k) W
  conn : ∀ v ∈ W, ∀ w, entrywiseDirectionalDeriv ℂ (fun y => (μ y)⁻¹ • Gt y) v w =
    ((μ v)⁻¹ • Gt v) * ∑ k, fderiv ℂ (fun y => U.x y (f k)) v w • B k v
  coordinatesAlgebraic : ∀ j, AlgOn W (fun v p => U.x v (f p)) (fun v => U.x v j)
  algB : ∀ k i j, AlgOn W (fun v p => U.x v (f p)) (fun v => B k v i j)

structure SeparableEquationSystem (d ι : Type) where
  P : ι → Polynomial (MvPolynomial d ℂ)
  h : MvPolynomial d ℂ
  ne : h ≠ 0
  lc : ∀ j, (P j).leadingCoeff ∣ h
  sep : ∀ j, ∃ u v, u * P j + v * Polynomial.derivative (P j) = Polynomial.C h

abbrev Fib (g : ℕ) (e : Type) := SymmetricCoordinateSpace g × (e → ℂ)
abbrev Tot (g : ℕ) (d e : Type) := (d → ℂ) × Fib g e
def actF {e : Type} (γ : Sp g) (q : Fib g e) : Fib g e := (actV γ q.1, q.2)
section
variable {m d e : Type} [Fintype m] [Fintype d] [Fintype e]
def Sol (U : Unif g m) (Q : SeparableEquationSystem d (m ⊕ e)) (w : d → ℂ) (q : Fib g e) : Prop :=
  MvPolynomial.eval w Q.h ≠ 0 ∧ q.1 ∈ U.Ω ∧ ∀ j, evP (Q.P j) w (Sum.elim (U.x q.1) q.2 j) = 0
def sheets (U : Unif g m) (Q : SeparableEquationSystem d (m ⊕ e)) : Set (Tot g d e) :=
  {p | ∃ σ : (d → ℂ) → Fib g e, AnalyticAt ℂ σ p.1 ∧ σ p.1 = p.2 ∧ ∀ᶠ w in 𝓝 p.1, Sol U Q w (σ w)}
structure IsCov (h : MvPolynomial d ℂ) (S : Set (Tot g d e)) (Γ : Subgroup (Sp g)) : Prop where
  ne : h ≠ 0
  mem : ∀ p ∈ S, MvPolynomial.eval p.1 h ≠ 0 ∧ ∀ γ ∈ Γ, (den γ.1 (sym p.2.1)).det ≠ 0
  stable : ∀ γ ∈ Γ, ∀ p ∈ S, (p.1, actF γ p.2) ∈ S
  loc : ∀ w0, MvPolynomial.eval w0 h ≠ 0 → ∃ r > 0, ∃ 𝓑 : Set ((d → ℂ) → Fib g e), 𝓑.Finite ∧
    (∀ σ ∈ 𝓑, AnalyticOnNhd ℂ σ (Metric.ball w0 r) ∧ ∀ w ∈ Metric.ball w0 r, (w, σ w) ∈ S) ∧
    ∀ p ∈ S, p.1 ∈ Metric.ball w0 r → ∃ γ ∈ Γ, ∃ σ ∈ 𝓑, p.2 = actF γ (σ p.1)
  inj : ∀ p ∈ S, ∃ W ∈ 𝓝 p, Set.InjOn Prod.fst (S ∩ W)
structure Per (S : Set (Tot g d e)) (Γ : Subgroup (Sp g)) (g' : ℕ) where
  pr : SymmetricCoordinateSpace g → SymmetricCoordinateSpace g'
  π : Γ →* Sp g'
  an : ∀ p ∈ S, AnalyticAt ℂ pr p.2.1 ∧ pr p.2.1 ∈ HS g'
  equi : ∀ γ : Γ, ∀ p ∈ S, pr (actV γ.1 p.2.1) = actV (π γ) (pr p.2.1)
structure IsMon (S : Set (SymmetricCoordinateSpace g)) (Γ : Subgroup (Sp g)) (𝔫 : LieSubalgebra ℚ (Mat g ℚ)) : Prop where
  sp : ∀ a ∈ 𝔫, InSymplecticLieAlgebra a
  diff : ∀ v ∈ S, ∀ v' ∈ S, SiegelComplexStructureOfCoords v - SiegelComplexStructureOfCoords v' ∈ realSpan (𝔫 : Set (Mat g ℚ))
  least : ∀ 𝔪 : LieSubalgebra ℚ (Mat g ℚ),
    (∀ v ∈ S, ∀ v' ∈ S, SiegelComplexStructureOfCoords v - SiegelComplexStructureOfCoords v' ∈ realSpan (𝔪 : Set (Mat g ℚ))) → 𝔫 ≤ 𝔪
  normal : ∀ v ∈ S, Normal (SiegelComplexStructureOfCoords v) (realSpan (𝔫 : Set (Mat g ℚ)))
  span : ∀ a ∈ 𝔫, AdSpan ℚ Γ a
def om {n : Type} [Fintype n] [DecidableEq n] [DecidableEq d] (c : (d → ℂ) → Matrix n n ℂ) (i : d)
    (w : d → ℂ) : Matrix n n ℂ := entrywiseDirectionalDeriv ℂ c w (Pi.single i 1) * (c w)⁻¹
end
def nrm {n : Type} [Fintype n] (𝔥 : Submodule ℂ (Matrix n n ℂ)) : Set (Matrix n n ℂ) :=
  {b | ∀ a ∈ 𝔥, b * a - a * b ∈ 𝔥}
def Mov {n : Type} [Fintype n] (𝔥 : Submodule ℂ (Matrix n n ℂ)) (T : Matrix n n ℂ → Matrix n n ℂ) : Prop :=
  ∀ (V : Submodule ℂ (Matrix n n ℂ)) (b : Matrix n n ℂ), (∀ a ∈ 𝔥, ∀ z ∈ V, a * z - z * a ∈ V) →
    (∀ a ∈ 𝔥, a * b - b * a ∈ V) → T b - b ∈ V
def ConjugatingMatrices {n : Type} [Fintype n] [DecidableEq n] (𝔥 : Submodule ℂ (Matrix n n ℂ)) : Set (Matrix n n ℂ) :=
  {c | c.det ≠ 0 ∧ Mov 𝔥 fun b => c * b * c⁻¹}

def AxSchanuelConclusion {ι : Type} (α : ℂ → SymmetricCoordinateSpace g) (y : ℂ → ι → ℂ) : Prop :=
  ∃ 𝔫 : LieSubalgebra ℚ (Mat g ℚ), (∀ a ∈ 𝔫, InSymplecticLieAlgebra a) ∧
    Normal (SiegelComplexStructureOfCoords (α 0)) (realSpan (𝔫 : Set (Mat g ℚ))) ∧
    (∀ᶠ u in 𝓝 (0 : ℂ), SiegelComplexStructureOfCoords (α u) - SiegelComplexStructureOfCoords (α 0) ∈ realSpan (𝔫 : Set (Mat g ℚ))) ∧
    ∃ s : Finset (UpperTriangleIndex g ⊕ ι), GermAlgebraicallyIndependent 0 (fun u (i : s) => Sum.elim (α u) (y u) i.1) ∧
      Module.finrank ℝ ↥(realSpan (𝔫 : Set (Mat g ℚ)) ⊓ pp (SiegelComplexStructureOfCoords (α 0))) + 2 ≤ 2 * s.card

def AxSchanuelUniformisation : Prop :=
  ∀ (g : ℕ) (m : Type) [Fintype m] (U : Unif g m) (α : ℂ → SymmetricCoordinateSpace g) (C : Conn U (α 0)), U.Ω ⊆ HS g →
    AnalyticAt ℂ α 0 → ¬ (∀ᶠ u in 𝓝 (0 : ℂ), α u = α 0) → AxSchanuelConclusion α (fun u p => U.x (α u) (C.f p))
def MonodromyAlgebraOfCovering : Prop :=
  ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (Tot g d e))
    (Γ : Subgroup (Sp g)), IsCov h S Γ → IsConnected S → ∀ (g' : ℕ) (X : Per S Γ g'),
      ∃ 𝔫, IsMon ((fun p => X.pr p.2.1) '' S) X.π.range 𝔫
end SiegelZilberPink.AxSchanuelOnArc
