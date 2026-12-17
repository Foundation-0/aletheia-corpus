/- Reading edition
Defines points of the Siegel space as upper-triangular coordinates, the arithmetic action,
symplectic Lie conditions, algebraic-over relations, uniformization data and covers, and
states the analytic arc Lie algebra bound.
-/

import Mathlib
import P.Siegel.S.SiegelModularAtypicalSetting

set_option autoImplicit false
noncomputable section
namespace Siegel2.AnalyticUniformization
open Matrix Complex Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

abbrev hNLeMul3 (g : ℕ) := Fin g ⊕ Fin g
abbrev archimedeanSum (g : ℕ) := {p : Fin g × Fin g // p.1 ≤ p.2}
abbrev Point3 (g : ℕ) := archimedeanSum g → ℂ
def sym (v : Point3 g) : CoordinateFamily g :=
  of fun i j => if h : i ≤ j then v ⟨(i, j), h⟩ else v ⟨(j, i), le_of_not_ge h⟩
def upperTriangularCoords (τ : CoordinateFamily g) : Point3 g := fun p => τ p.1.1 p.1.2
def heightSubmodule (g : ℕ) : Set (Point3 g) := {v | sym v ∈ siegelProof g}
def act5 (γ : SubFamily g) (v : Point3 g) : Point3 g := upperTriangularCoords (act2 γ.1 (sym v))
def evalSup (τ : CoordinateFamily g) : MatrixFamily g ℝ :=
  fromBlocks (τ.map re * (τ.map im)⁻¹) (-(τ.map im + τ.map re * (τ.map im)⁻¹ * τ.map re))
    (τ.map im)⁻¹ (-((τ.map im)⁻¹ * τ.map re))
def imagPartMatrix (v : Point3 g) : MatrixFamily g ℝ := evalSup (sym v)
def IsSymplecticLieSubalgebra {R : Type} [CommRing R] (a : MatrixFamily g R) : Prop :=
  aᵀ * Matrix.J (Fin g) R + Matrix.J (Fin g) R * a = 0
def repMatrix (R : Type) [CommRing R] (γ : SubFamily g) : MatrixFamily g R := γ.1.map (Int.cast : ℤ → R)
def conjAction3 (R : Type) [CommRing R] (γ : SubFamily g) (b : MatrixFamily g R) : MatrixFamily g R := repMatrix R γ * b * repMatrix R γ⁻¹
def pp (J : MatrixFamily g ℝ) : Submodule ℝ (MatrixFamily g ℝ) :=
  LinearMap.ker (LinearMap.mulRight ℝ J + LinearMap.mulLeft ℝ J)
def ev (τ : CoordinateFamily g) (a : MatrixFamily g ℂ) : CoordinateFamily g := fromCols (1 : CoordinateFamily g) (-τ) * a * fromRows τ (1 : CoordinateFamily g)
def isPositiveComplexStructure (J : MatrixFamily g ℝ) : Prop :=
  J * J = -1 ∧ IsSymplecticLieSubalgebra J ∧ (-(Matrix.J (Fin g) ℝ * J)).PosDef
def IsCommutatorStable (J : MatrixFamily g ℝ) (U : Submodule ℝ (MatrixFamily g ℝ)) : Prop := ∀ a ∈ U, J * a - a * J ∈ U
def minimalBreakpoints {R n : Type} [CommRing R] [Fintype n] (U : Set (Matrix n n R)) : Submodule R (Matrix n n R) :=
  Submodule.span R {c | ∃ a ∈ U, ∃ b ∈ U, c = a * b - b * a}
def isCommutatorInGammaSpan (R : Type) [Field R] [CharZero R] (Γ : Subgroup (SubFamily g)) (a : MatrixFamily g ℚ) : Prop :=
  ∃ (s : Finset (SubFamily g)) (c : SubFamily g → ℚ), (∀ γ ∈ s, γ ∈ Γ) ∧ ∀ b : MatrixFamily g R,
    a.map (Rat.cast : ℚ → R) * b - b * a.map (Rat.cast : ℚ → R) = ∑ γ ∈ s, (c γ : R) • (conjAction3 R γ b - b)

section
variable (𝕜 : Type) [RCLike 𝕜] {E m n : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
def matrixAnalyticOn (f : E → Matrix m n 𝕜) (s : Set E) : Prop := ∀ i j, AnalyticOnNhd 𝕜 (fun x => f x i j) s
def hNoPrimeFactor (f : E → Matrix m n 𝕜) (x v : E) : Matrix m n 𝕜 := of fun i j => fderiv 𝕜 (fun y => f y i j) x v
end
def laplacian2 (f : ℂ → ℝ) (u : ℂ) : ℝ :=
  fderiv ℝ (fun z => fderiv ℝ f z 1) u 1 + fderiv ℝ (fun z => fderiv ℝ f z I) u I
def upperHalf : Set ℂ := {u | 0 < u.im}
def ackermannBound2 (u : ℂ) : ℝ := ‖u + I‖ ^ 2 / u.im

def evalAtMatrix {p : Type} (Hp : p → p → MvPolynomial (hNLeMul3 g × hNLeMul3 g) ℝ) (J : MatrixFamily g ℝ) : Matrix p p ℝ :=
  of fun i j => MvPolynomial.eval (fun e => J e.1 e.2) (Hp i j)
structure EquivariantPositiveMetric (g : ℕ) (p : Type) [Fintype p] [DecidableEq p] where
  ρ : SubFamily g →* Matrix p p ℤ
  rep2 : MatrixFamily g ℝ →ₗ[ℝ] Matrix p p ℝ
  Hp : p → p → MvPolynomial (hNLeMul3 g × hNLeMul3 g) ℝ
  pos : ∀ v ∈ heightSubmodule g, (evalAtMatrix Hp (imagPartMatrix v)).PosDef
  inv : ∀ γ, ∀ v ∈ heightSubmodule g, ((ρ γ).map (Int.cast : ℤ → ℝ))ᵀ * evalAtMatrix Hp (imagPartMatrix (act5 γ v)) *
    (ρ γ).map (Int.cast : ℤ → ℝ) = evalAtMatrix Hp (imagPartMatrix v)
  shiftDerivation : ∀ v ∈ heightSubmodule g, ∀ w : Point3 g, hNoPrimeFactor ℝ (fun y => evalAtMatrix Hp (imagPartMatrix y)) v w = evalAtMatrix Hp (imagPartMatrix v) * rep2 (hNoPrimeFactor ℝ imagPartMatrix v (I • w))

structure Uniform2 (g : ℕ) (m : Type) [Fintype m] where
  Γ : Subgroup (SubFamily g)
  Ω : Set (Point3 g)
  x : Point3 g → m → ℂ
  isOpen : IsOpen Ω
  boundary_condition_of_approx : ∀ γ ∈ Γ, ∀ v ∈ Ω, (den γ.1 (sym v)).det ≠ 0
  exists_stabilize_of_monotone : ∀ γ ∈ Γ, ∀ v ∈ Ω, act5 γ v ∈ Ω ∧ x (act5 γ v) = x v
  hAnalytic2 : AnalyticOnNhd ℂ x Ω
  theta_tangent_eq_zero_of_proportional : ∀ v ∈ Ω, ∃ f : archimedeanSum g → m, Function.Injective (fderiv ℂ (fun y p => x y (f p)) v)
  proper : ∀ K : Set (m → ℂ), IsCompact K → ∃ K' ⊆ Ω, IsCompact K' ∧
    ∀ v ∈ Ω, x v ∈ K → ∃ γ ∈ Γ, act5 γ v ∈ K'

def polyEvalAt {d : Type} (P : Polynomial (MvPolynomial d ℂ)) (w : d → ℂ) (y : ℂ) : ℂ :=
  (P.map (MvPolynomial.eval w)).eval y
def isAlgebraicOver {E d : Type} (D : Set E) (ξ : E → d → ℂ) (φ : E → ℂ) : Prop :=
  ∃ P : Polynomial (MvPolynomial d ℂ), P ≠ 0 ∧ ∀ w ∈ D, polyEvalAt P (ξ w) (φ w) = 0
def isAlgebraicFunction {d : Type} (D : Set (d → ℂ)) (φ : (d → ℂ) → ℂ) : Prop := isAlgebraicOver D id φ
def isAlgIndependentGerm {d : Type} (u0 : ℂ) (a : ℂ → d → ℂ) : Prop :=
  ∀ P : MvPolynomial d ℂ, (∀ᶠ u in 𝓝 u0, MvPolynomial.eval (a u) P = 0) → P = 0

structure LocalChartModel {m : Type} [Fintype m] (U : Uniform2 g m) (v1 : Point3 g) where
  baseForm : Point3 g → MatrixFamily g ℂ
  μ : Point3 g → ℂ
  f : archimedeanSum g → m
  W : Set (Point3 g)
  B : archimedeanSum g → Point3 g → MatrixFamily g ℂ
  entryAnalytic : matrixAnalyticOn ℂ baseForm U.Ω
  stab : ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, ∃ κ : ℂ, κ ≠ 0 ∧ baseForm (act5 γ v) = κ • (repMatrix ℂ γ * baseForm v)
  flag : ∀ v ∈ U.Ω, (baseForm v).toBlocks₁₂ = sym v * (baseForm v).toBlocks₂₂
  isOpen : IsOpen W
  mem : v1 ∈ W
  sub : W ⊆ U.Ω
  chart2 : ∀ v ∈ W, Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v)
  analytic2 : AnalyticOnNhd ℂ μ W
  ne : ∀ v ∈ W, μ v ≠ 0 ∧ (baseForm v).det ≠ 0
  regularB : ∀ k, matrixAnalyticOn ℂ (B k) W
  conn : ∀ v ∈ W, ∀ w, hNoPrimeFactor ℂ (fun y => (μ y)⁻¹ • baseForm y) v w =
    ((μ v)⁻¹ • baseForm v) * ∑ k, fderiv ℂ (fun y => U.x y (f k)) v w • B k v
  exists_poly_eval_ne_zero : ∀ j, isAlgebraicOver W (fun v p => U.x v (f p)) (fun v => U.x v j)
  algDomain : ∀ k i j, isAlgebraicOver W (fun v p => U.x v (f p)) (fun v => B k v i j)

structure DefiningMatrices (d ι : Type) where
  P : ι → Polynomial (MvPolynomial d ℂ)
  h : MvPolynomial d ℂ
  ne : h ≠ 0
  lc : ∀ j, (P j).leadingCoeff ∣ h
  sep : ∀ j, ∃ u v, u * P j + v * Polynomial.derivative (P j) = Polynomial.C h

abbrev StepFiber (g : ℕ) (e : Type) := Point3 g × (e → ℂ)
abbrev ParameterFiberPair (g : ℕ) (d e : Type) := (d → ℂ) × StepFiber g e
def actFiber {e : Type} (γ : SubFamily g) (q : StepFiber g e) : StepFiber g e := (act5 γ q.1, q.2)
section
variable {m d e : Type} [Fintype m] [Fintype d] [Fintype e]
def MatchedBasic (U : Uniform2 g m) (Q : DefiningMatrices d (m ⊕ e)) (w : d → ℂ) (q : StepFiber g e) : Prop :=
  MvPolynomial.eval w Q.h ≠ 0 ∧ q.1 ∈ U.Ω ∧ ∀ j, polyEvalAt (Q.P j) w (Sum.elim (U.x q.1) q.2 j) = 0
def exists_two_coordinate_family (U : Uniform2 g m) (Q : DefiningMatrices d (m ⊕ e)) : Set (ParameterFiberPair g d e) :=
  {p | ∃ σ : (d → ℂ) → StepFiber g e, AnalyticAt ℂ σ p.1 ∧ σ p.1 = p.2 ∧ ∀ᶠ w in 𝓝 p.1, MatchedBasic U Q w (σ w)}
structure IsEquivariantSheetCover (h : MvPolynomial d ℂ) (S : Set (ParameterFiberPair g d e)) (Γ : Subgroup (SubFamily g)) : Prop where
  ne : h ≠ 0
  mem : ∀ p ∈ S, MvPolynomial.eval p.1 h ≠ 0 ∧ ∀ γ ∈ Γ, (den γ.1 (sym p.2.1)).det ≠ 0
  exists_stabilize_of_monotone : ∀ γ ∈ Γ, ∀ p ∈ S, (p.1, actFiber γ p.2) ∈ S
  loc : ∀ w0, MvPolynomial.eval w0 h ≠ 0 → ∃ r > 0, ∃ 𝓑 : Set ((d → ℂ) → StepFiber g e), 𝓑.Finite ∧
    (∀ σ ∈ 𝓑, AnalyticOnNhd ℂ σ (Metric.ball w0 r) ∧ ∀ w ∈ Metric.ball w0 r, (w, σ w) ∈ S) ∧
    ∀ p ∈ S, p.1 ∈ Metric.ball w0 r → ∃ γ ∈ Γ, ∃ σ ∈ 𝓑, p.2 = actFiber γ (σ p.1)
  inj : ∀ p ∈ S, ∃ W ∈ 𝓝 p, Set.InjOn Prod.fst (S ∩ W)
structure PeriodicAnalyticData (S : Set (ParameterFiberPair g d e)) (Γ : Subgroup (SubFamily g)) (g' : ℕ) where
  pr : Point3 g → Point3 g'
  π : Γ →* SubFamily g'
  hAnalytic2 : ∀ p ∈ S, AnalyticAt ℂ pr p.2.1 ∧ pr p.2.1 ∈ heightSubmodule g'
  stab : ∀ γ : Γ, ∀ p ∈ S, pr (act5 γ.1 p.2.1) = act5 (π γ) (pr p.2.1)
structure MinimalLieAlgebraData (S : Set (Point3 g)) (Γ : Subgroup (SubFamily g)) (𝔫 : LieSubalgebra ℚ (MatrixFamily g ℚ)) : Prop where
  sp : ∀ a ∈ 𝔫, IsSymplecticLieSubalgebra a
  diff : ∀ v ∈ S, ∀ v' ∈ S, imagPartMatrix v - imagPartMatrix v' ∈ realSpan2 (𝔫 : Set (MatrixFamily g ℚ))
  least : ∀ 𝔪 : LieSubalgebra ℚ (MatrixFamily g ℚ),
    (∀ v ∈ S, ∀ v' ∈ S, imagPartMatrix v - imagPartMatrix v' ∈ realSpan2 (𝔪 : Set (MatrixFamily g ℚ))) → 𝔫 ≤ 𝔪
  normal : ∀ v ∈ S, IsCommutatorStable (imagPartMatrix v) (realSpan2 (𝔫 : Set (MatrixFamily g ℚ)))
  span : ∀ a ∈ 𝔫, isCommutatorInGammaSpan ℚ Γ a
def logDeriv2 {n : Type} [Fintype n] [DecidableEq n] [DecidableEq d] (c : (d → ℂ) → Matrix n n ℂ) (i : d)
    (w : d → ℂ) : Matrix n n ℂ := hNoPrimeFactor ℂ c w (Pi.single i 1) * (c w)⁻¹
end
def norm2 {n : Type} [Fintype n] (𝔥 : Submodule ℂ (Matrix n n ℂ)) : Set (Matrix n n ℂ) :=
  {b | ∀ a ∈ 𝔥, b * a - a * b ∈ 𝔥}
def isInertConjugate {n : Type} [Fintype n] (𝔥 : Submodule ℂ (Matrix n n ℂ)) (T : Matrix n n ℂ → Matrix n n ℂ) : Prop :=
  ∀ (V : Submodule ℂ (Matrix n n ℂ)) (b : Matrix n n ℂ), (∀ a ∈ 𝔥, ∀ z ∈ V, a * z - z * a ∈ V) →
    (∀ a ∈ 𝔥, a * b - b * a ∈ V) → T b - b ∈ V
def HeightAtMost2 {n : Type} [Fintype n] [DecidableEq n] (𝔥 : Submodule ℂ (Matrix n n ℂ)) : Set (Matrix n n ℂ) :=
  {c | c.det ≠ 0 ∧ isInertConjugate 𝔥 fun b => c * b * c⁻¹}

def existsBoundingLieAlgebra {ι : Type} (α : ℂ → Point3 g) (y : ℂ → ι → ℂ) : Prop :=
  ∃ 𝔫 : LieSubalgebra ℚ (MatrixFamily g ℚ), (∀ a ∈ 𝔫, IsSymplecticLieSubalgebra a) ∧
    IsCommutatorStable (imagPartMatrix (α 0)) (realSpan2 (𝔫 : Set (MatrixFamily g ℚ))) ∧
    (∀ᶠ u in 𝓝 (0 : ℂ), imagPartMatrix (α u) - imagPartMatrix (α 0) ∈ realSpan2 (𝔫 : Set (MatrixFamily g ℚ))) ∧
    ∃ s : Finset (archimedeanSum g ⊕ ι), isAlgIndependentGerm 0 (fun u (i : s) => Sum.elim (α u) (y u) i.1) ∧
      Module.finrank ℝ ↥(realSpan2 (𝔫 : Set (MatrixFamily g ℚ)) ⊓ pp (imagPartMatrix (α 0))) + 2 ≤ 2 * s.card

def analyticArcLieAlgebraBound : Prop :=
  ∀ (g : ℕ) (m : Type) [Fintype m] (U : Uniform2 g m) (α : ℂ → Point3 g) (C : LocalChartModel U (α 0)), U.Ω ⊆ heightSubmodule g →
    AnalyticAt ℂ α 0 → ¬ (∀ᶠ u in 𝓝 (0 : ℂ), α u = α 0) → existsBoundingLieAlgebra α (fun u p => U.x (α u) (C.f p))
def CanonicalHeightBoundForInducedHom : Prop :=
  ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (ParameterFiberPair g d e))
    (Γ : Subgroup (SubFamily g)), IsEquivariantSheetCover h S Γ → IsConnected S → ∀ (g' : ℕ) (X : PeriodicAnalyticData S Γ g'),
      ∃ 𝔫, MinimalLieAlgebraData ((fun p => X.pr p.2.1) '' S) X.π.range 𝔫
end Siegel2.AnalyticUniformization
