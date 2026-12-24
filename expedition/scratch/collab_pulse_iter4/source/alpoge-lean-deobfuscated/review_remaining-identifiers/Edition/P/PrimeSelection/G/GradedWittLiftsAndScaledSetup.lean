/- Reading edition
Defines tail controlled points, approximate and coarse graded lifts, graded Witt actions
with commutation and chain conditions, constraint transport, grid corner parameters, and
the scaled setup bundling these data.
-/

import P.PrimeSelection.U.UniformPrimeSelectionReductions
import P.CoordinateModels.G.GaussianIntervalGradingAndLift
import P.CoordinateModels.G.GaussianGeometricPointFromFiltrations
import P.CoordinateModels.A.AffineWeightedWittSystemData

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.PrimeBounds
open AuxiliaryTheory AuxiliaryTheory.FiniteRankModel AuxiliaryTheory.SubmoduleModel
open AuxiliaryTheory.CoordinateModels (LatticeExpression)
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (PrimeFieldClosure2 SampleSpace finsetIndicator ProjectorGrading IntervalDimensionModel GradedWittRepresentation GeometricPoint2 StripData evaluate2 coordLevel coordinatesOverSlots)
open AuxiliaryTheory.CoordinateModels.WittPolynomials (WittMultiIndex CoordIndex CoordPolynomial integerWittPoint dualIndexWeight WittDualityData weightBelow translatedWeightAbove indicatorWeight2)

section Blocks
variable (p : ℕ) [Fact p.Prime] {B : Type} [Fintype B] [DecidableEq B]
structure TailControlledPoint (Ω : FiniteRankModel.{0} (PrimeFieldClosure2 p)) (j : B → ℕ) (κ : ℝ) extends GeometricPoint2 p Ω j κ where
  Ξ : B → ℝ → Ω.Sub Unit
  eval_pairing_cancels : ∀ β c, C.IsCellSplit (Ξ β c)
  inf_le : ∀ β a a', C.cell {ω | a ≤ (ω β).1} ⊓ Y (Pi.single β (p ^ j β)) (Pi.single β 1) 0 a' ≤ Ξ β (a + a')
  tail : ∀ β (E : Set (SampleSpace B)) (c s : ℝ), MeasurableSet E → 0 ≤ s →
    (∀ ω ∈ E, (ω β).1 + (j β * (ω β).1 + (ω β).2) / (j β + 1) + s ≤ c) →
    relativeDimension (C.cell E ⊓ Ξ β c) ≤ Real.exp (-s ^ 2 / (4 * κ)) * C.ν.real E

variable {p} {j : B → ℕ} {Ω : FiniteRankModel.{0} (PrimeFieldClosure2 p)} {κ : ℝ}
structure ApproxGradedLift {M : FiniteRankModel.{0} (PrimeFieldClosure2 p)} {c : ℕ} (w : IntervalDimensionModel M j c) (s : ℕ) (η : ℝ) where
  N : FiniteRankModel.{0} (PrimeFieldClosure2 p)
  a : GradedWittRepresentation N j
  lift : M.Sub Unit → N.Sub Unit
  lift_inf : ∀ S S', lift (S ⊓ S') = lift S ⊓ lift S'
  lift_top : lift ⊤ = ⊤
  length : ∀ S, relativeDimension S ≤ relativeDimension (lift S) ∧ relativeDimension (lift S) ≤ (1 + η) * relativeDimension S
  blockOfSubmodules : ∀ S, w.G.respectsSubmodule S → a.G.respectsSubmodule (lift S)
  le_lift : ∀ d, a.G.sub2 {d} ≤ lift (w.G.sub2 {h | ∀ β, h β * p ^ j β ≤ d β + s ∧ d β ≤ h β * p ^ j β + s})
  lift_le : ∀ H, lift (w.G.sub2 H) ≤ a.G.sub2 {d | ∃ h ∈ H, ∀ β, h β * p ^ j β ≤ d β + s ∧ d β ≤ h β * p ^ j β + s}
  move : ∀ ε d, (a.G.sub2 {d}).mapEnd (evaluate2 a.T ε) ≤ lift ((w.G.sub2 {h | ∀ β, h β * p ^ j β ≤ d β + s}).mapEnd (w.U ε).1)

structure StripLift (X : GeometricPoint2 p Ω j κ) (P : StripData) (η : ℝ) {N : FiniteRankModel.{0} (PrimeFieldClosure2 p)} (G : ProjectorGrading N (B → ℕ))
    (τ : (B → ℕ) → B → ℝ) (r : ℝ) where
  lift : Ω.Sub Unit → N.Sub Unit
  mono : Monotone lift
  lift_inf : ∀ S S', X.baseKernel P ≤ S' → lift (S ⊓ S') = lift S ⊓ lift S'
  liftEq : ∀ S, lift (S ⊓ X.M P ⊔ X.baseKernel P) = lift S
  length : ∀ S, relativeDimension (lift S) - (relativeDimension (S ⊓ X.M P) - relativeDimension (S ⊓ X.baseKernel P)) ∈ Set.Icc 0 η
  blockOfSubmodules : ∀ S, X.C.IsCellSplit S → G.respectsSubmodule (lift S)
  top : ∀ d, G.π d ≠ 0 → ∀ β, τ d β ≤ P.R + P.Δ + r
  le_lift : ∀ d, G.sub2 {d} ≤ lift (X.C.cell (P.boundedStrip ∩ {ω | ∀ β, |P.y ω β - τ d β| ≤ r}))
  lift_le : ∀ E, MeasurableSet E → lift (X.C.cell E) ≤ G.sub2 {d | ∃ ω ∈ E ∩ P.boundedStrip, ∀ β, |P.y ω β - τ d β| ≤ r}

structure CoarseGradedLift (X : GeometricPoint2 p Ω j κ) (P : StripData) (D : ℕ) (η : ℝ) where
  N : FiniteRankModel.{0} (PrimeFieldClosure2 p)
  a : GradedWittRepresentation N j
  L : StripLift X P η a.G (CoordinateModels.AuxiliaryEstimate.rescaledCoord p j D) 2
  move : ∀ (z : B → ℤ) (T : Finset B) d (c : ℝ), c ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - CoordinateModels.AuxiliaryEstimate.rescaledCoord p j D d β) →
    (a.G.sub2 {d}).mapEnd (evaluate2 a.T (integerWittPoint p (PrimeFieldClosure2 p) z)) ≤ L.lift (X.Y z (finsetIndicator T) 0 c)
end Blocks

section PrimeDefects
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
def scaledCoord2 (p : ℕ) (t : CoordIndex dep → ℕ) (β : CoordIndex dep) : ℝ := t β / (p : ℝ) ^ β.1.2
def weightedCoordSum (p : ℕ) (ω : ι → ℝ) (t : CoordIndex dep → ℕ) : ℝ := ∑ β, ω β.1.1 * scaledCoord2 p t β

structure GradedWittAction (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) where
  N : FiniteRankModel.{0} (PrimeFieldClosure2 p)
  G : ProjectorGrading N (CoordIndex dep → ℕ)
  ϱ : CoordPolynomial (PrimeFieldClosure2 p) dep →ₐ[PrimeFieldClosure2 p] N.toSubmoduleModel.endomorphismAlgebra
  ν : CoordIndex dep → N.toSubmoduleModel.endomorphismAlgebra
  r : CoordIndex dep → WittMultiIndex dep →₀ N.toSubmoduleModel.endomorphismAlgebra
  generator : ∀ β, ϱ (MvPolynomial.X β) = ν β + (r β).sum fun _ f => f
  exists_uniform_gram_eq : ∀ β t, ν β * G.π t = G.π (t + Pi.single β 1) * ν β
  hCommute : ∀ β s t, r β s * G.π t = G.π (t + s) * r β s
  hChain3 : ∀ β, ∀ s ∈ (r β).support,
    (∀ β' ∈ s.support, β'.1.1 = β.1.1 ∧ β.1.2 < β'.1.2) ∧ dualIndexWeight p 1 s = 1 / (p : ℝ) ^ β.1.2
  commute : ∀ β β' s s', Commute (ν β) (ν β') ∧ Commute (ν β) (r β' s') ∧ Commute (r β s) (r β' s')

namespace GradedWittAction
variable (Z : GradedWittAction p dep)
def box (a a' : ℝ) : Z.N.Sub Unit := Z.G.sub2 {t | ∀ β, a ≤ scaledCoord2 p t β ∧ scaledCoord2 p t β < a'}
def kernel (h : ℕ) : Z.N.Sub Unit :=
  Sub.comapEnd ((Finset.univ : Finset (CoordIndex dep)).toList.map fun β => Z.ν β ^ (p ^ β.1.2 * h)).prod ⊥
structure Reduction2 (h : ℕ) where
  π : WittMultiIndex dep →₀ Z.N.toSubmoduleModel.endomorphismAlgebra
  degree : ∀ a t, π a * Z.G.π t ≠ 0 → ∀ l, dualIndexWeight p (indicatorWeight2 {l}) a = ∑ β ∈ coordinatesOverSlots dep {l}, scaledCoord2 p t β
  linear : ∀ β a, dualIndexWeight p 1 a ≤ h →
    π a * Z.ϱ (MvPolynomial.X β) = if a β = 0 then 0 else π (a - Finsupp.single β 1)
  short : ∀ (H : Set (CoordIndex dep → ℕ)) (S : Z.N.Sub Unit), (∀ t ∈ H, ∀ β, scaledCoord2 p t β ≤ h) → S ≤ Z.G.sub2 H →
    (∀ t ∈ H, S.mapEnd (π (Finsupp.equivFunOnFinite.symm t)) = ⊥) → relativeDimension S ≤ relativeDimension (Z.G.sub2 H ⊓ Z.kernel h)
end GradedWittAction

variable {Ω : FiniteRankModel.{0} (PrimeFieldClosure2 p)} {κ : ℝ}
structure PointedWittLift (X : GeometricPoint2 p Ω (coordLevel dep) κ) (P : StripData) (η : ℝ) (e : (ι → ℤ) → CoordPolynomial (PrimeFieldClosure2 p) dep)
    extends GradedWittAction p dep where
  L : StripLift X P η G (scaledCoord2 p) 3
  point : ∀ (z : ι → ℤ) (T : Finset (CoordIndex dep)) t (c : ℝ), c ≤ ∑ β ∈ T, (P.A + P.Δ - 6 - scaledCoord2 p t β) →
    (G.sub2 {t}).mapEnd (ϱ (e z)) ≤ L.lift (X.Y (fun β => z β.1.1) (finsetIndicator T) 0 c)
  last : ∀ β, ∃ f : Polynomial (PrimeFieldClosure2 p), f.coeff 0 = 1 ∧ ∀ t (c : ℝ), c ≤ P.A + P.Δ - 6 - scaledCoord2 p t β →
    (G.sub2 {t}).mapEnd (Polynomial.aeval (ν β ^ p ^ β.1.2) f) ≤ L.lift (X.Y (Pi.single β (p ^ β.1.2)) (Pi.single β 1) 0 c)

def initialNodeLabel (X : GeometricPoint2 p Ω (coordLevel dep) κ) (P : StripData) : Constraint ι (ι → ℤ) → Ω.Sub Unit
  | .t z T θ => X.M P ⊓ X.Y (fun β => z β.1.1) (finsetIndicator (coordinatesOverSlots dep T)) 0 ((coordinatesOverSlots dep T).card * P.A - θ * P.N) ⊔ X.exceptionalCell P
  | .c ω γ => X.M P ⊓ X.Y 0 0 (fun β => ω β.1.1) (γ * P.N) ⊔ X.exceptionalCell P
def PointedWittLift.transportModel {X : GeometricPoint2 p Ω (coordLevel dep) κ} {P : StripData} {η : ℝ} {e : (ι → ℤ) → CoordPolynomial (PrimeFieldClosure2 p) dep}
    (Z : PointedWittLift X P η e) : Constraint ι (ι → ℤ) → Z.N.Sub Unit
  | .t z T θ => (Z.G.sub2 {t | ∑ β ∈ coordinatesOverSlots dep T, (scaledCoord2 p t β - P.Δ + 6) ≤ θ * P.N}).mapEnd (Z.ϱ (e z)) ⊔
      Z.L.lift (X.exceptionalCell P)
  | .c ω γ => Z.L.lift (initialNodeLabel X P (.c ω γ))
def Admissible3 : Constraint ι (ι → ℤ) → Prop
  | .t _ T _ => T.Nonempty
  | .c ω _ => ∀ l, ω l ≤ 1
def of_radius_le (e : ℝ) : Constraint ι (ι → ℤ) → Constraint ι (ι → ℤ)
  | .t z T θ => .t z T (θ + e)
  | .c ω γ => .c ω (γ - e)
def exprSubmodule (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N N' : ℝ) :
    LatticeExpression (Constraint ι (ι → ℤ)) → Submodule (PrimeFieldClosure2 p) (CoordPolynomial (PrimeFieldClosure2 p) dep)
  | .atom (.t z T θ) => translatedWeightAbove dep (PrimeFieldClosure2 p) (integerWittPoint p (PrimeFieldClosure2 p) z) (indicatorWeight2 T) (θ * N) ⊓ weightBelow p dep (PrimeFieldClosure2 p) 1 N'
  | .atom (.c ω γ) => weightBelow p dep (PrimeFieldClosure2 p) (fun l => (ω l : ℝ)) (γ * N) ⊓ weightBelow p dep (PrimeFieldClosure2 p) 1 N'
  | .sup x y => exprSubmodule p dep N N' x ⊓ exprSubmodule p dep N N' y
  | .inf x y => exprSubmodule p dep N N' x ⊔ exprSubmodule p dep N N' y
end PrimeDefects

def gridCorner (b n : ℕ) (a e σ : ℝ) : StripData :=
  ⟨n * a * σ, e / (2 * b) / (n * a) * σ, e / (2 * b) * (e / (2 * b) / (n * a) * σ), σ ^ 2, e / (2 * b), 1, (a - 1) * σ⟩
def gaussianMassConstant {ι : Type} [Fintype ι] (dep : ι → ℕ) (n : ℕ) (a e : ℝ) : ℝ :=
  (∏ β : CoordIndex dep, Real.exp (-(n * a) ^ 2 / (2 * (β.1.2 + 1))) *
    ((e / (2 * Fintype.card (CoordIndex dep))) ^ 2 / (n * a)) ^ 2 / (8 * (β.1.2 + 1))) / 2

structure TranscendenceBasisAlgSize (b n : ℕ) (a e σ : ℝ) : Prop where
  blocks : 1 ≤ b
  order : 1 ≤ n
  eBounds : 0 < e ∧ e ≤ 1 / 4
  tail : 3 ≤ a ∧ 6 * (b : ℝ) ≤ Real.exp ((a - 1) ^ 2 / 4)
  hLogLarge : 320 * (b : ℝ) ^ 3 * n * a / e ^ 2 ≤ σ

structure ScaledSetup (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n : ℕ)
    (a e σ : ℝ) where
  depth : ∀ l, 0 < dep l ∧ dep l ≤ n
  sizes : TranscendenceBasisAlgSize (Fintype.card (CoordIndex dep)) n a e σ
  prime : σ ^ 3 ≤ p
  Ω : FiniteRankModel.{0} (PrimeFieldClosure2 p)
  X : TailControlledPoint p Ω (coordLevel dep) (σ ^ 2)
  E : (ι → ℤ) → CoordPolynomial (PrimeFieldClosure2 p) dep
  dist : ∃ π, WittDualityData p dep (PrimeFieldClosure2 p) π E
  Z : PointedWittLift X.toGeometricPoint2 (gridCorner (Fintype.card (CoordIndex dep)) n a e σ) (1 / (4 * σ)) E

def forallScaledSetups (Q : ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n : ℕ)
    (a e σ : ℝ), ScaledSetup p dep n a e σ → ℝ → StripData → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n : ℕ) (a e σ : ℝ)
    (S : ScaledSetup p dep n a e σ), Q p ι dep n a e σ S (Fintype.card (CoordIndex dep)) (gridCorner (Fintype.card (CoordIndex dep)) n a e σ)

end ArithmeticCore.PrimeBounds
