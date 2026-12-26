/- Reading edition
Formulates model uniqueness, bounded polynomial finiteness, genus bounds, and lifting of
simple plane points, together with reductions to discriminant and plane curve corollaries.
-/

module
public import P.Arithmetic.U.UniformityCountingStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.HankelDeterminantsAndCurves
open NumberField Module Polynomial ArithmeticResults.Curves2

def ModelFieldEquivalence : Prop := ∀ (F K K' : Type) [Field F] [Field K] [Algebra F K] [Field K'] [Algebra F K']
  (G : F[X][X]) (t y : K) (t' y' : K'), ArithmeticResults.Curves2.importedIsModel G t y → ArithmeticResults.Curves2.importedIsModel G t' y' →
    Nonempty (K ≃ₐ[F] K')

def BoundedPolynomialFiniteness : Prop := ∀ (F : Type) [Field F] [NumberField F], (∀ H : ℝ, {a : F | StatementData.ht a ≤ H}.Finite) →
  ∀ (n : ℕ) (H : ℝ), {G : F[X][X] | DegreeLe2 G n ∧ height2 G ≤ H}.Finite

def ReductionChain4 : Prop := SmallHeightModelExists → NorthcottUniformBound → BoundedPolynomialFiniteness → ModelFieldEquivalence → LargeCurvesFinitelyMany

def GenusBoundByDegree : Prop := ∀ n : ℕ, ∃ γ : ℕ, ∀ (F K : Type) [Field F] [CharZero F] [Field K] [Algebra F K]
  (G : F[X][X]) (t y : K), IsCurveFunctionField F K → ArithmeticResults.Curves2.importedIsModel G t y → DegreeLe2 G n → ArithmeticResults.Curves2.genus2 F K ≤ γ

def SmoothPointPlace : Prop := ∀ (F K : Type) [Field F] [CharZero F] [Field K] [Algebra F K] (G : F[X][X])
  (t y : K), IsCurveFunctionField F K → ArithmeticResults.Curves2.importedIsModel G t y → G.IsPrimitive → ∀ a b : F, G.evalEval a b = 0 →
    (derivative G).evalEval a b ≠ 0 → ∃ O ∈ points2 F K, t ∈ O ∧ y ∈ O ∧
      O.valuation (t - algebraMap F K a) < 1 ∧ O.valuation (y - algebraMap F K b) < 1

def SingularFibreBound : Prop := ∀ (F K : Type) [Field F] [CharZero F] [Field K] [Algebra F K] (G : F[X][X]) (t y : K)
  (n : ℕ), ArithmeticResults.Curves2.importedIsModel G t y → DegreeLe2 G n → G.IsPrimitive →
    {p : F × F | G.evalEval p.1 p.2 = 0 ∧ (derivative G).evalEval p.1 p.2 = 0}.encard ≤ n ^ 2 * (2 * n - 1)

def PlaneCorollaryOfDegreePointBound : Prop := DegreeUniformPlaceBound → GenusBoundByDegree → SmoothPointPlace → SingularFibreBound → PlaneModelZeroCountBound

end ArithmeticCore.HankelDeterminantsAndCurves
