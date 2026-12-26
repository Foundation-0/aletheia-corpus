/- Reading edition
Formulates fixed field, discriminant and fixed degree reductions using plane point and
genus estimates that explicitly assume a curve model.
-/

module
public import P.Arithmetic.D.DifferentialModelHeightReductions

@[expose] public section

noncomputable section
namespace ArithmeticCore.HankelDeterminantsAndCurves.PlaneModels
open NumberField Module Polynomial StatementData ArithmeticResults.Curves2

def UniformPlaneModelPointBound : Prop := ∀ n, ∃ c : ℕ, ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K]
  (G : k[X][X]) (t y : K), IsCurveFunctionField k K → importedIsModel G t y → DegreeLe2 G n →
    (points2 k K).encard ≤ c * ((Prod.fst '' {p : k × k | G.evalEval p.1 p.2 = 0}).encard + 1) ∧
      (G.IsPrimitive → {p : k × k | G.evalEval p.1 p.2 = 0}.encard ≤ (points2 k K).encard + c) ∧ genus2 k K ≤ c

def CurveFixedFieldCorollaryReduction : Prop := UniformPlaneModelPointBound → NumberFieldHeightFacts → ∀ n, HasPlaneModelOfBoundedDegree n →
  (∀ d, LargeHeightFirstCoordinateBound {d} fun C L => C * (1 + L)) → (∀ d, ModelAndPointHeightReduction n {d} fun C L => C * (1 + L)) → UniformPlaceCountBound

def CurveDiscriminantModelReduction : Prop := UniformPlaneModelPointBound → ∀ n, HasPlaneModelOfBoundedDegree n →
  (LargeHeightFirstCoordinateBound Set.univ fun C L => C * (1 + L)) → (ModelAndPointHeightReduction n Set.univ fun C L => C * (1 + L)) → SmallHeightModelExists

def CurveFixedDegreePointReduction : Prop := UniformPlaneModelPointBound → NumberFieldHeightFacts → ∀ n, HasPlaneModelOfBoundedDegree n →
  (∀ d, LargeHeightFirstCoordinateBound {d} fun C L => L + C) → (∀ d, ModelAndPointHeightReduction n {d} fun C L => L + C) → DegreeUniformPlaceBound

def CurvePlaneCorollaryReduction : Prop := UniformPlaneModelPointBound → DegreeUniformPlaceBound → PlaneModelZeroCountBound

end ArithmeticCore.HankelDeterminantsAndCurves.PlaneModels
