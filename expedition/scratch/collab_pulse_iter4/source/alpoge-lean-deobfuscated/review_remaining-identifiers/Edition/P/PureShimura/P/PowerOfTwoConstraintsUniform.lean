/- Reading edition
Defines a statement uniform over lift data asserting that compatible plane models with
algebraic, Laurent-integral images impose power-of-two constraints on the induced map and
its constant terms.
-/

import P.PureShimura.P.PowerOfTwoConstraintStatement
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.F.FrobeniusLiftStripStatements
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer
open Matrix MvPowerSeries LatticeModel
open Lie (isAutomorphismMatrix)
def PowerOfTwoConstraintsHold : Prop := UniformOverLiftData (degree18 := (PureShimuraBounds2.Y.affineLineGrading 5)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {p} e r _ => ∀ m (R R' : Type) [CommRing R] [CommRing R'] (a : LocalAlgebraicChart _ m R) (a' : LocalAlgebraicChart _ m R') (U V : degreeFactor2 p e.W m) N
  (I : LiftingInputData p e.H e.μ e.frobeniusOnValuationRing (4 * N + 1) a U) (I' : LiftingInputData p e.H e.μ e.frobeniusOnValuationRing (4 * N + 1) a V) π, ∀ x ∈ PeriodData p e.H e.μ e.frobeniusOnValuationRing N,
  ∀ (y : R' →+* V.S) g G' (f : U.S →+* FormalCoordinateData 1 e.W) (F : V.S →+* r.O), a.withinBounds p e.H e.μ ⊤ → a'.withinBounds p e.H e.μ ⊤ → a'.Condition p → I.IsChartMorphism I' π →
    isAutomorphismMatrix e.H.L g → isWeightTriangular e.H e.μ g → (∀ d, isGaugeCompatible e.H I'.c a' d (RingHom.id _) y (g * x.map V.j)) → IsLiftCompatible p e.H a' I'.c.φ y G' →
    Intertwining2 I'.c.φ I'.c.G G' (g * x.map V.j) → f.comp U.j = C → F.comp π = r.ι.comp f → FixesLowVectors r.ρ (F.comp y) →
    (∀ i, IsAlgebraic r.ι.range (F (y (a'.t i)))) → (∀ i j, IsAlgebraic r.ι.range (F (g i j))) →
      PowerOfTwoConstraints π (constantCoeff.comp f) (Set.range y ∪ {u | ∃ i j, u = g i j})
end PureShimura2.FrobeniusChartsAndTransfer
