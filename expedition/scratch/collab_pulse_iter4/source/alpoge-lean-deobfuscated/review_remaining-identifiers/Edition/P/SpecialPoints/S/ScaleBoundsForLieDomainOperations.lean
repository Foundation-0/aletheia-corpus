/- Reading edition
Defines domain size bounds and supplies instances propagating them through scalar
extensions, arithmetic actions, adjoint matrices, Killing forms and complex projections.
-/

import P.SpecialPoints.Z.ZilberPinkCoreStatementPredicates
import P.SpecialPoints.G.GraphBoundsAndFunctionComposition
import P.PureShimura.Z.ZilberPinkSubdatumAndModularFormStatements

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds2.K
open PureShimura2 Matrix Complex
variable {s : Sc} {i j k l n m : ℕ} {K α E : Type} [Field K] [FiniteCoords K E] {T : thetaChar K} {L : LieLattice2 n} {D : Datum2}

class BoxRow (s : Sc) {n : ℕ} (L : LieLattice2 n) (j : outParam ℕ) : Prop where h : Small2 L (s.affineLineGrading j)
class DomainSizeBound (s : Sc) (D : Datum2) (j : outParam ℕ) : Prop where h : isBoundedDatum D (s.affineLineGrading j)
theorem BoxRow.dim (h : BoxRow s L j) : levelPowerOperator s n j := ⟨h.h.1⟩
theorem levelPowerOperator.abs2 {c : ℤ} (h : |c| ≤ s.affineLineGrading j) : levelPowerOperator s c.natAbs j := ⟨Int.ofNat_le.1 ((Int.natCast_natAbs c).trans_le h)⟩
instance BoxRow.c [h : BoxRow s L j] {x y z} : levelPowerOperator s (L.c x y z).natAbs j := .abs2 (h.h.2 x y z)
instance DomainSizeBound.certificateBoxes [h : DomainSizeBound s D j] : BoxRow s D.L j := ⟨h.h.2.1⟩
instance DomainSizeBound.dim [h : BoxRow s D.L j] : levelPowerOperator s D.n j := h.dim
instance DomainSizeBound.y [h : DomainSizeBound s D j] : smallCols ℝ s D.y₀ j := ⟨h.h.2.2⟩
theorem smallCols.exists_lattice_matrix_factorization {A : Matrix (Fin m) (Fin n) ℚ} (h : ReducedFourVertexData (s.affineLineGrading j) A) : smallCols ℚ s A j := ⟨fun y => h y.1 y.2.1⟩
section
variable {A : Matrix (Fin m) (Fin n) ℚ} [smallCols ℚ s A j]
instance smallCols.realMatrix : smallCols ℝ s (realMatrix A) (j + 1) := .ratCastMatrix
instance smallCols.hMem8 [FiniteCoords K ℂ] [generatedSubalgebra K ℂ] : smallCols K s (SubdataAndModularForms.hMem8 A) (j + 1) := .ratCastMatrix
instance smallCols.realSquareMatrix {A : SquareMatrix n ℚ} [smallCols ℚ s A j] : smallCols ℝ s (W.realSquareMatrix A) (j + 1) := .ratCastMatrix
instance smallCols.countable_algebraicClosure_rat {x : Vec2 n ℚ} [smallCols ℚ s x j] : smallCols ℝ s (countable_algebraicClosure_rat x) (j + 1) := ⟨fun y => (smallCols.embed2 (q := x y.1)).al y.2⟩
instance smallCols.domainActionMatrix [FiniteCoords K ℂ] [generatedSubalgebra K ℂ] {γ : IntGL D.n} [∀ x y, levelPowerOperator s (γ.1 x y).natAbs j] : smallCols K s (EntrywiseAnalyticAt.domainActionMatrix D γ) (j + 1) := .intCastMatrix
variable [FiniteCoords ℝ α] {f : α → Vec2 n ℝ} [h : polyQbar ℝ s f i] [levelPowerOperator s n k]
instance Place2.reindexRat : Place2 ℝ s (fun a => W.reindexRat A (f a)) (max i (max j k) + 3) :=
  have : levelPowerOperator s (lexKey ℝ α) i := ⟨h.p.c⟩
  (polyQbar.modularAction (M := fun _ => PureShimura2.realMatrix A)).up
instance Place2.act2 {γ : IntGL n} [∀ x y, levelPowerOperator s (γ.1 x y).natAbs l] : Place2 ℝ s (fun a => act2 γ (f a)) (max i (max l k) + 3) :=
  have : levelPowerOperator s (lexKey ℝ α) i := ⟨h.p.c⟩
  (polyQbar.modularAction (M := fun _ => γ.1.map (Int.cast : ℤ → ℝ))).up
instance Place2.permutationTags : Place2 ℝ s (fun a => permutationTags (f a)) i := ⟨h.p.c, fun y => (Place2.ofRealComp (h := .map_mem2 (h := h.p))).h y.2⟩
end
section
variable [CommRing E] [generatedSubalgebra K E] [u : BoxRow s L j]
instance Place2.ad [FiniteCoords K α] {f : α → Fin n → E} [h : polyQbar K s f i] : Place2 K s (fun a => ad L E (f a)) (max i j + 3) :=
  have := h.p; have : levelPowerOperator s (lexKey K α) i := ⟨h.p.c⟩; have := u.dim
  (inferInstance : Place2 K s (fun a => ∑ x, f a x • (L.c x).map (Int.cast : ℤ → E)) _).up
instance smallCols.killingMatrix2 : smallCols K s (killingMatrix2 L E) (j + 4) :=
  have := u.dim
  ⟨(show Matrix.of (fun x y => ((L.c x).map (Int.cast : ℤ → E) * (L.c y).map (Int.cast : ℤ → E)).trace) = PureShimura2.killingMatrix2 L E from
    Matrix.ext fun x y => by simp [PureShimura2.killingMatrix2, trace, mul_apply]) ▸ degreeBlock s _⟩
end
variable [u : BoxRow s D.L j]
instance Place2.e2 [FiniteCoords K α] [FiniteCoords K ℂ] [generatedSubalgebra K ℂ] {f : α → Vec2 D.n ℂ} [h : polyQbar K s f i] : Place2 K s (fun a => D.e2 (f a)) (max i j + 7) :=
  have : levelPowerOperator s (lexKey K α) i := ⟨h.p.c⟩
  (inferInstance : Place2 K s (fun a => 1 + PureShimura2.ad D.L ℂ (f a) + (2 : ℂ)⁻¹ • PureShimura2.ad D.L ℂ (f a) ^ 2) _).up
variable [FiniteCoords ℝ α] {f g : α → Vec2 D.n ℝ} [h : polyQbar ℝ s f i]
instance Place2.exceptionRateNNReal : Place2 ℝ s (fun a => N.exceptionRateNNReal D (f a)) (max i j + 7) :=
  have : levelPowerOperator s (lexKey ℝ α) i := ⟨h.p.c⟩
  (inferInstance : Place2 ℝ s (fun a => 1 + (2 : ℝ) • PureShimura2.ad D.L ℝ (f a) ^ 2) _).up
instance Place2.twistedKillingForm : Place2 ℝ s (fun a => D.twistedKillingForm (f a)) (max i j + 10) :=
  have : levelPowerOperator s (lexKey ℝ α) i := ⟨h.p.c⟩
  (inferInstance : Place2 ℝ s (fun a => -(killingMatrix2 D.L ℝ * N.exceptionRateNNReal D (f a))) _).up
instance Place2.hPolar [polyQbar ℝ s g k] : Place2 ℝ s (fun a => SubdataAndModularForms.hPolar D (f a) (g a)) (max i (max j k) + 14) :=
  (inferInstance : Place2 ℝ s (fun a => g a ⬝ᵥ D.twistedKillingForm (f a) *ᵥ g a) _).up
instance Place2.complexAdjoint : Place2 ℝ s (fun a => D.complexAdjoint (f a)) (max i j + 3) := Place2.ad (f := fun a => PureShimura2.permutationTags (f a))
instance Place2.pm : Place2 ℝ s (fun a => D.pm (f a)) (max i j + 8) :=
  have : levelPowerOperator s (lexKey ℝ α) i := ⟨h.p.c⟩
  (inferInstance : Place2 ℝ s (fun a => (2 : ℂ)⁻¹ • (I • D.complexAdjoint (f a) - D.complexAdjoint (f a) ^ 2)) _).up
instance Place2.bracket2 : Place2 ℝ s (fun a => D.bracket2 (f a)) (max i j + 8) :=
  have : levelPowerOperator s (lexKey ℝ α) i := ⟨h.p.c⟩
  (inferInstance : Place2 ℝ s (fun a => -((2 : ℂ)⁻¹ • (I • D.complexAdjoint (f a) + D.complexAdjoint (f a) ^ 2))) _).up

end PureShimuraBounds2.K
