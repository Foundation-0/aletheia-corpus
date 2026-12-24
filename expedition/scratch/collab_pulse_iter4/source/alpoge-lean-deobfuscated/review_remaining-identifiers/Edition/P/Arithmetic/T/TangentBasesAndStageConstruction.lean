/- Reading edition
Defines local tangent conditions, adapted bases, rectangle scalings, and the growth and
minor bounds used to formulate the construction of stage representatives.
-/

import P.Arithmetic.S.StageChainSmallTangentRelations

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial NumberField Module AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.V.Vojta HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.Constants2 ArithmeticCore.UniformExplicitBoundsForm
open ArithmeticCore.One (lead LeadingMinorPivotBounds)
open ArithmeticCore.V.Main7.SubstMap (subst)
open StatementData (ht)
open Fintype (card)

section Defs
variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]

def logTangentMatrix {s : ℕ} (x : ι → F) (V : Matrix (Fin s) ι F) : Matrix ι (Fin s) F :=
  fun l a => V a l / x l

def rectanglePlaceMatrix (κ : RectangleRepresentation ι) (u : F) : Matrix ι ι F :=
  if κ.kind = 1 then (Matrix.updateCol (1 : Matrix ι ι F) κ.i₀ fun l => (κ.e l : F) / u)⁻¹
  else 1

def FinitePlaceTangentConditions (x : ι → F) (Φ : FinitePlace F → Matrix ι ι F) (S : Finset (FinitePlace F)) :
    Prop :=
  ∀ w, (Φ w).det ≠ 0 ∧ (∀ i l, w (Φ w i l) ≤ 1) ∧ (w ∉ S → Φ w = 1) ∧
    ∀ v : ι → F, (∀ l, w ((Φ w).mulVec (fun l => v l / x l) l) ≤ 1) → HasPadicCorrection w x v

def AdaptedTangentBasisConditions {s : ℕ} (x : ι → F) (V : Matrix (Fin s) ι F) (Φ : FinitePlace F → Matrix ι ι F)
    (ν : Matrix ι (Fin s) F) (L : Fin s → ℝ) : Prop :=
  (∃ C : Matrix (Fin s) (Fin s) F, C.det ≠ 0 ∧ ν = logTangentMatrix x V * C) ∧ Monotone L ∧
  (∀ l a, (∀ w : FinitePlace F, w ((Φ w * ν) l a) ≤ 1) ∧
    ∀ w : InfinitePlace F, w (ν l a) ≤ Real.exp (L a)) ∧
  (∀ a, L a ≤ ∑ l, ∑ b, ht (logTangentMatrix x V l b) + 2 * fieldConstant2 F) ∧
  ∀ (j : Fin (s + 1)) (T : Finset (FinitePlace F)) (o : FinitePlace F → ℝ)
    (o' : InfinitePlace F → ℝ), (∀ w ∈ T, ∀ τ, w (lead (Φ w * ν) τ j) ≤ Real.exp (o w)) →
    (∀ (w : InfinitePlace F) τ, w (lead ν τ j) ≤ Real.exp (o' w)) →
    finrank ℚ F * ∑ k : Fin s with k.val < j.val, L k ≤
      ∑ w ∈ T, o w + ∑ w : InfinitePlace F, w.mult * o' w +
        finrank ℚ F * (2 * (card ι + 1) ^ 2 * fieldConstant2 F)

def RectangleScalingConditions (K D W : ℕ) (x : ι → F) (J : ℝ) (u : Bool → F) (integerShift : InfinitePlace F → RectangleRepresentation ι)
    (κ₁ : FinitePlace F → RectangleRepresentation ι) (S : Finset (FinitePlace F)) : Prop :=
  (∀ a, u a ≠ 0 ∧ ht (u a) ≤ (6 * K + 1) * J) ∧
  (∀ w, (integerShift w).IsAdmissible12 W ∧ (integerShift w).real = true ∧ (integerShift w).kind = 2 ∧ w (u true) ≤ 1 ∧
    ∀ l, w (x l * u true ^ (-(integerShift w).e l)) ≤ 1 ∧ w (u true ^ ((integerShift w).e l + 1) / x l) ≤ 1) ∧
  (∀ w, (κ₁ w).IsAdmissible12 W ∧ (κ₁ w).real = false ∧ (w ∉ S → (κ₁ w).kind = 0) ∧
    w (u false) ≤ 1 ∧
    (∀ l, w (x l * u false ^ (-(κ₁ w).e l)) ≤ 1 ∧
      w (u false ^ ((κ₁ w).e l + if (κ₁ w).kind = 2 then 1 else 0) / x l) ≤ 1) ∧
    ((κ₁ w).kind = 1 → order w (u false) = 1 ∧ w ((κ₁ w).e (κ₁ w).i₀) = 1)) ∧
  -(∑ w : InfinitePlace F, w.mult * (integerShift w).kindExponent D W * Real.log (w (u true)) +
    ∑ w ∈ S, (κ₁ w).kindExponent D W * Real.log (w (u false))) ≤
    (D + 1) * -(∑ w ∈ S with (κ₁ w).kind = 1, Real.log (w (u false))) +
      finrank ℚ F * (10 * (K + 1) ^ 2 * J)
end Defs

def TangentCramerBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (s r g : ℕ)
  (𝓛 : RationalPolynomialData (Fin s) r) (c : 𝓛.γ → F) (x : Fin s ⊕ Fin r → F) V A, 𝓛.Size2 g → s + r ≤ g →
  IsTangentFrameAt 𝓛 c x V A → ∀ a l, QuotOfSize2 ((g + 1) ^ 3) (Sum.elim c x) (V a l)

def RectanglePlaceMatrixConditions : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
  (K D W : ℕ) (x : ι → F) (J : ℝ) (u : Bool → F) (integerShift : InfinitePlace F → RectangleRepresentation ι)
  (κ₁ : FinitePlace F → RectangleRepresentation ι) (S : Finset (FinitePlace F)), (∀ l, x l ≠ 0) →
  RectangleScalingConditions K D W x J u integerShift κ₁ S → FinitePlaceTangentConditions x (fun w => rectanglePlaceMatrix (κ₁ w) (u false)) S

def AdaptedTangentBasisExistence : Prop := ∀ (F : Type) [Field F] [NumberField F] (k s r : ℕ)
  (x : Fin s ⊕ Fin r → F) (V : Matrix (Fin s) (Fin s ⊕ Fin r) F)
  (Φ : FinitePlace F → Matrix (Fin s ⊕ Fin r) (Fin s ⊕ Fin r) F) (S : Finset (FinitePlace F))
  (J : ℝ), 0 < k → (∀ l, x l ≠ 0) → (∀ i j, V i (.inl j) = if i = j then 1 else 0) →
  FinitePlaceTangentConditions x Φ S → ¬ hasSmallTangentRelation x V (J / k) →
  ∃ ν L, AdaptedTangentBasisConditions x V Φ ν L ∧ ∀ a, J / k < L a

def RectangleOrderEnumeration : Prop := ∀ s r K W : ℕ, 0 < s → s + r ≤ K → (K + 1) ^ K ≤ W →
  ∃ (φ : Type) (_ : Fintype φ) (κ : φ → RectangleRepresentation (Fin s ⊕ Fin r))
    (τ : φ → Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r)),
    card φ ≤ (W + 2) ^ (4 * K) ∧ (∀ f, (κ f).IsAdmissible12 W) ∧
      ∀ κ' : RectangleRepresentation (Fin s ⊕ Fin r), κ'.IsAdmissible12 W → ∀ τ', ∃ f, κ f = κ' ∧ τ f = τ'

def FieldConstantScaleBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (K W g : ℕ) (γ : Type)
  [Fintype γ] (c : γ → F) (J : ℝ), K ≤ W → W ≤ g →
  (importedProjectiveLevelBound 0 2 g : ℝ) * (height2 c + fieldConstant2 F) ≤ J →
  (100 * (K + 1) * (W + 1) ^ 2 : ℕ) * fieldConstant2 F ≤ J

def StageRepresentativeConstruction (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F]
  (K k s r D W T θ y g : ℕ) (𝓛 : RationalPolynomialData (Fin s) r) (c : 𝓛.γ → F) (x : Fin s ⊕ Fin r → F) V A
  (J : ℝ) (u : Bool → F) (integerShift : InfinitePlace F → RectangleRepresentation (Fin s ⊕ Fin r))
  (κ₁ : FinitePlace F → RectangleRepresentation (Fin s ⊕ Fin r)) (S : Finset (FinitePlace F))
  (ν : Matrix (Fin s ⊕ Fin r) (Fin s) F) (L : Fin s → ℝ),
  0 < k → 0 < s → s + r ≤ K → D + 1 ≤ T → T ≤ W → (K + 1) ^ K ≤ W → r * T + 3 ≤ θ + y →
  20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) ≤ T → W ≤ g →
  𝓛.Size2 g → IsTangentFrameAt 𝓛 c x V A → G g * (height2 c + fieldConstant2 F) ≤ J → ∑ l, ht (x l) ≤ K * J →
  ¬ hasSmallTangentRelation x V (J / k) → (∀ a l, QuotOfSize2 ((g + 1) ^ 3) (Sum.elim c x) (V a l)) →
  RectangleScalingConditions K D W x J u integerShift κ₁ S → AdaptedTangentBasisConditions x V (fun w => rectanglePlaceMatrix (κ₁ w) (u false)) ν L →
  (∀ a, J / k < L a) →
  ∃ (φ : Type) (_ : Fintype φ) (P : Wiring s r φ), card φ ≤ (W + 2) ^ (4 * K) ∧
    P.CutParameters W T θ (G g) ∧ ∀ e : ℕ, ∃ (z : SystemData2 s r φ F) (a : InfinitePlace F → φ)
      (b : FinitePlace F → φ), z.x = x ∧ P.AdmissibleScale z D W T e (G g) ∧ P.HoldsOnWiringData z (· ≠ 0) ∧
      P.allEntriesSatisfy z (ht · ≤ G g * J) ∧ (∀ i, differenceChartEquations (fun i => subst c (𝓛.ρ i)) z i = 0) ∧
      (∀ j (w : InfinitePlace F) i, w (P.variableAssignment z j (a w) i) ≤ 1) ∧
      (∀ j (w : FinitePlace F) i, w (P.variableAssignment z j (b w) i) ≤ 1) ∧
      ∀ j, (∀ j' : Fin (s + 1), j = some j' → P.j₁ ≤ j'.val) →
        finrank ℚ F * J ≤ negativeLocalLogSum (z.β j) a b

def InjectiveFormEvaluation : Prop := AdelicBasisReduction → AdaptedTangentBasisExistence
def FieldConstantBoundFromGrowth : Prop := GrowthIterationProperties → FieldConstantScaleBound
def StageConstructionFromMinorBounds : Prop := GrowthIterationProperties → PolynomialBoundProperties → QuotientHeightBound (importedProjectiveLevelBound 0 1) → LeadingMinorPivotBounds →
  TriangularFactorization → RectangleOrderEnumeration → StageRepresentativeConstruction (importedProjectiveLevelBound 0 2)

end ArithmeticCore.FixedDegree2
