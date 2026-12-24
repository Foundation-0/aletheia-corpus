/- Reading edition
Defines Cramer-rule coordinates, candidate weights, their minimum and the resulting volume
deficit for a parameter set, along with hypotheses characterizing thresholds, spread gain
and global volume inequalities.
-/

import P.SurfaceInequalities.P.ProofPlanStatementsForCurveBounds
import P.SurfaceInequalities.A.AdmissibleRescalingSpreadBounds

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.CyclicGraphData

open Module ValuedFunctionFields IntermediateField HasDefinableGraph HasBoundedFibers Filter Coordinates4 Val
open scoped Classical NNReal

set_option linter.unusedVariables false

variable {k K : Type} [Field k] [Field K] [Algebra k K] {S : AuxiliaryParameters2}

namespace LaurentFiltrations

variable (z : LaurentFiltrations k S) (v : k → ℝ) (ν : ℕ) (m : ℕ → ℕ)

def coordinates4 (t : GeneratorData S) (j : Fin (dim S.g (2 * S.n₀ + S.n₁ + 1))) : k :=
  ((z.E.submatrix id S.σ).updateRow j fun l => z.coneGenerators ν l t).det / (z.E.submatrix id S.σ).det

def inversePowerWeights (j : ℕ) : GeneratorData S → ℝ := Sum.elim (fun _ => (v z.q ^ m j)⁻¹) (Sum.elim (fun _ => (v z.q)⁻¹) fun _ => 0)

def squareThickening : ℝ := Real.log (max 1 (⨆ x : GeneratorData S × {j : Fin (dim S.g (2 * S.n₀ + S.n₁ + 1)) // j.1 < ν},
  v (z.coordinates4 ν x.1 x.2) * z.inversePowerWeights v m x.2.1 x.1))

end LaurentFiltrations

namespace AuxiliaryCoordinates2

variable (z : AuxiliaryCoordinates2 k S) (J : ℕ) (v : k → ℝ)

def candidateWeight (x : Fin S.g × SpreadIndex S.g J) : ℝ :=
  (2 * S.g - 2) * (max ((z.c x.1).logMaxPairingNorm v x.2.ν) (logSupDividedDifferenceDet v z.b z.u 1 - x.2.α * localContribution2 v (z.c x.1).q) +
    logSupDividedDifferenceDet v z.b z.u S.r - logSupDividedDifferenceDet v z.b z.u 1) + 3 * x.2.z * localContribution2 v (z.c x.1).q +
      S.A * ((z.c x.1).delta v (wt v z.b z.ξ) + (z.c x.1).squareThickening v x.2.ν x.2.m)

def minWeight2 : ℝ := min ((2 * S.g - 2) * logSupDividedDifferenceDet v z.b z.u S.r) (⨅ x, z.candidateWeight J v x)

def volumeDeficit2 : ℝ := S.m * (S.m - 1) / 2 * z.minWeight2 J v + z.determinantNorm v - z.baseVolume v

end AuxiliaryCoordinates2

def AuxiliaryFrameData.gen (D : AuxiliaryFrameData k K S) (ν : Fin S.g) (n : ℕ) : GeneratorData S → K :=
  Sum.elim (fun t => (D.G ν _ t.1 * D.X.D (D.G ν _ t.2.1) - D.G ν _ t.2.1 * D.X.D (D.G ν _ t.1)) * D.G ν _ t.2.2)
    (Sum.elim (fun t => if n ≤ t.1.1 then D.G ν _ t.1 * D.G ν _ t.2 else 0) fun t => D.q ν • D.G ν _ t)

namespace IsAdmissible9

def IsRationalLogRatio {K : Type} [Field K] (A : Subfield K) (f : ValuedPoint K → ℝ) : Prop := ∃ n : ℕ, n ≠ 0 ∧ IsLogRatioDefinable A fun τ => n * f τ

def LocalSpreadGain (g n₀ n₁ A : ℕ) : Prop := ForAllBranchFrames fun L Ω F _ _ _ _ _ X β s b => genus2 Ω F = g →
  ∀ (r J : ℕ) (κ : SpreadIndex g J) (u : Fin r → Fin s → Ω) (ξ : Fin r → F →ₗ[Ω] Ω) (G : ∀ w, Fin (dim g w) → F) (q : Ω)
    (δ θ : ℝ), 0 ≤ δ → 0 ≤ θ → (∀ a, ∀ η ∈ X.R 2 0, ξ a η = pair2 X b (u a) η) →
    ApproximationCondition (fun a => β a) X b n₀ n₁ G q κ.ν u δ θ → ValuationSeparation2 (fun a => β a) X n₀ n₁ G q κ.ν κ.m δ →
      HasLocalDropBound L X β ξ ((2 * g - 2) * (max θ (logSupDividedDifferenceDet (fun a => β a) b u 1 - κ.α * localContribution2 (fun a => β a) q) +
        logSupDividedDifferenceDet (fun a => β a) b u r - logSupDividedDifferenceDet (fun a => β a) b u 1) + 3 * κ.z * localContribution2 (fun a => β a) q + A * δ)

def LeadingSpaceDescription : Prop := ForAllAdmissibleData3 fun S k K _ _ _ D => ∀ v : AbsoluteValue k ℝ, IsNonarchimedean v → ∀ (ν : Fin S.g) (n : ℕ),
  (∀ t, ∃ c, (D.branchCoordinates ν).diagramColumnWeight v n t = v c) ∧ 0 < weightedMaxMinor v ((D.branchCoordinates ν).augmentedMinorMatrix2 n) ((D.branchCoordinates ν).diagramColumnWeight v n) ∧
    ∀ η, η ∈ quadraticMultiplierSet v D.X S.n₀ S.n₁ (D.G ν) (D.q ν) n ↔
      ∃ a, norm2 v ((D.branchCoordinates ν).augmentedMinorMatrix2 n) ((D.branchCoordinates ν).diagramColumnWeight v n) a ≤ 1 ∧ η = ∑ i, a i • D.G ν 2 i

def DeltaThresholdCharacterization : Prop := ForAllAdmissibleData3 fun S k K _ _ _ D => ∀ v : AbsoluteValue k ℝ, IsNonarchimedean v →
  v (S.L.factorial : k) = 1 → ∀ (ν : Fin S.g) (n : ℕ), 0 ≤ (D.branchCoordinates ν).delta v (wt v D.b D.toAuxiliaryCoordinates.ξ) ∧
    0 ≤ (D.branchCoordinates ν).logMaxPairingNorm v n ∧ (∀ δ, (D.branchCoordinates ν).delta v (wt v D.b D.toAuxiliaryCoordinates.ξ) ≤ δ →
      ApproximationCondition v D.X D.b S.n₀ S.n₁ (D.G ν) (D.q ν) n D.u δ ((D.branchCoordinates ν).logMaxPairingNorm v n)) ∧
    ∀ θ, 0 ≤ θ → ApproximationCondition v D.X D.b S.n₀ S.n₁ (D.G ν) (D.q ν) n D.u 0 θ →
      (D.branchCoordinates ν).delta v (wt v D.b D.toAuxiliaryCoordinates.ξ) = 0 ∧ (D.branchCoordinates ν).logMaxPairingNorm v n ≤ θ

def SpreadThresholdCharacterization : Prop := ForAllAdmissibleData3 fun S k K _ _ _ D => ∀ (v : AbsoluteValue k ℝ) (ν : Fin S.g) (n : ℕ) (m : ℕ → ℕ),
  0 ≤ (D.branchCoordinates ν).squareThickening v n m ∧ ∀ δ, 0 ≤ δ → ((D.branchCoordinates ν).squareThickening v n m ≤ δ ↔ ValuationSeparation2 v D.X S.n₀ S.n₁ (D.G ν) (D.q ν) n m δ)

def WeightsHaveSmallQuotient : Prop := ∀ (K : Type) [Field K] (A : Subfield K) (S : AuxiliaryParameters2) (z : AuxiliaryCoordinates2 K S) (J : ℕ), z.HasEntriesIn A →
  IsRationalLogRatio A (fun τ => (z.map τ.φ).minWeight2 J τ.v) ∧ IsRationalLogRatio A fun τ => (z.map τ.φ).volumeDeficit2 J τ.v

def AuxiliaryFirstMomentNonneg : Prop := ForAllAdmissibleData3 fun S Ω F _ _ _ D => ∀ (L : Type) [Field L] [Algebra L Ω] (t : Ω) (J n' : ℕ)
  (p : Fin n' → MvPolynomial (Fin S.s) ℤ), FunctionFieldBase L t → LocalSpreadGain S.g S.n₀ S.n₁ S.A → IsTangentCondition p D.b D.u →
    IsAdmissiblePlaceFunction (fun β : NormalizedPlace L t => D.toAuxiliaryCoordinates.minWeight2 J (valuationToAbsoluteValue β.1)) → 0 ≤ mean2 fun β : NormalizedPlace L t => D.toAuxiliaryCoordinates.volumeDeficit2 J (valuationToAbsoluteValue β.1)

def EventualGlobalHeightLowerBound : Prop := forallAlgebraicFamily fun I U K _ φ κ _ a => ∀ (S : AuxiliaryParameters2) (F : Type) [Field F] [Algebra K F] [IsCurveFunctionField K F]
  (D : AuxiliaryFrameData K F S) (J n' : ℕ) (p : Fin n' → MvPolynomial (Fin S.s) ℤ) (A : Subfield K), D.IsWellFormed →
  LocalSpreadGain S.g S.n₀ S.n₁ S.A → IsTangentCondition p D.b D.u → D.toAuxiliaryCoordinates.HasEntriesIn A → ∀ ε > (0 : ℝ), ∃ (C : ℝ) (Z : Finset K), (Z : Set K) ⊆ A ∧
    ∀ᶠ i in U, TangentFrame.ForallNumberField fun E _ _ _ => ∀ T : Ext E, (∀ c ∈ Z, IsInBaseField E (φ i c)) →
      HasFinitePlaceSupport T (fun v => (D.toAuxiliaryCoordinates.map (φ i)).volumeDeficit2 J v) ∧
        -(finrank ℚ E * (ε * ht (fun t => φ i (a t)) + C)) ≤ T.total_layout_size_le fun v => (D.toAuxiliaryCoordinates.map (φ i)).volumeDeficit2 J v

structure LocalAuxiliaryBounds {E K : Type} [Field E] [NumberField E] [Algebra E Qbar] [Field K] [Algebra Qbar K] (T : Ext E)
    {S : AuxiliaryParameters2} (D : AuxiliaryFrameData Qbar K S) (N J : ℕ) (f : Fin (dim S.g S.m) → K) (y l : AbsoluteValue Qbar ℝ → ℝ) : Prop where
  fs : HasFinitePlaceSupport T y ∧ HasFinitePlaceSupport T l
  determinantNorm : ∀ v ∈ Set.range T.inf ∪ Set.range T.fin, ∀ Q : Fin (dim S.g S.m) → Place5 Qbar K, (∀ j, (Q j).OrderAtLeast3 0 D.X.x) →
    Real.exp (l v) * weightedEvaluationDet v D.X D.b S.m f Q ≤ 1
  inf : ∀ v, (2 * S.g - 2) * logSupDividedDifferenceDet (T.inf v) D.b D.u S.r ≤ y (T.inf v)
  fin : ∀ v, (2 * S.g - 2) * logSupDividedDifferenceDet (T.fin v) D.b D.u S.r ≤ y (T.fin v) ∨ T.fin v (N.factorial : Qbar) = 1 ∧
    ∃ ν : Fin S.g, HasRescaledSpreadBound (T.fin v) D.X D.b S.n₀ S.n₁ (D.G ν) (D.q ν) J D.u (y (T.fin v))

def GlobalVolumeInequality : Prop := TangentFrame.ForallNumberField fun E _ _ _ => ∀ (T : Ext E) (S : AuxiliaryParameters2) (K : Type) [Field K] [Algebra Qbar K]
  [IsCurveFunctionField Qbar K] (D : AuxiliaryFrameData Qbar K S) (N J : ℕ) (f : Fin (dim S.g S.m) → K) (f₁ : Fin S.g → K) Z V y l, D.IsWellFormed →
  S.L ≤ N → IsSectionBasis D.X S.m f → IsBaseVolumeWitness D.X D.b S.L₁ f₁ Z V → (∀ a ∈ Z, IsInBaseField E a) → (∀ i j, IsInBaseField E (evaluationMatrix3 D.Q' f i j)) →
  (∀ i j, IsInBaseField E (evaluationMatrix3 D.Q₁ f₁ i j)) → LocalAuxiliaryBounds T D N J f y l → HasFinitePlaceSupport T (fun v => D.toAuxiliaryCoordinates.volumeDeficit2 J v) →
    T.total_layout_size_le (fun v => D.toAuxiliaryCoordinates.volumeDeficit2 J v) + T.total_layout_size_le l ≤ S.m * (S.m - 1) / 2 * T.total_layout_size_le y + finrank ℚ E * V

def UniformParameterBound : Prop := ∀ (g n n₀ n₁ A N L₁ J m s n' : ℕ) (A₀ ε : ℝ) (p : Fin n' → MvPolynomial (Fin s) ℤ), 0 ≤ A₀ →
  LocalSpreadGain g n₀ n₁ A → 2 ≤ m → 0 < ε → ∃ A₂ : ℝ, ForallCurveData n fun F K _ _ _ _ _ C => ∀ (L : ℕ) (X : Frame Qbar K)
    (b : Fin s → Qbar) (e : ∀ w, Fin (dim g w) → K) (r : ℕ) (u : Fin r → Fin s → Qbar) (f₁ : Fin g → K) Z V,
      IsNormalizedFrameData g n₀ n₁ N L C.z X b e → (N + 1) ^ 2 ≤ L₁ → IsBaseVolumeWitness X b L₁ f₁ Z V → ht b ≤ A₀ * (C.H + 1) → IsRegularLocalData p b u →
        UniformSectionHeightBound g n₀ n₁ N J m X b e u ε (V + ε * (C.H + 1) + A₂)

end IsAdmissible9

end ArithmeticCore.BogomolovMiyaokaYauTheory.CyclicGraphData
