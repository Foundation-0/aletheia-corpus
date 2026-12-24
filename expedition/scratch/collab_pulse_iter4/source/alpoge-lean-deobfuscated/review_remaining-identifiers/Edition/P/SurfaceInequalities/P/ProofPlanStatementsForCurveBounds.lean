/- Reading edition
Defines the intermediate statements of a large proof plan about weighted norms, evaluation
matrices, definability, product formula axioms and volume inequalities, plus implications
linking them.
-/

import P.SurfaceInequalities.C.CurveDataLayoutsAndThresholds

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.CyclicGraphData

open Module ValuedFunctionFields IntermediateField HasDefinableGraph HasBoundedFibers Filter Coordinates4 Val
open scoped Classical NNReal

set_option linter.unusedVariables false

def PolynomialBoundOfGridValues : Prop := ∀ (k : Type) [Field k] (β : Valuation k ℝ≥0) (L : ℕ) (Λ : Finset ℕ) (p : Polynomial k) (c e : k)
  (t : ℝ), β (L.factorial : k) = 1 → (∀ l ∈ Λ, l ≤ L) → p.natDegree < Λ.card → e ≠ 0 →
    (∀ l ∈ Λ, valuationReal β (p.eval (c + l * e)) ≤ t) → taylorGaussNorm (valuationReal β) p c (β e) ≤ t

def LocalAlgebraProperties : Prop := ForAllCoveredFrames fun k K _ _ _ X _ b => ∀ w : ℕ, ∀ φ ∈ X.R w 0,
  (∀ w' : ℕ, ∀ ψ ∈ X.R w' 0, φ * ψ ∈ X.R (w + w' : ℕ) 0) ∧
  (∀ ψ ∈ X.R w 0, φ * X.D ψ - ψ * X.D φ ∈ X.R (2 * w + 1 : ℕ) 0) ∧
  (∀ y : Place5 k K, y.OrderAtLeast3 0 X.x → y.OrderAtLeast3 0 (φ * exists_conjugating X b ^ w)) ∧
  ∀ y : Place5 k K, y.OrderAtLeast3 0 X.x → y.val X.x ∉ Set.range b → y.OrderAtLeast3 0 φ ∧ y.OrderAtLeast3 0 (X.D φ)

def WeightedNormPointBound : Prop := ForAllCoveredFrames fun k K _ _ _ X _ b => ∀ (β : Valuation k ℝ≥0) (N w : ℕ), indexWeight X ≤ N →
  β (N.factorial : k) = 1 → ∀ φ ∈ X.R w 0, (φ ≠ 0 → 0 < maxPairwiseEqualityExponent (valuationReal β) X b w φ) ∧ ∀ y : Place5 k K, y.OrderAtLeast3 0 X.x →
    y.val X.x ∉ Set.range b → valuationReal β (y.val φ) * (⨅ l, valuationReal β (y.val X.x - b l)) ^ w ≤ maxPairwiseEqualityExponent (valuationReal β) X b w φ

def WeightedNormFromPoints : Prop := ForAllCoveredFrames fun k K _ _ _ X s b => ∀ (β : Valuation k ℝ≥0) (L w : ℕ), 0 < w → IsEvaluationBound X s w L →
  β (L.factorial : k) = 1 → ∀ φ ∈ X.R w 0, ∀ t : ℝ, 0 ≤ t →
    (∀ y ∈ progressionPlaces X b L, valuationReal β (y.val φ) * (⨅ l, valuationReal β (y.val X.x - b l)) ^ w ≤ t) → maxPairwiseEqualityExponent (valuationReal β) X b w φ ≤ t

def ForAllEvaluationData (p : ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (_ : Frame k K) (s : ℕ) (_ : Fin s → k)
    (_ _ M : ℕ) (_ : Fin M → Place5 k K) (r : ℕ), (Fin r → K) → Prop) : Prop :=
  ForAllCoveredFrames fun k K _ _ _ X s b => ∀ (L w M : ℕ) (Q : Fin M → Place5 k K) (r : ℕ) (f : Fin r → K), 0 < w →
    IsEvaluationBound X s w L → Set.range Q = progressionPlaces X b L → (∀ i, f i ∈ X.R w 0) → p k K X s b L w M Q r f

def PointBounds2 : Prop := ForAllEvaluationData fun k K _ _ _ X s b L w M Q r f =>
  (LinearIndependent k f → LinearIndependent k (evaluationMatrix3 Q f)) ∧
  (∀ (r' : ℕ) (g : Matrix (Fin r') (Fin r) k), evaluationMatrix3 Q (fun i => ∑ j, g i j • f j) = g * evaluationMatrix3 Q f ∧
    evaluationMatrix3 Q (fun i => X.D (∑ j, g i j • f j)) = g * evaluationMatrix3 Q fun j => X.D (f j)) ∧
  ∀ v : AbsoluteValue k ℝ, (∀ j, ∃ c, c ≠ 0 ∧ wt v b (fun j => (Q j).val X.x) w j = v c) ∧
    (IsNonarchimedean v → v (L.factorial : k) = 1 → ∀ a,
      maxPairwiseEqualityExponent v X b w (∑ i, a i • f i) = norm2 v (evaluationMatrix3 Q f) (wt v b (fun j => (Q j).val X.x) w) a)

def ExistsEnumerationOfPlaces : Prop := ForAllCoveredFrames fun k K _ _ _ X _ b => ∀ L, ∃ (M : ℕ) (Q : Fin M → Place5 k K), Set.range Q = progressionPlaces X b L

def MatchedGenerated : Prop := ForAllEvaluationData fun k K _ _ _ X s b L w M Q r f => IsSectionBasis X w f →
  (∃ (σ : Fin r → Fin M) (f' : Fin r → K), IsSectionBasis X w f' ∧ (evaluationMatrix3 Q f').submatrix id σ = 1) ∧
  ∀ (σ : Fin r → Fin M) (f' : Fin r → K), IsSectionBasis X w f' → (evaluationMatrix3 Q f').submatrix id σ = 1 →
    ((evaluationMatrix3 Q f).submatrix id σ).det ≠ 0 ∧ evaluationMatrix3 Q f = (evaluationMatrix3 Q f).submatrix id σ * evaluationMatrix3 Q f' ∧
      ∀ T : Subfield k, (∀ i j, evaluationMatrix3 Q f i j ∈ T) → ∀ i j, evaluationMatrix3 Q f' i j ∈ T

def ForAllAdmissibleData3 (p : ∀ (S : AuxiliaryParameters2) (k K : Type) [Field k] [Field K] [Algebra k K], AuxiliaryFrameData k K S → Prop) : Prop :=
  ∀ (S : AuxiliaryParameters2) (k K : Type) [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K] (D : AuxiliaryFrameData k K S), D.IsWellFormed → p S k K D

def LeadingSpaceDescription : Prop := ForAllAdmissibleData3 fun S k K _ _ _ D => ∀ v : AbsoluteValue k ℝ, IsNonarchimedean v → ∀ ν : Fin S.g,
  (∀ t, ∃ c, (D.branchCoordinates ν).diagramColumnWeight v ν t = v c) ∧ 0 < weightedMaxMinor v ((D.branchCoordinates ν).augmentedMinorMatrix2 ν) ((D.branchCoordinates ν).diagramColumnWeight v ν) ∧
    ∀ η, η ∈ quadraticMultiplierSet v D.X S.n₀ S.n₁ (D.G ν) (D.q ν) ν ↔
      ∃ a, norm2 v ((D.branchCoordinates ν).augmentedMinorMatrix2 ν) ((D.branchCoordinates ν).diagramColumnWeight v ν) a ≤ 1 ∧ η = ∑ i, a i • D.G ν 2 i

def DeltaThresholdCharacterization : Prop := ForAllAdmissibleData3 fun S k K _ _ _ D => ∀ v : AbsoluteValue k ℝ, IsNonarchimedean v →
  v (S.L.factorial : k) = 1 → ∀ ν : Fin S.g, 0 ≤ (D.branchCoordinates ν).delta v (wt v D.b D.toAuxiliaryCoordinates.ξ) ∧ 0 ≤ (D.branchCoordinates ν).logMaxPairingNorm v ν ∧
    ApproximationCondition v D.X D.b S.n₀ S.n₁ (D.G ν) (D.q ν) ν D.u ((D.branchCoordinates ν).delta v (wt v D.b D.toAuxiliaryCoordinates.ξ)) ((D.branchCoordinates ν).logMaxPairingNorm v ν) ∧
    ∀ θ, 0 ≤ θ → ApproximationCondition v D.X D.b S.n₀ S.n₁ (D.G ν) (D.q ν) ν D.u 0 θ →
      (D.branchCoordinates ν).delta v (wt v D.b D.toAuxiliaryCoordinates.ξ) = 0 ∧ (D.branchCoordinates ν).logMaxPairingNorm v ν ≤ θ

def LogRatioDefinability2 : Prop := ∀ (S : AuxiliaryParameters2) (K : Type) [Field K] (A : Subfield K) (z : LaurentFiltrations K S) (ν : ℕ)
  (ω : ValuedPoint K → ℕ → Fin S.M → ℝ), z.HasEntriesIn A → (∀ w j, IsRatioOfValuationSuprema A fun τ => ω τ w j) →
    IsLogRatioDefinable A (fun τ => (z.map τ.φ).logMaxPairingNorm τ.v ν) ∧ IsLogRatioDefinable A fun τ => (z.map τ.φ).delta τ.v (ω τ)

def ThresholdDefinability : Prop := ∀ (K : Type) [Field K] (A : Subfield K),
  (∀ (s M w : ℕ) (b : Fin s → K) (ξ : Fin M → K), (∀ i, b i ∈ A) → (∀ j, ξ j ∈ A) → ∀ j,
    IsRatioOfValuationSuprema A fun τ => wt τ.v (fun i => τ.φ (b i)) (fun j => τ.φ (ξ j)) w j) ∧
  ∀ (S : AuxiliaryParameters2) (z : AuxiliaryCoordinates2 K S), z.HasEntriesIn A → IsLogRatioDefinable A (fun τ => (z.map τ.φ).cappedLocalBound τ.v) ∧ IsLogRatioDefinable A fun τ => (z.map τ.φ).localDetVolumeTerm τ.v

def DerivationDependence : Prop := ∀ (k : Type) [Field k] (s r n' : ℕ) (p : Fin n' → MvPolynomial (Fin s) ℤ) (b : Fin s → k)
  (u : Fin r → Fin s → k), (IsTangentCondition p b u → ∀ d : Derivation ℤ k k, ∃ c : Fin r → k, ∀ i, d (b i) = ∑ a, c a * u a i) ∧
  ∀ (I k' : Type) [Field k'] (U : Filter I) (φ : I → k → k'), EventuallyRingHom2 U (B := fun _ => k') φ →
    ∀ᶠ i in U, IsTangentCondition p (fun j => φ i (b j)) (fun a j => φ i (u a j)) ↔ IsTangentCondition p b u

def DerivationKillingSubfield : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), FunctionFieldBase L t →
  ∃ d : Derivation ℤ Ω Ω, d t = 1 ∧ ∀ c, d (algebraMap L Ω c) = 0

def WeightedMinorFirstMomentFormula : Prop := forAllCopyFamilies fun L Ω F _ _ _ _ _ _ t C => ∀ (s N w M r : ℕ) (b : Fin s → Ω) (Q : Fin M → Place5 Ω F)
  (f : Fin r → F), GoodReductionData C.X b → 0 < w → IsEvaluationBound C.X s w N → Set.range Q = progressionPlaces C.X b N → IsSectionBasis C.X w f →
  HasGaloisOrthonormalBasis (C.ν w) (C.X.R w 0) → ∀ ψ : NormalizedPlace L t → ℝ,
    (∀ β, ψ β = Real.log (weightedMaxMinor (valuationToAbsoluteValue β.1) (evaluationMatrix3 Q f) (wt (valuationToAbsoluteValue β.1) b (fun j => (Q j).val C.X.x) w))) →
      IsAdmissiblePlaceFunction ψ ∧ mean2 ψ = -avgLogCovolume (C.ν w) (C.X.R w 0)

def AuxiliaryFirstMomentNonneg : Prop := ForAllAdmissibleData3 fun S Ω F _ _ _ D => ∀ (L : Type) [Field L] [Algebra L Ω] (t : Ω) (n' : ℕ)
  (p : Fin n' → MvPolynomial (Fin S.s) ℤ), FunctionFieldBase L t → LocalSpreadGain S.g S.n₀ S.n₁ S.A → IsTangentCondition p D.b D.u →
    IsAdmissiblePlaceFunction (fun β : NormalizedPlace L t => D.toAuxiliaryCoordinates.cappedLocalBound (valuationToAbsoluteValue β.1)) → 0 ≤ mean2 fun β : NormalizedPlace L t => D.toAuxiliaryCoordinates.localDetVolumeTerm (valuationToAbsoluteValue β.1)

def AdmissibleSpecialization2 : Prop := forAllFramedSpecializations fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ X₀ X sp => ∀ (S : AuxiliaryParameters2) (D : AuxiliaryFrameData k₀ F₀ S), D.X = X₀ →
  D.IsWellFormed → ∀ᶠ i in U, (D.push (X i) (φ i) (Φ i) (sp i)).IsWellFormed ∧ (D.push (X i) (φ i) (Φ i) (sp i)).toAuxiliaryCoordinates = D.toAuxiliaryCoordinates.map (φ i)

def HasFinitePlaceSupport {E : Type} [Field E] [NumberField E] [Algebra E Qbar] (T : Ext E) (y : AbsoluteValue Qbar ℝ → ℝ) : Prop :=
  (Function.support fun v => y (T.fin v)).Finite

def EventualGlobalHeightLowerBound : Prop := forallAlgebraicFamily fun I U K _ φ κ _ a => ∀ (S : AuxiliaryParameters2) (F : Type) [Field F] [Algebra K F] [IsCurveFunctionField K F]
  (D : AuxiliaryFrameData K F S) (n' : ℕ) (p : Fin n' → MvPolynomial (Fin S.s) ℤ) (A : Subfield K), D.IsWellFormed →
  LocalSpreadGain S.g S.n₀ S.n₁ S.A → IsTangentCondition p D.b D.u → D.toAuxiliaryCoordinates.HasEntriesIn A → ∀ ε > (0 : ℝ), ∃ (C : ℝ) (Z : Finset K), (Z : Set K) ⊆ A ∧
    ∀ᶠ i in U, TangentFrame.ForallNumberField fun E _ _ _ => ∀ T : Ext E, (∀ c ∈ Z, IsInBaseField E (φ i c)) →
      HasFinitePlaceSupport T (fun v => (D.toAuxiliaryCoordinates.map (φ i)).localDetVolumeTerm v) ∧
        -(finrank ℚ E * (ε * ht (fun t => φ i (a t)) + C)) ≤ T.total_layout_size_le fun v => (D.toAuxiliaryCoordinates.map (φ i)).localDetVolumeTerm v

def ProductFormulaAxioms : Prop := TangentFrame.ForallNumberField fun E _ _ _ => ∀ T : Ext E, (∀ v, IsNonarchimedean (T.fin v)) ∧
  (∀ y y', HasFinitePlaceSupport T y → HasFinitePlaceSupport T y' → HasFinitePlaceSupport T (fun v => y v + y' v) ∧ T.total_layout_size_le (fun v => y v + y' v) = T.total_layout_size_le y + T.total_layout_size_le y' ∧
    ∀ c : ℝ, (∀ v, y (T.inf v) ≤ y' (T.inf v) + c) → (∀ v, y (T.fin v) ≤ y' (T.fin v)) →
      T.total_layout_size_le y ≤ T.total_layout_size_le y' + finrank ℚ E * c) ∧
  (∀ y (c : ℝ), HasFinitePlaceSupport T y → HasFinitePlaceSupport T (fun v => c * y v) ∧ T.total_layout_size_le (fun v => c * y v) = c * T.total_layout_size_le y) ∧
  (∀ (ι : Type) [Fintype ι] (y : ι → AbsoluteValue Qbar ℝ → ℝ), (∀ i, HasFinitePlaceSupport T (y i)) →
    HasFinitePlaceSupport T (fun v => ∑ i, y i v) ∧ T.total_layout_size_le (fun v => ∑ i, y i v) = ∑ i, T.total_layout_size_le (y i)) ∧
  ∀ a, IsInBaseField E a → HasFinitePlaceSupport T (fun v => Real.log (v a)) ∧ T.total_layout_size_le (fun v => Real.log (v a)) = 0

def HeightBoundOfCoordinateBounds : Prop := ∀ (κ : Type) [Fintype κ] (a : κ → Qbar) (h : ℝ), (∀ t, ht ![a t] ≤ h) → ht a ≤ Fintype.card κ * h

def InverseBranchDistanceHeightBound : Prop := ∀ N : ℕ, ∃ A : ℝ, 0 ≤ A ∧ TangentFrame.ForallNumberField fun E _ _ _ => ∀ (T : Ext E) (s : ℕ) (b : Fin s → Qbar)
  (i j : Fin s) (l : ℕ) (ξ : Qbar), s ≤ N → l ≤ N → (∀ i, IsInBaseField E (b i)) → ξ = b i + l * (b j - b i) → ξ ∉ Set.range b →
    HasFinitePlaceSupport T (fun v => -Real.log (⨅ l, v (ξ - b l))) ∧
      T.total_layout_size_le (fun v => -Real.log (⨅ l, v (ξ - b l))) ≤ finrank ℚ E * (A * (ht b + 1))

structure LocalAuxiliaryBounds {E K : Type} [Field E] [NumberField E] [Algebra E Qbar] [Field K] [Algebra Qbar K] (T : Ext E)
    {S : AuxiliaryParameters2} (D : AuxiliaryFrameData Qbar K S) (N : ℕ) (f : Fin (dim S.g S.m) → K) (y l : AbsoluteValue Qbar ℝ → ℝ) : Prop where
  fs : HasFinitePlaceSupport T y ∧ HasFinitePlaceSupport T l
  determinantNorm : ∀ v ∈ Set.range T.inf ∪ Set.range T.fin, ∀ Q : Fin (dim S.g S.m) → Place5 Qbar K, (∀ j, (Q j).OrderAtLeast3 0 D.X.x) →
    Real.exp (l v) * weightedEvaluationDet v D.X D.b S.m f Q ≤ 1
  inf : ∀ v, (2 * S.g - 2) * logSupDividedDifferenceDet (T.inf v) D.b D.u S.r ≤ y (T.inf v)
  fin : ∀ v, (2 * S.g - 2) * logSupDividedDifferenceDet (T.fin v) D.b D.u S.r ≤ y (T.fin v) ∨ T.fin v (N.factorial : Qbar) = 1 ∧
    ∃ (ν : Fin S.g) (θ : ℝ), 0 ≤ θ ∧ ApproximationCondition (T.fin v) D.X D.b S.n₀ S.n₁ (D.G ν) (D.q ν) ν D.u 0 θ ∧ (2 * S.g - 2) *
      (θ + logSupDividedDifferenceDet (T.fin v) D.b D.u S.r - logSupDividedDifferenceDet (T.fin v) D.b D.u 1) + 3 * ν * localContribution2 (T.fin v) (D.q ν) ≤ y (T.fin v)

def EvaluationSupFormula : Prop := ForAllEvaluationData fun k K _ _ _ X s b L w M Q r f => ∀ v : AbsoluteValue k ℝ,
  evaluationDetSup v X b L w f = weightedMaxMinor v (evaluationMatrix3 Q f) (wt v b (fun j => (Q j).val X.x) w)

def IsBaseVolumeWitness {K : Type} [Field K] [Algebra Qbar K] (X : Frame Qbar K) {s g : ℕ} (b : Fin s → Qbar) (L : ℕ) (f : Fin g → K)
    (Z : Finset Qbar) (V : ℝ) : Prop := IsSectionBasis X 1 f ∧ TangentFrame.ForallNumberField fun E _ _ _ => ∀ T : Ext E, (∀ a ∈ Z, IsInBaseField E a) →
  HasFinitePlaceSupport T (fun v => -Real.log (evaluationDetSup v X b L 1 f)) ∧ T.total_layout_size_le (fun v => -Real.log (evaluationDetSup v X b L 1 f)) = finrank ℚ E * V

def FiniteIntermediateField : Prop := ∀ (K : Type) [Field K] [Algebra Qbar K] [IsCurveFunctionField Qbar K] (X : Frame Qbar K) (s g L : ℕ)
  (b : Fin s → Qbar), GoodReductionData X b → IsEvaluationBound X s 1 L → (genus2 Qbar K = g → 2 ≤ g → ∃ f : Fin g → K, IsSectionBasis X 1 f) ∧
    ∀ f : Fin g → K, IsSectionBasis X 1 f → ∃ Z V, IsBaseVolumeWitness X b L f Z V

def LatticeEstimates : Prop := ∀ g L : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ (K : Type) [Field K] [Algebra Qbar K] [IsCurveFunctionField Qbar K]
  (X : Frame Qbar K) (s : ℕ) (b : Fin s → Qbar) (V : ℝ), GoodReductionData X b → IsEvaluationBound X s 1 L → HodgeIndexProperty X b g L V →
    V ≤ A * (ht b + 1)

def GlobalVolumeInequality : Prop := TangentFrame.ForallNumberField fun E _ _ _ => ∀ (T : Ext E) (S : AuxiliaryParameters2) (K : Type) [Field K] [Algebra Qbar K]
  [IsCurveFunctionField Qbar K] (D : AuxiliaryFrameData Qbar K S) (N : ℕ) (f : Fin (dim S.g S.m) → K) (f₁ : Fin S.g → K) Z V y l, D.IsWellFormed →
  S.L ≤ N → IsSectionBasis D.X S.m f → IsBaseVolumeWitness D.X D.b S.L₁ f₁ Z V → (∀ a ∈ Z, IsInBaseField E a) → (∀ i j, IsInBaseField E (evaluationMatrix3 D.Q' f i j)) →
  (∀ i j, IsInBaseField E (evaluationMatrix3 D.Q₁ f₁ i j)) → LocalAuxiliaryBounds T D N f y l → HasFinitePlaceSupport T (fun v => D.toAuxiliaryCoordinates.localDetVolumeTerm v) →
    T.total_layout_size_le (fun v => D.toAuxiliaryCoordinates.localDetVolumeTerm v) + T.total_layout_size_le l ≤ S.m * (S.m - 1) / 2 * T.total_layout_size_le y + finrank ℚ E * V

def ExistsAdmissibleFrameOfGenerators : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K] (z : Fin 2 → K),
  adjoin k (Set.range z) = ⊤ → ∃ (j : Fin 2) (l l' : ℕ) (X : Frame k K) (s : ℕ) (b : Fin s → k),
    X.x = l' + (z j - l)⁻¹ ∧ GoodReductionData X b ∧ IsAdmissibleZeta X b ∧ ∀ i, b i ≠ 0

def MomentFunctionalExists : Prop := ForAllCoveredFrames fun k K _ _ _ X _ b => ∀ (z : Fin 2 → K) (J : ℕ × ℕ × ℕ) (w : ℕ),
  (J.1 : k) ∉ Set.range b → ∃ μ : K →ₗ[k] k, ∀ φ ∈ X.R w 0, μ φ = weightedFiberMoment X z J φ

def ComponentGermUniqueness : Prop := ForAllCoveredFrames fun k K _ _ _ X _ b => ∀ (z : Fin 2 → K) (w : ℕ), adjoin k (Set.range z) = ⊤ →
  ∀ φ ∈ X.R w 0, (∀ J : ℕ × ℕ × ℕ, (J.1 : k) ∉ Set.range b → weightedFiberMoment X z J φ = 0) → φ = 0

def SectionInterpolationByMoments : Prop := ForAllCoveredFrames fun k K _ _ _ X _ b => ∀ (z : Fin 2 → K) (w r : ℕ) (f : Fin r → K), IsSectionBasis X w f →
  (adjoin k (Set.range z) = ⊤ → ∃ J : Fin r → ℕ × ℕ × ℕ, (∀ j, ((J j).1 : k) ∉ Set.range b) ∧
    (Matrix.of fun i j => weightedFiberMoment X z (J j) (f i)).det ≠ 0) ∧
  ∀ J : Fin r → ℕ × ℕ × ℕ, (∀ j, ((J j).1 : k) ∉ Set.range b) → (Matrix.of fun i j => weightedFiberMoment X z (J j) (f i)).det ≠ 0 →
    (∃ e : Fin r → K, IsSectionBasis X w e ∧ ∀ i j, weightedFiberMoment X z (J j) (e i) = if i = j then 1 else 0) ∧
    (∀ f' : Fin r → K, IsSectionBasis X w f' → (Matrix.of fun i j => weightedFiberMoment X z (J j) (f' i)).det ≠ 0) ∧
    ∀ φ ∈ X.R w 0, ∀ ψ ∈ X.R w 0, (∀ j, weightedFiberMoment X z (J j) φ = weightedFiberMoment X z (J j) ψ) → φ = ψ

def ExistsNormalizedAdmissibleFrame : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K] (z : Fin 2 → K) (g n₀ n₁ : ℕ),
  adjoin k (Set.range z) = ⊤ → (Frame k K → genus2 k K = g) → 2 ≤ g → 2 ≤ n₀ → 2 ≤ n₁ → ∃ (N L : ℕ) (X : Frame k K)
    (s : ℕ) (b : Fin s → k) (e : ∀ w, Fin (dim g w) → K), IsAdmissibleZeta X b ∧ IsNormalizedFrameData g n₀ n₁ N L z X b e

def EventuallyNormalizedFrameData : Prop := forAllFramedSpecializations fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ X₀ X sp => ∀ (g n₀ n₁ N L : ℕ) (z : Fin 2 → F₀) (s : ℕ)
  (b : Fin s → k₀) (e : ∀ w, Fin (dim g w) → F₀), IsNormalizedFrameData g n₀ n₁ N L z X₀ b e →
    ∀ᶠ i in U, IsNormalizedFrameData g n₀ n₁ N L (fun j => Φ i (z j)) (X i) (fun j => φ i (b j)) fun w j => Φ i (e w j)

def NormalizedFrameDescent : Prop := forAllLimits fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ => ∀ (g n₀ n₁ N L : ℕ) (z : Fin 2 → F₀) (s : ℕ)
  (b : Fin s → k₀) (X : ∀ i, Frame k (F i)) (e : ∀ i w, Fin (dim g w) → F i),
  (∀ᶠ i in U, IsNormalizedFrameData g n₀ n₁ N L (fun j => Φ i (z j)) (X i) (fun j => φ i (b j)) (e i)) →
    ∃ (X₀ : Frame k₀ F₀) (e₀ : ∀ w, Fin (dim g w) → F₀), IsNormalizedFrameData g n₀ n₁ N L z X₀ b e₀ ∧
      ∀ᶠ i in U, (X i).x = Φ i X₀.x ∧ ∀ w ∈ auxiliaryWeights n₀ n₁, ∀ j, e i w j = Φ i (e₀ w j)

def ForallCurveData (n : ℕ) (p : ∀ (F K : Type) [Field F] [NumberField F] [Algebra F Qbar] [Field K] [Algebra Qbar K],
    GaloisEquivariantPlaneModel F K n → Prop) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Algebra F Qbar] [Field K] [Algebra Qbar K]
  [IsCurveFunctionField Qbar K] (C : GaloisEquivariantPlaneModel F K n), p F K C

def IsGaloisEquivariantNormFamily : Prop := ∀ n, ForallCurveData n fun F K _ _ _ _ _ C => ∀ (g n₀ n₁ N L : ℕ) (X : Frame Qbar K) (s : ℕ)
  (b : Fin s → Qbar) (e : ∀ w, Fin (dim g w) → K), IsNormalizedFrameData g n₀ n₁ N L C.z X b e → IsAdmissibleZeta X b →
    (∀ (γ : Qbar ≃ₐ[F] Qbar) i, ∃ j, γ (b i) = b j) ∧ C.IsDefinedOver F X.x ∧ ∀ w ∈ auxiliaryWeights n₀ n₁, ∀ j, C.IsDefinedOver F (e w j)

def EventuallyControlledFrameApproximation : Prop := forallAlgebraicFamily fun I U' k₀ _ φ κ _ a => ∀ (U : Ultrafilter I) (F₀ : Type) (K : I → Type) [Field F₀]
  [Algebra k₀ F₀] [∀ i, Field (K i)] [∀ i, Algebra Qbar (K i)] [IsCurveFunctionField k₀ F₀] [∀ i, IsCurveFunctionField Qbar (K i)]
  (Φ : ∀ i, F₀ → K i) (X₀ : Frame k₀ F₀) (X : ∀ i, Frame Qbar (K i)) (g n₀ n₁ N L : ℕ) (z : Fin 2 → F₀) (s : ℕ)
  (b : Fin s → k₀) (e : ∀ w, Fin (dim g w) → F₀), U' = U → EventuallyGeneratingHom U φ Φ → (∀ᶠ i in U, (X i).x = Φ i X₀.x) →
  IsNormalizedFrameData g n₀ n₁ N L z X₀ b e → ∃ C : ℝ, ∀ᶠ i in U, TangentFrame.ForallNumberField fun F _ _ _ => (∀ t, IsInBaseField F (φ i (a t))) →
    ∃ M : ℕ, M ≠ 0 ∧ Real.log M ≤ finrank ℚ F * (C * (ht (fun t => φ i (a t)) + 1)) ∧ ∀ v : AbsoluteValue Qbar ℝ,
      IsNonarchimedean v → v (L.factorial : Qbar) = 1 → ∀ w ∈ auxiliaryWeights n₀ n₁,
        LocalCondition2 v (X i) (fun j => φ i (b j)) w (fun j => Φ i (e w j)) (-Real.log (v M))

def UniformArithmeticFrameExistence : Prop := ∀ g n n₀ n₁ : ℕ, 2 ≤ g → 2 ≤ n₀ → 2 ≤ n₁ → ∃ (N : ℕ) (A : ℝ), 0 ≤ A ∧
  ForallCurveData n fun F K _ _ _ _ _ C => genus2 Qbar K = g → ∃ (L : ℕ) (X : Frame Qbar K) (s : ℕ) (b : Fin s → Qbar)
    (e : ∀ w, Fin (dim g w) → K), IsNormalizedFrameData g n₀ n₁ N L C.z X b e ∧ HasArithmeticBounds C g n₀ n₁ N X b e A

def ForAllFrameData (p : ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (g _ _ _ s r _ _ _ : ℕ) (_ : Frame k K)
    (_ : Fin s → k) (_ : ∀ w, Fin (dim g w) → K), (Fin r → Fin s → k) → Prop) : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K] (g n₀ n₁ m s r N L L' L₁ : ℕ) (z : Fin 2 → K)
    (X : Frame k K) (b : Fin s → k) (e : ∀ w, Fin (dim g w) → K) (u : Fin r → Fin s → k),
    IsNormalizedFrameData g n₀ n₁ N L z X b e → 2 ≤ m → IsEvaluationBound X s m L' → IsEvaluationBound X s 1 L₁ → p k K g n₀ n₁ m s r L L' L₁ X b e u

def ExistsAuxiliaryFrameData : Prop := ForAllFrameData fun k K _ _ _ g n₀ n₁ m s r L L' L₁ X b e u => ∀ (A : ℕ) (q : Fin g → k)
  (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) k), (∀ ν, q ν ≠ 0 ∧ ∀ w ∈ auxiliaryWeights n₀ n₁, (c ν w).det ≠ 0) →
    ∃ M M' M₁ σ σ' σ₁ f f₁ Q Q' Q₁, AuxiliaryFrameData.IsWellFormed (S := ⟨g, n₀, n₁, A, m, s, r, M, M', M₁, L, L', L₁, σ, σ', σ₁⟩)
      ⟨X, b, u, q, fun ν w i => ∑ j, c ν w i j • e w j, f, f₁, Q, Q', Q₁⟩

def FiniteFieldOfDefinitionForAuxiliaryData : Prop := ForAllFrameData fun k K _ _ _ g n₀ n₁ m s r L L' L₁ X b e u => ∀ (f' : Fin (dim g m) → K)
  (f₁' : Fin g → K), IsSectionBasis X m f' → IsSectionBasis X 1 f₁' → ∃ Z : Finset k, ∀ T : Subfield k, (∀ a ∈ Z, a ∈ T) →
    ∀ (A : ℕ) (q : Fin g → k) (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) k) M M' M₁ σ σ' σ₁ f f₁ Q Q' Q₁,
    (∀ ν, q ν ∈ T) → (∀ ν w i j, c ν w i j ∈ T) →
    ∀ D : AuxiliaryFrameData k K ⟨g, n₀, n₁, A, m, s, r, M, M', M₁, L, L', L₁, σ, σ', σ₁⟩,
      D = ⟨X, b, u, q, fun ν w i => ∑ j, c ν w i j • e w j, f, f₁, Q, Q', Q₁⟩ → D.IsWellFormed →
        D.toAuxiliaryCoordinates.HasEntriesIn T ∧ (∀ i j, evaluationMatrix3 Q' f' i j ∈ T) ∧ ∀ i j, evaluationMatrix3 Q₁ f₁' i j ∈ T

def UniformParameterBound : Prop := ∀ (g n n₀ n₁ A N L₁ m s n' : ℕ) (A₀ ε : ℝ) (p : Fin n' → MvPolynomial (Fin s) ℤ), 0 ≤ A₀ →
  LocalSpreadGain g n₀ n₁ A → 2 ≤ m → 0 < ε → ∃ A₂ : ℝ, ForallCurveData n fun F K _ _ _ _ _ C => ∀ (L : ℕ) (X : Frame Qbar K)
    (b : Fin s → Qbar) (e : ∀ w, Fin (dim g w) → K) (r : ℕ) (u : Fin r → Fin s → Qbar) (f₁ : Fin g → K) Z V,
      IsNormalizedFrameData g n₀ n₁ N L C.z X b e → (N + 1) ^ 2 ≤ L₁ → IsBaseVolumeWitness X b L₁ f₁ Z V → ht b ≤ A₀ * (C.H + 1) → IsRegularLocalData p b u →
        Auxiliary5 g n₀ n₁ N m X b e u ε (V + ε * (C.H + 1) + A₂)

def RelativeAuxiliaryFrameExistence2 : Prop := RelativeAuxiliaryFrameExistence

def GaussNormLagrangeStep : Prop := GaussNormProperties2 → PolynomialBoundOfGridValues
def LocalAlgebraOfValuationPowerRelation : Prop := FunctionFieldInputs → FrameOrderProperties → LocalAlgebraProperties
def WeightedNormLowerStep : Prop := FunctionFieldInputs → Val.BoxEstimates → LocalAlgebraProperties → WeightedNormPointBound
def WeightedNormUpperStep : Prop := FunctionFieldInputs → Val.BoxEstimates → TracePolynomialEvalSum → PolynomialBoundOfGridValues → LocalAlgebraProperties → WeightedNormFromPoints
def PointBoundsOfLocalAlgebra : Prop := FunctionFieldInputs → AbsValueIsValuation → LocalAlgebraProperties → WeightedNormPointBound → WeightedNormFromPoints → PointBounds2
def PointEnumerationStep : Prop := FunctionFieldInputs → FrameOrderProperties → ExistsEnumerationOfPlaces
def MatchedGeneratedOfJetIndex : Prop := WeightedMinorProperties → PointBounds2 → MatchedGenerated
def LocalEstimateOfPointBounds : Prop := FunctionFieldInputs → HasDefinableGraph.BoxEstimates → LocalAlgebraProperties → PointBounds2 → LeadingSpaceDescription
def DeltaThresholdReduction : Prop := TracePairingAndDerivation → HasDefinableGraph.BoxEstimates → PointBounds2 → LeadingSpaceDescription → DeltaThresholdCharacterization
def LogRatioDefinabilityStep : Prop := HasDefinableGraph.BoxEstimates → LogRatioDefinability2
def ThresholdDefinabilityStep : Prop := HasDefinableGraph.BoxEstimates → LogRatioDefinability2 → ThresholdDefinability
def DerivationDependenceOfJetIndex : Prop := WeightedMinorProperties → DerivationDependence
def DerivationExistenceStep : Prop := FunctionFieldInputs → DerivationKillingSubfield
def FirstMomentFormulaOfBranchNormAgreement : Prop := NormMeanDegreeAxioms → BranchNormAgreement → HasDefinableGraph.BoxEstimates → PointBounds2 → WeightedMinorFirstMomentFormula
def GeometricPointStep : Prop := GaloisBasis → DimensionFormula2 → TracePairingAndDerivation → LocalMinorBound → DifferentialFormCriterion → DeltaThresholdCharacterization → DerivationDependence → DerivationKillingSubfield → WeightedMinorFirstMomentFormula → AuxiliaryFirstMomentNonneg
def AdmissibleSpecializationStep2 : Prop := HasBoundedFibers.BoxEstimates → AdmissibleSpecialization2
def GlobalLowerBoundOfLocalEstimates : Prop := HasDefinableGraph.BoxEstimates → HasBoundedFibers.BoxEstimates → ThresholdDefinability → DerivationDependence → AuxiliaryFirstMomentNonneg → AdmissibleSpecialization2 → EventualGlobalHeightLowerBound
def ProductFormulaStep : Prop := AbsValueIsValuation → TangentFrame.PlaceProperties → ProductFormulaAxioms
def CoordinateHeightBoundOfPlaceSums : Prop := TangentFrame.PlaceProperties → ProductFormulaAxioms → HeightBoundOfCoordinateBounds
def PointDistanceStep : Prop := TangentFrame.PlaceProperties → ProductFormulaAxioms → InverseBranchDistanceHeightBound
def EvaluationSupStep : Prop := FunctionFieldInputs → FrameOrderProperties → WeightedMinorProperties → EvaluationSupFormula
def RecursiveStepOfBranchEstimates : Prop := HasDefinableGraph.BoxEstimates → HasBoundedFibers.BoxEstimates → ExistsEnumerationOfPlaces → ThresholdDefinability → EvaluationSupFormula → FiniteIntermediateField
def BaseVolumeBoundStep : Prop := TangentFrame.PlaceProperties → WeightedMinorProperties → PointBounds2 → ExistsEnumerationOfPlaces → ProductFormulaAxioms → InverseBranchDistanceHeightBound → EvaluationSupFormula → FiniteIntermediateField → LatticeEstimates
def GlobalVolumeStep : Prop := WeightedMinorProperties → PointBounds2 → MatchedGenerated → DeltaThresholdCharacterization → ProductFormulaAxioms → EvaluationSupFormula → GlobalVolumeInequality
def AdmissibleFrameConstruction : Prop := FunctionFieldInputs → GluingAndGenusBound.FrameDifferentOrder → ExistsAdmissibleFrameOfGenerators
def MomentFunctionalStep : Prop := FunctionFieldInputs → FrameOrderProperties → LocalAlgebraProperties → MomentFunctionalExists
def ComponentGermUniquenessReduction : Prop := FunctionFieldInputs → Val.BoxEstimates → TracePolynomialEvalSum → LocalAlgebraProperties → ComponentGermUniqueness
def VanishingMomentsStep : Prop := WeightedMinorProperties → MomentFunctionalExists → ComponentGermUniqueness → SectionInterpolationByMoments
def NormalizedFrameOfInterpolation : Prop := HasBoundedFibers.BoxEstimates → ExistsAdmissibleFrameOfGenerators → SectionInterpolationByMoments → ExistsNormalizedAdmissibleFrame
def FrameTransferOfBoxEstimates : Prop := HasBoundedFibers.BoxEstimates → EventuallyNormalizedFrameData
def NormalizedFrameDescentOfInterpolation : Prop := FunctionFieldInputs → HasBoundedFibers.BoxEstimates → SectionInterpolationByMoments → NormalizedFrameDescent
def IndependentSectionsOfFrameTransfer : Prop := HasBoundedFibers.BoxEstimates → SectionInterpolationByMoments → EventuallyNormalizedFrameData → IsGaloisEquivariantNormFamily
def ControlledApproxOfFrameTransfer : Prop := HasDefinableGraph.BoxEstimates → HasBoundedFibers.BoxEstimates → PointBounds2 → ExistsEnumerationOfPlaces → ThresholdDefinability → EventuallyNormalizedFrameData → EventuallyControlledFrameApproximation
def UniformFrameOfControlledApprox : Prop := TangentFrame.PlaceProperties → HasDefinableGraph.BoxEstimates → HasBoundedFibers.BoxEstimates → ExistsNormalizedAdmissibleFrame → EventuallyNormalizedFrameData → IsGaloisEquivariantNormFamily → EventuallyControlledFrameApproximation → UniformArithmeticFrameExistence
def AuxiliaryFrameDataConstruction : Prop := HasBoundedFibers.BoxEstimates → ExistsEnumerationOfPlaces → MatchedGenerated → ExistsAuxiliaryFrameData
def FieldOfDefinitionOfMatchedGenerated : Prop := TracePairingAndDerivation → HasBoundedFibers.BoxEstimates → PointBounds2 → ExistsEnumerationOfPlaces → MatchedGenerated → FiniteFieldOfDefinitionForAuxiliaryData
def AuxiliaryHeightBoundOfFrameData : Prop := TangentFrame.PlaceProperties → HasBoundedFibers.BoxEstimates → DerivationDependence → AdmissibleSpecialization2 → EventualGlobalHeightLowerBound → HeightBoundOfCoordinateBounds → GlobalVolumeInequality → NormalizedFrameDescent → ExistsAuxiliaryFrameData → FiniteFieldOfDefinitionForAuxiliaryData →
  UniformParameterBound
def RelativeFrameOfMinorAndHeightBounds : Prop := RefinedLocalMinorBound → FiniteIntermediateField → UniformArithmeticFrameExistence → UniformParameterBound → RelativeAuxiliaryFrameExistence2
def ArithmeticSubgroupStep : Prop := TangentFrame.PlaceProperties → LatticeEstimates → RelativeAuxiliaryFrameExistence2 → UniformAuxiliaryEstimates

end ArithmeticCore.BogomolovMiyaokaYauTheory.CyclicGraphData
