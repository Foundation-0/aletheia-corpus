/- Reading edition
Defines bounded-domain reduction, Hecke-coset, local Frobenius-lift, Hodge-frame
divisibility, and congruence-action contract statements culminating in an effective
polynomial-logarithmic conductor bound for inertia triviality on torsion.
-/

import P.SpecialPoints.M.ModularFieldHeightPropagation
import P.PureShimura.H.HeckeFrobeniusReductionSpecifications
import P.PureShimura.F.FrobeniusFrameReductionInputs
import P.PureShimura.I.IdealPairsAndGeneralPositionLemmas
import P.PureShimura.V.ValuationEstimatesForHomogeneousFunctions
import P.PureShimura.M.ModelCompatibilityAndReductionHypotheses

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.M
open PureShimura2 PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.ModPFrobenius PureShimura2.Lattice3 Matrix MvPowerSeries
open normProduct (Place2 IsBoundedIsogeny IsAdapted DiagonalTorsion isAdaptedTripleBlock queryKey ratMatrixToComplex translateWitt coprimeLevelSet inSomeLocalChart LocalAlgebraicChart Control UniformResiduesBelowDepth IsFixedByInertia ShiftChainCondition SubFamilyIsogenyCompatible ResidueProductClosure commonUnitTranslate ReductionSplitData GradedPairingData GlobalChartModel FiniteIntegralCover Frame)
open SquareMatrix3 (coprimeIntertwinedIsogenySet IsoData IsAdmissibleData2)
open normalizationMatrix (IsScaledLinearChange IsWeightLabelMatch GoodReductionPrimeData AdmissibleLevel)
section
variable (b b' : ℕ) {D : Datum2} (C : D.ThetaFamilyData) (c : Vec2 D.n ℝ) (𝔱 : RationalSubspace D.n) {T : AuxiliaryBounds} (o : TorsionExponents T D) (m : T.termModel)
def FrobAndInertiaTorsionSpec : Prop := (setB b fun p v => ∀ M ∈ coprimeLevelSet D.n p, SameCoset v C c 1 1 M 0) ∧
  ExpansionTermIndex b fun p v => ∀ M j : ℕ, M.Coprime p → SameCoset v C c 1 1 M j ∧ ∀ δ, IsPrimrecBoundedIndex v c 𝔱 δ → SameCoset v C c p δ M j
def FrobeniusInertiaAndMatrixCongruenceAt : Prop := FrobAndInertiaTorsionSpec b C c 𝔱 ∧ ExpansionTermIndex b fun _ v => polynomialGrowthLiftSubring v C c
def PrimePowerOrbitLocalSpec (M r : ℕ) : Prop := ExpansionTermIndex b fun _ v => ∀ Δ x, Lattice3.IsMatrixPreimageSubgroup o (PrimePowerDegreeLevelOne D r M) Δ → o.pr x = c → m.CoordinateFamily v.V x → Lower2 m v.V Δ x
def LocalFrobLiftChartSpec : Prop := ExpansionTermIndex b fun p v => ∀ δ x I τ, IsPrimrecBoundedIndex v c 𝔱 (o.mat δ) → o.pr x = c → m.CoordinatesIn AlgNumbers x → IsGoodPoint4 m v.V x I τ → ∃ s Φ,
  hBound6 m v.V p s δ Φ x I τ ∧ ∀ w, LaurentPoly m v.V τ w → ∃ j, ∃ h ∈ m.A v.V ⊤, T.extendedDegree j h ∧ v.V.valuation (T.ev x h) = 1 ∧ ∀ y,
    v.V.valuation (T.ev y h) = 1 → On2 m v.V w (m.Γ ⊓ powAct δ m.Γ) y → m.CoordinateFamily v.V (s • δ • y) ∧ EtaleCoordinates3 m v.V Φ (m.Γ ⊓ powAct δ m.Γ) y
def SubspaceVanishingFactorSpec (M r : ℕ) (U : RationalSubspace D.n) : Prop := ∀ x, o.pr x = c → HasBoundedAlgCoords m b x → ∀ I, ∃ W : Set (Fin (T.n + 1) → ℂ), W.Finite ∧
  (∀ ξ ∈ W, ∀ i, flagWeightsSatisfy b' (ξ i)) ∧ LatticeExpression c o m I U ⊆ Submodule.span ℂ W ∧ ExpansionTermIndex b' fun _ v => (∀ y ∈ D.subspaceSlice U c, inSomeLocalChart v C y) ∧
    ∀ Δ j j', Lattice3.IsMatrixPreimageSubgroup o (PreservesSubspaceFixingCenter r M U) Δ → ∀ f ∈ m.B v.V ⊥, ∀ f' ∈ m.B v.V ⊥, T.extendedDegree j f → T.extendedDegree j' f' →
      (∀ y I τ, IsGoodPoint4 m v.V y I τ → rescaleRange v.V (τ f) ∧ rescaleRange v.V (τ f')) → VanishesAtPoint v.V Δ x (f * f') → ∃ g ∈ ({f, f'} : Set T.R),
        (∀ y, m.CoordinateFamily v.V y → o.pr y ∈ D.subspaceSlice U c → v.V.valuation (T.ev y g) < 1) ∧
          ∀ τ, IsGoodPoint4 m v.V x I τ → ∀ ξ ∈ W, v.V.valuation (∑ b, coeff (.single b 1) (τ g) * ξ b) < 1
end
variable (F : ℕ → ℕ) (S : Scheme2)
structure Z (R : ℕ) {T : AuxiliaryBounds} {D : Datum2} (o : TorsionExponents T D) (C : D.ThetaFamilyData) (M : ℕ) (m : T.termModel) : Prop extends Support2 R o 1 C M m where
  eq : C = S.C D
def ForAllBoundedDomains (P : ∀ D : Datum2, D.ThetaFamilyData → ℕ → Prop) : Prop := ∀ D C R, C = S.C D → isBoundedDatum D R → P D C R
def ForAllBoundedTorusData (P : ∀ D : Datum2, Vec2 D.n ℝ → RationalSubspace D.n → ℕ → Prop) : Prop := ∀ D c 𝔱 R, AdmissibleData3 D c 𝔱 R → P D c 𝔱 R
def ForAllBoundedChartTorusData (P : ∀ D : Datum2, D.ThetaFamilyData → Vec2 D.n ℝ → RationalSubspace D.n → ℕ → Prop) : Prop := ∀ D C c 𝔱 R, C = S.C D → AdmissibleData3 D c 𝔱 R → P D C c 𝔱 R
def ForAllBoundedDomainModels (P : ∀ (D : Datum2) (_ : D.ThetaFamilyData) (_ : ℕ) (T : AuxiliaryBounds), TorsionExponents T D → T.termModel → ℕ → Prop) : Prop := ∀ D C M T o m R, Z S R o C M m → P D C M T o m R
def ForAllBoundedModelsWithRep (P : ∀ (D : Datum2) (𝔱 : RationalSubspace D.n) (_ : ModPFrobenius.firstRadius D 𝔱) (_ : ℕ) (T : AuxiliaryBounds), TorsionExponents T D → T.termModel → ℕ → Prop) : Prop :=
  ∀ D 𝔱 ρ C M T o m R, upperThreshold ρ R → Z S R o C M m → P D 𝔱 ρ M T o m R
def ForAllBoundedTorusModels (P : ∀ (D : Datum2) (_ : D.ThetaFamilyData) (_ : Vec2 D.n ℝ) (_ : RationalSubspace D.n) (_ : ℕ) (T : AuxiliaryBounds), TorsionExponents T D → T.termModel → ℕ → Prop) : Prop :=
  ∀ D c 𝔱 M T o m R, AdmissibleData3 D c 𝔱 R → Z S R o (S.C D) M m → P D (S.C D) c 𝔱 M T o m R
def truncatedSpace (P : ∀ (D : Datum2) (_ : RationalSubspace D.n) (T : AuxiliaryBounds), TorsionExponents T D → T.termModel → T.X → ℕ → Prop) : Prop :=
  ∀ D 𝔱 T o m x R, AdmissibleData3 D (TorsionExponents.pr o x) 𝔱 R → Z S R o (S.C D) 3 m → HasBoundedAlgCoords m R x → P D 𝔱 T o m x R

def ExistsThetaCoordModel : Prop := ∀ (D : Datum2) M R, isBoundedDatum D R → logT M R → ∃ (T : AuxiliaryBounds) (o : TorsionExponents T D) (m : T.termModel), Z S (F R) o (S.C D) M m ∧
  HasLocalProductExpansion.LaurentPoly D M ((S.C D).θ M) T.k ∧ ∃ (ε : m.κ ≃ Fin ((S.C D).r M)) (s : ℂ), ∀ y ∈ D.X, ∀ i, T.ev (o.sec y) (m.z i) = s * (S.C D).θ M y (ε i)
def BoundedAffineModelPullback : Prop := ForAllBoundedDomainModels S fun D _ _ T o m R => ∀ D₁ C₁ M₁ T₁ (o₁ : TorsionExponents T₁ D₁) m₁ α (z : Vec2 D.n ℝ), Z S R o₁ C₁ M₁ m₁ → ReducedFourVertexData R α → hasBoundedCoords ℝ R z →
  Top.HasCompatibleGaloisLift D₁ D α z → ∃ (T' : AuxiliaryBounds) (m' : T'.termModel) (e : Ext m₁ m') (L : RationalPeriodMap T T'), T'.IsCanonicalAction ∧ HasBoundedModelData m' R ∧ BoxOutputIndex m' (F R) m L ∧ L.b ≤ F R ∧
    (∀ y, o.pr (L.l y) = realMatrix α *ᵥ o₁.pr (e.x y) + z) ∧ ∀ j f, T'.extendedDegree j f → D₁.IsHolomorphicAtIdentity fun y => T'.ev (e.x.symm (o₁.sec y)) f
def BoundedWeightEigenbasis : Prop := ForAllBoundedTorusData fun D _ 𝔱 R => ∃ e : Module.Basis (Fin D.n) ℂ (Vec2 D.n ℂ), (∀ i j, flagWeightsSatisfy (F R) (e i j)) ∧ ∀ i,
  (∀ h ∈ degreeBlock 𝔱, ∃ l : ℂ, ad D.L ℂ h *ᵥ e i = l • e i) ∧ ∀ g : SquareMatrix D.n ℂ,
    (∀ x, g * ad D.L ℂ x = ad D.L ℂ (g *ᵥ x) * g) → (∀ h ∈ degreeBlock 𝔱, g *ᵥ h = h) → ∃ l : ℂ, g *ᵥ e i = l • e i
def ExistsBoundedBaseRep : Prop := ∀ D 𝔱 R, One D 𝔱 → AdmissibleData3 D D.y₀ 𝔱 R → ∃ ρ : ModPFrobenius.firstRadius D 𝔱, upperThreshold ρ (F R)
def ExistsBoundedSubdomainData : Prop := ForAllBoundedTorusData fun _ c 𝔱 R => ∀ U, isAdaptedTripleBlock c 𝔱 U → ∃ D₁ baseIndex10 φ z, holdsAfterForwardStep c 𝔱 U D₁ baseIndex10 φ z ∧ AdmissibleData3 D₁ D₁.y₀ baseIndex10 (F R) ∧
  ReducedFourVertexData (F R) (φ.map Int.cast) ∧ hasBoundedCoords ℝ (F R) z
def BoundedSpecialPointAndAdmissibleData : Prop := ∀ D R, isBoundedDatum D R → (∃ c, D.IsSpecialPoint c ∧ hasBoundedCoords ℝ (F R) c) ∧ (Top.IsVariableOrZero D → ∃ 𝔱, AdmissibleData3 D D.y₀ 𝔱 (F R))
def AlgebraicIdempotentExists : Prop := ∀ D R e, isBoundedDatum D R → scaleFactor5.IsCompactFactorProjection D e → (∀ i j, flagWeightsSatisfy (F R) (e i j : ℂ)) ∧ ∃ (k : ℕ) (a : Fin k → ℂ) (Y : Fin k → SquareMatrix D.n ℤ),
  (∀ i, flagWeightsSatisfy (F R) (a i)) ∧ (∀ i x, Y i * ad D.L ℤ x = ad D.L ℤ x * Y i) ∧ e.map Complex.ofReal = ∑ i, a i • ratMatrixToComplex (queryKey (Y i))
def PrimeToPTorsionGeneration : Prop := ForAllBoundedTorusData fun _ c 𝔱 R => ∃ d ≤ F R, 0 < d ∧ GeneralPos.GeneralPosition2 c 𝔱 d
def ModelValuationUpperSpec : Prop := ForAllBoundedModels fun _ m R => Ab (F R) fun _ V => extendLie.ThetaModelValuation.Upper m V
def GaloisEquivThetaRatios : Prop := ForAllBoundedDomains S fun D C R => ∀ k : ℕ, (∀ i, D.IsAutomorphicForm 3 k fun y => C.θ 3 y i) → ∀ (σ : ℂ ≃+* ℂ) x x' x'' u u'' α β, (∀ a ∈ boundedAlgField (F R), σ a = a) →
  D.EquivariantBasisChanges D α → D.EquivariantBasisChanges D β → C.GaloisCompatibleData σ x x' u → C.GaloisCompatibleData σ (translateWitt α x) x'' u'' → IsRationallyIntertwined u u'' α β → ∀ i j,
    σ (C.θ 3 (translateWitt α x) i / (D.idx5 (ratMatrixToComplex α) x ^ k * C.θ 3 x j)) = C.θ 3 (translateWitt β x') i / (D.idx5 (ratMatrixToComplex β) x' ^ k * C.θ 3 x' j)
def BoundedDomainPlaneNorm : Prop := ForAllBoundedDomains S fun _ C R => ∀ M, logT M R → IsPlaneNorm C M (F R)

def GoodReductionOutsideModelBound : Prop := ForAllBoundedModelData fun _ m R => Ab (F R) fun p V => TaggedIndex m V p
def UniformResiduesForCoprimeLevels : Prop := ForAllBoundedDomains S fun D C R => Ab (F R) fun p V => ∀ h y, isBoundedMeasurable2.HasBoundedAnnihilatingPolynomial C y → inSomeLocalChart (p := p) ⟨V, h⟩ C y → ∃ s, ∀ Q ∈ coprimeLevelSet D.n p, isBoundedMeasurable2.UniformResiduesBelowDepth V C Q s y
def SimilitudeValuationSquaring : Prop := ForAllBoundedDomains S fun D C R => ∃ q ≤ F R, 0 < q ∧ Ab (F R) fun p V => ∀ h, ∀ y ∈ D.X, ∀ a, isBoundedMeasurable2.baseDim (p := p) ⟨V, h⟩ C y a →
  ∃ α b, IsBoundedIsogeny D D q α ∧ isBoundedMeasurable2.baseDim ⟨V, h⟩ C (translateWitt α y) b ∧ V.valuation a ≤ V.valuation b ^ 2 ∧ (inSomeLocalChart ⟨V, h⟩ C (translateWitt α y) → inSomeLocalChart ⟨V, h⟩ C y)
def LevelWitnessToGoodReduction : Prop := ForAllBoundedDomains S fun _ C R => ∃ Q ≤ F R, 0 < Q ∧ Ab (F R) fun p V => ∀ h s y, isBoundedMeasurable2.UniformResiduesBelowDepth V C Q s y → inSomeLocalChart (p := p) ⟨V, h⟩ C y
def Level3GaloisActionLift : Prop := ForAllBoundedDomainModels S fun D C M T o m R => M = 3 → ∀ (σ : ℂ ≃+* ℂ) y y' u N A, (∀ a ∈ boundedAlgField R, σ a = a) → C.GaloisCompatibleData σ y y' u → 0 < N →
  isBoundedMeasurable2.GradingRep (D' := D) o 1 N A → m.logT A → sameValueAt (3 * N) (u (3 * N)) 1 → ∃ Φ, T.IsFrobeniusMatrix σ Φ ∧ (∀ i, Φ (m.z i) = m.z i) ∧
    (∀ f ∈ T.fixedPoints A, ∀ g ∈ m.Γ, Φ (T.ρ g f) = T.ρ g (Φ f)) ∧ ∀ x x' v, C.GaloisCompatibleData σ (isBoundedMeasurable2.point2 o 1 x) (isBoundedMeasurable2.point2 o 1 x') v → sameValueAt (3 * N) (v (3 * N)) 1 →
      (∀ i, T.ev x' (m.z i) = σ (T.ev x (m.z i))) → T.SingleStepContraction σ Φ A x x'
def ModelChartReductionBridge : Prop := ForAllBoundedDomainModels S fun D C M T o m R => (∀ y, D.IsSpecialPoint y → hasBoundedCoords ℝ R y → ∃ x, o.pr x = y ∧ HasBoundedAlgCoords m (F R) x) ∧ setB (F R) fun p v => TaggedIndex m v.V p ∧
  (∀ x, inSomeLocalChart v C (o.pr x) ↔ ∃ t : ℂˣ, m.CoordinateFamily v.V (t • x)) ∧ (∀ k h, MvPolynomial.IsHomogeneous h k → ValuationSeparates v o m m.Γ {y | UniformResiduesBelowDepth v C h y}) ∧
  (M = 3 → (∀ y y', normProduct.SubFamily v C 3 0 y y' ↔ ∃ i, LocalAlgebraicChart v C i y ∧ LocalAlgebraicChart v C i y' ∧
      ∀ j, v.V.valuation (C.θ 3 y j / C.θ 3 y i - C.θ 3 y' j / C.θ 3 y' i) < 1) ∧ ∀ j, ∀ f ∈ m.A v.V ⊤, T.extendedDegree j f →
      ∃ k h, MvPolynomial.IsHomogeneous h k ∧ ∀ x, m.CoordinateFamily v.V x → (UniformResiduesBelowDepth v C h (o.pr x) ↔ v.V.valuation (T.ev x f) = 1)) ∧
  ∀ N j A, N.Coprime p → Enumerates2 v o (M * N) j A → m.EtaleIdentityChart v.V A → ShiftChainCondition v C (M * N) j ∧
    (∀ x x', normProduct.SubFamily v C (M * N) j (o.pr x) (o.pr x') ↔ ∃ t t' : ℂˣ, m.sameValueAt v.V A (t • x) (t' • x')) ∧
    ∀ i f, Control v C (3 * N) i f → ValuationSeparates v o m A {y | LocalAlgebraicChart v C i y ∧ v.V.valuation (f y) = 1}

def RepSubgroupConjAndIndex : Prop := ∀ D 𝔱 (ρ : ModPFrobenius.firstRadius D 𝔱) M R, isBoundedDatum D R → upperThreshold ρ R → logT M R → Ab (F R) fun p V => ∀ σ, (∀ (G : Type) [Group G]
    (μ : G →* SquareMatrix D.n ℚ) (Γ : Subgroup G), (∀ g, g ∈ Γ ↔ ∃ γ ∈ D.level2 M, μ g = queryKey γ.1) → (∀ γ ∈ D.level2 M, queryKey γ.1 ∈ Set.range μ) →
      levelPowerOperator Γ (μ ⁻¹' ρ.H V p M σ) p) ∧ ∀ (h : V.valuation p < 1) (d : ℕ) η η' δ, d.Coprime p → IsBoundedIsogeny D D d η → η * η' = 1 → Commute η (queryKey ρ.ω) →
    DiagonalTorsion ⟨V, h⟩ 𝔱 (M * d ^ 2) (ρ.e (σ, 1)) δ → η * δ * η' ∈ ρ.H V p M σ
def LimitStructureStatement : Prop := ForAllBoundedModelsWithRep S fun _ _ _ _ _ _ m R => Ab (F R) fun _ V => m.MonomialRadical V
def BasepointFrobeniusLiftOnRatios : Prop := ForAllBoundedModelsWithRep S fun D 𝔱 ρ M T o m R => ∃ (d : ℕ) (x : T.X), d ≤ F R ∧ 0 < d ∧
  o.pr x = D.y₀ ∧ HasBoundedAlgCoords m (F R) x ∧ Ab (F R) fun p V => TaggedIndex m V p ∧ m.MonomialRadical V ∧ m.CoordinateFamily V x ∧ (∀ σ, levelPowerOperator m.Γ (o.mat ⁻¹' ρ.H V p M σ) p) ∧
    (IteratedContraction (boundedAlgField (F R)) V p → ∀ (h : V.valuation p < 1) (κ : Type) [Field κ] (r : m.A V ⊤ →+* κ) (δ : Fin T.n → T.G), ModPFrobenius.LevelFunction r →
      (∀ j, DiagonalTorsion ⟨V, h⟩ 𝔱 (M * d) (ρ.e (ρ.J (j.cast o.can.2), 1)) (o.mat (δ j))) → ∃ s Φ φ, ModPFrobenius.StructuralData p r x s δ Φ φ ∧
        ∀ j l, (List.ofFn φ).prod (r (intCastMatrixHom m V j) / r (intCastMatrixHom m V l)) = (r (intCastMatrixHom m V j) / r (intCastMatrixHom m V l)) ^ p)
def QuadraticFieldExtensionBound : Prop := ForAllBoundedModelsWithRep S fun _ 𝔱 ρ M T o m R => ExpansionTermIndex (F R) fun r _ => setB (F r) fun p v => ∀ (δ : Fin T.n → T.G) Δ, Lattice3.IsMatrixPreimageSubgroup o (PrimePowerDegreeLevelOne _ r M) Δ →
  (∀ j, DiagonalTorsion v 𝔱 M (ρ.e (ρ.J (j.cast o.can.2), 1)) (o.mat (δ j)) ∧ ∀ N ∈ T.Op, (N.subgroupOf m.Γ).Normal →
    (∀ γ ∈ N, γ ∈ m.Γ → (δ j)⁻¹ * γ * δ j ∈ m.Γ) → p ∣ N.relIndex m.Γ) →
  ∃ Δ' ≤ Δ, ∃ 𝒦 𝒥, keyEstimate.FrameworkConditions m.Γ Δ' 𝒦 𝒥 δ ∧ ∀ j, Lattice3.logT m (m.Γ ⊓ 𝒥 j) ∧ ¬ p ∣ (m.Γ ⊓ 𝒥 j).relIndex m.Γ
def DynamicalSetting2 : Prop := ForAllBoundedModelsWithRep S fun D _ _ M _ o m R => ExpansionTermIndex (F R) fun r _ => PrimePowerOrbitLocalSpec (F r) D.y₀ o m M r

def CongruenceSubgroupLevelData : Prop := ForAllBoundedDomainModels S fun D _ M T o m R => (∀ r N U, ∃ Δ Δ', Lattice3.IsMatrixPreimageSubgroup o (PrimePowerDegreeLevelOne D r N) Δ ∧ Lattice3.IsMatrixPreimageSubgroup o (PreservesSubspaceFixingCenter r N U) Δ') ∧ (setB (F R) fun p v => ∀ N j : ℕ,
    N.Coprime p → ∃ A, Enumerates2 v o (M * N) j A ∧ Lattice3.logT m A ∧ (j = 0 → N ∈ coprimeLevelSet D.n p → ¬ p ∣ A.relIndex m.Γ) ∧
      ∀ (d : ℕ) η A', d.Coprime p → IsBoundedIsogeny D D d (o.mat η) → Enumerates2 v o (M * N * d ^ 2) j A' → A' ≤ powAct η A) ∧
  ∀ c 𝔱, AdmissibleData3 D c 𝔱 R → setB (F R) fun p v => ∀ (N : ℕ) j A δ, N.Coprime p → Enumerates2 v o (M * N) j A → IsPrimrecBoundedIndex v c 𝔱 (o.mat δ) →
    ∀ γ ∈ m.Γ, (∀ f ∈ T.fixedPoints A, T.ρ (δ * γ * δ⁻¹) f = f) → γ ∈ A
def GaloisActionLevelCongruence : Prop := ForAllBoundedDomainModels S fun _ C M T o m R => setB (F R) fun p v => ∀ σ y y' u Ψ (N : ℕ) j A, C.GaloisCompatibleData σ y y' u → sameValueAt M (u M) 1 → GroupAction2 C o m M σ u Ψ →
  N.Coprime p → Enumerates2 v o (M * N) j A → (∀ f, Ψ f ∈ T.fixedPoints A ↔ f ∈ T.fixedPoints A) ∧ ∀ d ∈ m.Γ, ∀ d' ∈ m.Γ,
    (∀ f ∈ T.fixedPoints A, Ψ (T.ρ d f) = T.ρ d' (Ψ f)) → IsRelated2 v N j (queryKey (u (N * p ^ j)) * o.mat d) (o.mat d' * queryKey (u (N * p ^ j)))
def CentralizerSimilitudeCongr : Prop := ∀ (D : Datum2) M R, isBoundedDatum D R → logT M R → D.IsMinimalLie ⊤ D.y₀ → ∃ N₀ ≤ F R, 0 < N₀ ∧ ∀ p (v : Place2 p) a N₁ i δ u u', p.Prime →
  N₀ = p ^ a * N₁ → IsBoundedIsogeny D D (p ^ i) δ → normProduct.Eqv p 3 δ 1 → p ≠ 3 → LinearGroup.LocalCompatibility2 D u u' → (∀ z : SquareMatrix D.n ℤ, (∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z) →
    ∀ N, 0 < N → sameValueAt N (u N * z) (z * u N)) → (∀ N, 0 < N → HasBoundedDuplicationModel v M 1 (N * N₁) 0 δ u → normProduct.Eqv p N δ (queryKey (u N))) ∧
    ((∀ j, HasBoundedDuplicationModel v M 1 1 j δ u) → ∀ j, IsAdapted v D j δ (queryKey (u (p ^ j))))
def TorusSimilitudePadicApprox : Prop := ∀ D 𝔱 R, One D 𝔱 → AdmissibleData3 D D.y₀ 𝔱 R → ExpansionTermIndex (F R) fun p _ => ∀ u u' j, LinearGroup.LocalCompatibility2 D u u' → (∀ a ∈ 𝔱, LinearGroup.shareChannel u a a) →
  ∃ (d : ℕ) (θ : SquareMatrix D.n ℚ) (B : SquareMatrix D.n ℤ), d.Coprime p ∧ IsBoundedIsogeny D D d θ ∧ (∀ a ∈ 𝔱, θ *ᵥ a = a) ∧ (d : ℚ) • (θ - queryKey (u (p ^ j))) = (p ^ j : ℚ) • queryKey B
def CoprimeSimilitudeZpowersSpec : Prop := ForAllBoundedDomainModels S fun D C M _ o m R => setB (F R) fun p v => (∀ d α y, IsBoundedIsogeny D D d α → inSomeLocalChart v C y → inSomeLocalChart v C (translateWitt α y)) → ∀ d : ℕ, d.Coprime p →
  (d ∈ coprimeLevelSet D.n p ∨ ∀ (N : ℕ) A, N.Coprime p → Enumerates2 v o (M * N) 0 A → m.EtaleIdentityChart v.V A) → ∀ η, IsBoundedIsogeny D D d (o.mat η) → PrimeFieldClosure2 m v.V (.zpowers η)
def BasepointFrobInertiaSpec : Prop := ∀ D (C : D.ThetaFamilyData) 𝔱 R, One D 𝔱 → C = S.C D → AdmissibleData3 D D.y₀ 𝔱 R → FrobAndInertiaTorsionSpec (F R) C D.y₀ 𝔱
def BasepointGaloisMatrixCongruence : Prop := ∀ D (C : D.ThetaFamilyData) 𝔱 R, One D 𝔱 → C = S.C D → AdmissibleData3 D D.y₀ 𝔱 R → ExpansionTermIndex (F R) fun _ v => polynomialGrowthLiftSubring v C D.y₀
def FrobeniusInertiaAndGaloisCongruence : Prop := ForAllBoundedChartTorusData S fun _ C c 𝔱 R => FrobeniusInertiaAndMatrixCongruenceAt (F R) C c 𝔱
def LocalFrobLiftFromOrbit : Prop := ForAllBoundedDomainModels S fun D C M _ o m R => ∀ c 𝔱 r, AdmissibleData3 D c 𝔱 R → FrobeniusInertiaAndMatrixCongruenceAt R C c 𝔱 → r.Prime → r ≤ R → PrimePowerOrbitLocalSpec R c o m M r → LocalFrobLiftChartSpec (F R) c 𝔱 o m
def AllSubspacesVanishingSpec : Prop := ForAllBoundedTorusModels S fun _ C c 𝔱 M _ o m R => ExpansionTermIndex (F R) fun r _ => ∀ U, isAdaptedTripleBlock c 𝔱 U → SubspaceVanishingFactorSpec r (F r) C c o m M r U
def GeneralPrimePowerOrbit : Prop := ForAllBoundedTorusModels S fun _ _ c _ M _ o m R => ExpansionTermIndex (F R) fun r _ => PrimePowerOrbitLocalSpec (F r) c o m M r
def LevelSubgroupEtaleReduction : Prop := ForAllBoundedTorusModels S fun _ _ _ _ M _ o m R => ExpansionTermIndex (F R) fun p v => ∀ (N : ℕ) j A, N.Coprime p → Enumerates2 v o (M * N) j A → m.EtaleIdentityChart v.V A
def ResidueClosureAndUnitTranslation : Prop := ForAllBoundedTorusData fun D c 𝔱 R => ∀ m, 0 < m → m ≤ R → ExpansionTermIndex (F R) fun r _ => ExpansionTermIndex (F r) fun p v => (ResidueProductClosure v (S.C D) r (3 * m) c ⊤ ∧
  ∀ U, isAdaptedTripleBlock c 𝔱 U → ResidueProductClosure v (S.C D) r (3 * m) c U ∧ ∀ y ∈ D.subspaceSlice U c, inSomeLocalChart v (S.C D) y) ∧
    ∀ M : ℕ, M.Coprime p → ∀ U, U = ⊤ ∨ isAdaptedTripleBlock c 𝔱 U → commonUnitTranslate v (S.C D) r (3 * m) (3 * M) c U
def SplitPrimeAllLevelHeckeSpec : Prop := ForAllBoundedTorusData fun D _ _ R => (setB (F R) fun p v => ∀ M ∈ coprimeLevelSet D.n p, IsFixedByInertia v (S.C D) M 0) ∧ ExpansionTermIndex (F R) fun p v => ∀ M j : ℕ,
  M.Coprime p → ShiftChainCondition v (S.C D) (3 * M) j ∧ IsFixedByInertia v (S.C D) M j ∧ ∀ d : ℕ, d.Coprime p → SubFamilyIsogenyCompatible v (S.C D) (S.C D) (3 * M) j d
def LocalLiftToCongruenceFrame : Prop := ForAllBoundedTorusModels S fun _ C c 𝔱 M T o m R => M = 3 → ExpansionTermIndex (F R) fun p v => ∀ s δ Φ x I τ w y, IsPrimrecBoundedIndex v c 𝔱 (o.mat δ) → o.pr x = c →
  T.ev x (m.z (I 0)) = 1 → hBound6 m v.V p s δ Φ x I τ → LaurentPoly m v.V τ w → m.CoordinateFamily v.V y → (∀ γ ∈ m.Γ, On2 m v.V w (m.Γ ⊓ powAct δ m.Γ) (γ • y) →
    m.CoordinateFamily v.V (s • δ • γ • y) ∧ EtaleCoordinates3 m v.V Φ (m.Γ ⊓ powAct δ m.Γ) (γ • y)) → ∃ γ ∈ m.Γ, On2 m v.V w (m.Γ ⊓ powAct δ m.Γ) (γ • y) ∧
      normProduct.Frame2 v C (o.mat (δ * γ)) (o.pr y)
def NestedSplitFrobSimilitude : Prop := ForAllBoundedTorusData fun D c 𝔱 R => ∀ m, 0 < m → m ≤ R → (setB (F R) fun p v => ∀ M ∈ coprimeLevelSet D.n p, IsFixedByInertia v (S.C D) M 0) ∧
  ExpansionTermIndex (F R) fun r _ => ExpansionTermIndex (F r) fun _ v => ∃ δ, ReductionSplitData v (S.C D) r (3 * m) c 𝔱 δ

def HeckeCosetCountBound : Prop := ∀ D c 𝔱 M R, AdmissibleData3 D c 𝔱 R → logT M R → ExpansionTermIndex (F R) fun p v => ∀ δ, IsPrimrecBoundedIndex v c 𝔱 δ → δ ∈ coprimeIntertwinedIsogenySet D p M δ ∧
  ∃ S : Finset (SquareMatrix D.n ℚ), S.card < 2 * p ^ complexDimension2 D.L D.y₀ ∧ ∀ β ∈ coprimeIntertwinedIsogenySet D p M δ, ∃ t ∈ S, t ∈ coprimeIntertwinedIsogenySet D p M δ ∧ ∃ γ ∈ D.level2 M, β = t * queryKey γ.1
def ModelHeckeCosetBound : Prop := ForAllBoundedDomainModels S fun D _ M T o m R => ∀ c 𝔱, AdmissibleData3 D c 𝔱 R → ExpansionTermIndex (F R) fun p v => ∀ δ, IsPrimrecBoundedIndex v c 𝔱 (o.mat δ) →
  o.mat δ ∈ coprimeIntertwinedIsogenySet D p M (o.mat δ) ∧ IsoData m.Γ (o.mat ⁻¹' coprimeIntertwinedIsogenySet D p M (o.mat δ)) (2 * p ^ T.n)
def AdaptedValuationEstimates : Prop := ForAllBoundedDomainModels S fun D C M _ o m R => ∀ c 𝔱, AdmissibleData3 D c 𝔱 R → FrobeniusInertiaAndMatrixCongruenceAt R C c 𝔱 → ExpansionTermIndex (F R) fun p v => ∀ δ η x (d : ℕ), IsPrimrecBoundedIndex v c 𝔱 (o.mat δ) →
  o.pr x = c → m.CoordinatesIn AlgNumbers x → d.Coprime p → IsBoundedIsogeny D D d (o.mat η) → m.CoordinateFamily v.V (η • x) → ∃ η', IsBoundedIsogeny D D d (o.mat η') ∧
    o.mat (η' * δ * η⁻¹) ∈ coprimeIntertwinedIsogenySet D p M (o.mat δ) ∧ IsAdmissibleData2 m v.V p (η • x) (η' • x)
def LevelThreeDoubleCosetStability : Prop := ForAllBoundedChartTorusData S fun D C c 𝔱 R => ExpansionTermIndex (F R) fun _ v => ∀ δ, IsPrimrecBoundedIndex v c 𝔱 δ →
  normProduct.Stab v C 1 {β | ∃ γ ∈ D.level2 3, ∃ γ' ∈ D.level2 3, β = queryKey γ'.1 * (δ * queryKey γ.1)}
def Level3FrobFrameTransfer : Prop := ForAllBoundedTorusModels S fun _ C c 𝔱 M T o m R => M = 3 → ExpansionTermIndex (F R) fun p v => ∀ δ x y i, IsPrimrecBoundedIndex v c 𝔱 (o.mat δ) → o.pr x = c →
  T.ev x (m.z i) = 1 → m.CoordinateFamily v.V y → hwLe.IsFrobeniusRelated m v.V p δ x y → normProduct.Frame2 v C (o.mat δ) (o.pr y)
def ModThreeReduction : Prop := ForAllBoundedTorusModels S fun _ C c 𝔱 M _ o m R => M = 3 → ExpansionTermIndex (F R) fun _ v => ∀ δ, IsPrimrecBoundedIndex v c 𝔱 (o.mat δ) → SquareMatrix3.FrobeniusCompatibility3 v C o m δ
def FrobHodgeFrameDivisibility : Prop := ForAllBoundedTorusData fun D c 𝔱 R => ∃ (d : ℕ) (δ₀ : SquareMatrix D.n ℚ), d ≤ F R ∧ IsBoundedIsogeny D D d δ₀ ∧ translateWitt δ₀ c = c ∧ ∀ p (v : Place2 p) m δ, p.Prime → ¬ p ∣ d →
  DiagonalTorsion v 𝔱 m (Complex.I • permutationTags c) δ → translateWitt δ c = c ∧ ∀ (s : GradedPairingData) E (k : SquareMatrix s.N v.V), Frame s c E → E * ratMatrixToComplex δ₀ = k.map (↑) * E →
    ∃ g : SquareMatrix s.N v.V, (p : ℂ) • (E * ratMatrixToComplex δ) = (diagonal (fun a => (p : v.V) ^ (2 - s.w a : ℕ)) * g).map (↑) * E
def ExistsFrobFrameOperator : Prop := truncatedSpace S fun D 𝔱 _ o m x R => ∀ ε, IsScaledLinearChange (S.C D) o m ε → ∀ (s : GradedPairingData) l (H : PureShimura2.Transfer4.WeightedLieData s.N l) μ N₀ K
  (𝒢 : Set (GlobalChartModel (S.C D) s K N₀)), IsWeightLabelMatch s H μ → Small2 s.L R → ∀ (p : ℕ) [Fact p.Prime], F R < p →
    ∀ (v : Place2 p) r m₀ δ, GoodReductionPrimeData (S.C D) 𝔱 o m x v K r m₀ δ → ∀ 𝒜, normProduct.StructuralData v (S.C D) s H 𝒜 𝒢 r (3 * m₀) (o.pr x) 𝔱 o m ε.symm →
      ∃ Φ, normProduct.LiftSystemAxioms v (S.C D) s H 𝒜 Φ (o.pr x) (o.mat δ)

def ExistsSplitFrobModelLift : Prop := truncatedSpace S fun D 𝔱 _ o m x R => ∀ m₀ : ℕ, 0 < m₀ → m₀ ≤ R → ∃ r ≤ F R, r.Prime ∧ ¬ r ∣ 3 * m₀ ∧ setB (F R) fun p v =>
  (∀ M ∈ coprimeLevelSet D.n p, IsFixedByInertia v (S.C D) M 0) ∧
    (IteratedContraction (boundedAlgField (F R)) v.V p → ∃ δ, ReductionSplitData v (S.C D) r (3 * m₀) (o.pr x) 𝔱 (o.mat δ) ∧ AdmissibleLevel o m v.V p δ x)
def LevelThreeTransportIndexBounds : Prop := ForAllBoundedDomainModels S fun D C M _ o m R => M = 3 → ∀ s K ε (W : extendLie.CompatibleTransport D C s K) ψ l (H : PureShimura2.Transfer4.WeightedLieData s.N l) N, extendLie.Compat o m ε W ψ → boundedAlgField (F R) ≤ K →
  extendLie.ProjectionConclusion (extendLie.CompatibleTransport.FieldOfDefinition.act (W := W) (H := H) (N := N)) ∧ extendLie.ProjectionConclusion (extendLie.CompatibleTransport.FieldOfDefinition.exists_finite_valuation_conditions (W := W) (H := H) (N := N))
def EffectiveConductorInertiaBound : Prop := ∀ D R, isBoundedDatum D R → Top.IsVariableOrZero D → ∃ c ≤ F R, ∀ y k η, (S.C D).Support2 k y → (S.C D).HasIntegralHeightBound k y η → ∃ r : ℕ, 0 < r ∧
  Real.log r ≤ (Module.finrank ℚ k + η + 2) ^ c ∧ ∀ (N q : ℕ) (O : ValuationSubring ℂ) σ u, 0 < N → q.Prime → ¬ q ∣ r →
    (∀ l : ℕ, l.Prime → l ∣ N → ¬ q ∣ l * Nat.card (GL (Fin D.n) (ZMod l))) → O.valuation (q : ℂ) < 1 →
    (∀ a ∈ O, IsAlgebraic ℚ a → O.valuation (σ a - a) < 1) → (∀ a ∈ k, σ a = a) → (S.C D).GaloisCompatibleData σ y y u → sameValueAt N (u N) 1

end PureShimuraBounds2.M
