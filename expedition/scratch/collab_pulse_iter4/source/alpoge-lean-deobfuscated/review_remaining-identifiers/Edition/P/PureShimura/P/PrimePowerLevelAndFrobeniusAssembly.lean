/- Reading edition
Defines prime-power level conditions, level subgroups and Frobenius-lift compatibilities
on lattices, then packages chains of hypotheses as implications yielding Frobenius,
inertia, Hecke and reduction statements.
-/

import P.PureShimura.M.ModelReductionAndFrobeniusLiftSpecs
import P.PureShimura.I.IsotropicLinesAndTorusEigenvalueInputs

set_option autoImplicit false
noncomputable section
namespace PureShimura2.Lattice3
open Matrix MvPowerSeries PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.ModPFrobenius
open normProduct (Place2 IsBoundedIsogeny Eqv IsAdapted DiagonalTorsion isAdaptedTripleBlock IsAdaptedSelfCentralizingSubspace queryKey ratMatrixToComplex translateWitt affineLineGrading coprimeLevelSet inSomeLocalChart LocalAlgebraicChart SubFamily Control UniformResiduesBelowDepth IsFixedByInertia ShiftChainCondition SubFamilyIsogenyCompatible ResidueProductClosure commonUnitTranslate ReductionSplitData)

abbrev TriBits := IntermediateField ℚ ℂ
def IteratedContraction (K : TriBits) (V : ValuationSubring ℂ) (p : ℕ) : Prop := ∀ a ∈ K, a ∈ V → V.valuation (a ^ p - a) < 1
def HasBoundedProjectiveCoords (P : ∀ p, Place2 p → Prop) : Prop := ForAlmostAllPrimes fun p V => ∀ h, P p ⟨V, h⟩
def FunctionalTranscendence (P : ∀ p, Place2 p → Prop) : Prop := ∃ K : TriBits, FiniteDimensional ℚ K ∧ HasBoundedProjectiveCoords fun p v => IteratedContraction K v.V p → P p v
variable {p : ℕ} (v : Place2 p) {D : Datum2} (C : D.ThetaFamilyData) (c : Vec2 D.n ℝ) (𝔱 : RationalSubspace D.n)
def IsRelated2 (M j : ℕ) (α β : SquareMatrix D.n ℚ) : Prop := Eqv p M α β ∧ IsAdapted v D j α β
def SameCoset (q : ℕ) (δ : SquareMatrix D.n ℚ) (M j : ℕ) : Prop := ∀ σ u, BoundedGraphInput v.V q σ → C.GaloisCompatibleData σ c c u → IsRelated2 v M j δ (queryKey (u (M * p ^ j)))
def polynomialGrowthLiftSubring : Prop := ∀ σ u (π : ℂ), BoundedGraphInput v.V 1 σ → C.GaloisCompatibleData σ c c u → π ^ (p - 1) = -p → ∀ i j, v.V.valuation
  ((ratMatrixToComplex (queryKey (u p)) - (1 + (σ π / π - 1) • D.pm c + (π / σ π - 1) • D.bracket2 c)) i j) < 1
abbrev IsPrimrecBoundedIndex (δ : SquareMatrix D.n ℚ) : Prop := DiagonalTorsion v 𝔱 3 (Complex.I • permutationTags c) δ
def FrobAndInertiaTorsionSpec : Prop := (HasBoundedProjectiveCoords fun p v => ∀ M ∈ coprimeLevelSet D.n p, SameCoset v C c 1 1 M 0) ∧
  FunctionalTranscendence fun p v => ∀ M j : ℕ, M.Coprime p → SameCoset v C c 1 1 M j ∧ ∀ δ, IsPrimrecBoundedIndex v c 𝔱 δ → SameCoset v C c p δ M j
def SourceCodeIndex : Prop := FrobAndInertiaTorsionSpec C c 𝔱 ∧ FunctionalTranscendence fun _ v => polynomialGrowthLiftSubring v C c
def GateVarIndex (h : Vec2 D.n ℂ) : Prop := h ∈ Submodule.span ℂ (permutationTags '' (project2 𝔱 : Set (Vec2 D.n ℝ))) ∧
  ∀ (x : Vec2 D.n ℂ) (l : ℂ), x ≠ 0 → ad D.L ℂ h *ᵥ x = l • x → ∃ k : ℤ, l = k
def PrimePowerDegreeLevelOne (D : Datum2) (r M : ℕ) (α : SquareMatrix D.n ℚ) : Prop := (∃ j, IsBoundedIsogeny D D (r ^ j) α) ∧ Eqv r M α 1
def PreservesSubspaceFixingCenter (r M : ℕ) (U : RationalSubspace D.n) (α : SquareMatrix D.n ℚ) : Prop := PrimePowerDegreeLevelOne D r M α ∧ (∀ x ∈ U, α *ᵥ x ∈ U) ∧ ∀ a ∈ D.lieCenter U, α *ᵥ a = a
structure holdsAfterForwardStep (U : RationalSubspace D.n) (D₁ : Datum2) (baseIndex10 : RationalSubspace D₁.n) (φ : Matrix (Fin D.n) (Fin D₁.n) ℤ) (z : Vec2 D.n ℝ) : Prop where
  one : One D₁ baseIndex10 ∧ IsAdaptedSelfCentralizingSubspace D c 𝔱 ∧ isAdaptedTripleBlock c 𝔱 U
  ignoreExtra : Top.HasCompatibleGaloisLift D₁ D (φ.map Int.cast) z ∧ Function.Injective φ.mulVec ∧ ∀ x, matrixCentralizer x ∈ U ↔ ∃ x₁, x = φ *ᵥ x₁
  pt : c = φ.map Int.cast *ᵥ D₁.y₀ + z ∧ D.subspaceSlice U c = (φ.map Int.cast *ᵥ · + z) '' D₁.X
  tor : baseIndex10.map (φ.map Int.cast).mulVecLin = U ⊓ 𝔱
variable {T : AuxiliaryBounds} (o : TorsionExponents T D) (m : T.termModel)
def Enumerates2 (M j : ℕ) (A : Subgroup T.G) : Prop := ∀ g, g ∈ A ↔ ∃ γ ∈ affineLineGrading v D M j, o.mat g = queryKey γ.1
def GroupAction2 (M : ℕ) (σ : ℂ ≃+* ℂ) (u : ℕ → SquareMatrix D.n ℤ) (Ψ : T.R ≃+* T.R) : Prop := T.IsFrobeniusMatrix σ Ψ ∧ (∀ i, Ψ (m.z i) = m.z i) ∧
  ∀ N (A : Subgroup T.G), 0 < N → (∀ g, ∀ γ ∈ D.level2 N, o.mat g = queryKey γ.1 → g ∈ A) → ∀ x x' w,
    C.GaloisCompatibleData σ (o.pr x) (o.pr x') w → sameValueAt (M * N) (w (M * N)) (u (M * N)) → ∃ s : ℂˣ, T.SingleStepContraction σ Ψ A x (s • x')
def ValuationSeparates (A : Subgroup T.G) (O : Set (Vec2 D.n ℝ)) : Prop := ∀ x, m.CoordinateFamily v.V x → o.pr x ∈ O → ∃ j, ∃ f ∈ m.B v.V A, T.extendedDegree j f ∧
  v.V.valuation (T.ev x f) = 1 ∧ ∀ x', m.CoordinateFamily v.V x' → m.CoordinatesIn AlgNumbers x' → v.V.valuation (T.ev x' f) = 1 → o.pr x' ∈ O
def LatticeExpression (I : LayeredIndex m) (U : RationalSubspace D.n) : Set (Fin (T.n + 1) → ℂ) := insert (fun b => T.ev (o.sec c) (m.z (I b)))
  {ξ | ∃ w, D.LocalModelGrowth w ∧ w 0 = c ∧ (∀ t ∈ Metric.ball (0 : ℂ) 1, w t ∈ D.subspaceSlice U c) ∧ ξ = fun b => deriv (fun t => T.ev (o.sec (w t)) (m.z (I b))) 0}
def ForAllEmbeddedDomainCoordinates (P : ∀ (D : Datum2) (_ : D.ThetaFamilyData) (_ : ℕ) (T : AuxiliaryBounds), TorsionExponents T D → T.termModel → Prop) : Prop :=
  ∀ D C M T o m, 0 < M → 3 ∣ M → Is o 1 C M m → P D C M T o m
def IsMatrixPreimageSubgroup (P : SquareMatrix D.n ℚ → Prop) (Δ : Subgroup T.G) : Prop := ∀ g, g ∈ Δ ↔ P (o.mat g)
def PrimePowerOrbitLocalSpec (M r : ℕ) : Prop := FunctionalTranscendence fun _ v => ∀ Δ x, IsMatrixPreimageSubgroup o (PrimePowerDegreeLevelOne D r M) Δ → o.pr x = c → m.CoordinateFamily v.V x → Lower2 m v.V Δ x
def LocalFrobLiftChartSpec : Prop := FunctionalTranscendence fun p v => ∀ δ x I τ, IsPrimrecBoundedIndex v c 𝔱 (o.mat δ) → o.pr x = c → m.CoordinatesIn AlgNumbers x → IsGoodPoint4 m v.V x I τ → ∃ s Φ,
  hBound6 m v.V p s δ Φ x I τ ∧ ∀ w, LaurentPoly m v.V τ w → ∃ j, ∃ h ∈ m.A v.V ⊤, T.extendedDegree j h ∧ v.V.valuation (T.ev x h) = 1 ∧ ∀ y,
    v.V.valuation (T.ev y h) = 1 → On2 m v.V w (m.Γ ⊓ powAct δ m.Γ) y → m.CoordinateFamily v.V (s • δ • y) ∧ EtaleCoordinates3 m v.V Φ (m.Γ ⊓ powAct δ m.Γ) y

def ConditionalRationalTorsionBound : Prop := ∀ D c 𝔱 m, IsAdaptedSelfCentralizingSubspace D c 𝔱 → 0 < m → FunctionalTranscendence fun _ v => ∀ h, GateVarIndex 𝔱 h → ∃ δ, DiagonalTorsion v 𝔱 m h δ
def DynamicalSetting2 : Prop := forAllPeriodPoints fun D _ _ M _ o m => FunctionalTranscendence fun r _ => PrimePowerOrbitLocalSpec D.y₀ o m M r
def LocalFrobLiftFromOrbit : Prop := ForAllEmbeddedDomainCoordinates fun D C M _ o m => ∀ c 𝔱 r, IsAdaptedSelfCentralizingSubspace D c 𝔱 → SourceCodeIndex C c 𝔱 → r.Prime → ¬ r ∣ M → PrimePowerOrbitLocalSpec c o m M r → LocalFrobLiftChartSpec c 𝔱 o m
def FrobLiftConjugatesGenerators : Prop := ForAllEmbeddedDomainCoordinates fun _ C M T o m => ∀ σ y y' u Ψ g g', C.GaloisCompatibleData σ y y' u → sameValueAt M (u M) 1 → GroupAction2 C o m M σ u Ψ →
  IsRationallyIntertwined u u (o.mat g) (o.mat g') → ∀ i, Ψ (T.ρ g⁻¹ (m.z i)) = T.ρ g'⁻¹ (m.z i)
def ModelChartReductionBridge : Prop := ForAllEmbeddedDomainCoordinates fun D C M T o m => (∀ y, D.IsSpecialPoint y → ∃ x, o.pr x = y ∧ m.CoordinatesIn AlgNumbers x) ∧ HasBoundedProjectiveCoords fun p v => TaggedIndex m v.V p ∧
  (∀ x, inSomeLocalChart v C (o.pr x) ↔ ∃ t : ℂˣ, m.CoordinateFamily v.V (t • x)) ∧ (∀ k h, MvPolynomial.IsHomogeneous h k → ValuationSeparates v o m m.Γ {y | UniformResiduesBelowDepth v C h y}) ∧
  (M = 3 → (∀ y y', SubFamily v C 3 0 y y' ↔ ∃ i, LocalAlgebraicChart v C i y ∧ LocalAlgebraicChart v C i y' ∧
      ∀ j, v.V.valuation (C.θ 3 y j / C.θ 3 y i - C.θ 3 y' j / C.θ 3 y' i) < 1) ∧ ∀ j, ∀ f ∈ m.A v.V ⊤, T.extendedDegree j f →
      ∃ k h, MvPolynomial.IsHomogeneous h k ∧ ∀ x, m.CoordinateFamily v.V x → (UniformResiduesBelowDepth v C h (o.pr x) ↔ v.V.valuation (T.ev x f) = 1)) ∧
  ∀ N j A, N.Coprime p → Enumerates2 v o (M * N) j A → m.EtaleIdentityChart v.V A → ShiftChainCondition v C (M * N) j ∧
    (∀ x x', SubFamily v C (M * N) j (o.pr x) (o.pr x') ↔ ∃ t t' : ℂˣ, m.sameValueAt v.V A (t • x) (t' • x')) ∧
    ∀ i f, Control v C (3 * N) i f → ValuationSeparates v o m A {y | LocalAlgebraicChart v C i y ∧ v.V.valuation (f y) = 1}

def UnramifiedAndSplitPrimeBound : Prop := (∀ K : TriBits, FiniteDimensional ℚ K → HasBoundedProjectiveCoords fun p v => ∀ σ, BoundedGraphInput v.V 1 σ ∨ (IteratedContraction K v.V p ∧ BoundedGraphInput v.V p σ) → ∀ a ∈ K, σ a = a) ∧
  ∀ P, FunctionalTranscendence P → ∀ N, 0 < N → ∃ (r : ℕ) (w : Place2 r), r.Prime ∧ ¬ r ∣ N ∧ P r w
def SpecialPointGaloisTriviality : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData) c M, D.IsSpecialPoint c → 0 < M → 3 ∣ M → ∃ K : TriBits, FiniteDimensional ℚ K ∧ ∀ σ : ℂ ≃+* ℂ,
  (∀ a ∈ K, σ a = a) → σ (C.ζ 3) = C.ζ 3 ∧ (∃ u, C.GaloisCompatibleData σ c c u) ∧ ∀ u, C.GaloisCompatibleData σ c c u → sameValueAt M (u M) 1
def BoundedWeightEigenbasis : Prop := ∀ D c 𝔱, IsAdaptedSelfCentralizingSubspace D c 𝔱 → D.IsSpecialPoint c ∧ {U | isAdaptedTripleBlock c 𝔱 U}.Finite ∧ ∃ e : Module.Basis (Fin D.n) ℂ (Vec2 D.n ℂ),
  (∀ i j, IsAlgebraic ℚ (e i j)) ∧ ∀ i, (∀ h ∈ degreeBlock 𝔱, ∃ l : ℂ, ad D.L ℂ h *ᵥ e i = l • e i) ∧ ∀ g : SquareMatrix D.n ℂ,
    (∀ x, g * ad D.L ℂ x = ad D.L ℂ (g *ᵥ x) * g) → (∀ h ∈ degreeBlock 𝔱, g *ᵥ h = h) → ∃ l : ℂ, g *ᵥ e i = l • e i
def DiagonalTorsionMultiplicative : Prop := ∀ D c 𝔱, IsAdaptedSelfCentralizingSubspace D c 𝔱 → GateVarIndex 𝔱 (Complex.I • permutationTags c) ∧ ∀ p (v : Place2 p) m h h' δ δ', p.Prime → p ≠ 3 → GateVarIndex 𝔱 h → GateVarIndex 𝔱 h' →
  DiagonalTorsion v 𝔱 m h δ → DiagonalTorsion v 𝔱 m h' δ' → DiagonalTorsion v 𝔱 m (h + h') (δ * δ') ∧ (3 ∣ m → h = h' → δ = δ')
def BaseCaseAndSquaring : Prop := ∀ (D : Datum2) d α (Λ : Set (IntGL D.n)), IsBoundedIsogeny D D d α → Λ ⊆ D.level2 3 → (∀ a, (∀ y ∈ D.X, LinearGroup.IsKilledByAd D y a) → α *ᵥ a = a) →
  (∀ y ∈ D.X, ∃ γ ∈ Λ, translateWitt α y = act2 γ y) → ∃ γ ∈ Λ, α = queryKey γ.1
def CongruenceSubgroupLevelData : Prop := ForAllEmbeddedDomainCoordinates fun D _ M T o m => (∀ r N U, ∃ Δ Δ', IsMatrixPreimageSubgroup o (PrimePowerDegreeLevelOne D r N) Δ ∧ IsMatrixPreimageSubgroup o (PreservesSubspaceFixingCenter r N U) Δ') ∧ (HasBoundedProjectiveCoords fun p v => ∀ N j : ℕ,
    N.Coprime p → ∃ A, Enumerates2 v o (M * N) j A ∧ logT m A ∧ (j = 0 → N ∈ coprimeLevelSet D.n p → ¬ p ∣ A.relIndex m.Γ) ∧
      ∀ (d : ℕ) η A', d.Coprime p → IsBoundedIsogeny D D d (o.mat η) → Enumerates2 v o (M * N * d ^ 2) j A' → A' ≤ powAct η A) ∧
  ∀ c 𝔱, IsAdaptedSelfCentralizingSubspace D c 𝔱 → HasBoundedProjectiveCoords fun p v => ∀ (N : ℕ) j A δ, N.Coprime p → Enumerates2 v o (M * N) j A → IsPrimrecBoundedIndex v c 𝔱 (o.mat δ) →
    ∀ γ ∈ m.Γ, (∀ f ∈ T.fixedPoints A, T.ρ (δ * γ * δ⁻¹) f = f) → γ ∈ A
def GaloisActionLevelCongruence : Prop := ForAllEmbeddedDomainCoordinates fun _ C M T o m => HasBoundedProjectiveCoords fun p v => ∀ σ y y' u Ψ (N : ℕ) j A, C.GaloisCompatibleData σ y y' u → sameValueAt M (u M) 1 → GroupAction2 C o m M σ u Ψ →
  N.Coprime p → Enumerates2 v o (M * N) j A → (∀ f, Ψ f ∈ T.fixedPoints A ↔ f ∈ T.fixedPoints A) ∧ ∀ d ∈ m.Γ, ∀ d' ∈ m.Γ,
    (∀ f ∈ T.fixedPoints A, Ψ (T.ρ d f) = T.ρ d' (Ψ f)) → IsRelated2 v N j (queryKey (u (N * p ^ j)) * o.mat d) (o.mat d' * queryKey (u (N * p ^ j)))
def HasBoundedDuplicationModel (M e N j : ℕ) (δ : SquareMatrix D.n ℚ) (u : ℕ → SquareMatrix D.n ℤ) : Prop := ∀ γ ∈ D.level2 M, ∃ d d' : IntGL D.n, d⁻¹ * γ ^ e ∈ affineLineGrading v D N j ∧
  castMap2 d' * δ = δ * castMap2 d ∧ IsRelated2 v N j (queryKey (u (N * p ^ j)) * castMap2 d) (castMap2 d' * queryKey (u (N * p ^ j)))
def CentralizerSimilitudeCongr : Prop := ∀ (D : Datum2) M e, 0 < M → 3 ∣ M → 0 < e → D.IsMinimalLie ⊤ D.y₀ → ∃ N₀, 0 < N₀ ∧ ∀ p (v : Place2 p) a N₁ i δ u u', p.Prime →
  N₀ = p ^ a * N₁ → IsBoundedIsogeny D D (p ^ i) δ → Eqv p 3 δ 1 → p ≠ 3 → LinearGroup.LocalCompatibility2 D u u' → (∀ z : SquareMatrix D.n ℤ, (∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z) →
    ∀ N, 0 < N → sameValueAt N (u N * z) (z * u N)) → (∀ N, 0 < N → HasBoundedDuplicationModel v M e (N * N₁) 0 δ u → Eqv p N δ (queryKey (u N))) ∧
    ((∀ j, HasBoundedDuplicationModel v M e 1 j δ u) → ∀ j, IsAdapted v D j δ (queryKey (u (p ^ j))))
def TorusSimilitudePadicApprox : Prop := ∀ D 𝔱, One D 𝔱 → FunctionalTranscendence fun p _ => ∀ u u' j, LinearGroup.LocalCompatibility2 D u u' → (∀ a ∈ 𝔱, LinearGroup.shareChannel u a a) → ∃ (d : ℕ) (θ : SquareMatrix D.n ℚ) (B : SquareMatrix D.n ℤ),
  d.Coprime p ∧ IsBoundedIsogeny D D d θ ∧ (∀ a ∈ 𝔱, θ *ᵥ a = a) ∧ (d : ℚ) • (θ - queryKey (u (p ^ j))) = (p ^ j : ℚ) • queryKey B
def ExistsBoundedSubdomainData : Prop := ∀ D c 𝔱 U, IsAdaptedSelfCentralizingSubspace D c 𝔱 → isAdaptedTripleBlock c 𝔱 U → ∃ D₁ baseIndex10 φ z, holdsAfterForwardStep c 𝔱 U D₁ baseIndex10 φ z
def UnitSquareRootsGenerateFiniteField : Prop := ∀ (K : TriBits) (N : ℕ), FiniteDimensional ℚ K → 0 < N → ∃ L : TriBits, FiniteDimensional ℚ L ∧ ∀ b : ℂ, b ^ 2 ∈ K →
  (∀ O : ValuationSubring ℂ, O.valuation N = 1 → ∃ a ∈ K, O.valuation b = O.valuation a) → b ∈ L
def IntegralConjugatorStatement : Prop := ∀ D c 𝔱 U D₁ baseIndex10 φ z r, holdsAfterForwardStep (D := D) c 𝔱 U D₁ baseIndex10 φ z → r.Prime → r ≠ 3 → ∃ (L : TriBits) (d : ℕ), FiniteDimensional ℚ L ∧
  0 < d ∧ ∀ α₁, PrimePowerDegreeLevelOne D₁ r 3 α₁ → ∃ g ∈ Algebra.adjoin ℂ (ad D.L ℂ '' degreeBlock U), (∀ x, g * ad D.L ℂ x = ad D.L ℂ (g *ᵥ x) * g) ∧ g.det ≠ 0 ∧
    (∀ a ∈ degreeBlock (D.lieCenter U), g *ᵥ a = a) ∧ g * φ.map (Int.cast : ℤ → ℂ) = φ.map (Int.cast : ℤ → ℂ) * ratMatrixToComplex α₁ ∧
    ∀ i j, g i j ∈ L ∧ ∃ k : ℕ, IsIntegral ℤ (r ^ k * d * g i j) ∧ IsIntegral ℤ (r ^ k * d * g⁻¹ i j)
def ResiduePowerLifting : Prop := ∀ D c 𝔱 U D₁ baseIndex10 φ z r M, holdsAfterForwardStep (D := D) c 𝔱 U D₁ baseIndex10 φ z → r.Prime → r ≠ 3 → 0 < M → ∃ S : Set (SquareMatrix D₁.n ℚ), S.Finite ∧
  ∀ α₁, PrimePowerDegreeLevelOne D₁ r 3 α₁ → ∃ t ∈ S, PrimePowerDegreeLevelOne D₁ r 3 t ∧ ∃ α, PreservesSubspaceFixingCenter r M U α ∧ α * φ.map (Int.cast : ℤ → ℚ) * t = φ.map (Int.cast : ℤ → ℚ) * α₁

def BasepointFrobInertiaSpec : Prop := ∀ D (C : D.ThetaFamilyData) 𝔱, One D 𝔱 → FrobAndInertiaTorsionSpec C D.y₀ 𝔱
def BasepointFrobInertiaAssembly : Prop := LinearGroup.FrobeniusNorm → LinearGroup.CorrespondenceCommutesWithCentralizer → ExistsJointDomainModels → isBoundedMeasurable2.KummerInertiaRootGeneration → GoodReductionBound2 → GoodPointStatement → ExistsBoundedBaseRep → DiagonalAbsoluteValueEstimates → frobenius_lift_of_scaled_point → hasFamilySizeWithAdvice → factorial_power_intertwined_mod_subgroup → ConditionalRationalTorsionBound → UnramifiedAndSplitPrimeBound → SpecialPointGaloisTriviality → BoundedWeightEigenbasis → DiagonalTorsionMultiplicative →
  CongruenceSubgroupLevelData → GaloisActionLevelCongruence → CentralizerSimilitudeCongr → BasepointFrobInertiaSpec
def BasepointSplitReductionSpec : Prop := ∀ D (C : D.ThetaFamilyData) 𝔱, One D 𝔱 → FunctionalTranscendence fun _ v => polynomialGrowthLiftSubring v C D.y₀
def BasepointSplitReductionAssembly : Prop := F.CanonicalHeights2 → LinearGroup.FrobeniusNorm → GaloisTransportOfHomomorphisms → StabilizerFixesCentralizerModLevel → ExistsJointDomainModels → isBoundedMeasurable2.LevelTransport → GoodReductionBound2 → GoodPointStatement → ExistsBoundedBaseRep → torus_fixed_point_tangent_eigenvalues → DiagonalAbsoluteValueEstimates → expansion_coeff_algebraic_and_equivariant → integral_expansion_and_rigid_ring_maps → frobenius_lift_of_scaled_point → hasFamilySizeWithAdvice → SimultaneousDiagonalization → div_prime_integral_of_galois_fixed →
  SymplecticValuationCriterion → ConditionalRationalTorsionBound → FrobLiftConjugatesGenerators → UnramifiedAndSplitPrimeBound → SpecialPointGaloisTriviality → BoundedWeightEigenbasis → DiagonalTorsionMultiplicative → CongruenceSubgroupLevelData → TorusSimilitudePadicApprox → BasepointFrobInertiaSpec → BasepointSplitReductionSpec
def GeneralFrobAndReductionSpec : Prop := ∀ D (C : D.ThetaFamilyData) c 𝔱, Nonempty Scheme2 → IsAdaptedSelfCentralizingSubspace D c 𝔱 → SourceCodeIndex C c 𝔱
def GeneralFrobReductionAssembly : Prop := normProduct.allAuxiliaryInputs → F.SpecialLieStructure → LinearGroup.MinimalLieDomainGaloisTransport → UnramifiedAndSplitPrimeBound → SpecialPointGaloisTriviality → BoundedWeightEigenbasis → DiagonalTorsionMultiplicative → ExistsBoundedSubdomainData → BasepointFrobInertiaSpec → BasepointSplitReductionSpec → GeneralFrobAndReductionSpec

def ExistsExtensionHolomorphicIntegral : Prop := ForAllEmbeddedDomainCoordinates fun D _ _ _ o m => ∃ (T' : AuxiliaryBounds) (m' : T'.termModel) (e : Ext m m'), T'.IsCanonicalAction ∧ ∀ (j : ℕ) (F : T'.X → ℂ), harm j F →
  ((∃ f, ∀ y, T'.ev y f = F y) ↔ D.IsHolomorphicAtIdentity (fun y => F (e.x.symm (o.sec y))) ∧ ∃ P : Polynomial T'.R, P.Monic ∧
    ∀ y, P.eval₂ (T'.ev y : T'.R →+* ℂ) (F y) = 0)
def AffineSubdomainModelPullback : Prop := ForAllEmbeddedDomainCoordinates fun D _ _ T o _ => ForAllEmbeddedDomainCoordinates fun D₁ _ _ _ o₁ m₁ => ∀ α z, Top.HasCompatibleGaloisLift D₁ D α z → ∃ (T' : AuxiliaryBounds) (m' : T'.termModel) (e : Ext m₁ m')
  (L : RationalPeriodMap T T'), T'.IsCanonicalAction ∧ (∀ y, o.pr (L.l y) = realMatrix α *ᵥ o₁.pr (e.x y) + z) ∧ ∀ j f, T'.extendedDegree j f → D₁.IsHolomorphicAtIdentity fun y => T'.ev (e.x.symm (o₁.sec y)) f
def TangentExpressionsSpanAll : Prop := ForAllEmbeddedDomainCoordinates fun D _ _ T o m => ∀ c 𝔱, IsAdaptedSelfCentralizingSubspace D c 𝔱 → ∀ a ∈ m.χ, ∀ I, T.ev (o.sec c) (logHeight2 m a I) ≠ 0 →
  Submodule.span ℂ (⋃ U, ⋃ _ : isAdaptedTripleBlock c 𝔱 U, LatticeExpression c o m I U) = ⊤
def CoprimeSimilitudeZpowersSpec : Prop := ForAllEmbeddedDomainCoordinates fun D C M _ o m => HasBoundedProjectiveCoords fun p v => (∀ d α y, IsBoundedIsogeny D D d α → inSomeLocalChart v C y → inSomeLocalChart v C (translateWitt α y)) → ∀ d : ℕ, d.Coprime p →
  (d ∈ coprimeLevelSet D.n p ∨ ∀ (N : ℕ) A, N.Coprime p → Enumerates2 v o (M * N) 0 A → m.EtaleIdentityChart v.V A) → ∀ η, IsBoundedIsogeny D D d (o.mat η) → PrimeFieldClosure2 m v.V (.zpowers η)
def SubspaceVanishingFactorSpec (M r : ℕ) (U : RationalSubspace D.n) : Prop := ∀ x, o.pr x = c → m.CoordinatesIn AlgNumbers x → ∀ I, ∃ W : Set (Fin (T.n + 1) → ℂ), W.Finite ∧
  (∀ ξ ∈ W, ∀ b, ξ b ∈ AlgNumbers) ∧ LatticeExpression c o m I U ⊆ Submodule.span ℂ W ∧ FunctionalTranscendence fun _ v => (∀ y ∈ D.subspaceSlice U c, inSomeLocalChart v C y) ∧
    ∀ Δ j j', IsMatrixPreimageSubgroup o (PreservesSubspaceFixingCenter r M U) Δ → ∀ f ∈ m.B v.V ⊥, ∀ f' ∈ m.B v.V ⊥, T.extendedDegree j f → T.extendedDegree j' f' →
      (∀ y I τ, IsGoodPoint4 m v.V y I τ → rescaleRange v.V (τ f) ∧ rescaleRange v.V (τ f')) → VanishesAtPoint v.V Δ x (f * f') → ∃ g ∈ ({f, f'} : Set T.R),
        (∀ y, m.CoordinateFamily v.V y → o.pr y ∈ D.subspaceSlice U c → v.V.valuation (T.ev y g) < 1) ∧
          ∀ τ, IsGoodPoint4 m v.V x I τ → ∀ ξ ∈ W, v.V.valuation (∑ b, coeff (.single b 1) (τ g) * ξ b) < 1
def ForAllPeriodSetups (P : ∀ (D : Datum2) (_ : D.ThetaFamilyData) (_ : Vec2 D.n ℝ) (_ : RationalSubspace D.n) (_ : ℕ) (T : AuxiliaryBounds), TorsionExponents T D → T.termModel → Prop) : Prop :=
  ∀ S : Scheme2, normProduct.GoodReductionAndHeckeBounds S → ∀ D c 𝔱 M T o m, IsAdaptedSelfCentralizingSubspace D c 𝔱 → 0 < M → 3 ∣ M → Is o 1 (S.C D) M m → P D (S.C D) c 𝔱 M T o m
def AllSubspacesVanishingSpec : Prop := ForAllPeriodSetups fun _ C c 𝔱 M _ o m => FunctionalTranscendence fun r _ => ∀ U, isAdaptedTripleBlock c 𝔱 U → SubspaceVanishingFactorSpec C c o m M r U
def SubspaceVanishingAssembly : Prop := ExistsJointDomainModels → isBoundedMeasurable2.FullModelReductionAbove → isBoundedMeasurable2.ModelTransitionBounds → GoodReductionBound2 → UniformConstantsImplication → DensePeriodSubspaceIsTop → GoodPointStatement → ExistsBoundedBaseRep → LimitStructureStatement → expansion_coeff_algebraic_and_equivariant → exists_adapted_valuation_of_chart → nilpotent_family_prime_criterion → BoundedSymplecticDiagonalization → extension_transfers_reduction_props → DynamicalSetting2 → ModelChartReductionBridge → BoundedWeightEigenbasis → CongruenceSubgroupLevelData → ExistsBoundedSubdomainData →
  ResiduePowerLifting → AffineSubdomainModelPullback → CoprimeSimilitudeZpowersSpec → AllSubspacesVanishingSpec
def GeneralPrimePowerOrbit : Prop := ForAllPeriodSetups fun _ _ c _ M _ o m => FunctionalTranscendence fun r _ => PrimePowerOrbitLocalSpec c o m M r
def PrimePowerOrbitAssembly : Prop := isBoundedMeasurable2.ModelTransitionBounds → GoodReductionBound2 → DensePeriodSubspaceIsTop → GoodPointStatement → lower_of_linear_coeff_vanishing → ModelChartReductionBridge → BoundedWeightEigenbasis → CongruenceSubgroupLevelData → TangentExpressionsSpanAll → CoprimeSimilitudeZpowersSpec → AllSubspacesVanishingSpec → GeneralPrimePowerOrbit
def LevelSubgroupEtaleReduction : Prop := ForAllPeriodSetups fun _ _ _ _ M _ o m => FunctionalTranscendence fun p v => ∀ (N : ℕ) j A, N.Coprime p → Enumerates2 v o (M * N) j A → m.EtaleIdentityChart v.V A
def LevelSubgroupEtaleAssembly : Prop := isBoundedMeasurable2.ModelTransitionBounds → GoodPointStatement → hasFamilySizeWithAdvice → ConditionalRationalTorsionBound → LocalFrobLiftFromOrbit → ModelChartReductionBridge → UnramifiedAndSplitPrimeBound → BoundedWeightEigenbasis → DiagonalTorsionMultiplicative → CongruenceSubgroupLevelData → GeneralFrobAndReductionSpec → GeneralPrimePowerOrbit → LevelSubgroupEtaleReduction

def ForAllSpecialTorusSetups (P : ∀ (D : Datum2), D.ThetaFamilyData → Vec2 D.n ℝ → RationalSubspace D.n → Prop) : Prop := ∀ S : Scheme2, normProduct.GoodReductionAndHeckeBounds S → ∀ D c 𝔱, IsAdaptedSelfCentralizingSubspace D c 𝔱 → P D (S.C D) c 𝔱
def DerivationKernelCondition : Prop := ForAllSpecialTorusSetups fun D C c 𝔱 => ∀ m, 0 < m → FunctionalTranscendence fun r _ => FunctionalTranscendence fun p v => (ResidueProductClosure v C r (3 * m) c ⊤ ∧ ∀ U, isAdaptedTripleBlock c 𝔱 U →
  ResidueProductClosure v C r (3 * m) c U ∧ ∀ y ∈ D.subspaceSlice U c, inSomeLocalChart v C y) ∧ ∀ M : ℕ, M.Coprime p → ∀ U, U = ⊤ ∨ isAdaptedTripleBlock c 𝔱 U → commonUnitTranslate v C r (3 * m) (3 * M) c U
def DerivationKernelReduction : Prop := ExistsJointDomainModels → isBoundedMeasurable2.ModelTransitionBounds → integral_expansion_and_rigid_ring_maps → integral_closure_graded_description → nilpotent_family_prime_criterion → ModelChartReductionBridge → BoundedWeightEigenbasis → CongruenceSubgroupLevelData → CoprimeSimilitudeZpowersSpec → AllSubspacesVanishingSpec → GeneralPrimePowerOrbit → LevelSubgroupEtaleReduction → DerivationKernelCondition
def SplitPrimeAllLevelHeckeSpec : Prop := ForAllSpecialTorusSetups fun D C _ _ => (HasBoundedProjectiveCoords fun p v => ∀ M ∈ coprimeLevelSet D.n p, IsFixedByInertia v C M 0) ∧ FunctionalTranscendence fun p v => ∀ M j : ℕ, M.Coprime p →
  ShiftChainCondition v C (3 * M) j ∧ IsFixedByInertia v C M j ∧ ∀ d : ℕ, d.Coprime p → SubFamilyIsogenyCompatible v C C (3 * M) j d
def SplitPrimeHeckeAssembly : Prop := LinearGroup.FrobeniusNorm → LinearGroup.CorrespondenceCommutesWithCentralizer → ExistsJointDomainModels → isBoundedMeasurable2.KummerInertiaRootGeneration → isBoundedMeasurable2.ModelTransitionBounds → GoodReductionBound2 → GoodPointStatement → integral_closure_graded_description → exists_adapted_valuation_of_chart → exists_translate_compatible_reduction → FrobeniusLiftingProperty → ModelChartReductionBridge → UnramifiedAndSplitPrimeBound → SpecialPointGaloisTriviality → BoundedWeightEigenbasis → CongruenceSubgroupLevelData → GaloisActionLevelCongruence → GeneralFrobAndReductionSpec →
  CoprimeSimilitudeZpowersSpec → LevelSubgroupEtaleReduction → SplitPrimeAllLevelHeckeSpec
def LocalLiftToCongruenceFrame : Prop := ForAllPeriodSetups fun _ C c 𝔱 M T o m => M = 3 → FunctionalTranscendence fun p v => ∀ s δ Φ x I τ w y, IsPrimrecBoundedIndex v c 𝔱 (o.mat δ) → o.pr x = c →
  T.ev x (m.z (I 0)) = 1 → hBound6 m v.V p s δ Φ x I τ → LaurentPoly m v.V τ w → m.CoordinateFamily v.V y → (∀ γ ∈ m.Γ, On2 m v.V w (m.Γ ⊓ powAct δ m.Γ) (γ • y) →
    m.CoordinateFamily v.V (s • δ • γ • y) ∧ EtaleCoordinates3 m v.V Φ (m.Γ ⊓ powAct δ m.Γ) (γ • y)) → ∃ γ ∈ m.Γ, On2 m v.V w (m.Γ ⊓ powAct δ m.Γ) (γ • y) ∧
      normProduct.Frame2 v C (o.mat (δ * γ)) (o.pr y)
def LocalLiftFrameAssembly : Prop := LinearGroup.FrobeniusNorm → LinearGroup.CorrespondenceCommutesWithCentralizer → GoodReductionBound2 → DensePeriodSubspaceIsTop → GoodPointStatement → integral_closure_graded_description → exists_translate_compatible_reduction → FrobeniusLiftingProperty → ModelChartReductionBridge → UnramifiedAndSplitPrimeBound → SpecialPointGaloisTriviality → BoundedWeightEigenbasis → CongruenceSubgroupLevelData → GaloisActionLevelCongruence → GeneralFrobAndReductionSpec → LevelSubgroupEtaleReduction → LocalLiftToCongruenceFrame
def BoundedDiagonalTorsion : Prop := ForAllSpecialTorusSetups fun D C c 𝔱 => ∀ m, 0 < m → (HasBoundedProjectiveCoords fun p v => ∀ M ∈ coprimeLevelSet D.n p, IsFixedByInertia v C M 0) ∧
  FunctionalTranscendence fun r _ => FunctionalTranscendence fun _ v => ∃ δ, ReductionSplitData v C r (3 * m) c 𝔱 δ
def DiagonalTorsionFromInverse : Prop := LinearGroup.FrobeniusNorm → ExistsJointDomainModels → isBoundedMeasurable2.ModelTransitionBounds → GoodReductionBound2 → DensePeriodSubspaceIsTop → GoodPointStatement → exists_adapted_valuation_of_chart → ConditionalRationalTorsionBound → LocalFrobLiftFromOrbit → ModelChartReductionBridge → UnramifiedAndSplitPrimeBound → SpecialPointGaloisTriviality → BoundedWeightEigenbasis → DiagonalTorsionMultiplicative → GeneralFrobAndReductionSpec → GeneralPrimePowerOrbit → DerivationKernelCondition → SplitPrimeAllLevelHeckeSpec → LocalLiftToCongruenceFrame → BoundedDiagonalTorsion
def FinalSchemeStatementAssembly : Prop := normProduct.allAuxiliaryInputs → F.SpecialLieStructure → LinearGroup.MinimalLieDomainGaloisTransport → ExistsJointDomainModels → isBoundedMeasurable2.FullModelReductionAbove → BoundedSymplecticDiagonalization → InertiaAutoFixesIntegral → extension_transfers_reduction_props → ModelChartReductionBridge → AffineSubdomainModelPullback → SplitPrimeAllLevelHeckeSpec → ∀ S, normProduct.GoodReductionAndHeckeBounds S → normProduct.FrobeniusLiftStatement2 S

end PureShimura2.Lattice3
