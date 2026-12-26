/- Reading edition
Defines bounded algebraic subfields, model evaluation, bounded integrality, and the core
family of effective arithmetic, model-theoretic, Galois, and good-reduction contract
statements parameterized by a growth function.
-/

import P.SpecialPoints.Z.ZilberPinkCoreStatementPredicates
import P.SpecialPoints.Q.QuantitativeAlgebraAndDefinabilityStatements
import P.PureShimura.G.GradedFamilyFrobeniusStatements
import P.PureShimura.S.SubgroupFrameworkAndOrbitStatements

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.M
open PureShimura2 PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.ModPFrobenius PureShimura2.Lattice3 Matrix MvPolynomial
open normProduct (Place2 IsBoundedIsogeny DiagonalTorsion queryKey translateWitt coprimeLevelSet inSomeLocalChart IsFixedByInertia ShiftChainCondition SubFamilyIsogenyCompatible ReductionSplitData)

def boundedAlgField (b : ℕ) : TriBits := .adjoin ℚ {z | flagWeightsSatisfy b z}
def setB (b : ℕ) (P : ∀ p, Place2 p → Prop) : Prop := Ab b fun p V => ∀ h, P p ⟨V, h⟩
def ExpansionTermIndex (b : ℕ) (P : ∀ p, Place2 p → Prop) : Prop := setB b fun p v => IteratedContraction (boundedAlgField b) v.V p → P p v
section
variable {T : AuxiliaryBounds} (m : T.termModel) (R : ℕ)
def hCrossIntegral (x : T.X) : m.κ → ℂ := fun i => T.ev x (m.z i)
def SubFamily (f : T.R) : Prop := ∃ P : MvPolynomial m.κ AlgNumbers, productCoeff R P ∧ f = aeval m.z P
def IsBoundedIntegral (f : T.R) : Prop := ∃ Q : Polynomial T.R, Q.Monic ∧ Q.natDegree ≤ R ∧ (∀ i, SubFamily m R (Q.coeff i)) ∧ Q.eval f = 0
def FrobeniusNorm : Prop := ScaleAtLeast65536 R ∧ Fintype.card m.κ ≤ R ∧ m.e ≤ R ∧ T.n ≤ R ∧ T.k ≤ R ∧ coeffBound2 R (· ∈ Set.range (hCrossIntegral m))
def HasBoundedModelData : Prop := FrobeniusNorm m R ∧ ∀ I, SubFamily m R (m.J I)
def HasBoundedAlgCoords (x : T.X) : Prop := hasBoundedCoords ℂ R (hCrossIntegral m x)
def generators6 (m' : T.termModel) (g : T.G) : Prop := ∀ j, IsBoundedIntegral m R (T.ρ g⁻¹ (m'.z j))
def GeneralPosition2 (ξ : T.X) : Prop := Function.Injective (T.ev ξ)
def BoxOutputIndex {T₀ : AuxiliaryBounds} (m₀ : T₀.termModel) (L : RationalPeriodMap T₀ T) : Prop := L.N ≤ R ∧ ∀ a i, IsBoundedIntegral m R (L.lam a (m₀.z i))
end
variable (F : ℕ → ℕ) (S : Scheme2)
def ForAllBoundedModels (P : ∀ T : AuxiliaryBounds, T.termModel → ℕ → Prop) : Prop := ∀ T m R, FrobeniusNorm m R → P T m R
def ForAllBoundedModelData (P : ∀ T : AuxiliaryBounds, T.termModel → ℕ → Prop) : Prop := ∀ T m R, HasBoundedModelData m R → P T m R

def AlgRelTransitivity : Prop := K.On2 ℂ fun α β _ _ R => ∀ (a : α) (b : β) (c : ℂ), firstRadius ℂ R a b → firstRadius ℂ R (a, b) c → firstRadius ℂ (F R) a c
def IntegralLinearSolvability : Prop := ∀ (σ μ ν : Type) [Fintype σ] [Fintype ν] R (A : Matrix μ ν (MvPolynomial σ AlgNumbers)), ScaleAtLeast65536 R → Fintype.card σ ≤ R →
  Fintype.card ν ≤ R → (∀ i j, productCoeff R (A i j)) → Ab (F R) fun _ V => ∀ L, boundedAlgField R ≤ L → ∀ x, (∀ i a, ((A *ᵥ x) i).coeff a ∈ V.comap (algebraMap AlgNumbers ℂ) ∧
    (((A *ᵥ x) i).coeff a).1 ∈ L) → ∃ y, A *ᵥ y = A *ᵥ x ∧ ∀ j a, ((y j).coeff a).1 ∈ V ∧ ((y j).coeff a).1 ∈ L
def PrimeAvoidanceFiniteness : Prop := ForAllBoundedModels fun T m R => (RingHom.ker (aeval m.z : MvPolynomial m.κ AlgNumbers →ₐ[AlgNumbers] T.R) = .span {P | productCoeff (F R) P ∧ aeval m.z P = 0}) ∧
  (∃ ξ : T.X, GeneralPosition2 ξ) ∧ (∃ x, HasBoundedAlgCoords m (F R) x) ∧ ∃ (π : Matrix (Fin (T.n + 1)) m.κ ℤ) (s : m.κ → ℤ), (∀ i, |s i| ≤ F R ∧ ∀ b, |π b i| ≤ F R) ∧
    let x := π.map (Int.cast : ℤ → T.R) *ᵥ m.z
    AlgebraicIndependent AlgNumbers x ∧ ∀ i, IsIntegral (Algebra.adjoin AlgNumbers (Set.range x)) (m.z i) ∧ ∃ D ∈ Algebra.adjoin AlgNumbers (Set.range x), D ≠ 0 ∧
      D * m.z i ∈ Algebra.adjoin AlgNumbers (insert (∑ i, s i • m.z i) (Set.range x))
def BoundedIntegralProps : Prop := ForAllBoundedModels fun T m R => ∀ f, (∀ ξ, GeneralPosition2 ξ → firstRadius ℂ R (hCrossIntegral m ξ) (T.ev ξ f) → IsBoundedIntegral m (F R) f) ∧ (IsBoundedIntegral m R f →
  (∀ x, firstRadius ℂ (F R) (hCrossIntegral m x) (T.ev x f)) ∧ (Ab R fun _ V => f ∈ m.B V ⊥) ∧ (∀ j ≤ R, T.extendedDegree j f → f ∈ T.fixedPoints m.Γ → SubFamily m (F R) f) ∧
    ∃ A, Lattice3.logT m A ∧ f ∈ T.fixedPoints A ∧ A.relIndex m.Γ ∣ R.factorial)
def IntegralEvaluationRangeCoefficientBound : Prop := ForAllBoundedModels fun T m R => ∀ (ι : Type) [Fintype ι] (u : ι → T.R), Fintype.card ι ≤ R → (∀ i, IsBoundedIntegral m R (u i)) →
  coeffBound2 (F R) (· ∈ Set.range fun x => (hCrossIntegral m x, fun i => T.ev x (u i)))
def InFundamentalDomain {T : AuxiliaryBounds} (m : T.termModel) {ι : Type} (a : ι → T.R) (f : T.R) : Prop :=
  ∃ q ∈ Algebra.adjoin AlgNumbers (Set.range m.z ∪ Set.range a), q ≠ 0 ∧ q * f ∈ Algebra.adjoin AlgNumbers (Set.range m.z ∪ Set.range a)
def ForAllBoundedTuples (P : ∀ (T : AuxiliaryBounds) (_ : T.termModel) (_ : ℕ) (ι : Type) [Fintype ι], (ι → T.R) → Prop) : Prop := ForAllBoundedModels fun T m R =>
  ∀ (ι : Type) [Fintype ι] (a : ι → T.R), Fintype.card ι ≤ R → (∀ i, IsBoundedIntegral m R (a i) ∧ ∃ j ≤ R, T.extendedDegree j (a i)) → P T m R ι a
def BoundedFracSpanGenerators : Prop := ForAllBoundedTuples fun T m R _ _ a => ∃ s : Finset T.R, s.card ≤ F R ∧ (∀ u ∈ s, InFundamentalDomain m a u ∧ IsBoundedIntegral m (F R) u ∧ ∃ j ≤ F R, T.extendedDegree j u) ∧
  ∀ f, InFundamentalDomain m a f → f ∈ Submodule.span (m.A ⊤ ⊤) (s : Set T.R)
def ProportionalTupleRescaling : Prop := ForAllBoundedTuples fun T m R ι _ a => ∀ (u : ι → T.R), ∀ j ≤ R, a ≠ 0 → (∀ i, T.extendedDegree j (u i) ∧ InFundamentalDomain m a (u i) ∧ ∀ l, u i * a l = u l * a i) →
  (∀ x, ∃ i, T.ev x (u i) ≠ 0) → ∃ c : AlgNumbers, c ≠ 0 ∧ ∀ i, IsBoundedIntegral m (F R) (c • u i)
def existsWeightZeroQuotient : Prop := ForAllBoundedModels fun T m R => ∀ ξ (e : T.Ω →+* ℂ) (t t' : Fin T.n → T.F), GeneralPosition2 ξ → (∀ f, e (T.ι f) = T.ev ξ f) →
  firstRadius ℂ R (hCrossIntegral m ξ) (fun b => (e (T.φ (t b)), e (T.φ (t' b)))) → firstRadius ℂ (F R) (hCrossIntegral m ξ) (e (T.detPowerForm t' / T.detPowerForm t))

def ReductionDenominatorBound : Prop := ForAllBoundedModelData fun T m R => ∃ π s d D, d ≤ F R ∧ T.extendedDegree d D ∧ ∀ b, F R ≤ b → m.IsLinearlyDisjoint (boundedAlgField b) ∧ Ab (F b) fun p V => m.Good V (boundedAlgField b) π s p ∧
  ∀ (κ : Type) [Field κ] (r : m.A V ⊤ →+* κ), ModPFrobenius.LevelFunction r → ∃ D' : m.A V ⊤, D'.1 = D ∧ r D' ≠ 0 ∧
    ∀ j b, iteratedPderiv4 r j b → r.IsIntegralElem b → ∃ a : m.A V ⊤, T.extendedDegree (d + j) a.1 ∧ r D' * b = r a
def ModelTransitionBounds : Prop := ForAllBoundedModels fun T m R => (∀ m' g, FrobeniusNorm m' R → generators6 m R m' g → generators6 m' (F R) m g⁻¹ ∧ (∀ f, IsBoundedIntegral m' R f → IsBoundedIntegral m (F R) (T.ρ g⁻¹ f)) ∧
  (∀ x, HasBoundedAlgCoords m R x → HasBoundedAlgCoords m' (F R) (g • x)) ∧ Ab (F R) fun _ V => m.EquivariantBasisChanges V m' g) ∧ (∀ x, HasBoundedAlgCoords m R x → Ab R fun _ V => m.CoordinateFamily V x) ∧
    (m.MonomialRadical ⊤ → Ab (F R) fun _ V => m.MonomialRadical V)
def BoundedPolynomialForIntegrality : Prop := ForAllBoundedModels fun T m R => ∀ (ι : Type) [Fintype ι] (f : T.R) (u : ι → T.R), Fintype.card ι ≤ R → IsBoundedIntegral m R f → (∀ i, IsBoundedIntegral m R (u i)) →
  ∀ P : ℕ → ValuationSubring ℂ → Prop, (P = fun _ V => ∀ x, ∃ i, V.valuation (T.ev x f) ≤ V.valuation (T.ev x (u i))) → ForAlmostAllPrimes P → Ab (F R) P
def VanishingSetReductionBound : Prop := ForAllBoundedModels fun T m R => ∀ d ≤ R, ∀ X : Set T.X, (∀ x ∈ X, HasBoundedAlgCoords m R x) →
  (∀ f ∈ T.fixedPoints m.Γ, T.extendedDegree d f → (∀ x ∈ X, T.ev x f = 0) → f = 0) → Ab (F R) fun _ V => detectsGradedKernel m V d X
def InertiaAutoFixesIntegral : Prop := ForAllBoundedModels fun T m R => Ab (F R) fun _ V => ∀ x (k : TriBits) (σ : ℂ ≃+* ℂ), m.CoordinateFamily V x → m.CoordinatesIn k x →
  (∀ a ∈ V, IsAlgebraic k a → V.valuation (σ a - a) < 1) → (∀ a ∈ boundedAlgField (F R), σ a = a) → σ ∘ hCrossIntegral m x = hCrossIntegral m x →
    ∀ f, IsBoundedIntegral m R f → σ (T.ev x f) = T.ev x f
def BoundedSymplecticDiagonalization : Prop := ForAllBoundedModels fun T₁ m₁ R => ∀ (T : AuxiliaryBounds) (m : T.termModel) (L : RationalPeriodMap T T₁), FrobeniusNorm m R → BoxOutputIndex m₁ R m L → Ab (F R) fun _ V =>
  (∀ a, ∀ f ∈ m.B V ⊥, L.lam a f ∈ m₁.B V ⊥) ∧ ∀ y, m₁.CoordinateFamily V y → ∃ a, ∃ t : ℂˣ, t.1 = L.s a y ∧ m.CoordinateFamily V (t • L.l y)
def EffectiveOrbitVanishing : Prop := ForAllBoundedModels fun T m R => ∀ (E : Set T.G) x, (∀ g ∈ E, g⁻¹ ∈ E) → m.Γ ≤ .closure (E ∩ m.Γ) →
  (∀ w : List T.G, (∀ g ∈ w, g ∈ E) → generators6 m (F (R + w.length)) m w.prod) →
  (∀ j, ∀ f ∈ T.fixedPoints m.Γ, T.extendedDegree j f → (∀ g ∈ Subgroup.closure E, T.ev (g • x) f = 0) → f = 0) → ∀ j ≤ R, ∀ f ∈ T.fixedPoints m.Γ, T.extendedDegree j f →
    (∀ w : List T.G, w.length ≤ integerLogHeight (hxPolar F) R → (∀ g ∈ w, g ∈ E) → T.ev (w.prod • x) f = 0) → f = 0

structure Support2 (R : ℕ) {T : AuxiliaryBounds} {D D' : Datum2} (o : TorsionExponents T D) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (C : D'.ThetaFamilyData) (M : ℕ) (m : T.termModel) : Prop where
  sz : isBoundedDatum D R ∧ isBoundedDatum D' R ∧ logT M R ∧ HasBoundedModelData m R ∧ ∃ d, IsBoundedIsogeny D D' d α
  is : Is o α C M m
  positivePowerValues_transport : ∀ σ y y' u, (∀ a ∈ boundedAlgField R, σ a = a) → C.GaloisCompatibleData σ y y' u → sameValueAt M (u M) 1 → ∃ Φ, T.IsFrobeniusMatrix σ Φ ∧ (∀ i, Φ (m.z i) = m.z i) ∧
    ∀ N (A : Subgroup T.G), 0 < N → (∀ g, ∀ γ ∈ D'.level2 N, α * o.mat g = queryKey γ.1 * α → g ∈ A) → ∀ x x' v,
      C.GaloisCompatibleData σ (translateWitt α (o.pr x)) (translateWitt α (o.pr x')) v → sameValueAt (M * N) (v (M * N)) (u (M * N)) → ∃ s : ℂˣ, T.SingleStepContraction σ Φ A x (s • x')
def ExistsJointDomainModels : Prop := ∀ (D : Datum2) R (l : ℕ) (D' : Fin l → Datum2) (α : ∀ i, Matrix (Fin (D' i).n) (Fin D.n) ℚ) (M : Fin l → ℕ), 0 < l → l ≤ R → isBoundedDatum D R →
  (∀ i, (∃ d, IsBoundedIsogeny D (D' i) d (α i)) ∧ isBoundedDatum (D' i) R ∧ logT (M i) R) →
    ∃ (T : AuxiliaryBounds) (o : TorsionExponents T D), ∀ i, ∃ m, Support2 (F R) o (α i) (S.C (D' i)) (M i) m
def DomainModelTransitionAndLift : Prop := ∀ R T D D' (o : TorsionExponents T D) α M m, Support2 R o α (S.C D') M m → (∀ D'' β M' m' g (η : Matrix (Fin (Datum2.n D'')) (Fin (Datum2.n D')) ℚ), Support2 R o β (S.C D'') M' m' → ReducedFourVertexData R η →
  η * α = β * o.mat g → generators6 m (F R) m' g) ∧ ∀ y, D'.IsSpecialPoint y → hasBoundedCoords ℝ R y → ∃ x, translateWitt α (o.pr x) = y ∧ HasBoundedAlgCoords m (F R) x
def ForAllEmbeddedDomainCoordinates (P : ∀ (D : Datum2) (_ : ℕ) (T : AuxiliaryBounds), TorsionExponents T D → T.termModel → ℕ → Prop) : Prop := ∀ D M T o m R, Support2 R o 1 (S.C D) M m → P D M T o m R
def upperThreshold {D : Datum2} {𝔱 : RationalSubspace D.n} (ρ : ModPFrobenius.firstRadius D 𝔱) (R : ℕ) : Prop := One D 𝔱 ∧ LinearGroup.SpannedByBounded 𝔱 R ∧ (∀ i, hasBoundedCoords ℂ R (ρ.e i)) ∧ ReducedFourVertexData R (queryKey ρ.ω)
def AdmissibleData3 (D : Datum2) (c : Vec2 D.n ℝ) (𝔱 : RationalSubspace D.n) (R : ℕ) : Prop := isBoundedDatum D R ∧ normProduct.IsAdaptedSelfCentralizingSubspace D c 𝔱 ∧ hasBoundedCoords ℝ R c ∧ LinearGroup.SpannedByBounded 𝔱 R
def AffineSubdomainModelPullback : Prop := ForAllEmbeddedDomainCoordinates S fun D _ T o m R => ∀ D₁ M₁ T₁ (o₁ : TorsionExponents T₁ D₁) m₁ α (z : Vec2 D.n ℝ), Support2 R o₁ 1 (S.C D₁) M₁ m₁ → ReducedFourVertexData R α → hasBoundedCoords ℝ R z →
  Top.HasCompatibleGaloisLift D₁ D α z → SymplecticGrowth D₁ D α z → ∃ (T' : AuxiliaryBounds) (m' : T'.termModel) (e : Ext m₁ m') (L : RationalPeriodMap T T'), T'.IsCanonicalAction ∧ HasBoundedModelData m' R ∧ BoxOutputIndex m' (F R) m L ∧
    (∀ y, o.pr (L.l y) = realMatrix α *ᵥ o₁.pr (e.x y) + z) ∧ ∀ j f, T'.extendedDegree j f → D₁.IsHolomorphicAtIdentity fun y => T'.ev (e.x.symm (o₁.sec y)) f
def HolomorphicOrbitIdentity : Prop := ∀ D 𝔱 (ρ : ModPFrobenius.firstRadius D 𝔱) M r (w : Place2 r) (δ : Fin ρ.r → SquareMatrix D.n ℚ) f, One D 𝔱 → 0 < M → 3 ∣ M → r.Prime →
  (∀ σ, DiagonalTorsion w 𝔱 M (ρ.e (σ, 1)) (δ σ)) → D.IsHolomorphicAtIdentity f →
  (∀ t ∈ Submonoid.closure (Set.range δ), ∀ γ ∈ D.level2 M, f (translateWitt t (act2 γ D.y₀)) = 0) → ∀ y ∈ D.X, f y = 0
def CentralizerOrbitVanishing : Prop := ForAllEmbeddedDomainCoordinates S fun D _ T o m R => ∀ 𝔱 (ρ : ModPFrobenius.firstRadius D 𝔱), upperThreshold ρ R → ∃ x, o.pr x = D.y₀ ∧ HasBoundedAlgCoords m (F R) x ∧ ∀ d ≤ R, ∀ f ∈ T.fixedPoints m.Γ,
  T.extendedDegree d f → (∀ g, ReducedFourVertexData (F R) (o.mat g) → Commute (o.mat g) (queryKey ρ.ω) → T.ev (g • x) f = 0) → f = 0
def UnitDetCoveringMatrices : Prop := ∀ D c 𝔱 R, AdmissibleData3 D c 𝔱 R → ∃ s : Finset (SquareMatrix D.n ℚ), s.card ≤ F R ∧ (∀ a ∈ s, ReducedFourVertexData (F R) a ∧ ∃ d, IsBoundedIsogeny D D d a) ∧
  setB (F R) fun p v => ∀ (d : ℕ) g, d.Coprime p → IsBoundedIsogeny D D d g → ∃ a ∈ s, v.V.valuation (D.pm c * normProduct.ratMatrixToComplex g⁻¹ * normProduct.ratMatrixToComplex a * D.pm c +
    (1 - D.pm c) * normProduct.ratMatrixToComplex g⁻¹ * normProduct.ratMatrixToComplex a * (1 - D.pm c)).det = 1
def PrimeSimilitudeHeightBound : Prop := ∀ D c 𝔱 R r (w : Place2 r) m h δ, AdmissibleData3 D c 𝔱 R → r.Prime → r ≤ R → IsBoundedIsogeny D D r δ → DiagonalTorsion w 𝔱 m h δ → ReducedFourVertexData (F R) δ
def AdjointBasisCongruenceSpan : Prop := ∀ (D : Datum2) M R, isBoundedDatum D R → logT M R → D.IsMinimalLie ⊤ D.y₀ → ∀ i, ∃ (s : Finset (IntGL D.n)) (c : IntGL D.n → ℚ),
  (∀ γ ∈ s, γ ∈ D.level2 M ∧ flagWeightsSatisfy (F R) (c γ)) ∧ ad D.L ℚ (Pi.single i 1) = ∑ γ ∈ s, c γ • castMap2 γ
open NumberField in
def effectiveRealTailBounds : Prop := ∀ R (L : TriBits) [NumberField L] [IsTotallyComplex L] (m : ℕ), ScaleAtLeast65536 R → L ≤ boundedAlgField R → 0 < m → m ≤ R → ExpansionTermIndex (F R) fun p _ =>
  ∀ w : Ideal (𝓞 L), w.IsMaximal → (p : 𝓞 L) ∈ w → ∃ a, Ideal.span {a} = w ∧ (m : 𝓞 L) ∣ a - 1
def ConditionalRationalTorsionBound : Prop := ∀ D c 𝔱 m R, AdmissibleData3 D c 𝔱 R → 0 < m → m ≤ R → ExpansionTermIndex (F R) fun _ v => ∀ h, GateVarIndex 𝔱 h → ∃ δ, DiagonalTorsion v 𝔱 m h δ
def UnramifiedAndSplitPrimeBound : Prop := ∀ R, ScaleAtLeast65536 R → (setB (F R) fun p v => (∀ a ∈ boundedAlgField R, v.V.valuation a < 1 → a / p ∈ v.V) ∧
  ∀ σ, BoundedGraphInput v.V 1 σ ∨ (IteratedContraction (boundedAlgField R) v.V p ∧ BoundedGraphInput v.V p σ) → ∀ a ∈ boundedAlgField R, σ a = a) ∧ ∃ (r : ℕ) (w : Place2 r), r.Prime ∧ R < r ∧ r ≤ F R ∧ IteratedContraction (boundedAlgField R) w.V r
def SpecialPointGaloisTriviality : Prop := ∀ (D : Datum2) c M R, isBoundedDatum D R → logT M R → D.IsSpecialPoint c → hasBoundedCoords ℝ R c → ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ boundedAlgField (F R), σ a = a) →
  σ ((S.C D).ζ 3) = (S.C D).ζ 3 ∧ (∃ u, (S.C D).GaloisCompatibleData σ c c u) ∧ ∀ u, (S.C D).GaloisCompatibleData σ c c u → sameValueAt M (u M) 1
def Level3SimilitudeReduction : Prop := ∀ (D : Datum2) q R β, isBoundedDatum D R → q ≤ R → IsBoundedIsogeny D D q β → ∃ γ ∈ D.level2 3, ReducedFourVertexData (F R) (queryKey γ.1 * β)

def GoodReductionAndHeckeBounds : Prop := ∀ D D' R, isBoundedDatum D R → isBoundedDatum D' R → setB (F R) fun p v =>
  (∀ M ∈ coprimeLevelSet D.n p, ShiftChainCondition v (S.C D) (3 * M) 0 ∧ ∀ d ∈ coprimeLevelSet D.n p, SubFamilyIsogenyCompatible v (S.C D) (S.C D') (3 * M) 0 d) ∧
  (∀ d α y, IsBoundedIsogeny D D' d α → inSomeLocalChart v (S.C D) y → inSomeLocalChart v (S.C D') (translateWitt α y)) ∧ ∀ y ∈ D.X, D.sd y = 0 → inSomeLocalChart v (S.C D) y
def BoundedDiagonalTorsion : Prop := ∀ D c 𝔱 m R, AdmissibleData3 D c 𝔱 R → 0 < m → m ≤ R → (setB (F R) fun p v => ∀ M ∈ coprimeLevelSet D.n p, IsFixedByInertia v (S.C D) M 0) ∧
  ExpansionTermIndex (F R) fun r _ => ExpansionTermIndex (F (R + r)) fun _ v => ∃ δ, ReductionSplitData v (S.C D) r (3 * m) c 𝔱 δ
open normProduct in
def DefiningMatrixHeightBound (Z : ∀ {D : Datum2} {C : D.ThetaFamilyData} {s : GradedPairingData} {K N}, ℕ → Set (GlobalChartModel C s K N) → Prop) : Prop := ∀ D c 𝔱 m R, AdmissibleData3 D c 𝔱 R → 0 < m → m ≤ R →
  ∃ (s : GradedPairingData) (l : ℕ) (H : PureShimura2.Transfer4.WeightedLieData s.N l) (μ : Fin l → ℤ) (r N₀ : ℕ) (K : TriBits) (𝒢 : Set (GlobalChartModel (S.C D) s K N₀)), normalizationMatrix.IsWeightLabelMatch s H μ ∧ Small2 s.L (F R) ∧
    r.Prime ∧ ¬ r ∣ 3 * m ∧ 0 < N₀ ∧ 3 * m * r ∣ N₀ ∧ N₀ ≤ F R ∧ K ≤ boundedAlgField (F R) ∧ Z (F R) 𝒢 ∧ FiniteIntegralCover (S.C D) s 𝒢 ∧
    ∀ (p : ℕ) [Fact p.Prime], F R < p → ∀ v : Place2 p, (∀ M ∈ coprimeLevelSet D.n p, IsFixedByInertia v (S.C D) M 0) ∧ (IteratedContraction K v.V p →
      ∃ δ, ReductionSplitData v (S.C D) r (3 * m) c 𝔱 δ ∧ (densityProperty v → ∃ 𝒜 Φ, FullFamilyAxioms v (S.C D) s H 𝒜 Φ 𝒢 r (3 * m) c 𝔱 δ))

end PureShimuraBounds2.M
