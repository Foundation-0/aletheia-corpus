/- Reading edition
Defines many large-prime statements about environments, covering universal chart lifts,
Hecke transfers, frame diagonalization, equalizer closure, quasiperiodic lifts, tagged
index characterization, and rigidity of adjusted degree relations.
-/

import P.PureShimura.R.ReductionDataForFrobeniusAdmissibleGauges
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.U.UniformLargePrimeQuantifiers
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer
open Matrix LatticeModel Datum2
open Lie (isAutomorphismMatrix)
open normProduct (GaussianRayAgreement IsBoundedIsogeny translateWitt ratMatrixToComplex Over PreservesIntegralityOnKernel)
variable {D : Datum2} {𝒞 : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime] (e : Environment D 𝒞 p)
variable {e} {L L' : ℕ} (a : LevelStructure2 e L) (N : ℕ) (a' : LevelStructure2 e L) (κ : SquareMatrix D.n (HasBoundedProjectiveCoords p)) (U : LocalChart4 e)
variable {a U} {φ : a.R →+* a.R} {k : ℕ} (I : inductionData a U φ k)
variable (e)
def AdmissibleFamilyCondition : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 2)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun e _ => normProduct.overLiftsPoints e.𝒜
def UniversalChartLiftData : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 7)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {D _ p _} e _ => ForAllCoprimeLevels e fun a => (∀ c, (∀ i, a.d i c = 0) → (∀ x : a.R →+* e.w.V, x c ∈ e.ι.range) ∧
    ∀ (A : Type) [CommRing A] (j : e.W →+* A) (x : a.R →+* A), TorsionApproximation p A → (pIdeal p A).IsPrime → x c ∈ j.range) ∧
  (∃ U x, levelPowerOperator a U x ∧ ∀ (A : Type) [CommRing A] j ξ, IsAdicComplete (pIdeal p A) A → pairConsistencyIndicator e a j ξ → ∃! y : U.S →+* A, y.comp x = ξ ∧ y.comp U.j = j) ∧
  ∀ U x, levelPowerOperator a U x → (∀ (A : Type) [CommRing A] (y : U.S →+* A), IsHausdorff (pIdeal p A) A → (pIdeal p A).IsPrime →
      pairConsistencyIndicator e a (y.comp U.j) (y.comp x)) ∧
    (∀ T, T = ⊤ ∨ normProduct.isAdaptedTripleBlock D.y₀ e.𝔱 T → ∀ z ∈ U.coefficientSpace, ∀ y ∈ D.subspaceSlice T D.y₀, ∀ E f, a.On2 ((e.ι.comp z).comp x) y E → IsUnit (z f) →
      ∃ α E', ∃ z' : U.S →+* e.w.V, normProduct.IsAdmissibleIsogeny D e.r 3 T α ∧ z'.comp U.j = e.ι ∧ a.On2 (z'.comp x) (translateWitt α D.y₀) E' ∧ IsUnit (z' f)) ∧
    ∀ φ k, normProduct.Lift a φ → IsUnit (weightOneMinor e.H e.μ ((e.Φ a φ).map x)) → ∃ (J : LocalChart4 e) (I : inductionData a J φ k), ∃ π, IsUniversalChartMap I π x
def HeckeTransferCompatibility : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 6)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {D _ p _} e _ => ForAllCoprimeLevels e fun a => ForAllCoprimeLevels e fun b => (∀ η g β U x, SubmoduleModel D p β → Over a b η g β → levelPowerOperator a U x →
    isEtaleModP p η ∧ IsCompatibleTransition2 a U b β x (x.comp η) (g.1.map x)) ∧ ∀ β (U V : LocalChart4 e) x x' y E E', ∀ z ∈ U.coefficientSpace, ∀ z' ∈ V.coefficientSpace, SubmoduleModel D p β → levelPowerOperator a U x → levelPowerOperator b V x' →
  a.On2 ((e.ι.comp z).comp x) y E → b.On2 ((e.ι.comp z').comp x') (translateWitt β y) E' → ∀ M₀, Nat.Coprime M₀ p →
    ∃ M, M.Coprime p ∧ M₀ ∣ M ∧ ∃ c ∈ e.𝒜 (3 * M), ∃ η g η' g' E₁, ∃ (T : LocalChart4 e) (π : U.S →+* T.S) (ρ : V.S →+* T.S) (x₁ : c.R →+* T.S), ∃ w ∈ T.coefficientSpace, Over c a η g 1 ∧ Over c b η' g' β ∧ harm U T π ∧
      T.Db ∧ ρ.comp V.j = T.j ∧ isEtaleModP p (MvPolynomial.eval₂Hom T.j (ρ ∘ V.t)) ∧ isEtaleModP p (MvPolynomial.eval₂Hom T.j (x₁ ∘ c.t)) ∧
      RingHom.comp x₁ η = π.comp x ∧ RingHom.comp x₁ η' = ρ.comp x' ∧ w.comp π = z ∧ w.comp ρ = z' ∧ c.On2 ((e.ι.comp w).comp x₁) y E₁
def WitnessAndValuationCriteria : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 1)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {D 𝒞 _ _} e _ => ForAllCoprimeLevels e fun {L} a => ∀ a' ∈ e.𝒜 L, ∀ N κ,
  (∀ ξ baseHom2 Γ, (upperHalf e N a a' κ e.ι ξ baseHom2 Γ → ∃ α y, IsSplitGadget e N a a' κ α y ξ baseHom2 Γ) ∧ ((∀ f, (∀ α y ζ ζ' Γ', PreservesIntegralityOnKernel e.w D α →
    IsSplitGadget e N a a' κ α y ζ ζ' Γ' → val e a a' e.ι ζ ζ' Γ' f = 0) → val e a a' e.ι ξ baseHom2 Γ f = 0) →
      ∃ α y, PreservesIntegralityOnKernel e.w D α ∧ IsSplitGadget e N a a' κ α y ξ baseHom2 Γ)) ∧
  ∀ (K : Type) [Field K] [CharZero K] (j : e.W →+* K) x x' Γ, upperHalf e N a a' κ j x x' Γ → (∀ i, IsAlgebraic x.range (x' (a'.t i))) ∧
    (∀ i i', IsAlgebraic x.range (Γ i i')) ∧ ∀ i f (O : ValuationSubring K), normProduct.ThetaRatioCoordinates a' i f → (∀ r, x r ∈ O) →
      ∃ T ∈ 𝒞.𝒯 3, ∀ l ∈ T, x' (f l) ≠ 0 ∧ ∀ l', x' (f l') / x' (f l) ∈ O
def AnnihilatingPolynomialExists : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 2)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun e _ => ForAllCoprimeLevels e fun {L} a => ∀ a' ∈ e.𝒜 L, ∀ N κ, ∃ P : Polynomial a.R, P ≠ 0 ∧ ∀ α y
  (x : a.R →+* LatticeModel.FormalCoordinateData e.s.m e.W) x' Γ, (∀ i, ∃ c, x (a.t i) = .C c + .X i) → isWeightTriangular e.H e.μ Γ → TriBits a a' x x' Γ →
  let z := e.ι.comp MvPowerSeries.constantCoeff
  IsSplitGadget e N a a' κ α y (z.comp x) (z.comp x') (Γ.map z) → (∀ i, P.eval₂ x (x' (a'.t i)) = 0) ∧ ∀ i j, P.eval₂ x (Γ i j) = 0
def EtaleFrameExists : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 1)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun e _ => ∃ F, EtaleIdentityChart e F
def FrameStabilizerApproximation : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 1)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {D _ p _} e _ => ∀ F, EtaleIdentityChart e F → (∀ k, ∀ t ∈ frobeniusFixedTorus e, ∃ θ, ∃ t' ∈ frobeniusFixedTorus e, SubmoduleModel D p θ ∧ translateWitt θ D.y₀ = D.y₀ ∧
  netParams e F * ratMatrixToComplex θ = netParams e (t' * F) ∧ tailComplementSum p k t' t) ∧ ∃ θ l, FormalCoordinateData e θ D.y₀ (netParams e F) l ∧ ∀ i, e.frobeniusOnValuationRing (l i) = l i
def WeightProjectorWitnesses : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 1)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {D _ p _} e _ => ∀ F, EtaleIdentityChart e F → ∀ i, e.H.wt i ≠ 0 → e.H.wt i ⬝ᵥ e.μ = 0 → ∃ T θ' l, ∃ π : MatrixGroup e, ∃ y ∈ D.subspaceSlice T D.y₀,
  ∃ g ∈ FiniteGrowthAlgebra.G e.H ⊤ (⊤ : Subring ℂ), normProduct.isAdaptedTripleBlock D.y₀ e.𝔱 T ∧ RestIndex e.H π i ∧ FormalCoordinateData e θ' y (g * netParams e F) l ∧
    (∃ j, RestIndex e.H π j ∧ IsUnit (l j ^ (2 * (p - 1)) - 1)) ∧ ∀ ν (u : e.Wˣ), IsKernelWeight e.H π i ν → e.frobeniusOnValuationRing u = u → ∃ θ, ∃ t ∈ frobeniusFixedTorus e, SubmoduleModel D p θ ∧
      netParams e F * ratMatrixToComplex θ = netParams e (t * F) ∧ tailComplementSum p 1 t (e.H.scale2 ν u) ∧ Commute θ θ' ∧ (∀ x ∈ D.subspaceSlice T D.y₀, translateWitt θ x = x) ∧
      ∀ α, normProduct.IsAdmissibleIsogeny D e.r 3 T α → Commute α θ
def FrameDiagonalizationData : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 6)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {_ _ p _} e _ => ForAllCoprimeLevels e fun a => ∀ θ y (E : EnvironmentMatrix e) l ξ, ∀ g ∈ FiniteGrowthAlgebra.G e.H ⊤ (⊤ : Subring ℂ), a.On2 ξ y E → FormalCoordinateData e θ y (g * E) l →
  ∃ x, ∃ ε : MatrixGroup e, ∃ t ∈ FiniteGrowthAlgebra.T e.H (⊤ : Subring ℂ), ξ = e.ι.comp x ∧ isFiberwiseGroupValued e.H ε ∧ isWeightTriangular e.H e.μ ε ∧ netParams e ε = t * g ∧ ∀ G, IsLiftedFrobeniusMatrix e a e.frobeniusOnValuationRing x G →
    ∃ u : MatrixGroup e, isLatticeAutomorphism e.H (FiniteGrowthAlgebra.hPrimeCase ⊤ e.μ) u ∧ Intertwining2 e.frobeniusOnValuationRing G (hCofWeight p e.H e.μ e.W * u) ε ∧ diagonal (e.frobeniusOnValuationRing ∘ l) * u = u * diagonal l
def BaseFrameExists : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 7)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun e _ => ∃ E₀, firstRadius e E₀
def EqualizerClosureProperties : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 19)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {D _ p _} e _ => ∀ k E₀, firstRadius e E₀ → (∀ g ∈ diagonalEqualizer e k E₀, ∀ g' ∈ diagonalEqualizer e k E₀, g * g' ∈ diagonalEqualizer e k E₀) ∧
  (∀ g ∈ frobeniusFixedGroup e.H e.μ e.frobeniusOnValuationRing, tailComplementSum p k g 1 ∨ g ∈ FiniteGrowthAlgebra.T e.H ⊤ → g ∈ diagonalEqualizer e k E₀) ∧ forAllLiftStructures e k fun {_ a _ _} I => ∀ z ∈ SampleDomain I E₀, ∀ θ y E (c : MatrixGroup e),
    ∀ g ∈ frobeniusFixedGroup e.H e.μ e.frobeniusOnValuationRing, SubmoduleModel D p θ → translateWitt θ y = y → a.On2 ((e.ι.comp z).comp I.x) y E → E * ratMatrixToComplex θ = netParams e c * E →
      tailComplementSum p k (g * I.e.map z * c) (I.e.map z) → g ∈ diagonalEqualizer e k E₀
def EqualizerGeneratorExists : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 20)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {_ _ p _} e _ => ∀ k E₀, 0 < k → firstRadius e E₀ → ∀ i, e.H.wt i ≠ 0 → e.H.wt i ⬝ᵥ e.μ = 0 → ∃ h ∈ diagonalEqualizer e k E₀, ∃ π : MatrixGroup e,
  RestIndex e.H π i ∧ (∀ ν (u : e.Wˣ), IsKernelWeight e.H π i ν → e.frobeniusOnValuationRing u = u → tailComplementSum p 1 (h * e.H.scale2 ν u) (e.H.scale2 ν u * h)) ∧ ∃ (x : e.W) (v : Vec2 e.s.N e.W),
    IsUnit (x ^ (2 * (p - 1)) - 1) ∧ (∃ j, IsUnit (v j)) ∧ π *ᵥ v = v ∧ ∀ j, (p : e.W) ∣ (h *ᵥ v - x • v) j
def EqualizerImageLower : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 21)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun e _ => ∀ k E₀, firstRadius e E₀ → forAllLiftStructures e k fun {_ _ U _} I => ∀ g ∈ frobeniusFixedGroup e.H e.μ e.frobeniusOnValuationRing, U.Lower2 (matchingSectionSet I E₀ g)
def QuasiperiodicLiftProperties2 : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 9)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {D _ p _} e _ => ForAllCoprimeLevels e fun {L} a => ∀ a' ∈ e.𝒜 L, ∀ N κ U x x' Γ, QuasiperiodicLift a N a' κ U x x' Γ →
  exponentialTransportMatrix e N a a' κ U.j x x' Γ ∧ isWeightTriangular e.H e.μ Γ ∧ fiberTranslationCentralizer a a' x x' Γ ∧
  (∀ φ, normProduct.Lift a' φ → IsUnit (weightOneMinor e.H e.μ ((e.Φ a' φ).map x'))) ∧ (∀ z : U.S →+* e.w.V, z.comp U.j = e.ι →
    ∃ α y, PreservesIntegralityOnKernel e.w D α ∧ IsSplitGadget e N a a' κ α y (z.comp x) (z.comp x') (Γ.map z)) ∧
  (∀ V π, harm U V π → QuasiperiodicLift a N a' κ V (π.comp x) (π.comp x') (Γ.map π)) ∧
  ∀ b ∈ e.𝒜 L, ∀ c ∈ e.𝒜 L, ∀ γ ∈ D.level2 3, ∀ η g η' g', Over c a' η g 1 → Over c b η' g' (normProduct.queryKey γ.1) → ∀ (A : Type) [CommRing A]
    (z : U.S →+* A) (ζ : c.R →+* A), IsAdicComplete (pIdeal p A) A → ζ.comp η = z.comp x' → ∃ (V : LocalChart4 e) (π : _) (ζ' : c.R →+* V.S) (z' : V.S →+* A),
      harm U V π ∧ z'.comp π = z ∧ z'.comp ζ' = ζ ∧ RingHom.comp ζ' η = π.comp x' ∧ QuasiperiodicLift a N b (auxWidth p (normProduct.queryKey γ.1) * κ) V (π.comp x)
        (RingHom.comp ζ' η') ((g' * g⁻¹).1.map ζ' * Γ.map π)
def TaggedSlotExistence : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 24)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {_ _ p _} e _ => ∀ N, forAllLiftStructures e (4 * N + 1) fun {_ _ U _} I => U.Db → ∀ n ∈ PeriodData p e.H e.μ e.frobeniusOnValuationRing N,
  ∃ a' κ V π x' g, TaggedSlotIndex N a' κ I n V π x' g ∧ V.Db
def QuasiperiodicLiftFromTaggedIndex : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 10)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {D _ p _} e _ => ∀ N α y β β' α', TaggedIndex e N α y → SubmoduleModel D p β → SubmoduleModel D p β' → α' * β = β' * α →
  IsBoundedIsogeny D D (p ^ (2 * N)) α' → ForAllCoprimeLevels e fun {L} a => ∀ a' ∈ e.𝒜 L, ∀ ξ baseHom2 E E', a.On2 ξ (translateWitt β y) E → a'.On2 baseHom2 (translateWitt α' (translateWitt β y)) E' →
    ∃ U x x' Γ, QuasiperiodicLift a N a' (auxWidth p α') U x x' Γ ∧ ∃ z ∈ U.coefficientSpace, ξ = (e.ι.comp z).comp x ∧ baseHom2 = (e.ι.comp z).comp x' ∧
      IsSplitGadget e N a a' (auxWidth p α') α' (translateWitt β y) ξ baseHom2 (Γ.map (e.ι.comp z))
def TaggedIndexHeightBounds : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 11)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {D _ p _} e _ => ∀ N α, TaggedIndex e N α D.y₀ → PreservesIntegralityOnKernel e.w D α ∧ IsBoundedIsogeny D D (p ^ N) (α * (e.δ ^ N)⁻¹) ∧
  (∃ j, 0 < j ∧ IsBoundedIsogeny D D (p ^ j) (α * e.δ ^ j * α⁻¹))
def TaggedIndexCharacterization : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 26)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {D _ p _} e _ => ∀ N β, SubmoduleModel D p β → (∀ α, IsInvariantFamily e N α (translateWitt β D.y₀) → IsBoundedIsogeny D D (p ^ (2 * N)) α → normProduct.Eqv p 3 α 1 →
    TaggedIndex e N α (translateWitt β D.y₀)) ∧ ∀ α α', TaggedIndex e N α (translateWitt β D.y₀) → TaggedIndex e N α' (translateWitt β D.y₀) → ForAllCoprimeLevels e fun b => ForAllCoprimeLevels e fun b' => ∀ ξ baseHom2 (E E' : EnvironmentMatrix e)
      (g : SquareMatrix e.s.N e.w.V), b.On2 ξ (translateWitt α (translateWitt β D.y₀)) E → b'.On2 baseHom2 (translateWitt α' (translateWitt β D.y₀)) E' → IsUnit g →
      E' * ratMatrixToComplex α' = g.map e.w.V.subtype * E * ratMatrixToComplex α → ∃ γ ∈ D.level2 3, α' = normProduct.queryKey γ.1 * α
def LiftDifferenceAdjusted : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 27)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {D _ p _} e _ => ForAllCoprimeLevels e fun {L} a => ∀ a₁ ∈ e.𝒜 L, ∀ a₂ ∈ e.𝒜 L, ∀ N, ∀ κ₁ ∈ levelCongruenceSet D p 3, ∀ κ₂ ∈ levelCongruenceSet D p 3,
  ∀ (U : LocalChart4 e) x x₁ x₂ (Γ g : SquareMatrix e.s.N U.S), IsUnit g → QuasiperiodicLift a N a₁ κ₁ U x x₁ Γ → QuasiperiodicLift a N a₂ κ₂ U x x₂ (g * Γ) →
    exponentialTransportMatrix e 0 a₁ a₂ (κ₂ * κ₁⁻¹) U.j x₁ x₂ g
def AdjustedDegreeRigidity : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 2)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {D _ p _} e _ => ForAllCoprimeLevels e fun {L} a => ∀ (A : Type) [CommRing A] (j : e.W →+* A), TorsionApproximation p A →
  ∀ κ ∈ levelCongruenceSet D p 3, (∀ b ∈ e.𝒜 L, ∀ x x' g i f i' f', exponentialTransportMatrix e 0 a b κ j x x' g → normProduct.ThetaRatioCoordinates a i f → normProduct.ThetaRatioCoordinates b i' f' →
    ∀ l l', x (f l) * x' (f' l') = x (f l') * x' (f' l)) ∧ ∃ (n : ℕ) (u u' : Fin n → a.R), (p : a.R) ∣ ∑ l, u l * u' l - 1 ∧
    ∀ (x x' : a.R →+* A) g, exponentialTransportMatrix e 0 a a κ j x x' g → IsUnit (∑ l, x (u l) * x' (u' l)) → Nontrivial A → x = x' ∧ g = 1 ∧ congruentModAwayFromP L κ 1
def LaurentIntegralityExtends : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 10)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {_ _ p _} e _ => ∀ N k, forAllLiftStructures e k fun I => ∀ n a' κ V π x' g, TaggedSlotIndex N a' κ I n V π x' g →
  ∀ (O K : Type) [CommRing O] [Field K] [IsAlgClosed K] (ρ : O →+* LaurentSeries K) (z : V.S →+* O), TorsionApproximation p O → Function.Surjective ρ →
    RingHom.ker ρ = pIdeal p O → FixesLowVectors ρ (z.comp (π.comp I.x)) → ∃ (V' : LocalChart4 e) (z' : V'.S →+* O), ∃ b π' y g', harm V V' π' ∧
      TaggedSlotIndex N b κ I n V' (π'.comp π) y g' ∧ z'.comp π' = z ∧ FixesLowVectors ρ (z'.comp y)
def henselLiftingStatement : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 30)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {_ _ p _} e _ => ∀ N, forAllLiftStructures e (4 * N + 1) fun {_ _ U _} I => ∀ n ∈ PeriodData p e.H e.μ e.frobeniusOnValuationRing N,
  ∀ P : Ideal U.S, P.IsPrime → (p : U.S) ∈ P → ∃ a' κ V π x' g, TaggedSlotIndex N a' κ I n V π x' g ∧ ∃ Q : Ideal V.S, Q.IsPrime ∧ Q.comap π = P
def AdjustedDegreeFactorization : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 31)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {D _ p _} e _ => ∀ N, forAllLiftStructures e (4 * N + 1) fun {L a U _} I => ∀ a' ∈ e.𝒜 L, ∀ κ ∈ levelCongruenceSet D p 3,
  ∀ (O : Type) [CommRing O] φ (z : U.S →+* O) x' Γ, IsFrobeniusLiftExtension p φ φ (RingHom.id O) → exponentialTransportMatrix e N a a' κ (z.comp U.j) (z.comp I.x) x' Γ →
    ∃ (T : Type) (_ : CommRing T) (ψ : T →+* T) (i : O →+* T), ∃ n ∈ PeriodData p e.H e.μ e.frobeniusOnValuationRing N, ∃ (V : LocalChart4 e) (w : V.S →+* T), ∃ π y g, IsFrobeniusLiftExtension p φ ψ i ∧
      TaggedSlotIndex N a' κ I n V π y g ∧ w.comp π = i.comp z ∧ w.comp y = i.comp x' ∧ (g * n.map V.j * I.e.map π).map w = Γ.map i
end PureShimura2.FrobeniusChartsAndTransfer
