/- Reading edition
Defines the data for Frobenius-compatible frames, admissible gauge sets, and quasiperiodic
lifts over p-adic charts, then states the hypotheses used for large primes and how they
combine into retraction and congruence-transfer results.
-/

import P.PureShimura.E.EtaleModPChartsAndFrobeniusStructures
import P.PureShimura.F.ForwardStepConstructionAxioms
import P.PureShimura.U.UnitPreservingTranslationConditions

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer
open Matrix LatticeModel Datum2
open Lie (isAutomorphismMatrix)
open normProduct (GaussianRayAgreement IsBoundedIsogeny translateWitt ratMatrixToComplex Over PreservesIntegralityOnKernel)

variable {D : Datum2} {𝒞 : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime] (e : Environment D 𝒞 p)
abbrev LocalChart4 := degreeFactor2 p e.W e.s.m
abbrev LevelStructure2 (L : ℕ) := GaussianRayAgreement e.w 𝒞 e.s L
abbrev MatrixGroup := SquareMatrix e.s.N e.W
def SubmoduleModel (D : Datum2) (p : ℕ) (β : SquareMatrix D.n ℚ) : Prop := ∃ d, Nat.Coprime d p ∧ IsBoundedIsogeny D D d β
def netParams {a b : Type} (g : Matrix a b e.W) : Matrix a b ℂ := g.map fun w => (e.ι w : ℂ)
def frobeniusFixedTorus : Set (SquareMatrix e.s.N e.W) := {t | t ∈ FiniteGrowthAlgebra.T e.H ⊤ ∧ t.map e.frobeniusOnValuationRing = t}
def IsCompatibleTorusElement (N : ℕ) (τ : SquareMatrix D.n ℚ) : Prop := ∃ h, normProduct.DiagonalTorsion e.w e.𝔱 3 h τ ∧ IsBoundedIsogeny D D (p ^ N) τ ∧
  h ∈ Submodule.span ℂ (permutationTags '' (project2 e.𝔱 : Set (Vec2 D.n ℝ))) ∧ ∀ x, (∀ y ∈ D.X, D.complexAdjoint y *ᵥ x = 0) → ad D.L ℂ h *ᵥ x = 0
structure EtaleIdentityChart (F : Matrix (Fin e.s.N) (Fin D.n) e.W) : Prop where
  fr : normProduct.Frame e.s D.y₀ (netParams e F) ∧ F.map e.frobeniusOnValuationRing = F ∧ ∀ a ∈ e.𝔱, FiniteGrowthAlgebra.IsZeroWeightSupported e.H (netParams e F *ᵥ permutationTags (countable_algebraicClosure_rat a))
  sec : ∃ S : Matrix (Fin D.n) (Fin e.s.N) e.W, F * S = 1 ∧ ∀ d α, IsBoundedIsogeny D D d α → Commute (ratMatrixToComplex α) (netParams e (S * F))
  inner_frame_apply_eq_matrix_sum : ∀ L, ∀ a ∈ e.𝒜 L, ∀ x y E, a.On2 x y E → ∃ g ∈ FiniteGrowthAlgebra.G e.H ⊤ (⊤ : Subring ℂ), E = g * netParams e F
  del : IsBoundedIsogeny D D p e.δ ∧ PreservesIntegralityOnKernel e.w D e.δ
  ty1 : ∀ N τ, IsCompatibleTorusElement e N τ → PreservesIntegralityOnKernel e.w D τ ∧ ∃ ν, ∃ t ∈ frobeniusFixedTorus e, (∀ i, |e.H.wt i ⬝ᵥ ν| ≤ N) ∧
    (p : ℂ) ^ (2 * N) • (netParams e F * ratMatrixToComplex (τ * e.δ ^ N)) = netParams e (t * diagScale p e.H e.μ N ν e.W * F)
  ty2 : ∀ (N : ℕ) ν, (∀ i, |e.H.wt i ⬝ᵥ ν| ≤ N) → ∃ τ, ∃ t ∈ frobeniusFixedTorus e, IsCompatibleTorusElement e N τ ∧
    (p : ℂ) ^ (2 * N) • (netParams e F * ratMatrixToComplex (τ * e.δ ^ N)) = netParams e (t * diagScale p e.H e.μ N ν e.W * F)
def firstRadius (E₀ : EnvironmentMatrix e) : Prop := (∃ F, ∃ t ∈ FiniteGrowthAlgebra.T e.H (⊤ : Subring ℂ), EtaleIdentityChart e F ∧ E₀ = t * netParams e F) ∧ ∀ M, M.Coprime p → ∀ a ∈ e.𝒜 (3 * M),
  ∀ β ξ E, SubmoduleModel D p β → a.On2 ξ (translateWitt β D.y₀) E → ∃ x, ∃ ε : MatrixGroup e, ξ = e.ι.comp x ∧ isAutomorphismMatrix e.H.L ε ∧ isWeightTriangular e.H e.μ ε ∧ netParams e ε * E * ratMatrixToComplex β = E₀ ∧
    ∀ G, IsLiftedFrobeniusMatrix e a e.frobeniusOnValuationRing x G → Intertwining2 e.frobeniusOnValuationRing G (hCofWeight p e.H e.μ e.W) ε
def FormalCoordinateData (θ : SquareMatrix D.n ℚ) (y : Vec2 D.n ℝ) (E : EnvironmentMatrix e) (l : Fin e.s.N → e.W) : Prop := SubmoduleModel D p θ ∧ translateWitt θ y = y ∧ normProduct.Frame e.s y E ∧
  E * ratMatrixToComplex θ = netParams e (diagonal l) * E ∧ (∀ i j, e.H.wt i ≠ e.H.wt j → IsUnit (l i - l j)) ∧ (∀ i, e.H.wt i = 0 → l i = 1) ∧
  ∀ i, ∃ j, e.frobeniusOnValuationRing (l i) = l j ∧ e.s.w i = e.s.w j
variable {e} {L L' : ℕ} (a : LevelStructure2 e L) (N : ℕ) (a' : LevelStructure2 e L) (κ : SquareMatrix D.n (HasBoundedProjectiveCoords p)) (U : LocalChart4 e)
def levelPowerOperator (x : a.R →+* U.S) : Prop := (∀ i, x (a.t i) = U.t i) ∧ ∀ z : U.S →+* e.w.V, z.comp U.j = e.ι → ∃ y E, a.On2 (z.comp x) y E
def TriBits {A : Type} [CommRing A] (b : LevelStructure2 e L') (x : a.R →+* A) (x' : b.R →+* A) (Γ : SquareMatrix e.s.N A) : Prop :=
  ∀ φ φ' d, isGaugeCompatible e.H (e.selectCoordinateBlock a φ) (e.selectCoordinateBlock b φ') d x x' Γ
def fiberTranslationCentralizer {A : Type} [CommRing A] (b : LevelStructure2 e L') (x : a.R →+* A) (x' : b.R →+* A) (Γ : SquareMatrix e.s.N A) : Prop :=
  ∀ (B : Type) [CommRing B] φ (z : A →+* B) G G', TorsionApproximation p B → Lift p φ → IsLiftedFrobeniusMatrix e a φ (z.comp x) G → IsLiftedFrobeniusMatrix e b φ (z.comp x') G' →
    Intertwining2 φ G G' (Γ.map z)
structure QuasiperiodicLift (x : a.R →+* U.S) (x' : a'.R →+* U.S) (Γ : SquareMatrix e.s.N U.S) : Prop where
  nb : levelPowerOperator a U x ∧ ∀ φ, normProduct.Lift a φ → IsUnit (weightOneMinor e.H e.μ ((e.Φ a φ).map x))
  down2 : U.Lower2 {z | ∃ α y, IsInvariantFamily e N α y ∧ IsSplitGadget e N a a' κ α y ((e.ι.comp z).comp x) ((e.ι.comp z).comp x') (Γ.map (e.ι.comp z))}
  fl : TriBits a a' x x' Γ
def IsCompatibleTransition2 (b : LevelStructure2 e L') (β : SquareMatrix D.n ℚ) (x : a.R →+* U.S) (x' : b.R →+* U.S) (c : SquareMatrix e.s.N U.S) : Prop := isAutomorphismMatrix e.H.L c ∧ isWeightTriangular e.H e.μ c ∧
  TriBits a b x x' c ∧ fiberTranslationCentralizer a b x x' c ∧ ∀ z : U.S →+* e.w.V, z.comp U.j = e.ι → ∃ y E E', a.On2 (z.comp x) y E ∧
    b.On2 (z.comp x') (translateWitt β y) E' ∧ E' * ratMatrixToComplex β = (c.map fun f => (z f : ℂ)) * E
variable (e) in
def TaggedIndex (α : SquareMatrix D.n ℚ) (y : Vec2 D.n ℝ) : Prop := normProduct.Eqv p 3 α 1 ∧ ∃ M, M.Coprime p ∧ ∃ a ∈ e.𝒜 (3 * M), ∃ a' ∈ e.𝒜 (3 * M), ∃ U x x' Γ,
  QuasiperiodicLift a N a' (auxWidth p α) U x x' Γ ∧ ∃ z ∈ U.coefficientSpace, IsSplitGadget e N a a' (auxWidth p α) α y ((e.ι.comp z).comp x) ((e.ι.comp z).comp x') (Γ.map (e.ι.comp z))
abbrev inductionData (φ : a.R →+* a.R) (k : ℕ) := LiftingInputData p e.H e.μ e.frobeniusOnValuationRing k (e.selectCoordinateBlock a φ) U
variable {a U} {φ : a.R →+* a.R} {k : ℕ} (I : inductionData a U φ k)
def matchingSectionSet (E₀ : EnvironmentMatrix e) (g : SquareMatrix e.s.N e.W) : Set (U.S →+* e.W) := {z | z ∈ U.coefficientSpace ∧ ∃ β E, ∃ ε : MatrixGroup e, SubmoduleModel D p β ∧
  a.On2 ((e.ι.comp z).comp I.x) (translateWitt β D.y₀) E ∧ netParams e ε * E * ratMatrixToComplex β = E₀ ∧ tailComplementSum p k (I.e.map z) (g * ε)}
def SampleDomain (E₀ : EnvironmentMatrix e) : Set (U.S →+* e.W) := {z | z ∈ U.coefficientSpace ∧ ∀ f, (∀ z' ∈ matchingSectionSet I E₀ 1, (p : e.W) ∣ z' f) → (p : e.W) ∣ z f}
def TaggedSlotIndex (n : SquareMatrix e.s.N e.W) (V : LocalChart4 e) (π : U.S →+* V.S) (x' : a'.R →+* V.S) (g : SquareMatrix e.s.N V.S) : Prop := a' ∈ e.𝒜 L ∧ κ ∈ levelCongruenceSet D p 3 ∧
  harm U V π ∧ isAutomorphismMatrix e.H.L g ∧ QuasiperiodicLift a N a' κ V (π.comp I.x) x' (g * n.map V.j * I.e.map π)
variable (e)
def ForAllCoprimeLevels (Q : ∀ {L : ℕ}, LevelStructure2 e L → Prop) : Prop := ∀ M, M.Coprime p → ∀ a ∈ e.𝒜 (3 * M), Q a
def forAllLiftStructures (k : ℕ) (Q : ∀ {L : ℕ} {a : LevelStructure2 e L} {U : LocalChart4 e} {φ : a.R →+* a.R}, inductionData a U φ k → Prop) : Prop :=
  ForAllCoprimeLevels e fun a => ∀ U φ (I : inductionData a U φ k), normProduct.Lift a φ → levelPowerOperator a U I.x → Q I
def diagonalEqualizer (k : ℕ) (E₀ : EnvironmentMatrix e) : Set (SquareMatrix e.s.N e.W) := {g | g ∈ frobeniusFixedGroup e.H e.μ e.frobeniusOnValuationRing ∧ forAllLiftStructures e k fun I => matchingSectionSet I E₀ g ⊆ SampleDomain I E₀}

def BasepointChartCondition : Prop := forAllLargePrimeData fun {D _ _ _} e _ => normProduct.unitPreservingTranslation e.𝒜 e.r 3 D.y₀ e.𝔱
def UniformizationStatement3 : Prop := forAllLargePrimeData fun e _ => normProduct.overLiftsPoints e.𝒜
def RepSubgroupConjAndIndex : Prop := forAllLargePrimeData fun {D _ p _} e _ => ForAllCoprimeLevels e fun a => (∀ c, (∀ i, a.d i c = 0) → (∀ x : a.R →+* e.w.V, x c ∈ e.ι.range) ∧
    ∀ (A : Type) [CommRing A] (j : e.W →+* A) (x : a.R →+* A), TorsionApproximation p A → (pIdeal p A).IsPrime → x c ∈ j.range) ∧
  (∃ U x, levelPowerOperator a U x ∧ ∀ (A : Type) [CommRing A] j ξ, IsAdicComplete (pIdeal p A) A → pairConsistencyIndicator e a j ξ → ∃! y : U.S →+* A, y.comp x = ξ ∧ y.comp U.j = j) ∧
  ∀ U x, levelPowerOperator a U x → (∀ (A : Type) [CommRing A] (y : U.S →+* A), IsHausdorff (pIdeal p A) A → (pIdeal p A).IsPrime →
      pairConsistencyIndicator e a (y.comp U.j) (y.comp x)) ∧
    (∀ T, T = ⊤ ∨ normProduct.isAdaptedTripleBlock D.y₀ e.𝔱 T → ∀ z ∈ U.coefficientSpace, ∀ y ∈ D.subspaceSlice T D.y₀, ∀ E f, a.On2 ((e.ι.comp z).comp x) y E → IsUnit (z f) →
      ∃ α E', ∃ z' : U.S →+* e.w.V, normProduct.IsAdmissibleIsogeny D e.r 3 T α ∧ z'.comp U.j = e.ι ∧ a.On2 (z'.comp x) (translateWitt α D.y₀) E' ∧ IsUnit (z' f)) ∧
    ∀ φ k, normProduct.Lift a φ → IsUnit (weightOneMinor e.H e.μ ((e.Φ a φ).map x)) → ∃ (J : LocalChart4 e) (I : inductionData a J φ k), ∃ π, IsUniversalChartMap I π x
def ModPSpanWitness : Prop := forAllLargePrimeData fun {D _ p _} e _ => ForAllCoprimeLevels e fun a => ForAllCoprimeLevels e fun b => (∀ η g β U x, SubmoduleModel D p β → Over a b η g β → levelPowerOperator a U x →
    isEtaleModP p η ∧ IsCompatibleTransition2 a U b β x (x.comp η) (g.1.map x)) ∧ ∀ β (U V : LocalChart4 e) x x' y E E', ∀ z ∈ U.coefficientSpace, ∀ z' ∈ V.coefficientSpace, SubmoduleModel D p β → levelPowerOperator a U x → levelPowerOperator b V x' →
  a.On2 ((e.ι.comp z).comp x) y E → b.On2 ((e.ι.comp z').comp x') (translateWitt β y) E' → ∀ M₀, Nat.Coprime M₀ p →
    ∃ M, M.Coprime p ∧ M₀ ∣ M ∧ ∃ c ∈ e.𝒜 (3 * M), ∃ η g η' g' E₁, ∃ (T : LocalChart4 e) (π : U.S →+* T.S) (ρ : V.S →+* T.S) (x₁ : c.R →+* T.S), ∃ w ∈ T.coefficientSpace, Over c a η g 1 ∧ Over c b η' g' β ∧ harm U T π ∧
      T.Db ∧ ρ.comp V.j = T.j ∧ isEtaleModP p (MvPolynomial.eval₂Hom T.j (ρ ∘ V.t)) ∧ isEtaleModP p (MvPolynomial.eval₂Hom T.j (x₁ ∘ c.t)) ∧
      RingHom.comp x₁ η = π.comp x ∧ RingHom.comp x₁ η' = ρ.comp x' ∧ w.comp π = z ∧ w.comp ρ = z' ∧ c.On2 ((e.ι.comp w).comp x₁) y E₁
def CongruencePairAlgebraicity : Prop := forAllLargePrimeData fun {D 𝒞 _ _} e _ => ForAllCoprimeLevels e fun {L} a => ∀ a' ∈ e.𝒜 L, ∀ N κ,
  (∀ ξ baseHom2 Γ, (upperHalf e N a a' κ e.ι ξ baseHom2 Γ → ∃ α y, IsSplitGadget e N a a' κ α y ξ baseHom2 Γ) ∧ ((∀ f, (∀ α y ζ ζ' Γ', PreservesIntegralityOnKernel e.w D α →
    IsSplitGadget e N a a' κ α y ζ ζ' Γ' → val e a a' e.ι ζ ζ' Γ' f = 0) → val e a a' e.ι ξ baseHom2 Γ f = 0) →
      ∃ α y, PreservesIntegralityOnKernel e.w D α ∧ IsSplitGadget e N a a' κ α y ξ baseHom2 Γ)) ∧
  ∀ (K : Type) [Field K] [CharZero K] (j : e.W →+* K) x x' Γ, upperHalf e N a a' κ j x x' Γ → (∀ i, IsAlgebraic x.range (x' (a'.t i))) ∧
    (∀ i i', IsAlgebraic x.range (Γ i i')) ∧ ∀ i f (O : ValuationSubring K), normProduct.ThetaRatioCoordinates a' i f → (∀ r, x r ∈ O) →
      ∃ T ∈ 𝒞.𝒯 3, ∀ l ∈ T, x' (f l) ≠ 0 ∧ ∀ l', x' (f l') / x' (f l) ∈ O
def EquivariantFiberLiftExists : Prop := forAllLargePrimeData fun e _ => ForAllCoprimeLevels e fun {L} a => ∀ a' ∈ e.𝒜 L, ∀ N κ, ∃ P : Polynomial a.R, P ≠ 0 ∧ ∀ α y
  (x : a.R →+* LatticeModel.FormalCoordinateData e.s.m e.W) x' Γ, (∀ i, ∃ c, x (a.t i) = .C c + .X i) → isWeightTriangular e.H e.μ Γ → TriBits a a' x x' Γ →
  let z := e.ι.comp MvPowerSeries.constantCoeff
  IsSplitGadget e N a a' κ α y (z.comp x) (z.comp x') (Γ.map z) → (∀ i, P.eval₂ x (x' (a'.t i)) = 0) ∧ ∀ i j, P.eval₂ x (Γ i j) = 0

def ExistenceStatement : Prop := forAllLargePrimeData fun e _ => ∃ F, EtaleIdentityChart e F
def FrameTorusTranslations : Prop := forAllLargePrimeData fun {D _ p _} e _ => ∀ F, EtaleIdentityChart e F → (∀ k, ∀ t ∈ frobeniusFixedTorus e, ∃ θ, ∃ t' ∈ frobeniusFixedTorus e, SubmoduleModel D p θ ∧ translateWitt θ D.y₀ = D.y₀ ∧
  netParams e F * ratMatrixToComplex θ = netParams e (t' * F) ∧ tailComplementSum p k t' t) ∧ ∃ θ l, FormalCoordinateData e θ D.y₀ (netParams e F) l ∧ ∀ i, e.frobeniusOnValuationRing (l i) = l i
def heightsStatementFromUniform : Prop := forAllLargePrimeData fun {D _ p _} e _ => ∀ F, EtaleIdentityChart e F → ∀ i, e.H.wt i ≠ 0 → e.H.wt i ⬝ᵥ e.μ = 0 → ∃ T θ' l, ∃ π : MatrixGroup e, ∃ y ∈ D.subspaceSlice T D.y₀,
  ∃ g ∈ FiniteGrowthAlgebra.G e.H ⊤ (⊤ : Subring ℂ), normProduct.isAdaptedTripleBlock D.y₀ e.𝔱 T ∧ RestIndex e.H π i ∧ FormalCoordinateData e θ' y (g * netParams e F) l ∧
    (∃ j, RestIndex e.H π j ∧ IsUnit (l j ^ (2 * (p - 1)) - 1)) ∧ ∀ ν (u : e.Wˣ), IsKernelWeight e.H π i ν → e.frobeniusOnValuationRing u = u → ∃ θ, ∃ t ∈ frobeniusFixedTorus e, SubmoduleModel D p θ ∧
      netParams e F * ratMatrixToComplex θ = netParams e (t * F) ∧ tailComplementSum p 1 t (e.H.scale2 ν u) ∧ Commute θ θ' ∧ (∀ x ∈ D.subspaceSlice T D.y₀, translateWitt θ x = x) ∧
      ∀ α, normProduct.IsAdmissibleIsogeny D e.r 3 T α → Commute α θ
def DiagonalFrameGaugeLift : Prop := forAllLargePrimeData fun {_ _ p _} e _ => ForAllCoprimeLevels e fun a => ∀ θ y (E : EnvironmentMatrix e) l ξ, ∀ g ∈ FiniteGrowthAlgebra.G e.H ⊤ (⊤ : Subring ℂ), a.On2 ξ y E → FormalCoordinateData e θ y (g * E) l →
  ∃ x, ∃ ε : MatrixGroup e, ∃ t ∈ FiniteGrowthAlgebra.T e.H (⊤ : Subring ℂ), ξ = e.ι.comp x ∧ isFiberwiseGroupValued e.H ε ∧ isWeightTriangular e.H e.μ ε ∧ netParams e ε = t * g ∧ ∀ G, IsLiftedFrobeniusMatrix e a e.frobeniusOnValuationRing x G →
    ∃ u : MatrixGroup e, isLatticeAutomorphism e.H (FiniteGrowthAlgebra.hPrimeCase ⊤ e.μ) u ∧ Intertwining2 e.frobeniusOnValuationRing G (hCofWeight p e.H e.μ e.W * u) ε ∧ diagonal (e.frobeniusOnValuationRing ∘ l) * u = u * diagonal l
def ExistsRigidFrame : Prop := forAllLargePrimeData fun e _ => ∃ E₀, firstRadius e E₀
def AdmissibleSetClosure : Prop := forAllLargePrimeData fun {D _ p _} e _ => ∀ k E₀, firstRadius e E₀ → (∀ g ∈ diagonalEqualizer e k E₀, ∀ g' ∈ diagonalEqualizer e k E₀, g * g' ∈ diagonalEqualizer e k E₀) ∧
  (∀ g ∈ frobeniusFixedGroup e.H e.μ e.frobeniusOnValuationRing, tailComplementSum p k g 1 ∨ g ∈ FiniteGrowthAlgebra.T e.H ⊤ → g ∈ diagonalEqualizer e k E₀) ∧ forAllLiftStructures e k fun {_ a _ _} I => ∀ z ∈ SampleDomain I E₀, ∀ θ y E (c : MatrixGroup e),
    ∀ g ∈ frobeniusFixedGroup e.H e.μ e.frobeniusOnValuationRing, SubmoduleModel D p θ → translateWitt θ y = y → a.On2 ((e.ι.comp z).comp I.x) y E → E * ratMatrixToComplex θ = netParams e c * E →
      tailComplementSum p k (g * I.e.map z * c) (I.e.map z) → g ∈ diagonalEqualizer e k E₀
def AdmissibleEigenvectorWitness : Prop := forAllLargePrimeData fun {_ _ p _} e _ => ∀ k E₀, 0 < k → firstRadius e E₀ → ∀ i, e.H.wt i ≠ 0 → e.H.wt i ⬝ᵥ e.μ = 0 → ∃ h ∈ diagonalEqualizer e k E₀, ∃ π : MatrixGroup e,
  RestIndex e.H π i ∧ (∀ ν (u : e.Wˣ), IsKernelWeight e.H π i ν → e.frobeniusOnValuationRing u = u → tailComplementSum p 1 (h * e.H.scale2 ν u) (e.H.scale2 ν u * h)) ∧ ∃ (x : e.W) (v : Vec2 e.s.N e.W),
    IsUnit (x ^ (2 * (p - 1)) - 1) ∧ (∃ j, IsUnit (v j)) ∧ π *ᵥ v = v ∧ ∀ j, (p : e.W) ∣ (h *ᵥ v - x • v) j
def MatchingSectionsDense : Prop := forAllLargePrimeData fun e _ => ∀ k E₀, firstRadius e E₀ → forAllLiftStructures e k fun {_ _ U _} I => ∀ g ∈ frobeniusFixedGroup e.H e.μ e.frobeniusOnValuationRing, U.Lower2 (matchingSectionSet I E₀ g)

def QuasiperiodicLiftProperties : Prop := forAllLargePrimeData fun {D _ p _} e _ => ForAllCoprimeLevels e fun {L} a => ∀ a' ∈ e.𝒜 L, ∀ N κ U x x' Γ, QuasiperiodicLift a N a' κ U x x' Γ →
  exponentialTransportMatrix e N a a' κ U.j x x' Γ ∧ isWeightTriangular e.H e.μ Γ ∧ fiberTranslationCentralizer a a' x x' Γ ∧
  (∀ φ, normProduct.Lift a' φ → IsUnit (weightOneMinor e.H e.μ ((e.Φ a' φ).map x'))) ∧ (∀ z : U.S →+* e.w.V, z.comp U.j = e.ι →
    ∃ α y, PreservesIntegralityOnKernel e.w D α ∧ IsSplitGadget e N a a' κ α y (z.comp x) (z.comp x') (Γ.map z)) ∧
  (∀ V π, harm U V π → QuasiperiodicLift a N a' κ V (π.comp x) (π.comp x') (Γ.map π)) ∧
  ∀ b ∈ e.𝒜 L, ∀ c ∈ e.𝒜 L, ∀ γ ∈ D.level2 3, ∀ η g η' g', Over c a' η g 1 → Over c b η' g' (normProduct.queryKey γ.1) → ∀ (A : Type) [CommRing A]
    (z : U.S →+* A) (ζ : c.R →+* A), IsAdicComplete (pIdeal p A) A → ζ.comp η = z.comp x' → ∃ (V : LocalChart4 e) (π : _) (ζ' : c.R →+* V.S) (z' : V.S →+* A),
      harm U V π ∧ z'.comp π = z ∧ z'.comp ζ' = ζ ∧ RingHom.comp ζ' η = π.comp x' ∧ QuasiperiodicLift a N b (auxWidth p (normProduct.queryKey γ.1) * κ) V (π.comp x)
        (RingHom.comp ζ' η') ((g' * g⁻¹).1.map ζ' * Γ.map π)
def PrimeToPTorsionGeneration : Prop := forAllLargePrimeData fun {_ _ p _} e _ => ∀ N, forAllLiftStructures e (4 * N + 1) fun {_ _ U _} I => U.Db → ∀ n ∈ PeriodData p e.H e.μ e.frobeniusOnValuationRing N,
  ∃ a' κ V π x' g, TaggedSlotIndex N a' κ I n V π x' g ∧ V.Db
def scaledIntegralityTransitivity : Prop := forAllLargePrimeData fun {D _ p _} e _ => ∀ N α y β β' α', TaggedIndex e N α y → SubmoduleModel D p β → SubmoduleModel D p β' → α' * β = β' * α →
  IsBoundedIsogeny D D (p ^ (2 * N)) α' → ForAllCoprimeLevels e fun {L} a => ∀ a' ∈ e.𝒜 L, ∀ ξ baseHom2 E E', a.On2 ξ (translateWitt β y) E → a'.On2 baseHom2 (translateWitt α' (translateWitt β y)) E' →
    ∃ U x x' Γ, QuasiperiodicLift a N a' (auxWidth p α') U x x' Γ ∧ ∃ z ∈ U.coefficientSpace, ξ = (e.ι.comp z).comp x ∧ baseHom2 = (e.ι.comp z).comp x' ∧
      IsSplitGadget e N a a' (auxWidth p α') α' (translateWitt β y) ξ baseHom2 (Γ.map (e.ι.comp z))
def GoodReductionBound2 : Prop := forAllLargePrimeData fun {D _ p _} e _ => ∀ N α, TaggedIndex e N α D.y₀ → PreservesIntegralityOnKernel e.w D α ∧ IsBoundedIsogeny D D (p ^ N) (α * (e.δ ^ N)⁻¹) ∧
  (∃ j, 0 < j ∧ IsBoundedIsogeny D D (p ^ j) (α * e.δ ^ j * α⁻¹))
def ArithmeticStabilizerStatement : Prop := forAllLargePrimeData fun {D _ p _} e _ => ∀ N β, SubmoduleModel D p β → (∀ α, IsInvariantFamily e N α (translateWitt β D.y₀) → IsBoundedIsogeny D D (p ^ (2 * N)) α → normProduct.Eqv p 3 α 1 →
    TaggedIndex e N α (translateWitt β D.y₀)) ∧ ∀ α α', TaggedIndex e N α (translateWitt β D.y₀) → TaggedIndex e N α' (translateWitt β D.y₀) → ForAllCoprimeLevels e fun b => ForAllCoprimeLevels e fun b' => ∀ ξ baseHom2 (E E' : EnvironmentMatrix e)
      (g : SquareMatrix e.s.N e.w.V), b.On2 ξ (translateWitt α (translateWitt β D.y₀)) E → b'.On2 baseHom2 (translateWitt α' (translateWitt β D.y₀)) E' → IsUnit g →
      E' * ratMatrixToComplex α' = g.map e.w.V.subtype * E * ratMatrixToComplex α → ∃ γ ∈ D.level2 3, α' = normProduct.queryKey γ.1 * α
def QuasiperiodicLiftUniqueness : Prop := forAllLargePrimeData fun {D _ p _} e _ => ForAllCoprimeLevels e fun {L} a => ∀ a₁ ∈ e.𝒜 L, ∀ a₂ ∈ e.𝒜 L, ∀ N, ∀ κ₁ ∈ levelCongruenceSet D p 3, ∀ κ₂ ∈ levelCongruenceSet D p 3,
  ∀ (U : LocalChart4 e) x x₁ x₂ (Γ g : SquareMatrix e.s.N U.S), IsUnit g → QuasiperiodicLift a N a₁ κ₁ U x x₁ Γ → QuasiperiodicLift a N a₂ κ₂ U x x₂ (g * Γ) →
    exponentialTransportMatrix e 0 a₁ a₂ (κ₂ * κ₁⁻¹) U.j x₁ x₂ g
def TorsionReductionRigidity : Prop := forAllLargePrimeData fun {D _ p _} e _ => ForAllCoprimeLevels e fun {L} a => ∀ (A : Type) [CommRing A] (j : e.W →+* A), TorsionApproximation p A →
  ∀ κ ∈ levelCongruenceSet D p 3, (∀ b ∈ e.𝒜 L, ∀ x x' g i f i' f', exponentialTransportMatrix e 0 a b κ j x x' g → normProduct.ThetaRatioCoordinates a i f → normProduct.ThetaRatioCoordinates b i' f' →
    ∀ l l', x (f l) * x' (f' l') = x (f l') * x' (f' l)) ∧ ∃ (n : ℕ) (u u' : Fin n → a.R), (p : a.R) ∣ ∑ l, u l * u' l - 1 ∧
    ∀ (x x' : a.R →+* A) g, exponentialTransportMatrix e 0 a a κ j x x' g → IsUnit (∑ l, x (u l) * x' (u' l)) → Nontrivial A → x = x' ∧ g = 1 ∧ congruentModAwayFromP L κ 1
def ChartExtensionStatement : Prop := forAllLargePrimeData fun {_ _ p _} e _ => ∀ N k, forAllLiftStructures e k fun I => ∀ n a' κ V π x' g, TaggedSlotIndex N a' κ I n V π x' g →
  ∀ (O K : Type) [CommRing O] [Field K] [IsAlgClosed K] (ρ : O →+* LaurentSeries K) (z : V.S →+* O), TorsionApproximation p O → Function.Surjective ρ →
    RingHom.ker ρ = pIdeal p O → FixesLowVectors ρ (z.comp (π.comp I.x)) → ∃ (V' : LocalChart4 e) (z' : V'.S →+* O), ∃ b π' y g', harm V V' π' ∧
      TaggedSlotIndex N b κ I n V' (π'.comp π) y g' ∧ z'.comp π' = z ∧ FixesLowVectors ρ (z'.comp y)
def GramDeterminantAndGenerationBounds : Prop := forAllLargePrimeData fun {_ _ p _} e _ => ∀ N, forAllLiftStructures e (4 * N + 1) fun {_ _ U _} I => ∀ n ∈ PeriodData p e.H e.μ e.frobeniusOnValuationRing N,
  ∀ P : Ideal U.S, P.IsPrime → (p : U.S) ∈ P → ∃ a' κ V π x' g, TaggedSlotIndex N a' κ I n V π x' g ∧ ∃ Q : Ideal V.S, Q.IsPrime ∧ Q.comap π = P
def TaggedLiftExistence : Prop := forAllLargePrimeData fun {D _ p _} e _ => ∀ N, forAllLiftStructures e (4 * N + 1) fun {L a U _} I => ∀ a' ∈ e.𝒜 L, ∀ κ ∈ levelCongruenceSet D p 3,
  ∀ (O : Type) [CommRing O] φ (z : U.S →+* O) x' Γ, IsFrobeniusLiftExtension p φ φ (RingHom.id O) → exponentialTransportMatrix e N a a' κ (z.comp U.j) (z.comp I.x) x' Γ →
    ∃ (T : Type) (_ : CommRing T) (ψ : T →+* T) (i : O →+* T), ∃ n ∈ PeriodData p e.H e.μ e.frobeniusOnValuationRing N, ∃ (V : LocalChart4 e) (w : V.S →+* T), ∃ π y g, IsFrobeniusLiftExtension p φ ψ i ∧
      TaggedSlotIndex N a' κ I n V π y g ∧ w.comp π = i.comp z ∧ w.comp y = i.comp x' ∧ (g * n.map V.j * I.e.map π).map w = Γ.map i
def RetractionInputsImplication : Prop := boundedFiberWitnesses → frobeniusLiftsExist → PowerSeriesLiftProperties → congruenceBaseChangeInvariance → PairIterationProperties → factorization3 → FrobeniusGaugeHorizontality → liftingProperty → AdmissibleExtension → ThetaTruncationEstimates → ChartDerivationBasis → FrobeniusLiftStatement2 → LaurentSeriesExtensionTrivial → FrobeniusNormalFormBounds → FrobHodgeFrameDivisibility → FormalRigidityStatement → GaugeTransportCompatibility → RepSubgroupConjAndIndex → CongruencePairAlgebraicity →
  QuasiperiodicLiftProperties → QuasiperiodicLiftUniqueness → TorsionReductionRigidity → ChartExtensionStatement → GramDeterminantAndGenerationBounds → TaggedLiftExistence → RetractionForLocalCharts
def CongruenceTransferInputsImplication : Prop := boundedFiberWitnesses → EtaleDiagonalIdempotent → ChartDerivationBasis → SubgroupClosureAndRationality → RepSubgroupConjAndIndex → ModPSpanWitness → ExistsRigidFrame → congruenceTransferAlongCovers

end PureShimura2.FrobeniusChartsAndTransfer
