/- Reading edition
Defines differential charts with Lie connection data, frame and invariant polynomial
compatibility, and statements about étale lifts, square-zero deformations, frame
transitions and normal forms for gradings.
-/

import P.PureShimura.M.ModularFieldTheoryFramework
import P.PureShimura.C.ChartMeetAndFiniteEtaleExtensions
import P.PureShimura.A.AnalyticAndGaloisHypotheses

set_option autoImplicit false
noncomputable section
namespace PureShimura2.matrixSubring2
open Matrix MvPolynomial Filter Topology
open MatrixGroup (AuxiliaryBounds TorsionExponents Is AlgNumbers)
open normProduct (GradedPairingData Frame isScaledLieCompatible isWeightTriangular ratMatrixToComplex)

section
variable {A A' B : Type} [CommRing A] [CommRing A'] [CommRing B] {N N' n : ℕ}
def continuous_ad (c : Fin N → SquareMatrix N A) (x : Vec2 N A) : SquareMatrix N A := ∑ i, x i • c i
def Lie (c : Fin N → SquareMatrix N A) : Prop := (∀ i j k, c i k j = -c j k i) ∧ ∀ i j, c i * c j - c j * c i = ∑ k, c i k j • c k
def hbStep (φ : A →+* B) (g : Matrix (Fin N) (Fin N') B) (Q : MvPolynomial (Fin N) A) : MvPolynomial (Fin N') B :=
  eval₂ (C.comp φ) (g.map C *ᵥ X) Q
variable (A N n) in
structure isChartPlace where
  t : Fin n → A
  d : Fin n → Derivation ℤ A A
  c : Fin N → SquareMatrix N A
  h : Vec2 N A
  Γ : Fin n → SquareMatrix N A
  l : Matrix (Fin n) (Fin N) A
  τ : MvPolynomial (Fin N) ℤ → MvPolynomial (Fin N) A
namespace isChartPlace
variable (P : isChartPlace A N n) (φ : A →+* B)
def ad (x : Vec2 N B) : SquareMatrix N B := continuous_ad (fun i => (P.c i).map φ) x
def jets (w : List (Fin n)) (b : Fin n) : Vec2 N A := w.foldr (fun i r => P.d i ∘ r + r ᵥ* P.Γ i) (P.l b)
def localPairing (d : Derivation ℤ B B) : SquareMatrix N B := ∑ j, d (φ (P.t j)) • (P.Γ j).map φ
def tailComplementSum (d : Derivation ℤ B B) : Prop := ∀ a, d (φ a) = ∑ j, d (φ (P.t j)) * φ (P.d j a)
structure withinBounds : Prop where
  dt : ∀ i j, P.d i (P.t j) = (if i = j then 1 else 0) ∧ ∀ a, P.d i (P.d j a) = P.d j (P.d i a)
  lie : Lie P.c
  inducedMap : continuous_ad P.c P.h ^ 3 = continuous_ad P.c P.h ∧ P.l * continuous_ad P.c P.h = -P.l
  shiftDerivation : ∀ i j, P.Γ i * P.c j - P.c j * P.Γ i = (P.c j).map (P.d i) + continuous_ad P.c ((P.Γ i)ᵀ j)
  hgIntegrable : ∀ i j, (P.Γ j).map (P.d i) - (P.Γ i).map (P.d j) = P.Γ i * P.Γ j - P.Γ j * P.Γ i
  hsCompat : ∀ i b, P.jets [i] b ⬝ᵥ P.h = if i = b then -1 else 0
  gen : Submodule.span A {r | ∃ w b, r = P.jets w b} = ⊤
structure IsTransition (P' : isChartPlace A' N n) (φ' : A' →+* B) (D : Fin n → Derivation ℤ B B) (c : SquareMatrix N B) : Prop where
  ext : ∀ i, (∀ a, D i (φ a) = φ (P.d i a)) ∧ P'.tailComplementSum φ' (D i)
  lie : IsUnit c ∧ ∀ x, c * P.ad φ x = P'.ad φ' (c *ᵥ x) * c
  projection_relation : P'.ad φ' (φ' ∘ P'.h) *ᵥ (c *ᵥ (φ ∘ P.h) - φ' ∘ P'.h) = c *ᵥ (φ ∘ P.h) - φ' ∘ P'.h
  flat : ∀ i, c.map (D i) + c * (P.Γ i).map φ = P'.localPairing φ' (D i) * c
  jac : P'.l.map φ' * c = (of fun b i => D i (φ' (P'.t b))) * P.l.map φ
def Upper (𝒬 : Finset (MvPolynomial (Fin N) ℤ)) (P' : isChartPlace B N n) : Prop := P'.h = φ ∘ P.h ∧ P'.l = P.l.map φ ∧
  (∀ i, P'.c i = (P.c i).map φ) ∧ (∀ Q ∈ 𝒬, P'.τ Q = MvPolynomial.map φ (P.τ Q)) ∧
    ∀ i, P'.t i = φ (P.t i) ∧ P'.Γ i = (P.Γ i).map φ ∧ ∀ a, P'.d i (φ a) = φ (P.d i a)
end isChartPlace
def intervalGrading (s : GradedPairingData) (B : Type) [CommRing B] : SquareMatrix s.N B := diagonal fun a => ((s.w a : ℕ) : B) - 1
variable {s : GradedPairingData} (P : isChartPlace A s.N n) (𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)) (φ : A →+* B) (g : SquareMatrix s.N B)
def IsCompatibleGauge : Prop := IsUnit g ∧ (∀ x, g * P.ad φ x = ad s.L B (g *ᵥ x) * g) ∧ g * P.ad φ (φ ∘ P.h) = intervalGrading s B * g
def EquivariantBasisChanges : Prop := IsCompatibleGauge P φ g ∧ ∀ Q ∈ 𝒬, hbStep (Int.castRingHom B) g Q = MvPolynomial.map φ (P.τ Q)
def natSmulCancels (d : Derivation ℤ B B) (a : Vec2 s.N B) : Prop := P.tailComplementSum φ d ∧ g.map d + g * P.localPairing φ d = ad s.L B a * g
def etaleLiftsAtFinitePoints : Prop := ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ p e : ℕ, p.Prime → ¬ p ∣ N₀ → 0 < e → ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k p]
  (x : A →+* k), (∀ a, x a ^ p ^ e = x a) → ∃ (R : Type) (_ : CommRing R) (ι : A →+* R) (g : SquareMatrix s.N R) (y : R →+* k),
    ι.Etale ∧ EquivariantBasisChanges P 𝒬 ι g ∧ y.comp ι = x ∧ ∀ r, y r ^ p ^ e = y r
end
def UniformResiduesBelowDepth (s : GradedPairingData) (B : Type) [CommRing B] : Prop := IsUnit (2 : B) ∧ IsUnit (killingMatrix2 s.L B).det
def ForAllThetaCoordinateModels (Q : ∀ (s : GradedPairingData) {A B : Type} [CommRing A] [CommRing B], isChartPlace A s.N s.m → (A →+* B) → Prop) : Prop :=
  ∀ (s : GradedPairingData) (A B : Type) [CommRing A] [CommRing B] (P : isChartPlace A s.N s.m) (φ : A →+* B), P.withinBounds → UniformResiduesBelowDepth s B → Q s P φ
def squareZeroFrameLifting : Prop := ForAllThetaCoordinateModels fun s {_ B} _ _ P φ => ∀ (I : Ideal B) (g : SquareMatrix s.N B), I * I = ⊥ →
  IsCompatibleGauge P ((Ideal.Quotient.mk I).comp φ) (g.map (Ideal.Quotient.mk I)) → ∃ g', IsCompatibleGauge P φ g' ∧ ∀ i j, (g' - g) i j ∈ I
def FrameChartExistence : Prop := ForAllThetaCoordinateModels fun s {_ B} _ _ P φ => ∀ g, IsCompatibleGauge P φ g → (∀ d, P.tailComplementSum φ d → ∃! a, natSmulCancels P φ g d a) ∧
  (∀ d d' a a', natSmulCancels P φ g d a → natSmulCancels P φ g d' a' → (∀ b, d (d' b) = d' (d b)) → d ∘ a' - d' ∘ a = ad s.L B a *ᵥ a') ∧
  ∀ (d : Fin s.m → Derivation ℤ B B) (a : Fin s.m → Vec2 s.N B), (∀ i, natSmulCancels P φ g (d i) (a i)) →
    IsUnit (of fun i j => d i (φ (P.t j))).det → IsUnit (of fun i j => a i (s.low j).1).det
def frameTransitionCompatibility : Prop := ∀ (s : GradedPairingData) (A A' B R : Type) [CommRing A] [CommRing A'] [CommRing B] [CommRing R] (P : isChartPlace A s.N s.m)
  (P' : isChartPlace A' s.N s.m) φ φ' D (c : SquareMatrix s.N B) (β : B →+* R) g g', UniformResiduesBelowDepth s R → P.IsTransition φ P' φ' D c → IsCompatibleGauge P (β.comp φ) g →
    IsCompatibleGauge P' (β.comp φ') g' → isWeightTriangular (g' * c.map β * g⁻¹) ∧ isScaledLieCompatible s 1 (g' * c.map β * g⁻¹) ∧ ∀ d a a', natSmulCancels P (β.comp φ) g d a →
      natSmulCancels P' (β.comp φ') g' d a' → (∀ b, d (β b) = ∑ j, d (β (φ (P.t j))) * β (D j b)) →
        (g' * c.map β * g⁻¹).map d + g' * c.map β * g⁻¹ * ad s.L R a = ad s.L R a' * (g' * c.map β * g⁻¹)
def AlgebraicRelationProperty : Prop := ∀ (N n : ℕ) (A A' B : Type) [CommRing A] [CommRing A'] [CommRing B] (P : isChartPlace A N n) (P' : isChartPlace A' N n) φ φ' D
  (c : SquareMatrix N B) (J : SquareMatrix n B), P.withinBounds → P'.withinBounds → P.IsTransition φ P' φ' D c → (of fun b i => D i (φ' (P'.t b))) * J = 1 →
    (∀ c', P.IsTransition φ P' φ' D c' → c' = c) ∧ ∀ S : Subring B, φ.range ≤ S → φ'.range ≤ S → (∀ i, ∀ a ∈ S, D i a ∈ S) →
      (∀ i j, J i j ∈ S) → ∀ i j, c i j ∈ S ∧ c⁻¹ i j ∈ S
def PolynomialBoundOfLogDescent : Prop := ∀ (N n : ℕ) (B : Type) [CommRing B] (P' : isChartPlace B N n) 𝒬, P'.withinBounds → ∃ S : Finset B, ∀ (A : Type) [CommRing A]
  (φ : A →+* B), Function.Injective φ → (∀ a ∈ S, a ∈ φ.range) → (∀ i a, P'.d i (φ a) ∈ φ.range) → ∃ P : isChartPlace A N n, P.withinBounds ∧ P.Upper φ 𝒬 P'
def DefinesGroup {N l : ℕ} (H : Transfer4.WeightedLieData N l) (𝒬 : Finset (MvPolynomial (Fin N) ℤ)) : Prop := (∃ c, ∀ (k : Type) [Field k] [IsAlgClosed k],
    FiniteGrowthAlgebra.withinBounds c (⊤ : Subring k) → ∀ g : SquareMatrix N k, (g ∈ FiniteGrowthAlgebra.G H ⊤ ⊤ ↔ Lie.isAutomorphismMatrix H.L g ∧
      ∀ Q ∈ 𝒬, hbStep (Int.castRingHom k) g Q = MvPolynomial.map (Int.castRingHom k) Q) ∧ ∀ μ, g ∈ FiniteGrowthAlgebra.G H (FiniteGrowthAlgebra.hPrimeCase ⊤ μ) ⊤ ↔
        g ∈ FiniteGrowthAlgebra.G H ⊤ ⊤ ∧ ∀ i j, g i j ≠ 0 → H.wt i ⬝ᵥ μ = H.wt j ⬝ᵥ μ) ∧
  (∃ S : Finset (SquareMatrix N ℚ), ∀ g, Lie.isAutomorphismMatrix H.L g → ∃ δ ∈ S, ∃ k ∈ FiniteGrowthAlgebra.G H ⊤ ⊤, g = k * ratMatrixToComplex δ) ∧
  ∀ Z, ad H.L ℂ Z ^ 3 = 0 → Lie.truncatedExp H.L Z ∈ FiniteGrowthAlgebra.G H ⊤ ⊤
def existsInvariantPolynomials : Prop := ∀ N l (H : Transfer4.WeightedLieData N l), FiniteGrowthAlgebra.Std H → ∃ 𝒬, DefinesGroup H 𝒬
structure TaggedSlotIndex (s : GradedPairingData) {l : ℕ} (H : Transfer4.WeightedLieData s.N l) (μ : Fin l → ℤ) (𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)) : Prop where
  standard_statement : s.L = H.L ∧ FiniteGrowthAlgebra.Std H ∧ ∀ i, ((s.w i : ℕ) : ℤ) = 1 - H.wt i ⬝ᵥ μ
  inv : DefinesGroup H 𝒬
def ForAllBoundedTuples (Q : ∀ (s : GradedPairingData) {A : Type} [CommRing A], isChartPlace A s.N s.m → Finset (MvPolynomial (Fin s.N) ℤ) → Prop) : Prop :=
  ∀ (s : GradedPairingData) l (H : Transfer4.WeightedLieData s.N l) μ 𝒬 (A : Type) [CommRing A] [IsDomain A] [CharZero A] [Algebra.FiniteType ℤ A]
    (P : isChartPlace A s.N s.m), TaggedSlotIndex s H μ 𝒬 → P.withinBounds → (∀ ε : A →+* ℂ, ∃ g, EquivariantBasisChanges P 𝒬 ε g) → Q s P 𝒬
def SmoothImpliesReduced : Prop := ∀ (A R : Type) [CommRing A] [IsDomain A] [CommRing R] [Algebra A R], Algebra.Smooth A R → IsReduced R
def ConditionalRationalTorsionBound : Prop := ForAllBoundedTuples fun s {A} _ P 𝒬 => ∃ (N₀ : ℕ) (R : Type) (_ : CommRing R) (ι : A →+* R) (g₀ : SquareMatrix s.N R), 0 < N₀ ∧ ι.Smooth ∧
  EquivariantBasisChanges P 𝒬 ι g₀ ∧ ∀ (k : Type) [Field k] (x : A →+* k), (N₀ : k) ≠ 0 → (IsAlgClosed k → ∃ g, EquivariantBasisChanges P 𝒬 x g) ∧
    ∀ g, EquivariantBasisChanges P 𝒬 x g → ∃! y : R →+* k, y.comp ι = x ∧ g₀.map y = g
def smoothEtaleNeighborhoodExists : Prop := ∀ (A R k : Type) [CommRing A] [CommRing R] [Field k] (ι : A →+* R) (y : R →+* k) (p e : ℕ) [CharP k p], p.Prime →
  0 < e → ι.Smooth → (∀ r, y r ^ p ^ e = y r) → ∃ (R' : Type) (_ : CommRing R') (ψ : R →+* R') (y' : R' →+* k),
    (ψ.comp ι).Etale ∧ y'.comp ψ = y ∧ ∀ r, y' r ^ p ^ e = y' r
def BoundedFrameMatrixExists : Prop := ForAllBoundedTuples fun _ {_} _ P 𝒬 => etaleLiftsAtFinitePoints P 𝒬
def boundedFrameMatrixFromSmoothness : Prop := FiniteGrowthAlgebra.FrobeniusTwistedSurjectivity → ConditionalRationalTorsionBound → smoothEtaleNeighborhoodExists → BoundedFrameMatrixExists
def semisimpleGradingNormalForm : Prop := ∀ N (c : Fin N → SquareMatrix N ℂ) h, Lie c → (of fun i j => (c i * c j).trace).det ≠ 0 → continuous_ad c h ^ 3 = continuous_ad c h →
  (∀ z, continuous_ad c z * continuous_ad c h = 0 → z = 0) → ∃ (l : ℕ) (H : Transfer4.WeightedLieData N l) (μ : Fin l → ℤ) (g : SquareMatrix N ℂ), FiniteGrowthAlgebra.Std H ∧ IsUnit g ∧
    (∀ x, g * continuous_ad c x = ad H.L ℂ (g *ᵥ x) * g) ∧ g * continuous_ad c h = (diagonal fun i => ((-(H.wt i ⬝ᵥ μ) : ℤ) : ℂ)) * g
def polynomialClosureProperties : Prop := ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [StarAddMonoid E] [StarModule ℂ E] (n : ℕ)
  (ρ Q : E → Fin n → ℂ) v, AnalyticAt ℂ ρ v → Differentiable ℂ Q → (∀ᶠ u in 𝓝 v, ρ u ⬝ᵥ Q (star u) = 0) → ∀ u, ρ v ⬝ᵥ Q u = 0

section
variable {T : AuxiliaryBounds} (m : T.termModel)
def Val (A : Subgroup T.G) (x : T.X) (a : T.F) (c : ℂ) : Prop := ∃ j, ∃ f ∈ T.fixedPoints A, ∃ g ∈ T.fixedPoints A, T.extendedDegree j f ∧ T.extendedDegree j g ∧
  T.ev x g ≠ 0 ∧ T.φ a * T.ι g = T.ι f ∧ c * T.ev x g = T.ev x f
def encodedChartWitness (g : T.G) (π : T.F →+* T.F) : Prop := ∀ a, T.φ (π a) = T.ext (T.ρ g⁻¹).toRingEquiv (T.φ a)
def HasBoundedAnnihilatingPolynomial (x : T.X) : Prop := ∀ a c, Val ⊥ x a c → IsAlgebraic ℚ c
structure complementDigitSum (n : ℕ) where
  I : Fin (T.n + 1) → m.κ
  hn : n = T.n
  t : Fin n → T.F
  d : Fin n → Derivation ℤ T.F T.F
  ht : ∀ b, T.φ (t b) = T.ι (m.z (I (b.cast hn).succ)) / T.ι (m.z (I 0)) ∧ ∀ i, d i (t b) = if i = b then 1 else 0
structure SubringExtensionData (n : ℕ) extends complementDigitSum m n where
  e : ℕ
  u : T.R
  cs : Finset AlgNumbers
  A : Subring T.F
  hu : T.extendedDegree e u ∧ ∃ c ∈ m.χ, ∃ u', u = m.z (I 0) * m.J I * m.generatorMonomial c * u' ∧
    {u', m.J I} ⊆ (Subring.closure (algebraMap AlgNumbers T.R '' cs ∪ Set.range m.z) : Set T.R)
  hA : A.map T.φ = .closure (insert (T.ι (m.z (I 0)) ^ e / T.ι u)
    ((fun q => T.ι (algebraMap AlgNumbers T.R q)) '' cs ∪ Set.range fun i => T.ι (m.z i) / T.ι (m.z (I 0))))
  st : ∀ i, ∀ a ∈ A, d i a ∈ A
variable {m} {n : ℕ}
def complementDigitSum.Support2 (c : complementDigitSum m n) (x : T.X) : Prop := T.ev x (m.z (c.I 0) * m.J c.I) ≠ 0
def complementDigitSum.Has2 (c : complementDigitSum m n) {A : Subring T.F} {N : ℕ} (P : isChartPlace A N n) : Prop := ∀ b, P.t b = c.t b ∧ ∀ a, P.d b a = c.d b a
def SubringExtensionData.FieldInequalityAt (a : SubringExtensionData m n) (x : T.X) (ε : a.A →+* ℂ) : Prop := T.ev x a.u ≠ 0 ∧ ∀ f : a.A, Val m.Γ x f (ε f)
end
def DiscreteValueAndLogHeightBounds : Prop := ∀ T : AuxiliaryBounds, (∀ A x, ∃ (L : Subring T.F) (ε : L →+* ℂ), (∀ a c, Val A x a c ↔ ∃ h : a ∈ L, ε ⟨a, h⟩ = c) ∧
    ∀ a : L, ε a ≠ 0 → a.1⁻¹ ∈ L) ∧ (∀ g : T.G, ∃ π, encodedChartWitness g π ∧ ∀ x a c, Val ⊥ x (π a) c ↔ Val ⊥ (g • x) a c) ∧ ∀ (m : T.termModel) n,
  (n = T.n → ∀ x, ∃ c : complementDigitSum m n, c.Support2 x) ∧ ∀ c : complementDigitSum m n, (∀ (d : Derivation ℤ T.F T.F) a, d a = ∑ j, d (c.t j) * c.d j a) ∧
    ∀ x, c.Support2 x → ∀ i a z, Val m.Γ x a z → ∃ z', Val m.Γ x (c.d i a) z'
def jetCombinationExtension : Prop := ∀ (T : AuxiliaryBounds) (m : T.termModel) n (c : complementDigitSum m n) x (S : Finset T.F), c.Support2 x → (∀ a ∈ S, ∃ z, Val m.Γ x a z) →
  ∃ a : SubringExtensionData m n, a.tocomplementDigitSum = c ∧ T.ev x a.u ≠ 0 ∧ ∀ f ∈ S, f ∈ a.A
def DomainPointsHaveHermitianLifts : Prop := ∀ (T : AuxiliaryBounds) (m : T.termModel) n, (∀ a : SubringExtensionData m n, Algebra.FiniteType ℤ a.A ∧ (∀ x, T.ev x a.u ≠ 0 → ∃ ε, a.FieldInequalityAt x ε) ∧
    (a.u ≠ 0 → ∀ ε : a.A →+* ℂ, ∃ (σ : ℂ ≃+* ℂ) (x : T.X), a.FieldInequalityAt x (σ.toRingHom.comp ε))) ∧
  ∀ u : T.X → T.R, (∀ x, u x ∈ T.fixedPoints m.Γ ∧ T.ev x (u x) ≠ 0) → ∃ (r : ℕ) (x : Fin r → T.X), ∀ c ∈ m.χ,
    ∃ (k : ℕ) (b : Fin r → T.R), (∀ j, b j ∈ T.fixedPoints m.Γ) ∧ m.generatorMonomial c ^ k = ∑ j, b j * u (x j)

section
variable {T : AuxiliaryBounds} {D : Datum2} (o : TorsionExponents T D) (m : T.termModel) {s : GradedPairingData} {l : ℕ} (H : Transfer4.WeightedLieData s.N l)
  (𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)) (E₀ : Matrix (Fin s.N) (Fin D.n) ℂ)
structure FrameReduction extends SubringExtensionData m s.m where
  P : isChartPlace A s.N s.m
  ok : P.withinBounds ∧ tocomplementDigitSum.Has2 P ∧ etaleLiftsAtFinitePoints P 𝒬
  E : Vec2 D.n ℝ → Matrix (Fin s.N) (Fin D.n) ℂ
  fr : ∀ x ε, toSubringExtensionData.FieldInequalityAt x ε → (∃ g, EquivariantBasisChanges P 𝒬 ε g) ∧ (∀ g, IsCompatibleGauge P ε g → Frame s (o.pr x) (g * E (o.pr x)) ∧
      (EquivariantBasisChanges P 𝒬 ε g → ∃ k ∈ FiniteGrowthAlgebra.G H ⊤ (⊤ : Subring ℂ), g * E (o.pr x) = k * E₀)) ∧
    (∀ γ ∈ m.Γ, E (o.pr (γ • x)) * ratMatrixToComplex (o.mat γ) = E (o.pr x)) ∧
    (HasBoundedAnnihilatingPolynomial x → ∀ a, LinearGroup.IsKilledByAd D (o.pr x) a → ∀ i, IsAlgebraic ℚ ((E (o.pr x) *ᵥ permutationTags (countable_algebraicClosure_rat a)) i))
  arithmetic_action_preserves_curve : ∀ x w, T.ev x u ≠ 0 → D.LocalModelGrowth w → w 0 = o.pr x → ∃ ε : ℂ → A →+* ℂ, ∀ᶠ z in 𝓝 (0 : ℂ), toSubringExtensionData.FieldInequalityAt (o.sec (w z)) (ε z) ∧
    (∀ a, HasDerivAt (ε · a) (∑ j, deriv (ε · (P.t j)) z * ε z (P.d j a)) z) ∧ ∀ i k, HasDerivAt (fun z => E (w z) i k)
      (((∑ j, deriv (ε · (P.t j)) z • (P.Γ j).map (ε z)) * E (w z)) i k) z
variable {o m H 𝒬 E₀}
def IsBoundedIsogeny (a b : FrameReduction o m H 𝒬 E₀) : Prop := ∀ g π, encodedChartWitness g π → ∃ c, a.P.IsTransition a.A.subtype b.P (π.comp b.A.subtype) a.d c ∧
  ∀ x, T.ev x a.u ≠ 0 → T.ev (g • x) b.u ≠ 0 → ∃ c₀ : SquareMatrix s.N ℂ, (∀ i j, Val ⊥ x (c i j) (c₀ i j)) ∧
    b.E (o.pr (g • x)) * ratMatrixToComplex (o.mat g) = c₀ * a.E (o.pr x)
end
def ForAllModels2 (Q : ∀ {T : AuxiliaryBounds} {D : Datum2}, TorsionExponents T D → T.termModel → Prop) : Prop :=
  ∀ (T : AuxiliaryBounds) (D : Datum2) (o : TorsionExponents T D) (C : D.ThetaFamilyData) m, Is o 1 C 3 m → Q o m
def ExpansionWitness : Prop := ForAllModels2 fun {T D} o m => ∃ (s : GradedPairingData) (l : ℕ) (H : Transfer4.WeightedLieData s.N l), ∃ μ 𝒬 E₀, ∃ (r : ℕ) (a : Fin r → FrameReduction o m H 𝒬 E₀),
  TaggedSlotIndex s H μ 𝒬 ∧ (∀ x, D.IsSpecialPoint (o.pr x) → HasBoundedAnnihilatingPolynomial x) ∧ (∀ i j, IsBoundedIsogeny (a i) (a j)) ∧ ∀ c ∈ m.χ,
    ∃ (k : ℕ) (b : Fin r → T.R), (∀ j, b j ∈ T.fixedPoints m.Γ) ∧ m.generatorMonomial c ^ k = ∑ j, b j * (a j).u

end PureShimura2.matrixSubring2
