/- Reading edition
Defines valuation budgets of ℚ-divisors, comparability up to scalars, valuation-bounded
lattices, flag steps for monomial orders, local lattice data and quantifier wrappers for a
function-field height and volume argument.
-/

import P.SurfaceInequalities.V.ValuativeIntersectionAndLatticeBounds

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.budget7

open Module ValuedFunctionFields IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

variable (L Ω : Type) {K F : Type} [Field L] [Field Ω] [Field K] [Field F] [Algebra L Ω] [Algebra Ω K]

def divisorValue (D : RationalDivisor K) (V : ValuationSubring K) : V.ValueGroup := V.valuation (Classical.epsilon (RepresentsDivisorValuation D V))

def MutuallyComparable (D D' : RationalDivisor K) : Prop := ∀ V, Over L Ω V → divisorValue D V = divisorValue D' V

def LinearlyEquivalent (D D' : RationalDivisor K) : Prop := ∃ s : K, s ≠ 0 ∧ ∀ V, Over L Ω V → divisorValue D V = V.valuation s * divisorValue D' V

def HasNonzero2 (S : Finset F) : Prop := ∃ s ∈ S, s ≠ 0

abbrev MonomialOrd (σ : Type) := MonomialOrder.{0, 0} σ

section Lattice

variable {W σ : Type} [AddCommGroup W] [Module K W]

def boundedSpan (V : ValuationSubring K) (γ : V.ValueGroup) (G : Set W) : AddSubgroup W :=
  .closure {w | ∃ c : K, ∃ g ∈ G, V.valuation c ≤ γ ∧ w = c • g}

def IsLeadingDivisor (G : Finset W) (A : Submodule K W) (w : W) (M : RationalDivisor K) : Prop := w ∉ A ∧ ∀ V, Over L Ω V → ∀ a : K,
  (∃ z ∈ A, a • w + z ∈ boundedSpan V 1 (G : Set W)) ↔ V.valuation a ≤ divisorValue M V

def varPrecedes (o : MonomialOrd σ) (i j : σ) : Prop := Finsupp.single i 1 ≺[o] Finsupp.single j 1

def IsLeadingDivisorBasis (o : MonomialOrd σ) (G : Finset W) (e : Basis σ K W) (M : σ → RationalDivisor K) : Prop :=
  ∀ i, IsLeadingDivisor L Ω G (.span K (e '' {j | varPrecedes o j i})) (e i) (M i)

structure Compatibility2 (B : RationalDivisor K →ₗ[ℚ] RationalDivisor K →ₗ[ℚ] ℝ) (G : Finset W) (D : RationalDivisor K) (c : Submodule K W → RationalDivisor K)
    (ch : Submodule K W → ℝ) : Prop where
  span : Submodule.span K (G : Set W) = ⊤
  bot : c ⊥ = 0 ∧ ch ⊥ = 0
  step : ∀ A w M, IsLeadingDivisor L Ω G A w M →
    LinearlyEquivalent L Ω (c (A ⊔ K ∙ w) - c A) (M - D) ∧ ch (A ⊔ K ∙ w) - ch A = B (M - D) (M - D)

def toMvPolynomial3 (e : Basis σ K W) : W →ₗ[K] MvPolynomial σ K := e.constr K X

def AdmissibleAction (G : Finset W) (e : Basis σ K W) (m : ℕ) (D : RationalDivisor K) (V : ValuationSubring K) (φ : MvPolynomial σ K) : Prop :=
  φ ∈ boundedSpan V (divisorValue D V) ((toMvPolynomial3 e '' (G : Set W)) ^ m)

def mono [Fintype σ] (M : σ → RationalDivisor K) (α : σ →₀ ℕ) : RationalDivisor K := ∑ i, (α i : ℚ) • M i

def VolumeUpperBound [Fintype σ] (o : MonomialOrd σ) (m : ℕ) (I : Finset (σ →₀ ℕ)) : Prop :=
  ∀ α ∈ I, ∑ i, α i = m ∧ ∀ β : σ →₀ ℕ, ∑ i, β i = m → β ≺[o] α → β ∈ I

end Lattice

variable (K) in
def finsetDivisor [Algebra F K] (S : Finset F) : RationalDivisor K := localSelection (algebraMap F K ∘ fun s : S => (s : F))

variable (K) in
def listPoleDivisor [Algebra F K] (l : List F) : RationalDivisor K := (l.map fun u => finsetDivisor K {1, u}).sum

def AllNonconstant [Algebra Ω F] (l : List F) : Prop := ∀ u ∈ l, ∀ c : Ω, u ≠ algebraMap Ω F c

def LeadingTermFamily {W σ : Type} [AddCommGroup W] [Module K W] [Algebra F K] (o : MonomialOrd σ) (G : Finset W)
    (e : Basis σ K W) (M : σ → RationalDivisor K) (E : RationalDivisor K) (H : σ → Finset (σ →₀ F)) : Prop := ∀ i,
  (∀ h ∈ H i, (∀ j, varPrecedes o i j → h j = 0) ∧ ∀ V, Over L Ω V →
    h.sum (fun j a => algebraMap F K a • e j) ∈ boundedSpan V (divisorValue E V) (G : Set W)) ∧
  HasNonzero2 ((H i).image (· i)) ∧ MutuallyComparable L Ω (finsetDivisor K ((H i).image (· i))) (M i + E)

variable (F) in
def IsPrincipalDifference [Algebra F K] (N : RationalDivisor K) : Prop := ∃ S T : Finset F, HasNonzero2 S ∧ HasNonzero2 T ∧ MutuallyComparable L Ω N (finsetDivisor K S - finsetDivisor K T)

variable (F) in
def boundedElements [Algebra F K] (N : RationalDivisor K) (V : ValuationSubring K) : Set F := {a | V.valuation (algebraMap F K a) ≤ divisorValue N V}

variable {L Ω}

def IsLocallyApproximable (b : Valuation Ω ℝ≥0) (V : ValuationSubring K) : Prop := ∀ a, b a ≤ 1 → algebraMap Ω K a ∈ V

variable {t : Ω} {Y : Type} [AddCommGroup Y] [Module Ω Y]

def NormBallContained (Λ : ValuationSubring K → Set Y) (ν : NormalizedPlace L t → Y → ℝ≥0) (U : Submodule Ω Y) : Prop :=
  HasGaloisOrthonormalBasis ν U ∧ ∀ (b : NormalizedPlace L t) V, IsLocallyApproximable b.1 V → ∀ φ ∈ U, ν b φ ≤ 1 → φ ∈ Λ V

def IsUnitBounded (ν : NormalizedPlace L t → Y → ℝ≥0) (U : Submodule Ω Y) (S : Set Y) : Prop := ∀ s ∈ S, s ∈ U ∧ ∀ b, ν b s ≤ 1

variable (Ω) in
def IsLatticeFamily (Λ : ValuationSubring K → Set Y) : Prop := ∀ V, 0 ∈ Λ V ∧ (∀ φ ∈ Λ V, ∀ ψ ∈ Λ V, φ + ψ ∈ Λ V) ∧
  ∀ c : Ω, algebraMap Ω K c ∈ V → ∀ φ ∈ Λ V, c • φ ∈ Λ V

def weightedSupNorm2 {J : Type} [Fintype J] (l : J → NormalizedPlace L t → ℝ≥0) (b : NormalizedPlace L t) (z : J → Ω) : ℝ≥0 :=
  Finset.univ.sup fun j => b.1 (z j) / l j b

def IsRealizedWeight (l : NormalizedPlace L t → ℝ≥0) : Prop := (∀ b, ∃ c : Ω, c ≠ 0 ∧ b.1 c = l b) ∧ IsAdmissiblePlaceFunction fun b => size2 (l b)

variable [Algebra Ω F] [Algebra F K]

variable (L) in
def IsFiltrationCompatible {ι : Type} [LinearOrder ι] (Λ : ValuationSubring K → Set Y) (p : ι → Y →ₗ[Ω] F) (N : ι → RationalDivisor K) : Prop :=
  ∀ V, Over L Ω V → ∀ φ ∈ Λ V, ((∀ i, p i φ = 0) → φ = 0) ∧ ∀ i, (∀ j, i < j → p j φ = 0) → p i φ ∈ boundedElements F (N i) V

variable (L Ω F) in
structure SectionFamilyProperties [Module F Y] {ι : Type} (Λ : RationalDivisor K → ValuationSubring K → Set Y) (N : ι → RationalDivisor K) : Prop where
  of_mutually_comparable : ∀ D D', MutuallyComparable L Ω D D' → ∀ V, Over L Ω V → Λ D V = Λ D' V
  down : ∀ D (u : F) V φ, φ ∈ Λ (D + finsetDivisor K {1, u}) V → u • φ ∈ Λ (D + finsetDivisor K {1, u}) V → φ ∈ Λ D V
  up : ∀ D (u : F) V, ∀ φ ∈ Λ D V, ∀ ψ ∈ Λ D V, φ + u • ψ ∈ Λ (D + finsetDivisor K {1, u}) V
  orderedProjections : ∃ (_ : LinearOrder ι) (p : ι → Y →ₗ[Ω] F), ∀ D, IsFiltrationCompatible L (Λ D) p fun i => N i + D

variable (F) in
def boundedPolynomials2 {W σ : Type} [AddCommGroup W] [Module K W] (G : Finset W) (e : Basis σ K W) (m : ℕ) (I : Finset (σ →₀ ℕ))
    (D : RationalDivisor K) (V : ValuationSubring K) : Set (MvPolynomial σ F) :=
  {φ | φ.support ⊆ I ∧ AdmissibleAction G e m D V (map (algebraMap F K) φ)}

@[reducible] def weightedOrder3 {σ : Type} (o : MonomialOrd σ) (I : Finset (σ →₀ ℕ)) : LinearOrder I :=
  LinearOrder.lift' (fun α => o.toSyn α.1) fun _ _ h => Subtype.ext (o.toSyn.injective h)

variable (K) in
def level2 {J : Type} [Fintype J] (S₀ : Finset F) (S : J → Finset F) (α : J →₀ ℕ) : RationalDivisor K :=
  finsetDivisor K S₀ + mono (fun j => finsetDivisor K (S j)) α

def productSet2 {J : Type} [Fintype J] (S₀ : Finset F) (S : J → Finset F) (α : J →₀ ℕ) : Finset F := S₀ * ∏ j, S j ^ α j

variable (Ω) in
def divisorOfFinset (S : Finset F) : Divisor2 Ω F := poleDivisor Ω fun s : S => (s : F)

variable (L) in
def ReductionChart (S : Finset F) (a : F) (Z : Finset (Place5 Ω F)) : Prop := a ≠ 0 ∧
  (∃ l : S → L, a = ∑ s : S, mapConstant Ω (l s) * (s : F)) ∧ principalDivisor Ω a + divisorOfFinset Ω S = ∑ P ∈ Z, Finsupp.single P 1

variable (Ω) in
def IsAdmissible9 (S₀ S : Finset F) : Prop := HasNonzero2 S₀ ∧ HasNonzero2 S ∧ Submodule.span Ω (S₀ : Set F) = riemannRochSpace2 Ω (divisorOfFinset Ω S₀) ∧
  0 < (divisorOfFinset Ω S).indexWeight ∧ 2 * (genus2 Ω F : ℤ) + (divisorOfFinset Ω S).indexWeight ≤ (divisorOfFinset Ω S₀).indexWeight

variable (t) (y : F) (B : RationalDivisor K →ₗ[ℚ] RationalDivisor K →ₗ[ℚ] ℝ)

variable (Ω) in
def scaledIntersection (N N' : RationalDivisor K) : ℝ := finrank Ω⟮y⟯ F * B N N'

def fiberEulerCharacteristic (N : RationalDivisor K) : ℝ := scaledIntersection Ω y B (eval2 K t) N + 1 - genus2 Ω F

variable (L)

def IsHighDegreeRepresentable (N : RationalDivisor K) : Prop := IsPrincipalDifference L Ω F N ∧ 2 * (genus2 Ω F : ℝ) ≤ scaledIntersection Ω y B (eval2 K t) N

def HasWitness {ι : Type} [Fintype ι] (Λ : ValuationSubring K → Set Y) (N : ι → RationalDivisor K) (a : ℝ) : Prop :=
  ∃ (ν : NormalizedPlace L t → Y → ℝ≥0) (U : Submodule Ω Y), NormBallContained Λ ν U ∧ (finrank Ω U : ℝ) = ∑ i, fiberEulerCharacteristic t y B (N i) ∧
    ∑ i, scaledIntersection Ω y B (N i) (N i) / 2 - a ≤ avgLogCovolume ν U

variable {L t}

structure Loc (E : RationalDivisor K → Divisor2 Ω F) (l : RationalDivisor K → Place5 Ω F → NormalizedPlace L t → ℝ≥0) : Prop where
  add : ∀ N N' N'', IsPrincipalDifference L Ω F N → IsPrincipalDifference L Ω F N' → MutuallyComparable L Ω N'' (N + N') → E N'' = E N + E N' ∧ l N'' = l N * l N'
  cl : ∀ S, HasNonzero2 S → E (finsetDivisor K S) = divisorOfFinset Ω S ∧ ∀ P b, l (finsetDivisor K S) P b = localizationAt (fun s : S => (s : F)) P b.1
  size : ∀ N, IsPrincipalDifference L Ω F N → ∀ P, IsRealizedWeight (l N P)
  deg : ∀ N, IsPrincipalDifference L Ω F N → scaledIntersection Ω y B (eval2 K t) N = (E N).indexWeight
  val : ∀ N, IsPrincipalDifference L Ω F N → ∀ (b : NormalizedPlace L t) a, (∀ V, IsLocallyApproximable b.1 V → a ∈ boundedElements F N V) →
    a ∈ riemannRochSpace2 Ω (E N) ∧ ∀ P, b.1 (P.val (a * P.uniformizer5 ^ E N P)) ≤ l N P b

def Base : Prop := FunctionFieldInputs ∧ NormMeanDegreeAxioms

def ForAllTranscendentalElements (p : ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω], Ω → Prop) : Prop :=
  ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), FunctionFieldBase L t → p L Ω t

def ForAllIntersectionPairings (p : ∀ (L Ω K : Type) [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K], Ω → K →
    (RationalDivisor K →ₗ[ℚ] RationalDivisor K →ₗ[ℚ] ℝ) → Prop) : Prop :=
  ForAllFieldTowers fun L Ω K _ _ _ _ _ t x => ∀ B, IsIntersectionPairing L t x B → p L Ω K t x B

def forAllCurveFunctionFields (p : ∀ (L Ω K F : Type) [Field L] [Field Ω] [Field K] [Field F] [Algebra L Ω] [Algebra Ω K]
    [Algebra Ω F] [Algebra F K], Ω → F → (RationalDivisor K →ₗ[ℚ] RationalDivisor K →ₗ[ℚ] ℝ) → Prop) : Prop :=
  ForAllIntersectionPairings fun L Ω K _ _ _ _ _ t x B => ∀ (F : Type) [Field F] [Algebra Ω F] [Algebra F K] [IsScalarTower Ω F K]
    [IsCurveFunctionField Ω F] (y : F), algebraMap F K y = x → p L Ω K F t y B

end ArithmeticCore.BogomolovMiyaokaYauTheory.budget7
