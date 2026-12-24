/- Reading edition
Defines bounded integrality certificates, valued points and algebraic ratio closure rules,
and states search, dichotomy and uniform bound propositions relating mean logarithmic
height gaps between even and odd coordinates to certificates.
-/

import P.Vojta.C.ComplexDefinabilityInterfaceStatements
import P.Arithmetic.N.NormMeanAndDegreeAxiomBundles
import P.Arithmetic.C.CurveFunctionFieldStatementCatalog

noncomputable section

namespace ArithmeticCore.Vojta

open MvPolynomial V.SchemeSetting2 SearchHeights2 Encodable Module ValuedFunctionFields
open scoped Classical

section
variable {k : Type} [Field k]

def ApproximationCondition (N : ℕ) (y : k) (z : ℕ → k) : Prop := ∃ M ≤ N, ∃ q : SignedPolynomialCode, encode q ≤ N ∧ (M + 1 : ℕ) * y = q.val (prepend y⁻¹ z)

variable (r : ℕ) (x : ℕ → k)

def truncateCoordinates (i : ℕ) : k := if i < 2 * r then x i else 0

def HasNonzeroEvenAndOddCoordinates : Prop := (∃ i < r, x (2 * i) ≠ 0) ∧ ∃ i < r, x (2 * i + 1) ≠ 0

def HasBoundedScaledRatios (m n N : ℕ) : Prop := ∃ f ≠ (0 : k), ∀ i < r, ∀ j ≤ 2 * r, ∀ l < r, x (2 * i) * prepend 1 x j = 0 ∨
  ApproximationCondition N (f * x (2 * l + 1) ^ (m * n + 1) / (x (2 * i) ^ (m * n) * prepend 1 x j ^ n)) fun u =>
    if u % 2 = 0 then truncateCoordinates r x u / x (2 * i) else prepend 1 (truncateCoordinates r x) (u / 2) / prepend 1 x j

def oddIntegralityCertificate (n N : ℕ) (γ : ℕ → k) (τ : k) : Prop := ∃ f ≠ (0 : k), ∀ l < r, ∀ i < r, ∀ e ≤ 1, x (2 * l + 1) = 0 ∨
  ApproximationCondition N (f * x (2 * i) ^ n * τ ^ e / x (2 * l + 1) ^ n) fun u =>
    if u % 2 = 0 then γ (u / 2) else truncateCoordinates r x u / x (2 * l + 1)

end

def logSupFirstMoment (L : Type) {Ω ι : Type} [Field L] [Field Ω] [Algebra L Ω] (τ : Ω) (a : ι → Ω) : ℝ :=
  mean2 fun b : NormalizedPlace L τ => Real.log (⨆ i, (b.1 (a i) : ℝ))

def Proj (E : List SignedPolynomialCode) (r : ℕ) (x : ℕ → ℂ) : Prop := ∃ y : ℕ → ℂ, HasAuxiliarySolution E fun i => if i < 2 * r then x i else y i

def searchCertificateExists (E : List SignedPolynomialCode) (r n N : ℕ) : Prop := ∃ (γ : ℕ → ℂ) (p : SignedPolynomialCode), encode p ≤ N ∧
  (∃ τ, p.val (prepend τ γ) ≠ 0) ∧ ∀ τ, p.val (prepend τ γ) ≠ 0 → ∃ x, Proj E r x ∧ HasNonzeroEvenAndOddCoordinates r x ∧ oddIntegralityCertificate r x n N γ τ

def forallDownwardClosedFields (p : ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω], Ω → Prop) : Prop :=
  ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (τ : Ω), FunctionFieldBase L τ → p L Ω τ

structure IntegralityBoundAxioms : Prop where
  mono {k : Type} [Field k] {N N' : ℕ} {y : k} {z} : N ≤ N' → ApproximationCondition N y z → ApproximationCondition N' y z
  map {k k' : Type} [Field k] [Field k'] (σ : k →+* k') {N : ℕ} {y : k} {z} : ApproximationCondition N (σ y) (σ ∘ z) ↔ ApproximationCondition N y z
  ex {k : Type} [Field k] [CharZero k] (y : k) (z : ℕ → k) : IsIntegral (Algebra.adjoin ℚ (Set.range z)) y ↔
    ∃ N, ApproximationCondition N y z
  le {k : Type} [Field k] {N : ℕ} {y : k} {z} (v : AbsoluteValue k ℝ) : ApproximationCondition N y z → (∀ u, v (z u) ≤ 1) →
    v (N + 1).factorial * v y ≤ (N + 2).factorial ∧ (IsNonarchimedean v → v (N + 1).factorial * v y ≤ 1)

def evenDominanceDichotomy : Prop := ∀ (r m : ℕ) (x : ℕ → ℂ), HasNonzeroEvenAndOddCoordinates r x → (∃ n N, HasBoundedScaledRatios r x m n N) ∨ ¬forallDownwardClosedFields fun L Ω _ _ _ τ =>
  ∀ x' : ℕ → Ω, MutuallyComparable (truncateCoordinates r x) x' → logSupFirstMoment L τ (fun i : Fin r => x' (2 * i + 1)) ≤ logSupFirstMoment L τ fun i : Fin r => x' (2 * i)

def heightGap_gives_certificate : Prop := forallDownwardClosedFields fun L Ω _ _ _ τ => ∀ (r : ℕ) (x : ℕ → Ω), HasNonzeroEvenAndOddCoordinates r x →
  logSupFirstMoment L τ (fun i : Fin r => x (2 * i)) < logSupFirstMoment L τ (fun i : Fin r => x (2 * i + 1)) →
    ∃ (n N : ℕ) (γ : ℕ → L), oddIntegralityCertificate r x n N (fun i => algebraMap L Ω (γ i)) τ

def certificate_gives_heightGap : Prop := forallDownwardClosedFields fun L Ω _ _ _ τ => ∀ (r n N : ℕ) (x : ℕ → Ω) (γ : ℕ → L), HasNonzeroEvenAndOddCoordinates r x →
  oddIntegralityCertificate r x n N (fun i => algebraMap L Ω (γ i)) τ →
    logSupFirstMoment L τ (fun i : Fin r => x (2 * i)) < logSupFirstMoment L τ fun i : Fin r => x (2 * i + 1)

def ExistsLevelDownwardClosedSubfield : Prop := ∀ (γ : ℕ → ℂ) (τ : ℂ), Transcendental (IntermediateField.adjoin ℚ (Set.range γ)) τ →
  ∃ L : Subfield ℂ, FunctionFieldBase L τ ∧ ∀ i, γ i ∈ L

structure SearchDefinability : Prop where
  proj : IsDiophantineRel fun (a : List SignedPolynomialCode × ℕ) x => Proj a.1 a.2 x
  recursive : IsDiophantineRel fun (r : ℕ) x => HasNonzeroEvenAndOddCoordinates r x
  pos : IsDiophantineRel fun (a : ℕ × ℕ × ℕ × ℕ) x => HasBoundedScaledRatios a.1 x a.2.1 a.2.2.1 a.2.2.2
  neg : IsDiophantineRel fun (a : List SignedPolynomialCode × ℕ × ℕ × ℕ) z => ∃ x, Proj a.1 a.2.1 x ∧ HasNonzeroEvenAndOddCoordinates a.2.1 x ∧
    oddIntegralityCertificate a.2.1 x a.2.2.1 a.2.2.2 (fun i => z (i + 1)) (z 0)
  searchSpec : IsDiophantineRel fun (a : List SignedPolynomialCode × ℕ × ℕ × ℕ) _ => searchCertificateExists a.1 a.2.1 a.2.2.1 a.2.2.2

def searchTerminates : Prop := ∀ (E : List SignedPolynomialCode) (r m : ℕ) (x : ℕ → ℂ), Proj E r x → HasNonzeroEvenAndOddCoordinates r x →
  ∃ n N, HasBoundedScaledRatios r x m n N ∨ searchCertificateExists E r n N

def uniformSearchBound : Prop := ∃ W : ℕ → ℕ, ShiftChainCondition W ∧ ∀ (E : List SignedPolynomialCode) (r m : ℕ), (∀ (L : Subfield ℂ) (τ : ℂ), FunctionFieldBase L τ →
  ∀ x, Proj E r x → HasNonzeroEvenAndOddCoordinates r x → logSupFirstMoment L τ (fun i : Fin r => x (2 * i + 1)) ≤ logSupFirstMoment L τ fun i : Fin r => x (2 * i)) →
    ∀ x, Proj E r x → HasNonzeroEvenAndOddCoordinates r x → ∃ n, HasBoundedScaledRatios r x m n (W (encode E + r + m))

structure ValuedPoint (V : Type) : Type 1 where
  k : Type
  [field : Field k]
  φ : V → k
  v : AbsoluteValue k ℝ

attribute [instance] ValuedPoint.field

section
variable {P : Type} [HasSize P] (V : P → Type)

structure IsRegularFamily2 (φ : ∀ π (τ : ValuedPoint (V π)), τ.k) : Prop where
  map : ∀ π (τ τ' : ValuedPoint (V π)) (σ : τ.k →+* τ'.k), τ'.φ = σ ∘ τ.φ → φ π τ' = σ (φ π τ)
  liftData5 : IsDefinableValue ((GaussianRayAgreement.base_proof P).adjoinCoordinates V) fun π x => φ π ⟨ℂ, x.2, .trivial⟩

def IsAlgebraicFamily (I : P → Type) (φ : ∀ π (τ : ValuedPoint (V π)), I π → τ.k) : Prop :=
  IsAdmissible8 I ∧ IsRegularFamily2 (fun p : Σ π, I π => V p.1) fun p τ => φ p.1 τ p.2

def IsRatioOfValuationSuprema (f : ∀ π, ValuedPoint (V π) → ℝ) : Prop := ∃ I J S T, IsAlgebraicFamily V I S ∧ IsAlgebraicFamily V J T ∧ ∀ π τ, T π τ ≠ 0 ∧
  f π τ = (⨆ i, τ.v (S π τ i)) / ⨆ j, τ.v (T π τ j)

def IsLogRatioDefinable (f : ∀ π, ValuedPoint (V π) → ℝ) : Prop := ∃ I J S T, ∃ n : P → ℕ, ShiftChainCondition n ∧ IsAlgebraicFamily V I S ∧ IsAlgebraicFamily V J T ∧ ∀ π τ,
  S π τ ≠ 0 ∧ T π τ ≠ 0 ∧ (n π + 1) * f π τ = Real.log (⨆ i, τ.v (S π τ i)) - Real.log (⨆ j, τ.v (T π τ j))

def HasUniformBoxBound {V κ : Type} (a : κ → V) (R : (V → ℂ) → Prop) : Prop := ∀ c, {y | R y ∧ y ∘ a = c}.Countable

end

def ForallComputablePullback {P : Type} [HasSize P] (J : P → Type) (p : ∀ (P' : Type) [HasSize P'] (ρ : P' → P), (∀ π, J (ρ π)) → Prop) :
    Prop := ∀ (P' : Type) [HasSize P'] (ρ : P' → P), ShiftChainCondition ρ → ∀ j, p P' ρ j

structure AlgebraicClosureRules : Prop where
  pull {P P' : Type} [HasSize P] [HasSize P'] {V : P → Type} {φ} {ρ : P' → P} : IsRegularFamily2 V φ → ShiftChainCondition ρ →
    IsRegularFamily2 (fun π => V (ρ π)) fun π => φ (ρ π)
  atom {P : Type} [HasSize P] {V : P → Type} (a : ∀ π, V π) : IsRegularFamily2 V fun π τ => τ.φ (a π)
  nat {P : Type} [HasSize P] {V : P → Type} {n : P → ℕ} : ShiftChainCondition n → IsRegularFamily2 V fun π _ => n π
  zero {P : Type} [HasSize P] {V : P → Type} : IsRegularFamily2 V fun _ _ => 0
  one {P : Type} [HasSize P] {V : P → Type} : IsRegularFamily2 V fun _ _ => 1
  add {P : Type} [HasSize P] {V : P → Type} {f g} : IsRegularFamily2 V f → IsRegularFamily2 V g → IsRegularFamily2 V fun π τ => f π τ + g π τ
  sub {P : Type} [HasSize P] {V : P → Type} {f g} : IsRegularFamily2 V f → IsRegularFamily2 V g → IsRegularFamily2 V fun π τ => f π τ - g π τ
  mul {P : Type} [HasSize P] {V : P → Type} {f g} : IsRegularFamily2 V f → IsRegularFamily2 V g → IsRegularFamily2 V fun π τ => f π τ * g π τ
  div {P : Type} [HasSize P] {V : P → Type} {f g} : IsRegularFamily2 V f → IsRegularFamily2 V g → IsRegularFamily2 V fun π τ => f π τ / g π τ
  pow {P : Type} [HasSize P] {V : P → Type} {f} {n : P → ℕ} : IsRegularFamily2 V f → ShiftChainCondition n → IsRegularFamily2 V fun π τ => f π τ ^ n π
  cases {P : Type} [HasSize P] {V : P → Type} {f : ∀ π (τ : ValuedPoint (V π)), τ.k} (p : P → Prop) :
    (IsRegularFamily2 (fun π : {π // p π} => V π.1) fun π => f π.1) → (IsRegularFamily2 (fun π : {π // ¬p π} => V π.1) fun π => f π.1) → IsRegularFamily2 V f
  elim {P : Type} [HasSize P] {V I J : P → Type} {f : ∀ π (τ : ValuedPoint (V π)), I π ⊕ J π → τ.k} (j : ∀ π, I π ⊕ J π) :
    (ForallComputablePullback I fun _ _ ρ i => IsRegularFamily2 (fun π => V (ρ π)) fun π τ => f (ρ π) τ (.inl (i π))) →
    (ForallComputablePullback J fun _ _ ρ i => IsRegularFamily2 (fun π => V (ρ π)) fun π τ => f (ρ π) τ (.inr (i π))) → IsRegularFamily2 V fun π τ => f π τ (j π)
  ite {P : Type} [HasSize P] {V I : P → Type} {S f g} : IsAlgebraicFamily V I S → IsRegularFamily2 V f → IsRegularFamily2 V g →
    IsRegularFamily2 V fun π τ => if S π τ = 0 then f π τ else g π τ
  prod {P : Type} [HasSize P] {V I : P → Type} [∀ π, Fintype (I π)] {S} : IsAlgebraicFamily V I S → IsRegularFamily2 V fun π τ => ∏ i, S π τ i
  det {P : Type} [HasSize P] {V : P → Type} {n : P → ℕ} {M : ∀ π (τ : ValuedPoint (V π)), Matrix (Fin (n π)) (Fin (n π)) τ.k} :
    ShiftChainCondition n → (ForallComputablePullback (fun π => Fin (n π) × Fin (n π)) fun _ _ ρ j =>
      IsRegularFamily2 (fun π => V (ρ π)) fun π τ => M (ρ π) τ (j π).1 (j π).2) → IsRegularFamily2 V fun π τ => (M π τ).det

structure RatioClosureRules : Prop where
  pull {P P' : Type} [HasSize P] [HasSize P'] {V : P → Type} {f} {ρ : P' → P} : IsRatioOfValuationSuprema V f → ShiftChainCondition ρ →
    IsRatioOfValuationSuprema (fun π => V (ρ π)) fun π => f (ρ π)
  atom {P : Type} [HasSize P] {V : P → Type} {f} : IsRegularFamily2 V f → IsRatioOfValuationSuprema V fun π τ => τ.v (f π τ)
  zero {P : Type} [HasSize P] {V : P → Type} : IsRatioOfValuationSuprema V fun _ _ => 0
  one {P : Type} [HasSize P] {V : P → Type} : IsRatioOfValuationSuprema V fun _ _ => 1
  mul {P : Type} [HasSize P] {V : P → Type} {f g} : IsRatioOfValuationSuprema V f → IsRatioOfValuationSuprema V g → IsRatioOfValuationSuprema V fun π τ => f π τ * g π τ
  inv {P : Type} [HasSize P] {V : P → Type} {f} : IsRatioOfValuationSuprema V f → IsRatioOfValuationSuprema V fun π τ => (f π τ)⁻¹
  pow {P : Type} [HasSize P] {V : P → Type} {f} {n : P → ℕ} : IsRatioOfValuationSuprema V f → ShiftChainCondition n → IsRatioOfValuationSuprema V fun π τ => f π τ ^ n π
  max {P : Type} [HasSize P] {V : P → Type} {f g} : IsRatioOfValuationSuprema V f → IsRatioOfValuationSuprema V g → IsRatioOfValuationSuprema V fun π τ => max (f π τ) (g π τ)
  elim {P : Type} [HasSize P] {V I J : P → Type} {f : ∀ π, ValuedPoint (V π) → I π ⊕ J π → ℝ} (j : ∀ π, I π ⊕ J π) :
    (ForallComputablePullback I fun _ _ ρ i => IsRatioOfValuationSuprema (fun π => V (ρ π)) fun π τ => f (ρ π) τ (.inl (i π))) →
    (ForallComputablePullback J fun _ _ ρ i => IsRatioOfValuationSuprema (fun π => V (ρ π)) fun π τ => f (ρ π) τ (.inr (i π))) → IsRatioOfValuationSuprema V fun π τ => f π τ (j π)
  many {P : Type} [HasSize P] {V I : P → Type} {f : ∀ π, ValuedPoint (V π) → I π → ℝ} : IsAdmissible8 I →
    (ForallComputablePullback I fun _ _ ρ i => IsRatioOfValuationSuprema (fun π => V (ρ π)) fun π τ => f (ρ π) τ (i π)) → (IsRatioOfValuationSuprema V fun π τ => ⨆ i, f π τ i) ∧
      (IsRatioOfValuationSuprema V fun π τ => ⨅ i, f π τ i) ∧ ∀ s : ∀ π, Finset (I π), IsRatioOfValuationSuprema V fun π τ => ∏ i ∈ s π, f π τ i

structure LogRatioClosureRules : Prop where
  pull {P P' : Type} [HasSize P] [HasSize P'] {V : P → Type} {f} {ρ : P' → P} : IsLogRatioDefinable V f → ShiftChainCondition ρ →
    IsLogRatioDefinable (fun π => V (ρ π)) fun π => f (ρ π)
  log {P : Type} [HasSize P] {V : P → Type} {f} : IsRatioOfValuationSuprema V f → IsLogRatioDefinable V fun π τ => Real.log (f π τ)
  zero {P : Type} [HasSize P] {V : P → Type} : IsLogRatioDefinable V fun _ _ => 0
  add {P : Type} [HasSize P] {V : P → Type} {f g} : IsLogRatioDefinable V f → IsLogRatioDefinable V g → IsLogRatioDefinable V fun π τ => f π τ + g π τ
  sub {P : Type} [HasSize P] {V : P → Type} {f g} : IsLogRatioDefinable V f → IsLogRatioDefinable V g → IsLogRatioDefinable V fun π τ => f π τ - g π τ
  neg {P : Type} [HasSize P] {V : P → Type} {f} : IsLogRatioDefinable V f → IsLogRatioDefinable V fun π τ => -f π τ
  smul {P : Type} [HasSize P] {V : P → Type} {f} {c : P → ℝ} (n : P → ℕ) : IsLogRatioDefinable V f → ShiftChainCondition c → ShiftChainCondition n →
    (∀ π, n π ≠ 0 ∧ ∃ a : ℤ, n π * c π = a) → IsLogRatioDefinable V fun π τ => c π * f π τ
  max {P : Type} [HasSize P] {V : P → Type} {f g} : IsLogRatioDefinable V f → IsLogRatioDefinable V g → IsLogRatioDefinable V fun π τ => max (f π τ) (g π τ)
  min {P : Type} [HasSize P] {V : P → Type} {f g} : IsLogRatioDefinable V f → IsLogRatioDefinable V g → IsLogRatioDefinable V fun π τ => min (f π τ) (g π τ)
  inf {P : Type} [HasSize P] {V I : P → Type} {f : ∀ π, ValuedPoint (V π) → I π → ℝ} : IsAdmissible8 I →
    (ForallComputablePullback I fun _ _ ρ i => IsLogRatioDefinable (fun π => V (ρ π)) fun π τ => f (ρ π) τ (i π)) → IsLogRatioDefinable V fun π τ => ⨅ i, f π τ i

def integralityAxiomsStatement : Prop := AuxiliaryInputs → CodeSizeBounds → IntegralityBoundAxioms
def heightGapCertificateStatement : Prop := FunctionFieldInputs → NormMeanDegreeAxioms → IntegralityBoundAxioms → heightGap_gives_certificate
def certificateHeightGapStatement : Prop := FunctionFieldInputs → NormMeanDegreeAxioms → IntegralityBoundAxioms → certificate_gives_heightGap
def LevelDownwardClosedSubfieldStatement : Prop := ExistsLevelDownwardClosedSubfield
def searchSpecStatement : Prop := AuxiliaryInputs → DefinableClosedUnderNot → SearchDefinability
def searchTerminationStatement : Prop := AuxiliaryInputs → ComplexEmbeddingFacts → ExistsParameterWitness → IntegralityBoundAxioms → evenDominanceDichotomy → heightGap_gives_certificate → SearchDefinability → searchTerminates
def uniformSearchBoundStatement : Prop := AuxiliaryInputs → ComplexEmbeddingFacts → CodeSizeBounds → DefinableClosedUnderNot → ComputableUniformBound2 → IntegralityBoundAxioms → certificate_gives_heightGap → ExistsLevelDownwardClosedSubfield → SearchDefinability →
  searchTerminates → uniformSearchBound
def algebraicRulesStatement : Prop := DefinableLogic → DefinableComplexFunctions → AlgebraicClosureRules
def ratioRulesStatement : Prop := AlgebraicClosureRules → RatioClosureRules
def logRatioRulesStatement : Prop := AlgebraicClosureRules → RatioClosureRules → LogRatioClosureRules

end ArithmeticCore.Vojta
