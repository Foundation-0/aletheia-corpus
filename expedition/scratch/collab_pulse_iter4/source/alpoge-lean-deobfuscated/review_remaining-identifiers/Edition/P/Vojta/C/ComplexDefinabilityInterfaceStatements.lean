/- Reading edition
Defines the statements for compactness, complex embeddings, open complements, parametrized
solutions, code size bounds, definability closure, definable logic and functions,
countable-to-finite sets and algebraic dependence, together with their implication chain.
-/

import P.Vojta.D.DefinableParameterFamilies

noncomputable section

namespace ArithmeticCore.Vojta

open MvPolynomial V.SchemeSetting2 SearchHeights2 Encodable
open scoped Classical

def Compactness2 : Prop := ∀ E : ℕ → List SignedPolynomialCode, (∀ N, ∃ x, ∀ i ≤ N, HasAuxiliarySolution (E i) x) →
    ∃ x, ∀ i, HasAuxiliarySolution (E i) x

structure ComplexEmbeddingFacts : Prop where
  embed (ι k : Type) [Countable ι] [Field k] [CharZero k] (x : ι → k) : ∃ x' : ι → ℂ, MutuallyComparable x x'
  shadow (E : List SignedPolynomialCode) (x x' : ℕ → ℂ) : MutuallyComparable x x' → HasAuxiliarySolution E x → HasAuxiliarySolution E x'
  witness (E : List SignedPolynomialCode) (x : ℕ → ℂ) : HasAuxiliarySolution E x → ∃ y, (∀ c ∈ E, c.val (interleave6 x y) = 0) ∧
    ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range x)) (y i)
  free (x x' : ℕ → ℂ) (t t' : ℂ) : MutuallyComparable x x' → Transcendental (IntermediateField.adjoin ℚ (Set.range x)) t →
    Transcendental (IntermediateField.adjoin ℚ (Set.range x')) t' → MutuallyComparable (prepend t x) (prepend t' x')
  relation (x : ℕ → ℂ) (t : ℂ) : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range x)) t ↔
    ∃ p : SignedPolynomialCode, p.val (prepend t x) = 0 ∧ ∃ t', p.val (prepend t' x) ≠ 0
  avoid (ι : Type) [Countable ι] (x : ι → ℂ) (Z : Set ℂ) : Z.Countable →
    ∃ t ∉ Z, Transcendental (IntermediateField.adjoin ℚ (Set.range x)) t

def OpenComplementCriterion : Prop := ∀ (E : List SignedPolynomialCode) (x : ℕ → ℂ), ¬HasAuxiliarySolution E x →
    ∃ (A : List SignedPolynomialCode) (d : SignedPolynomialCode),
  (∀ c ∈ A, c.val x = 0) ∧ d.val x ≠ 0 ∧ ∀ x', (∀ c ∈ A, c.val x' = 0) → d.val x' ≠ 0 → ¬HasAuxiliarySolution E x'

def PrimitiveElementElimination : Prop := ∀ (E : List SignedPolynomialCode) (x : ℕ → ℂ), HasAuxiliarySolution E x →
    ∃ (A w r : List SignedPolynomialCode) (d : SignedPolynomialCode) (n : ℕ),
  (∀ c ∈ A, c.val x = 0) ∧ d.val x ≠ 0 ∧ ∀ x' : ℕ → ℂ, (∀ c ∈ A, c.val x' = 0) → d.val x' ≠ 0 → ∀ θ : ℂ,
    d.val x' * θ ^ (n + 1) + ((List.range (n + 1)).map fun i => (w.getD i []).val x' * θ ^ i).sum = 0 →
      ∀ c ∈ E, c.val (interleave6 x' fun i => (r.getD i []).val (prepend θ x') / d.val x') = 0

def DefinableClosedUnderNot : Prop := ∀ (α : Type) [Primcodable α] (R : α → (ℕ → ℂ) → Prop), IsDiophantineRel R →
  IsDiophantineRel fun a x => ¬R a x

def ComputableUniformBound2 : Prop := ∀ (α : Type) [Primcodable α] (S : α × ℕ → (ℕ → ℂ) → Prop), IsDiophantineRel S →
  (∀ a x, ∃ c, S (a, c) x) → ∃ N : α → ℕ, Computable N ∧ ∀ a x, ∃ c ≤ N a, S (a, c) x

def ExistsParameterWitness : Prop := ∃ W : ℕ → ℕ, ShiftChainCondition W ∧ ∀ (E : List SignedPolynomialCode) (x : ℕ →
    ℂ), ∃ p : SignedPolynomialCode, encode p ≤ W (encode E) ∧
  (∃ t, p.val (prepend t x) ≠ 0) ∧ ((∀ t, HasAuxiliarySolution E (prepend t x) → p.val (prepend t x) = 0) ∨
    ∀ t, ¬HasAuxiliarySolution E (prepend t x) → p.val (prepend t x) = 0)

structure CodeSizeBounds : Prop where
  length_le_and_encode_mem_lt (E : List SignedPolynomialCode) : E.length ≤ encode E ∧ ∀ c ∈ E, encode c ≤ encode E
  code (c : SignedPolynomialCode) : c.length ≤ encode c ∧ ∀ m ∈ c, m.2.length ≤ encode c ∧ ∀ i ∈ m.2, i < encode c
  list : ∃ G : ℕ → ℕ, ShiftChainCondition G ∧ ∀ (β : Type) [Primcodable β] (l : List β) (b : ℕ), l.length ≤ b →
    (∀ a ∈ l, encode a ≤ b) → encode l ≤ G b
  prog (α β : Type) [Primcodable α] [Primcodable β] (f : α → β) : Computable f →
    ∃ G : ℕ → ℕ, ShiftChainCondition G ∧ ∀ a b, encode a ≤ b → encode (f a) ≤ G b
  controlled_approx_of_same_point (E : List SignedPolynomialCode) (x x' : ℕ → ℂ) : (∀ i < encode E, x i = x' i) →
      HasAuxiliarySolution E x → HasAuxiliarySolution E x'
  polynomialSize3 (V : Type) (c : SignedPolynomialCode) (v : ℕ → Option V) : polynomialSize3 (c.val fun i =>
      (v i).elim 0 (X : V → MvPolynomial V ℤ)) ≤
    2 * encode c

structure DefinabilityClosure (G : ℕ → ℕ) : Prop where
  pure (V : Type) (p : Prop) (b : ℕ) : IsBoundedDiophantine (G b) fun _ : V → ℂ => p
  zero (V : Type) (p : MvPolynomial V ℤ) (b : ℕ) : polynomialSize3 p ≤ b → IsBoundedDiophantine (G b) fun y : V → ℂ => aeval y p = 0
  not (V : Type) (R : (V → ℂ) → Prop) (b : ℕ) : IsBoundedDiophantine b R → IsBoundedDiophantine (G b) fun y => ¬R y
  all (V J : Type) [Finite J] (R : J → (V → ℂ) → Prop) (b : ℕ) : Nat.card J ≤ b → (∀ j, IsBoundedDiophantine b (R j)) →
    IsBoundedDiophantine (G b) fun y => ∀ j, R j y
  ex (V W : Type) (R : (V ⊕ W → ℂ) → Prop) (b : ℕ) : IsBoundedDiophantine b R → IsBoundedDiophantine (G b) fun y => ∃ a, R (Sum.elim y a)
  order (V : Type) (R : (V → ℂ) → Prop) (e : V → ℕ) (b : ℕ) : IsBoundedDiophantine b R → (∀ v, e v ≤ b) →
    ∃ E : List SignedPolynomialCode, encode E ≤ G b ∧ ∀ x : ℕ → ℂ, R (x ∘ e) ↔ HasAuxiliarySolution E x

def HasDefinabilityClosure : Prop := ∃ G : ℕ → ℕ, ShiftChainCondition G ∧ DefinabilityClosure G

structure DefinableLogic : Prop where
  pure {Γ : GaussianRayAgreement} (p : Γ.P → Prop) : UniformlyDefinable Γ fun π _ => p π
  not {Γ R} : UniformlyDefinable Γ R → UniformlyDefinable Γ fun π x => ¬R π x
  and {Γ R S} : UniformlyDefinable Γ R → UniformlyDefinable Γ S → UniformlyDefinable Γ fun π x => R π x ∧ S π x
  or {Γ R S} : UniformlyDefinable Γ R → UniformlyDefinable Γ S → UniformlyDefinable Γ fun π x => R π x ∨ S π x
  imp {Γ R S} : UniformlyDefinable Γ R → UniformlyDefinable Γ S → UniformlyDefinable Γ fun π x => R π x → S π x
  iff {Γ R S} : UniformlyDefinable Γ R → UniformlyDefinable Γ S → UniformlyDefinable Γ fun π x => R π x ↔ S π x
  forallIndex {Γ : GaussianRayAgreement} {J : Γ.P → Type} {R : ∀ π, Γ.X π → J π → Prop} : IsAdmissible8 J →
      (∀ (Γ' : GaussianRayAgreement) (ρ : Hom Γ' Γ)
    (j : ∀ π, J (ρ.par π)), UniformlyDefinable Γ' fun π x => R (ρ.par π) (ρ.pt x) (j π)) → UniformlyDefinable Γ fun π x => ∀ j, R π x j
  existsIndex {Γ : GaussianRayAgreement} {J : Γ.P → Type} {R : ∀ π, Γ.X π → J π → Prop} : IsAdmissible8 J →
      (∀ (Γ' : GaussianRayAgreement) (ρ : Hom Γ' Γ)
    (j : ∀ π, J (ρ.par π)), UniformlyDefinable Γ' fun π x => R (ρ.par π) (ρ.pt x) (j π)) → UniformlyDefinable Γ fun π x => ∃ j, R π x j
  forallBoundedNat {Γ : GaussianRayAgreement} {n : Γ.P → ℕ} {R : ∀ π, Γ.X π → ℕ → Prop} : ShiftChainCondition n →
      (∀ (Γ' : GaussianRayAgreement) (ρ : Hom Γ' Γ)
    (j : Γ'.P → ℕ), ShiftChainCondition j → UniformlyDefinable Γ' fun π x => R (ρ.par π) (ρ.pt x) (j π)) →
        UniformlyDefinable Γ fun π x => ∀ j ≤ n π, R π x j
  existsBoundedNat {Γ : GaussianRayAgreement} {n : Γ.P → ℕ} {R : ∀ π, Γ.X π → ℕ → Prop} : ShiftChainCondition n →
      (∀ (Γ' : GaussianRayAgreement) (ρ : Hom Γ' Γ)
    (j : Γ'.P → ℕ), ShiftChainCondition j → UniformlyDefinable Γ' fun π x => R (ρ.par π) (ρ.pt x) (j π)) →
        UniformlyDefinable Γ fun π x => ∃ j ≤ n π, R π x j
  existsFiber {Γ : GaussianRayAgreement} {Y W r h} {R : ∀ π x, Y π x → Prop} : (UniformlyDefinable
      (Γ.adjoinCoordinates W) fun π x => ∃ a, r π x.1 a x.2) →
    (UniformlyDefinable (Γ.ext Y W r h) fun π x => R π x.1 x.2) → UniformlyDefinable Γ fun π x => ∃ a, R π x a
  forallFiber {Γ : GaussianRayAgreement} {Y W r h} {R : ∀ π x, Y π x → Prop} {R' : ∀ π, Γ.X π → (W π → ℂ) → Prop} :
    (UniformlyDefinable (Γ.adjoinCoordinates W) fun π x => R' π x.1 x.2) → (∀ π x a y, r π x a y → (R π x a ↔ R' π x y)) →
      UniformlyDefinable (Γ.ext Y W r h) fun π x => R π x.1 x.2
  forallFunction {Γ : GaussianRayAgreement} {W : Γ.P → Type} {R : ∀ π, Γ.X π → (W π → ℂ) → Prop} : (∀ (Γ' :
      GaussianRayAgreement) (ρ : Hom Γ' Γ)
    (a : ∀ π, Γ'.X π → W (ρ.par π) → ℂ), IsDefinableFamily Γ' (fun π => W (ρ.par π)) a →
      UniformlyDefinable Γ' fun π x => R (ρ.par π) (ρ.pt x) (a π x)) → UniformlyDefinable Γ fun π x => ∃ a, R π x a
  existsFunction {Γ : GaussianRayAgreement} {W : Γ.P → Type} {R : ∀ π, Γ.X π → (W π → ℂ) → Prop} : (∀ (Γ' :
      GaussianRayAgreement) (ρ : Hom Γ' Γ)
    (a : ∀ π, Γ'.X π → W (ρ.par π) → ℂ), IsDefinableFamily Γ' (fun π => W (ρ.par π)) a →
      UniformlyDefinable Γ' fun π x => R (ρ.par π) (ρ.pt x) (a π x)) → UniformlyDefinable Γ fun π x => ∀ a, R π x a
  forallScalar {Γ : GaussianRayAgreement} {R : ∀ π, Γ.X π → ℂ → Prop} : (∀ (Γ' : GaussianRayAgreement) (ρ :
      Hom Γ' Γ) (a : ∀ π, Γ'.X π → ℂ), IsDefinableValue Γ' a →
    UniformlyDefinable Γ' fun π x => R (ρ.par π) (ρ.pt x) (a π x)) → UniformlyDefinable Γ fun π x => ∃ a, R π x a
  existsScalar {Γ : GaussianRayAgreement} {R : ∀ π, Γ.X π → ℂ → Prop} : (∀ (Γ' : GaussianRayAgreement) (ρ :
      Hom Γ' Γ) (a : ∀ π, Γ'.X π → ℂ), IsDefinableValue Γ' a →
    UniformlyDefinable Γ' fun π x => R (ρ.par π) (ρ.pt x) (a π x)) → UniformlyDefinable Γ fun π x => ∀ a, R π x a
  given {Γ : GaussianRayAgreement} {R} {S : ∀ π x, R π x → Prop} : UniformlyDefinable Γ R → (∀ (Γ' : GaussianRayAgreement) (ρ : Hom Γ' Γ)
    (h : ∀ π (x : Γ'.X π), R (ρ.par π) (ρ.pt x)), UniformlyDefinable Γ' fun π x => S (ρ.par π) (ρ.pt x) (h π x)) →
      UniformlyDefinable Γ fun π x => ∃ h, S π x h
  implication {Γ : GaussianRayAgreement} {R S : ∀ π, Γ.X π → Prop} : UniformlyDefinable Γ R →
      (∀ (Γ' : GaussianRayAgreement) (ρ : Hom Γ' Γ),
    (∀ π (x : Γ'.X π), R (ρ.par π) (ρ.pt x)) → UniformlyDefinable Γ' fun π x => S (ρ.par π) (ρ.pt x)) →
        UniformlyDefinable Γ fun π x => R π x ∧ S π x
  var {Γ : GaussianRayAgreement} (W : Γ.P → Type) : IsDefinableFamily (Γ.adjoinCoordinates W) W fun _ x => x.2
  zero {Γ : GaussianRayAgreement} {W : Γ.P → Type} (p : ∀ π, MvPolynomial (W π) ℤ) : (ShiftChainCondition fun π =>
      polynomialSize3 (p π)) →
    UniformlyDefinable (Γ.adjoinCoordinates W) fun π x => aeval x.2 (p π) = 0
  subst {Γ : GaussianRayAgreement} {W : Γ.P → Type} {R : ∀ π, Γ.X π → (W π → ℂ) → Prop} {a} :
    (UniformlyDefinable (Γ.adjoinCoordinates W) fun π x => R π x.1 x.2) → IsDefinableFamily Γ W a →
        UniformlyDefinable Γ fun π x => R π x (a π x)
  invariance_under_change_of_realization {P : Type} [HasSize P] {V : P → Type} {R} : IsDefinableRelation V R →
      ∀ π y y', MutuallyComparable y y' → R π y → R π y'

structure DefinableComplexFunctions : Prop where
  graph {Γ : GaussianRayAgreement} {φ : ∀ π, Γ.X π → ℂ} : (∀ (Γ' : GaussianRayAgreement) (ρ : Hom Γ' Γ) (a : ∀ π,
      Γ'.X π → ℂ), IsDefinableValue Γ' a →
    UniformlyDefinable Γ' fun π x => a π x = φ (ρ.par π) (ρ.pt x)) → IsDefinableValue Γ φ
  eq {Γ φ ψ} : IsDefinableValue Γ φ → IsDefinableValue Γ ψ → UniformlyDefinable Γ fun π x => φ π x = ψ π x
  ne {Γ φ ψ} : IsDefinableValue Γ φ → IsDefinableValue Γ ψ → UniformlyDefinable Γ fun π x => φ π x ≠ ψ π x
  zero {Γ} : IsDefinableValue Γ fun _ _ => 0
  one {Γ} : IsDefinableValue Γ fun _ _ => 1
  nat {Γ : GaussianRayAgreement} {n : Γ.P → ℕ} : ShiftChainCondition n → IsDefinableValue Γ fun π _ => n π
  int {Γ : GaussianRayAgreement} {n : Γ.P → ℤ} : ShiftChainCondition n → IsDefinableValue Γ fun π _ => n π
  add {Γ φ ψ} : IsDefinableValue Γ φ → IsDefinableValue Γ ψ → IsDefinableValue Γ fun π x => φ π x + ψ π x
  sub {Γ φ ψ} : IsDefinableValue Γ φ → IsDefinableValue Γ ψ → IsDefinableValue Γ fun π x => φ π x - ψ π x
  neg {Γ φ} : IsDefinableValue Γ φ → IsDefinableValue Γ fun π x => -φ π x
  mul {Γ φ ψ} : IsDefinableValue Γ φ → IsDefinableValue Γ ψ → IsDefinableValue Γ fun π x => φ π x * ψ π x
  inv {Γ φ} : IsDefinableValue Γ φ → IsDefinableValue Γ fun π x => (φ π x)⁻¹
  div {Γ φ ψ} : IsDefinableValue Γ φ → IsDefinableValue Γ ψ → IsDefinableValue Γ fun π x => φ π x / ψ π x
  pow {Γ : GaussianRayAgreement} {φ} {n : Γ.P → ℕ} : IsDefinableValue Γ φ → ShiftChainCondition n →
      IsDefinableValue Γ fun π x => φ π x ^ n π
  ite {Γ R φ ψ} [∀ π x, Decidable (R π x)] : UniformlyDefinable Γ R → IsDefinableValue Γ φ → IsDefinableValue Γ ψ →
    IsDefinableValue Γ fun π x => if R π x then φ π x else ψ π x
  sum {Γ : GaussianRayAgreement} {J : Γ.P → Type} {s : ∀ π, Finset (J π)} {φ : ∀ π, Γ.X π → J π →
      ℂ} : (ShiftChainCondition fun π => (s π).card) →
    (∀ (Γ' : GaussianRayAgreement) (ρ : Hom Γ' Γ) (j : ∀ π, J (ρ.par π)), (∀ π, j π ∈ s (ρ.par π)) →
      IsDefinableValue Γ' fun π x => φ (ρ.par π) (ρ.pt x) (j π)) → IsDefinableValue Γ fun π x => ∑ j ∈ s π, φ π x j
  prod {Γ : GaussianRayAgreement} {J : Γ.P → Type} {s : ∀ π, Finset (J π)} {φ : ∀ π, Γ.X π → J π →
      ℂ} : (ShiftChainCondition fun π => (s π).card) →
    (∀ (Γ' : GaussianRayAgreement) (ρ : Hom Γ' Γ) (j : ∀ π, J (ρ.par π)), (∀ π, j π ∈ s (ρ.par π)) →
      IsDefinableValue Γ' fun π x => φ (ρ.par π) (ρ.pt x) (j π)) → IsDefinableValue Γ fun π x => ∏ j ∈ s π, φ π x j
  det {Γ : GaussianRayAgreement} {n : Γ.P → ℕ} {M : ∀ π, Γ.X π → Matrix (Fin (n π)) (Fin (n π)) ℂ} : ShiftChainCondition n →
    (IsDefinableFamily Γ (fun π => Fin (n π) × Fin (n π)) fun π x j => M π x j.1 j.2) → IsDefinableValue Γ fun π x => (M π x).det
  aeval {Γ : GaussianRayAgreement} {W : Γ.P → Type} {a} (p : ∀ π, MvPolynomial (W π) ℤ) : (ShiftChainCondition fun π =>
      polynomialSize3 (p π)) → IsDefinableFamily Γ W a →
    IsDefinableValue Γ fun π x => aeval (a π x) (p π)
  elim {Γ : GaussianRayAgreement} {W W' : Γ.P → Type} {a a'} : IsDefinableFamily Γ W a → IsDefinableFamily Γ W' a' →
    IsDefinableFamily Γ (fun π => W π ⊕ W' π) fun π x => Sum.elim (a π x) (a' π x)
  indep {Γ : GaussianRayAgreement} {I J : Γ.P → Type} {a : ∀ π, Γ.X π → I π → J π → ℂ} : IsAdmissible8 I → IsAdmissible8 J →
    (IsDefinableFamily Γ (fun π => I π × J π) fun π x j => a π x j.1 j.2) → UniformlyDefinable Γ fun π x => LinearIndependent ℂ (a π x)

def CountableDefinableFinite : Prop := ∀ (Γ : GaussianRayAgreement) (R : ∀ π, Γ.X π → ℂ → Prop), (∀ (Γ' :
    GaussianRayAgreement) (ρ : Hom Γ' Γ)
  (a : ∀ π, Γ'.X π → ℂ), IsDefinableValue Γ' a → UniformlyDefinable Γ' fun π x => R (ρ.par π) (ρ.pt x) (a π x)) →
      ∃ c : Γ.P → ℕ, ShiftChainCondition c ∧
    ∀ π x, {t | R π x t}.Countable → {t | R π x t}.Finite ∧ {t | R π x t}.ncard ≤ c π

def AlgebraicDependenceBound2 : Prop := ∀ (P : Type) [HasSize P] (V κ : P → Type) (a : ∀ π, κ π → V π) (R : ∀ π,
    (V π → ℂ) → Prop), IsAdmissible8 κ →
  IsDefinableRelation V R → ∃ c : P → ℕ, ShiftChainCondition c ∧ ∀ π (y : V π → ℂ) (v : V π), R π y →
    {t | ∃ y', R π y' ∧ y' ∘ a π = y ∘ a π ∧ y' v = t}.Countable → ∃ p : MvPolynomial (Option (κ π)) ℤ, polynomialSize3 p ≤ c π ∧
      aeval (fun o : Option (κ π) => o.elim (y v) (y ∘ a π)) p = 0 ∧
        ∃ t, aeval (fun o : Option (κ π) => o.elim t (y ∘ a π)) p ≠ 0

def CompactnessStatement : Prop := AuxiliaryInputs → ComplexEmbeddingFacts → Compactness2
def EmbeddingFactsStatement : Prop := AuxiliaryInputs → ComplexEmbeddingFacts
def OpenComplementStatement : Prop := AuxiliaryInputs → ComplexEmbeddingFacts → Compactness2 → OpenComplementCriterion
def ParametrizationStatement : Prop := AuxiliaryInputs → ComplexEmbeddingFacts → OpenComplementCriterion → PrimitiveElementElimination
def NegationClosureReduction : Prop := AuxiliaryInputs → Compactness2 → OpenComplementCriterion →
    PrimitiveElementElimination → DefinableClosedUnderNot
def UniformBoundStatement2 : Prop := AuxiliaryInputs → Compactness2 → DefinableClosedUnderNot → ComputableUniformBound2
def CodeSizeBoundsStatement : Prop := AuxiliaryInputs → CodeSizeBounds
def ParameterWitnessOfInputs : Prop := AuxiliaryInputs → ComplexEmbeddingFacts → CodeSizeBounds → Compactness2 →
    DefinableClosedUnderNot → ComputableUniformBound2 → ExistsParameterWitness
def DefinabilityClosureStatement : Prop := AuxiliaryInputs → CodeSizeBounds → DefinableClosedUnderNot → HasDefinabilityClosure
def DefinableLogicStatement : Prop := ComplexEmbeddingFacts → CodeSizeBounds → HasDefinabilityClosure → DefinableLogic
def DefinableFunctionsStatement : Prop := AuxiliaryInputs → DefinableLogic → DefinableComplexFunctions
def CountableFinitenessStatement : Prop := AuxiliaryInputs → CodeSizeBounds → ExistsParameterWitness →
    HasDefinabilityClosure → DefinableLogic → CountableDefinableFinite
def AlgebraicDependenceStatement : Prop := AuxiliaryInputs → CodeSizeBounds → ExistsParameterWitness →
    HasDefinabilityClosure → DefinableLogic → DefinableComplexFunctions → AlgebraicDependenceBound2

end ArithmeticCore.Vojta
