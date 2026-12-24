/- Reading edition
Defines the target propositions for algebraic curve function fields over algebraically
closed characteristic zero bases, covering place orders, Riemann–Roch spaces, residues,
Laurent expansions, extensions, base change, and derivations, bundled into one structure.
-/

import P.Arithmetic.P.PlacesDivisorsAndFramesOfFunctionFields

namespace ArithmeticCore.ValuedFunctionFields

open scoped Classical
open Polynomial

def Divisor2.poleDegree {k F : Type} [Field k] [Field F] [Algebra k F] (D : Divisor2 k F) : ℤ :=
  D.sum fun _ n => max 0 (-n)

def SemilinearFieldIso.ofAlgEquiv2 {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E]
    [Algebra F E] [IsScalarTower k F E] (σ : E ≃ₐ[F] E) : SemilinearFieldIso k E E where
  σ := σ.toRingEquiv
  τ := RingEquiv.refl k
  comm c := by
    simp only [AlgEquiv.coe_ringEquiv, RingEquiv.refl_apply]
    rw [IsScalarTower.algebraMap_apply k F E, AlgEquiv.commutes]

def isBaseExtension (k F k' F' : Type) [Field k] [Field F] [Field k'] [Field F'] [Algebra k F]
    [Algebra k k'] [Algebra k F'] [Algebra k' F'] [Algebra F F'] [IsScalarTower k k' F']
    [IsScalarTower k F F'] : Prop :=
  IntermediateField.adjoin k' (Set.range (algebraMap F F')) = ⊤ ∧
    Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k k' F')
      (IsScalarTower.toAlgHom k F F'))

def OrderMul : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (P : Place5 k F) (a b : F), a ≠ 0 → b ≠ 0 → P.order3 (a * b) = P.order3 a + P.order3 b

def upperTailAdd : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (P : Place5 k F) (n : ℤ) (a b : F), P.OrderAtLeast3 n a → P.OrderAtLeast3 n b → P.OrderAtLeast3 n (a + b)

def orderConstZero : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (P : Place5 k F) (c : k), c ≠ 0 → P.order3 (algebraMap k F c) = 0

def memRingIffUpperTail : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (P : Place5 k F) (a : F), a ∈ P.R ↔ P.OrderAtLeast3 0 a

def existsUniformizer : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (P : Place5 k F), ∃ z : F, P.order3 z = 1

def subValUpperTailOne : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (P : Place5 k F) (a : F), P.OrderAtLeast3 0 a → P.OrderAtLeast3 1 (a - algebraMap k F (P.val a))

def orderFiniteSupport : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (a : F), a ≠ 0 → {P : Place5 k F | P.order3 a ≠ 0}.Finite

def principalDegreeZero : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (a : F), a ≠ 0 → (principalDivisor k a).indexWeight = 0

def regularEverywhereConst : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (a : F), (∀ P : Place5 k F, P.OrderAtLeast3 0 a) → ∃ c : k, a = algebraMap k F c

def infinitePlaces2 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F],
  Infinite (Place5 k F)

def poleDegreeEqFinrank : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (x : F), (∀ c : k, x ≠ algebraMap k F c) →
    FiniteDimensional (IntermediateField.adjoin k {x}) F ∧
    (principalDivisor k x).poleDegree = (Module.finrank (IntermediateField.adjoin k {x}) F : ℤ)

def ExistsDerivationOfNonconstant : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (x : F), (∀ c : k, x ≠ algebraMap k F c) → ∃ D : Derivation k F F, D x = 1

def derivationUnique : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (D D' : Derivation k F F) (x : F), D x = 1 → D' = D' x • D

def rrSpaceFiniteDim : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (E : Divisor2 k F), FiniteDimensional k (riemannRochSpace2 k E)

def memRRSpaceIff : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (E : Divisor2 k F) (f : F), f ∈ riemannRochSpace2 k E ↔ ∀ P : Place5 k F, P.OrderAtLeast3 (-(E P)) f

def RiemannRochFormula : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (Φ : Frame k F) (E : Divisor2 k F),
    (Module.finrank k (riemannRochSpace2 k E) : ℤ) - Module.finrank k (riemannRochSpace2 k (Φ.K - E)) = E.indexWeight + 1 - genus2 k F

def canonicalDegree : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (Φ : Frame k F), Φ.K.indexWeight = 2 * (genus2 k F : ℤ) - 2

def rationalGenusZero : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k],
  IsCurveFunctionField k (RatFunc k) ∧ genus2 k (RatFunc k) = 0

def rationalPlacesClassified : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k],
  (∀ P : Place5 k (RatFunc k),
    (∃ a : k, P.order3 (RatFunc.X - algebraMap k (RatFunc k) a) = 1) ∨ P.order3 RatFunc.X = -1) ∧
  (∀ a : k, ∃! P : Place5 k (RatFunc k), P.order3 (RatFunc.X - algebraMap k (RatFunc k) a) = 1) ∧
  (∃! P : Place5 k (RatFunc k), P.order3 RatFunc.X = -1)

def laurentEmbedding : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (P : Place5 k F) (z : F), P.order3 z = 1 →
    ∃ φ : F →ₐ[k] LaurentSeries k, (∀ f, φ f = P.laurentExpansion z f) ∧
      φ z = HahnSeries.single (1 : ℤ) (1 : k)

def laurentLeadingCoeff : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (P : Place5 k F) (z f : F), P.order3 z = 1 → f ≠ 0 →
    (∀ i < P.order3 f, P.laurentCoeff z i f = 0) ∧ P.laurentCoeff z (P.order3 f) f ≠ 0

def laurentCoeffsOfExpansion : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (P : Place5 k F) (z f g : F) (m N : ℤ) (c : ℤ → k), P.order3 z = 1 → P.OrderAtLeast3 0 g → m ≤ N →
    f = (∑ i ∈ Finset.Ico m N, algebraMap k F (c i) * z ^ i) + z ^ N * g →
    (∀ i < m, P.laurentCoeff z i f = 0) ∧ ∀ i ∈ Finset.Ico m N, P.laurentCoeff z i f = c i

def derivationLaurentCoeffs : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (P : Place5 k F) (z : F) (a : Derivation ℤ F F) (b : Derivation ℤ k k),
    P.order3 z = 1 → (∀ c : k, a (algebraMap k F c) = algebraMap k F (b c)) →
    ((∀ f ∈ P.R, a f ∈ P.R) ↔ a z ∈ P.R) ∧
    ∀ (f : F) (i : ℤ), P.laurentCoeff z i (a f) = b (P.laurentCoeff z i f) +
      ∑ j ∈ Finset.Icc (P.order3 (a z)) (i + 1 - P.order3 f),
        P.laurentCoeff z j (a z) * ((i - j + 1 : ℤ) : k) * P.laurentCoeff z (i - j + 1) f

def residueIndepUniformizer : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (Φ : Frame k F) (P : Place5 k F) (z z' f : F), P.order3 z = 1 → P.order3 z' = 1 →
    P.laurentCoeff z (-1) (f / Φ.D z) = P.laurentCoeff z' (-1) (f / Φ.D z')

def residueFrameChange : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (Φ Ψ : Frame k F) (P : Place5 k F) (f : F), Φ.residue4 P f = Ψ.residue4 P (f * Ψ.D Φ.x)

def residueTheorem : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (Φ : Frame k F) (f : F), ∃ S : Finset (Place5 k F),
    (∀ P ∉ S, Φ.residue4 P f = 0) ∧ ∑ P ∈ S, Φ.residue4 P f = 0

def residueLogDeriv : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (Φ : Frame k F) (P : Place5 k F) (g : F), g ≠ 0 → Φ.residue4 P (Φ.D g / g) = (P.order3 g : k)

def ResidueCriterionForApproximation : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (Φ : Frame k F) (E : Divisor2 k F) (S : Finset (Place5 k F)) (h : Place5 k F → F),
    (∃ f : F, (∀ P ∈ S, P.OrderAtLeast3 (-(E P)) (f - h P)) ∧ ∀ P ∉ S, P.OrderAtLeast3 (-(E P)) f) ↔
      ∀ q ∈ Φ.R 1 (-E), ∑ P ∈ S, Φ.residue4 P (h P * q) = 0

def weakApproximation : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (S : Finset (Place5 k F)) (h : Place5 k F → F) (n : Place5 k F → ℤ),
    ∃ f : F, ∀ P ∈ S, P.OrderAtLeast3 (n P) (f - h P)

def strongApproximation : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (S : Finset (Place5 k F)) (Q : Place5 k F) (h : Place5 k F → F) (n : Place5 k F → ℤ), Q ∉ S →
    ∃ f : F, (∀ P ∈ S, P.OrderAtLeast3 (n P) (f - h P)) ∧ ∀ P ∉ S, P ≠ Q → P.OrderAtLeast3 0 f

def fundamentalIdentity : Prop := ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E]
  [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] [IsCurveFunctionField k F] [IsCurveFunctionField k E]
  (P : Place5 k F), ∃ S : Finset (Place5 k E), (∀ Q, Q.le_ack_five_factorial_add F = P ↔ Q ∈ S) ∧
    ∑ Q ∈ S, Q.ramificationIndex F = Module.finrank F E

def orderPullbackRamification : Prop := ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E]
  [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] [IsCurveFunctionField k F] [IsCurveFunctionField k E]
  (Q : Place5 k E) (f : F), f ≠ 0 → Q.order3 (algebraMap F E f) = Q.ramificationIndex F * (Q.le_ack_five_factorial_add F).order3 f

def RiemannHurwitzFormula2 : Prop := ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E]
  [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] [IsCurveFunctionField k F] [IsCurveFunctionField k E],
  ∃ S : Finset (Place5 k E), (∀ Q ∉ S, Q.ramificationIndex F = 1) ∧
    2 * (genus2 k E : ℤ) - 2 = Module.finrank F E * (2 * (genus2 k F : ℤ) - 2) +
      ∑ Q ∈ S, ((Q.ramificationIndex F : ℤ) - 1)

def normOrderSum : Prop := ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E]
  [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] [IsCurveFunctionField k F] [IsCurveFunctionField k E]
  (P : Place5 k F) (f : E), f ≠ 0 → ∃ S : Finset (Place5 k E), (∀ Q, Q.le_ack_five_factorial_add F = P ↔ Q ∈ S) ∧
    P.order3 (Algebra.norm F f) = ∑ Q ∈ S, Q.order3 f

def charpolyReduction : Prop := ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F]
  [Algebra k E] [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] [IsCurveFunctionField k F]
  [IsCurveFunctionField k E] (P : Place5 k F) (f : E), (∀ Q : Place5 k E, Q.le_ack_five_factorial_add F = P → Q.OrderAtLeast3 0 f) →
    ∃ S : Finset (Place5 k E), (∀ Q, Q.le_ack_five_factorial_add F = P ↔ Q ∈ S) ∧
      (∀ i, P.OrderAtLeast3 0 ((LinearMap.mulLeft F f).charpoly.coeff i)) ∧
      ∑ i ∈ Finset.range ((LinearMap.mulLeft F f).charpoly.natDegree + 1),
          C (P.val ((LinearMap.mulLeft F f).charpoly.coeff i)) * X ^ i =
        ∏ Q ∈ S, (X - C (Q.val f)) ^ Q.ramificationIndex F

def galoisTransitive : Prop := ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F]
  [Algebra k E] [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] [IsGalois F E]
  [IsCurveFunctionField k F] [IsCurveFunctionField k E] (Q Q' : Place5 k E), Q.le_ack_five_factorial_add F = Q'.le_ack_five_factorial_add F →
    ∃ σ : E ≃ₐ[F] E, Q.mapPlace (SemilinearFieldIso.ofAlgEquiv2 σ) = Q'

def InertiaCardAndCharacterInjectivity : Prop := ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F]
  [Algebra k E] [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] [IsGalois F E]
  [IsCurveFunctionField k F] [IsCurveFunctionField k E] (Q : Place5 k E) (z : E), Q.order3 z = 1 →
    Nat.card {σ : E ≃ₐ[F] E // Q.mapPlace (SemilinearFieldIso.ofAlgEquiv2 σ) = Q} = Q.ramificationIndex F ∧
    ∀ σ τ : E ≃ₐ[F] E, Q.mapPlace (SemilinearFieldIso.ofAlgEquiv2 σ) = Q →
      Q.mapPlace (SemilinearFieldIso.ofAlgEquiv2 τ) = Q → Q.val (σ z / z) = Q.val (τ z / z) → σ = τ

def integralClosureIff : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (f g : F), (∀ c : k, f ≠ algebraMap k F c) →
    (g ∈ integralClosure (Algebra.adjoin k {f}) F ↔ ∀ P : Place5 k F, P.OrderAtLeast3 0 f → P.OrderAtLeast3 0 g)

def BasePointFreePencilTrick : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (A B : Divisor2 k F) (s t u v : F), s ∈ riemannRochSpace2 k A → t ∈ riemannRochSpace2 k A → s ≠ 0 → t ≠ 0 →
    (∀ P : Place5 k F, P.order3 s + A P = 0 ∨ P.order3 t + A P = 0) →
    u ∈ riemannRochSpace2 k B → v ∈ riemannRochSpace2 k B → s * u + t * v = 0 →
    ∃ w ∈ riemannRochSpace2 k (B - A), u = t * w ∧ v = -(s * w)

def pluricanonicalGenerates : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (Φ : Frame k F) (n : ℤ), (n = 2 ∧ 3 ≤ genus2 k F) ∨ (n = 3 ∧ 2 ≤ genus2 k F) →
    IntermediateField.adjoin k {f : F | ∃ q ∈ Φ.R n 0, ∃ q' ∈ Φ.R n 0, q' ≠ 0 ∧ f = q / q'} = ⊤

def existsBaseExtension : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (k' : Type) [Field k'] [Algebra k k'] [IsAlgClosed k'],
  ∃ (F' : Type) (_ : Field F') (_ : Algebra k F') (_ : Algebra k' F') (_ : Algebra F F')
    (_ : IsScalarTower k k' F') (_ : IsScalarTower k F F'), IsCurveFunctionField k' F' ∧ isBaseExtension k F k' F'

def TensorSquareIsDomain : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F],
  IsDomain (TensorProduct k F F)

def forBaseExtension (Stmt : ∀ (k F k' F' : Type) [Field k] [Field F] [Field k'] [Field F']
    [Algebra k F] [Algebra k k'] [Algebra k F'] [Algebra k' F'] [Algebra F F']
    [IsScalarTower k k' F'] [IsScalarTower k F F'], Prop) : Prop :=
  ∀ (k F k' F' : Type) [Field k] [Field F] [Field k'] [Field F'] [Algebra k F] [Algebra k k']
    [Algebra k F'] [Algebra k' F'] [Algebra F F'] [IsScalarTower k k' F'] [IsScalarTower k F F'],
    IsCurveFunctionField k F → IsCurveFunctionField k' F' → isBaseExtension k F k' F' → Stmt k F k' F'

def genusBaseInvariant : Prop := forBaseExtension fun k F k' F' _ _ _ _ _ _ _ _ _ _ _ =>
  genus2 k' F' = genus2 k F

def placesBaseExtension : Prop := forBaseExtension fun k F k' F' _ _ _ _ _ _ _ _ _ _ _ =>
  (∀ P' : Place5 k' F', (∃ P : Place5 k F, P'.R.comap (algebraMap F F') = P.R ∧
      ∀ f : F, P'.order3 (algebraMap F F' f) = P.order3 f) ∨
    ∀ f : F, P'.OrderAtLeast3 0 (algebraMap F F' f)) ∧
  ∀ P : Place5 k F, ∃! P' : Place5 k' F', P'.R.comap (algebraMap F F') = P.R

def rrDimBaseInvariant : Prop := forBaseExtension fun k F k' F' _ _ _ _ _ _ _ _ _ _ _ =>
  ∀ (E : Divisor2 k F) (E' : Divisor2 k' F'),
    (∀ (P : Place5 k F) (P' : Place5 k' F'), P'.R.comap (algebraMap F F') = P.R → E' P' = E P) →
    (∀ P' : Place5 k' F', (∀ P : Place5 k F, P'.R.comap (algebraMap F F') ≠ P.R) → E' P' = 0) →
    Module.finrank k' (riemannRochSpace2 k' E') = Module.finrank k (riemannRochSpace2 k E)

def derivationsExtendBase : Prop := forBaseExtension fun k F k' F' _ _ _ _ _ _ _ _ _ _ _ =>
  (∀ D : Derivation k F F, ∃ D' : Derivation k' F' F',
      ∀ f, D' (algebraMap F F' f) = algebraMap F F' (D f)) ∧
  ∀ (a : Derivation ℤ F F) (a' : Derivation ℤ k' k') (b : Derivation ℤ k k),
    (∀ c : k, a (algebraMap k F c) = algebraMap k F (b c)) →
    (∀ c : k, a' (algebraMap k k' c) = algebraMap k k' (b c)) →
    ∃ A : Derivation ℤ F' F', (∀ f, A (algebraMap F F' f) = algebraMap F F' (a f)) ∧
      ∀ c, A (algebraMap k' F' c) = algebraMap k' F' (a' c)

def orderTransport : Prop := ∀ (k F F' : Type) [Field k] [Field F] [Field F'] [Algebra k F]
  [Algebra k F'] [IsCurveFunctionField k F] (φ : SemilinearFieldIso k F F') (P : Place5 k F) (f : F),
    (P.mapPlace φ).order3 (φ.σ f) = P.order3 f ∧ (P.mapPlace φ).val (φ.σ f) = φ.τ (P.val f)

def transportCurveGenus : Prop := ∀ (k F F' : Type) [Field k] [Field F] [Field F'] [Algebra k F]
  [Algebra k F'] [IsCurveFunctionField k F], SemilinearFieldIso k F F' → IsCurveFunctionField k F' ∧ genus2 k F' = genus2 k F


def canonicalOrderUniformizer : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (Φ : Frame k F) (P : Place5 k F) (z : F), P.order3 z = 1 → Φ.K P = -P.order3 (Φ.D z)

def finiteExtCurve : Prop := ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F]
  [Algebra k E] [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] [IsCurveFunctionField k F],
  IsCurveFunctionField k E

def subfieldCurve : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (L : IntermediateField k F), L ≠ ⊥ → IsCurveFunctionField k L ∧ FiniteDimensional L F

def residueLinear : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (Φ : Frame k F) (P : Place5 k F) (f g : F) (c : k),
    Φ.residue4 P (f + g) = Φ.residue4 P f + Φ.residue4 P g ∧ Φ.residue4 P (algebraMap k F c * f) = c * Φ.residue4 P f

def residueZeroOfRegular : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (Φ : Frame k F) (P : Place5 k F) (f : F), P.OrderAtLeast3 (-(Φ.K P)) f → Φ.residue4 P f = 0

def residueSimplePole : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (Φ : Frame k F) (P : Place5 k F) (z f : F), P.order3 z = 1 → P.OrderAtLeast3 (-(Φ.K P) - 1) f →
    Φ.residue4 P f = P.val (f * z / Φ.D z)

def rrSpaceNegDegree : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (E : Divisor2 k F), E.indexWeight < 0 → riemannRochSpace2 k E = ⊥

def riemannRochLarge : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (E : Divisor2 k F), 2 * (genus2 k F : ℤ) - 2 < E.indexWeight →
    (Module.finrank k (riemannRochSpace2 k E) : ℤ) = E.indexWeight + 1 - genus2 k F

def rrDimDropPoint : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (E : Divisor2 k F) (P : Place5 k F), 2 * (genus2 k F : ℤ) ≤ E.indexWeight →
    Module.finrank k (riemannRochSpace2 k (E - Finsupp.single P 1)) + 1 = Module.finrank k (riemannRochSpace2 k E)

def rrDimLeDegree : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (E : Divisor2 k F), 0 ≤ E.indexWeight → (Module.finrank k (riemannRochSpace2 k E) : ℤ) ≤ E.indexWeight + 1

def genusZeroCoordinate : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (P Q : Place5 k F), genus2 k F = 0 → P ≠ Q →
    ∃ x : F, P.order3 x = 1 ∧ Q.order3 x = -1 ∧ (∀ R : Place5 k F, R ≠ P → R ≠ Q → R.order3 x = 0) ∧
      IntermediateField.adjoin k {x} = ⊤

def basePointFreeSurjective : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
  (A B : Divisor2 k F) (s t : F), s ∈ riemannRochSpace2 k A → t ∈ riemannRochSpace2 k A → s ≠ 0 → t ≠ 0 →
    (∀ P : Place5 k F, P.order3 s + A P = 0 ∨ P.order3 t + A P = 0) →
    2 * (genus2 k F : ℤ) - 2 < (B - A).indexWeight →
    ∀ f ∈ riemannRochSpace2 k (A + B), ∃ u ∈ riemannRochSpace2 k B, ∃ v ∈ riemannRochSpace2 k B, f = s * u + t * v

def pullbackRRSpaceIff : Prop := ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F]
  [Algebra k E] [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] [IsCurveFunctionField k F]
  [IsCurveFunctionField k E] (D : Divisor2 k F) (D' : Divisor2 k E),
    (∀ Q : Place5 k E, D' Q = (Q.ramificationIndex F : ℤ) * D (Q.le_ack_five_factorial_add F)) →
    ∀ f : F, algebraMap F E f ∈ riemannRochSpace2 k D' ↔ f ∈ riemannRochSpace2 k D

def derivationExtendsAlgebraic : Prop := ∀ (K L : Type) [Field K] [Field L] [CharZero K] [Algebra K L]
  [Algebra.IsAlgebraic K L] (a : Derivation ℤ K K),
    ∃! A : Derivation ℤ L L, ∀ c : K, A (algebraMap K L c) = algebraMap K L (a c)

def derivationExtendsTranscendental : Prop := ∀ (K L : Type) [Field K] [Field L] [Algebra K L] (x : L),
  Transcendental K x → IntermediateField.adjoin K {x} = ⊤ →
    ∀ (a : Derivation ℤ K K) (y : L), ∃ A : Derivation ℤ L L,
      (∀ c : K, A (algebraMap K L c) = algebraMap K L (a c)) ∧ A x = y

structure FunctionFieldInputs : Prop where
  existence3 : OrderMul
  dualSpan : upperTailAdd
  valZero : orderConstZero
  hMemIff : memRingIffUpperTail
  valNeZero : existsUniformizer
  valMul : subValUpperTailOne
  finiteSupport2 : orderFiniteSupport
  gluingBound : principalDegreeZero
  liftBound2 : regularEverywhereConst
  liftExt : infinitePlaces2
  poleDegree : poleDegreeEqFinrank
  valMul2 : ExistsDerivationOfNonconstant
  valInv : derivationUnique
  finiteDim : rrSpaceFiniteDim
  spaceMono : memRRSpaceIff
  degreeMul : RiemannRochFormula
  degreeAdd : canonicalDegree
  regFull : rationalGenusZero
  regBase : rationalPlacesClassified
  latticeCount : laurentEmbedding
  latticeWitness : laurentLeadingCoeff
  latticeSpec : laurentCoeffsOfExpansion
  latticeFrame : derivationLaurentCoeffs
  latticeDual : residueIndepUniformizer
  frameExt : residueFrameChange
  normFull : residueTheorem
  dualCount : residueLogDeriv
  diffAux : ResidueCriterionForApproximation
  diffFull : weakApproximation
  weightEnergy : strongApproximation
  regularExt : fundamentalIdentity
  regular6 : orderPullbackRamification
  regularBasis : RiemannHurwitzFormula2
  regularMatrix : normOrderSum
  regularCover : charpolyReduction
  inertiaReg : galoisTransitive
  inertia : InertiaCardAndCharacterInjectivity
  matrixBase : integralClosureIff
  weightData3 : BasePointFreePencilTrick
  weightAux : pluricanonicalGenerates
  auxD : existsBaseExtension
  localChart3 : TensorSquareIsDomain
  localLift2 : genusBaseInvariant
  localBase : placesBaseExtension
  frameLocal : rrDimBaseInvariant
  frameSetup : derivationsExtendBase
  inertiaBase : orderTransport
  inertiaAux : transportCurveGenus
  valSub2 : canonicalOrderUniformizer
  auxA : finiteExtCurve
  auxB2 : subfieldCurve
  basisData3 : residueLinear
  basisSpec : residueZeroOfRegular
  basisBound : residueSimplePole
  weightGluing : rrSpaceNegDegree
  weightData : riemannRochLarge
  weightSpec2 : rrDimDropPoint
  weightPos : rrDimLeDegree
  weightGlobal : genusZeroCoordinate
  diffWeights : basePointFreeSurjective
  regularDiff : pullbackRRSpaceIff
  setupA : derivationExtendsAlgebraic
  setupB : derivationExtendsTranscendental

end ArithmeticCore.ValuedFunctionFields
