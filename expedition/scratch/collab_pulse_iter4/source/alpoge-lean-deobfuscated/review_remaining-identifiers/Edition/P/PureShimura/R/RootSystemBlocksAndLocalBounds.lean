/- Reading edition
Defines root decomposition data, block idempotents, valuation-controlled approximations
and l-adic embeddings into ℂ, then states number-field facts on discriminants,
unit-modulus integral elements and divisor counts as propositional interfaces.
-/

import P.PureShimura.P.PadicLieGroupUnipotentApproximationFramework
import P.PureShimura.A.ArithmeticPointBoundInputs

set_option autoImplicit false
noncomputable section
namespace PureShimura2.PadicLevelBounds
open Matrix NumberField
open L (harm)
open Transfer4 (Lower2)
open E (ComplexSubfield IsMinimalFlat)
open GeometricPointStabilizers (AllIntegral FrameworkConditions IsEquivariantEmbedding DiagonalTorsion ExplicitAbc respectsWeights toFamily2 hScaledBound)
open SubdataAndModularForms (hMem8)
open W (isIrreducibleDatum)

section
variable {n n' : ℕ} (L : LieLattice2 n) (L' : LieLattice2 n') {K : Type} [Field K]
structure RootDecomposition (T : Submodule K (Vec2 n K)) where
  m : ℕ
  z : Fin m → Vec2 n K
  π : Fin m → SquareMatrix n K
  α : Fin m → Vec2 n K →ₗ[K] K
  conjIndex2 : Fin m → Fin m
  A : Fin m → Fin m → ℤ
  dec : ∀ y, y - ∑ i, π i *ᵥ y ∈ T ∧ ∀ i, π i *ᵥ y ∈ Submodule.span K {z i}
  consequence_of_common_and_shared : ∀ i, z i ≠ 0 ∧ π i *ᵥ z i = z i ∧ (∀ j, j ≠ i → π j *ᵥ z i = 0) ∧ ∀ s ∈ T, π i *ᵥ s = 0
  norm_charpoly_root_le : ∀ s ∈ T, (∀ s' ∈ T, ad L K s *ᵥ s' = 0) ∧ ∀ i, ad L K s *ᵥ z i = α i s • z i ∧ α (conjIndex2 i) s = -α i s
  inj : ∀ i j, (∀ s ∈ T, α i s = α j s) → i = j
  co : ∀ i, ad L K (z i) *ᵥ z (conjIndex2 i) ∈ T ∧ A i i = 2 ∧ ∀ j, α j (ad L K (z i) *ᵥ z (conjIndex2 i)) = A i j ∧ |A i j| ≤ n
def Condition (e : SquareMatrix n K) : Prop := e * e = e ∧ eᵀ * killingMatrix2 L K = killingMatrix2 L K * e ∧ (∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a) ∧
  (∃ a, ad L K (e *ᵥ a) * e ≠ 0) ∧ ∀ V ≤ LinearMap.range e.mulVecLin, (∀ a, ∀ y ∈ V, ad L K (e *ᵥ a) *ᵥ y ∈ V) →
    V = ⊥ ∨ V = LinearMap.range e.mulVecLin
def productCoeff (e : SquareMatrix n K) (e' : SquareMatrix n' K) (ψ : Matrix (Fin n') (Fin n) K) : Prop := Condition L e ∧ Condition L' e' ∧ ψ * e = ψ ∧
  LinearMap.range ψ.mulVecLin = LinearMap.range e'.mulVecLin ∧ ∀ a, ψ * ad L K (e *ᵥ a) = ad L' K (ψ *ᵥ a) * ψ
variable {L} {T T' : Submodule K (Vec2 n K)} (R : RootDecomposition L T) (v : Val K)
def RootDecomposition.c (i : Fin R.m) : Vec2 n K := ad L K (R.z i) *ᵥ R.z (R.conjIndex2 i)
def RootDecomposition.BoxRow (e : SquareMatrix n K) : Prop := (∀ s ∈ T, ad L K s * e = e * ad L K s) ∧ (∀ i j, e *ᵥ R.z i = R.z i → j ≠ i → j ≠ R.conjIndex2 i →
  ad L K (R.z i) *ᵥ ad L K (R.z i) *ᵥ R.z j = 0) ∧ 2 ≤ Module.finrank K ↥(LinearMap.range e.mulVecLin ⊓ T)
def RootDecomposition.TaggedIndex (φ : Matrix (Fin n') (Fin n) K) (b : ℝ) : Prop := ∀ i y s, 0 ≤ s → logT v s (φ *ᵥ y) → logT v (b * s) (φ *ᵥ R.π i *ᵥ y)
def RootDecomposition.BoundedRepresentation (e : SquareMatrix n K) (φ : Matrix (Fin n') (Fin n) K) (b : ℝ) : Prop := (∀ i, e *ᵥ R.z i = R.z i → ∀ j k,
  v.ν ((φ *ᵥ R.z i) j) * v.ν ((φ *ᵥ R.z (R.conjIndex2 i)) k) ≤ b) ∧
  ∀ s ∈ T, ∀ r, 0 ≤ r → (∀ i, e *ᵥ R.z i = R.z i → v.ν (R.α i s) ≤ r) → logT v (b * r) (φ *ᵥ e *ᵥ s)
variable (L)
def Is (e : SquareMatrix n K) (ψ : Matrix (Fin n') (Fin n) K) (𝒜 : Subgroup (GL (Fin n) K)) : Prop := 𝒜 ≤ congruenceSubgroup3 L v 1 ⊓ genericFiberMap {e} ∧
  ∀ g ∈ 𝒜, ∀ y s, logT v s (ψ *ᵥ y) → logT v s (ψ *ᵥ g.1 *ᵥ y)
def IteratedContraction (c : ℕ) (e : SquareMatrix n K) (ψ : Matrix (Fin n') (Fin n) K) (T : Submodule K (Vec2 n K)) (a : Vec2 n K) : Prop :=
  a ∈ T ∧ a ≠ 0 ∧ e *ᵥ a = a ∧ residualTerm2 L c a ∧ ∀ σ : K ≃+* K, (∀ x, v.ν (σ x) = v.ν x) → e.map σ = e → ψ.map σ = ψ →
    (∀ s, σ ∘ s ∈ T ↔ s ∈ T) → σ ∘ a = a
variable {L} [CharZero K] (R' : RootDecomposition L T')
structure isChartPlace (c : ℕ) (b : ℝ) (e : SquareMatrix n K) (e' : SquareMatrix n' K) (ψ : Matrix (Fin n') (Fin n) K) : Prop where
  ok : withinBounds L v c b ∧ withinBounds L' v c b
  hOrderAux : productCoeff L L' e e' ψ ∧ R.BoxRow e ∧ R'.BoxRow e
  rowSchedule : RationalPeriodMap v b e ∧ RationalPeriodMap v b e' ∧ (∀ i, RationalPeriodMap v b (R.π i)) ∧ (∀ i, RationalPeriodMap v b (R'.π i)) ∧ R.TaggedIndex v ψ b ∧ R'.TaggedIndex v ψ b
structure WeightControlled (T' : Submodule K (Vec2 n K)) (c : ℕ) (e : SquareMatrix n K) (μ h x E F hw : Vec2 n K) (B : Prop) : Prop where
  ty : IsPrimrecBoundedIndex L c e h x E F B
  mem : h ∈ T ∧ x ∈ T ∧ E ∈ Set.range R.z ∧ F ∈ Set.range R.z ∧ (x - e *ᵥ x = μ - e *ᵥ μ ∨ e *ᵥ x = x)
  w : hw ∈ T' ∧ e *ᵥ hw = hw ∧ hw ≠ 0 ∧ residualTerm2 L c hw
variable (L) in
def FieldInequalityAt (T : Submodule K (Vec2 n K)) (c : ℕ) (e : SquareMatrix n K) (ψ : Matrix (Fin n') (Fin n) K) (h hw : Vec2 n K) (r : ℝ) : Prop :=
  (∀ i, IsBoundedApproximation v r (lo L hw i) (lo L h i) ∧ IsBoundedApproximation v r (lo L h i) (lo L hw i)) ∧ (∃ a, IteratedContraction L v c e ψ T a) ∧
  ∀ 𝒜, Is L v e ψ 𝒜 → (filtrationApproxSubgroup L v h r).relIndex 𝒜 ≠ 0 ∧ (filtrationApproxSubgroup L v h r).relIndex 𝒜 ≤ (2 * c + 1) ^ n
end

def structureProperties : Prop := ∀ n n' (L : LieLattice2 n) (L' : LieLattice2 n') (K : Type) [Field K] [CharZero K] T (R : RootDecomposition L T) (e : SquareMatrix n K) e' ψ,
  (killingMatrix2 L K).det ≠ 0 → (killingMatrix2 L' K).det ≠ 0 → productCoeff L L' e e' ψ → R.BoxRow e → (∀ a, e *ᵥ a = a → ψ *ᵥ a = 0 → a = 0) ∧
  (∃ q q' : ℕ, 0 < q ∧ q ≤ 4 * n ∧ 0 < q' ∧ q' ≤ n' ^ 3 ∧ ∀ a b, (q : K) * (ψ *ᵥ a) ⬝ᵥ killingMatrix2 L' K *ᵥ ψ *ᵥ b =
    q' * (ad L K (e *ᵥ a) * ad L K (e *ᵥ b) * e).trace) ∧ (∀ s ∈ T, e *ᵥ s ∈ T) ∧ ∀ i, (e *ᵥ R.z i = R.z i ∨ e *ᵥ R.z i = 0) ∧
    ((∀ s ∈ T, R.α i (e *ᵥ s) = 0) → ad L K (R.z i) * e = 0) ∧ (e *ᵥ R.z i = R.z i → e *ᵥ R.z (R.conjIndex2 i) = R.z (R.conjIndex2 i) ∧
      residualTerm2 L 2 (R.c i) ∧ ∀ j, j ≠ i → j ≠ R.conjIndex2 i → |R.A i j| ≤ 1)
def ForAllThetaCoordinateModels (P : ℕ → ℕ → ∀ {n n' : ℕ} {L : LieLattice2 n} (_ : LieLattice2 n') {K : Type} [Field K] [CharZero K] {T T' : Submodule K (Vec2 n K)},
    RootDecomposition L T → RootDecomposition L T' → Val K → ℝ → SquareMatrix n K → Matrix (Fin n') (Fin n) K → Prop) : Prop := ∀ n n', ∃ c₀, ∀ c, c₀ ≤ c → ∃ C,
  ∀ (L : LieLattice2 n) (L' : LieLattice2 n') (K : Type) [Field K] [CharZero K] T T' (R : RootDecomposition L T) (R' : RootDecomposition L T') (v : Val K) b e e' ψ,
    isChartPlace L' R v R' c b e e' ψ → P c C L' R R' v b e ψ
def MainReduction3 : Prop := ForAllThetaCoordinateModels fun c C _ _ L _ _ _ _ T _ R _ v b e ψ => R.BoundedRepresentation v e ψ (b ^ C) ∧ R.BoundedRepresentation v e e (b ^ C) ∧
  ∀ a ∈ T, residualTerm2 L c a → logT v (b ^ C) a
def largeEntryWitnessStatement : Prop := ForAllThetaCoordinateModels fun c C _ _ L _ _ _ _ T T' _ _ v b e ψ => ∀ i j, b ^ C < v.ν (ψ i j) → ∃ a r, IteratedContraction L v c e ψ T a ∧ 0 < r ∧
  r ^ c * v.ν (ψ i j) ≤ b ^ C ∧ let V := LinearMap.range e.mulVecLin
  let Q := fun a' => ∃ u u', UniformResiduesBelowDepth L v c V a r u ∧ UniformResiduesBelowDepth L v c V (-a) (b ^ C) u' ∧ a' = (u * u').1 *ᵥ a
  (∃ a' ∈ T', Q a') ∧ ∀ 𝒜, Is L v e ψ 𝒜 → ∀ g ∈ 𝒜, Q (g.1 *ᵥ a)
def embeddingDomainCorrespondence : Prop := ∀ n, ∃ c₀, ∀ c, c₀ ≤ c → ∀ (L : LieLattice2 n) (K : Type) [Field K] [CharZero K] T (R : RootDecomposition L T) (e : SquareMatrix n K) μ a,
  (killingMatrix2 L K).det ≠ 0 → Condition L e → R.BoxRow e → μ ∈ T → residualTerm2 L 1 μ → e *ᵥ μ ≠ 0 → a ∈ T → a ≠ 0 → e *ᵥ a = a → residualTerm2 L c a →
  ∃ h x E F B, WeightControlled R T c e μ h x E F h B ∧ ∀ i, ∀ y ∈ wt L a i, e *ᵥ y = y → (i = 0 → y ∈ wt L h 0) ∧ (i ≤ 0 → y ∈ lo L h 0)
def polynomialClosureProperties : Prop := ForAllThetaCoordinateModels fun c C _ _ L _ _ _ _ T T' R _ v b e ψ => ∀ μ ∈ T, residualTerm2 L 1 μ → e *ᵥ μ ≠ 0 → ∀ i j, b ^ C < v.ν (ψ i j) →
  ∃ h x E F hw B r, WeightControlled R T' c e μ h x E F hw B ∧ 0 < r ∧ r ^ c * v.ν (ψ i j) ≤ b ^ C ∧ FieldInequalityAt L v T c e ψ h hw r

structure Place2 (l : ℕ) [Fact l.Prime] extends Val ℂ where
  κ : ℚ_[l] →+* ℂ
  nm : ∀ a, ν (κ a) = ‖a‖
  iso : ∀ σ : ℂ ≃+* ℂ, (∀ a, σ (κ a) = κ a) → ∀ z, ν (σ z) = ν z
  fix : ∀ z, (∀ σ : ℂ ≃+* ℂ, (∀ a, σ (κ a) = κ a) → σ z = z) → z ∈ κ.range
  powAct : ∀ (σ : ℂ ≃+* ℂ) (F : ComplexSubfield), FiniteDimensional ℚ F → (∀ z ∈ F, ν (σ z) < 1 ↔ ν z < 1) →
    ∃ ρ : ℂ ≃+* ℂ, (∀ a, ρ (κ a) = κ a) ∧ ∀ z ∈ F, ρ z = σ z
def Place2.IsProductDecomp {l : ℕ} [Fact l.Prime] (v : Place2 l) (σ : ℂ ≃+* ℂ) : Prop := ∀ a, σ (v.κ a) = v.κ a
def IsRelated2 (F : ComplexSubfield) (σ τ : ℂ ≃+* ℂ) : Prop := ∀ z ∈ F, σ z = τ z
def BoundedSplitPrimeForPairs : Prop := ∀ (l : ℕ) [Fact l.Prime], Nonempty (Place2 l) ∧ (∀ (v : Val ℂ) z, IsIntegral ℤ z → v.ν z ≤ 1) ∧
  ∀ (d a : ℕ) (z : ℂ), (minpoly ℚ z).natDegree ≤ d → IsIntegral ℤ ((l : ℂ) ^ (a + 1) * z) → ¬ IsIntegral ℤ ((l : ℂ) ^ a * z) →
    ∃ v : Place2 l, (l : ℝ) ^ (a + 1) ≤ v.ν z ^ (2 * d)
def productFormulaBound : Prop := ∀ (F : ComplexSubfield) [NumberField F] (ξ : F) (s : ℚ) (R : ℝ), ξ ≠ 0 → s ≠ 0 → (∀ τ : F →+* ℂ, ‖τ ξ‖ ≤ R) →
  (∀ (l : ℕ) [Fact l.Prime], ∃ v : Place2 l, ∏ τ : F →+* ℂ, v.ν (τ ξ) ≤ ‖(s : ℚ_[l])‖) → |(s : ℝ)| ≤ R ^ Module.finrank ℚ F
def unitModulusIntegralCountBound : Prop := ∀ d, ∃ c : ℕ, ∀ (F : ComplexSubfield) [NumberField F] (N : ℕ), Module.finrank ℚ F ≤ d → 0 < N →
  {χ : ℂ | χ ∈ F ∧ IsIntegral ℤ (N * χ) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ χ‖ = 1}.encard ≤ (c * N.divisors.card ^ c : ℕ)
def FieldDegreeStatement : Prop := ∃ c : ℕ, ∀ f, ∃ F : ComplexSubfield, FiniteDimensional ℚ F ∧ f ≤ Module.finrank ℚ F ∧
  (∀ z ∈ F, ∀ σ : ℂ ≃+* ℂ, σ z ∈ F ∧ star z = z) ∧ ∀ (l : ℕ) [Fact l.Prime] (v : Place2 l), ∃ s : Finset (ℂ ≃+* ℂ), s.card ≤ c ∧
    ∀ σ, v.IsProductDecomp σ → ∃ τ ∈ s, IsRelated2 F σ τ
def FieldEnlargementBound : Prop := ∀ d, ∃ c : ℕ, ∀ (F K : ComplexSubfield) [NumberField F] [NumberField K] (S : Set ℂ) (H : ℕ), Module.finrank ℚ F ≤ d →
  F = IntermediateField.adjoin ℚ S → K ≤ F → (∀ z ∈ S, IsIntegral ℤ z ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ z‖ ≤ H) → (discr K).natAbs ≤ (H + 2) ^ c
def SchemeClassFromZeroBound : Prop := ∀ d, ∃ c : ℕ, ∀ (F : ComplexSubfield) [NumberField F] (q : ℕ) (𝓛 : Finset Nat.Primes) (a : Nat.Primes → ℕ)
  (v : ∀ l : Nat.Primes, Place2 l), Module.finrank ℚ F ≤ d → 0 < q → (∀ l ∈ 𝓛, ¬ l.1 ∣ q) → ∃ (π : ℂ) (m : ℕ), π ∈ F ∧ 0 < m ∧
    m ≤ (q + (discr F).natAbs + 2) ^ c ∧ m.Coprime q ∧ IsIntegral ℤ ((π - 1) / q) ∧ ∀ l (σ : ℂ ≃+* ℂ) (k : ℕ),
      (k = a l ∧ l ∈ 𝓛 ∧ ∃ ρ, (v l).IsProductDecomp ρ ∧ IsRelated2 F σ ρ) ∨ (k = 0 ∧ ¬ (l ∈ 𝓛 ∧ ∃ ρ, (v l).IsProductDecomp ρ ∧ IsRelated2 F σ ρ)) →
        (v l).ν m ≤ (v l).ν (σ π) * l.1 ^ k ∧ (v l).ν (σ π) * l.1 ^ k ≤ 1
def divisorCountBounds : Prop := ∀ k : ℕ, ∃ c : ℕ, ∀ N : ℕ, 0 < N → N.divisors.card ^ k ≤ c * N ∧ 2 ^ N.primeFactors.card ≤ N.divisors.card

def IsIntegralWithDenom {a b : Type} (q : ℕ) (A : Matrix a b ℂ) : Prop := ∀ i, AllIntegral (((q : ℂ) • A) i)
def entriesInField {a b : Type} (F : ComplexSubfield) (A : Matrix a b ℂ) : Prop := ∀ i j, A i j ∈ F
structure firstRadius {D : Datum2} (x : Vec2 D.n ℝ) {𝔱 : RationalSubspace D.n} (δ : SquareMatrix D.n ℚ) (R : RootDecomposition D.L (degreeBlock 𝔱)) (F : ComplexSubfield) (q : ℕ) : Prop where
  pt : D.IsAdmissibleExtension 𝔱 x ∧ 0 < q ∧ Lie.IsSpecialPoint F
  pr : ∀ i, R.π i ∈ Algebra.adjoin ℂ {hMem8 δ} ∧ IsIntegralWithDenom q (R.π i) ∧ entriesInField F (R.π i) ∧ (∀ j, R.z i j ∈ F) ∧
    (R.π i).map star = R.π (R.conjIndex2 i) ∧ ∀ σ : ℂ ≃+* ℂ, ∃ j, (R.π i).map σ = R.π j
  inducedMap : ∀ c, ∀ a ∈ degreeBlock 𝔱, residualTerm2 D.L c a → star a = -a ∧ ∀ j, a j ∈ F
def BoundedDenominatorStatement : Prop := ∀ D : Datum2, isIrreducibleDatum D → ∃ c : ℕ, ∀ y U t (E : ℕ) x 𝔱 δ, DiagonalTorsion D y U t E x 𝔱 δ → ∃ (R : RootDecomposition D.L (degreeBlock 𝔱)) (q : ℕ),
  q ≤ (E + 2) ^ c ∧ firstRadius x δ R (.adjoin ℚ ((minpoly ℚ δ).rootSet ℂ)) q ∧ (minpoly ℚ δ).natDegree ≤ D.n ∧
    ∀ χ ∈ (minpoly ℚ δ).rootSet ℂ, IsIntegral ℤ (q * χ) ∧ ‖χ‖ = 1
structure ProjectorTorusData (D : Datum2) (U 𝔱 : RationalSubspace D.n) (t : Vec2 D.n ℤ) (e ε : SquareMatrix D.n ℂ) (μ : Vec2 D.n ℂ) (w : GL (Fin D.n) ℂ) (q : ℕ) : Prop where
  fa : ε * ε = ε ∧ ε * e = e ∧ ε ∈ lieCenter D.L ℂ ∧ ∀ ω ∈ lieCenter D.L ℂ, ∃ z : ℂ, ε * ω = z • ε
  mu : μ ∈ degreeBlock 𝔱 ∧ ε *ᵥ μ = μ ∧ residualTerm2 D.L 1 μ ∧ e *ᵥ μ ≠ 0 ∧ μ - e *ᵥ μ ∈ degreeBlock (hScaledBound D U t) ∧ hScaledBound D U t ≤ 𝔱
  ww : w ∈ G D.L ℂ ∧ w.1 * e = e ∧ (∀ a ∈ degreeBlock 𝔱, w ∈ vecStabilizer a) ∧ 0 < q ∧ IsIntegralWithDenom q w.1 ∧ IsIntegralWithDenom q w⁻¹.1 ∧
    (∀ σ : ℂ ≃+* ℂ, e.map σ = e → w.1.map σ = w.1) ∧ ∀ k ∈ G D.L ℂ, (k ∈ genericFiberMap {e} → (∀ a ∈ degreeBlock (hScaledBound D U t), k ∈ vecStabilizer a) → k ∈ genericFiberMap {w.1}) ∧
      ∀ a, a ≠ 0 → e *ᵥ a = a → k ∈ genericFiberMap {w.1} ⊓ vecStabilizer a → k ∈ genericFiberMap {e}
def centralIdempotentDataStatement : Prop := ∀ D : Datum2, ∃ c : ℕ, ∀ y U t (B E q : ℕ) e x 𝔱 δ (R : RootDecomposition D.L (degreeBlock 𝔱)) F, FrameworkConditions D y U t B → IsEquivariantEmbedding D U e →
  DiagonalTorsion D y U t E x 𝔱 δ → firstRadius x δ R F q → R.BoxRow e ∧ entriesInField F e ∧ e.map star = e ∧ ∃ ε μ w q', q' ≤ (B + q + 2) ^ c ∧ ProjectorTorusData D U 𝔱 t e ε μ w q'
def RetractionForLocalCharts : Prop := ∀ D D' : Datum2, ∃ (c : ℕ) (F₀ : ComplexSubfield), FiniteDimensional ℚ F₀ ∧ (∀ z ∈ F₀, ∀ σ : ℂ ≃+* ℂ, σ z ∈ F₀ ∧ star z = z) ∧
  ∀ y y' U U' β e e' ψ (N N' : ℕ), D.IsMinimalLie U y → D'.IsMinimalLie U' y' → ExplicitAbc ψ U U' β e e' → D.PrimePowerOrbitLocalSpec (toFamily2 D U) N → D'.PrimePowerOrbitLocalSpec (toFamily2 D' U') N' →
    productCoeff D.L D'.L e e' ψ ∧ (∀ σ : ℂ ≃+* ℂ, IsRelated2 F₀ σ (.refl ℂ) → e.map σ = e → ψ.map σ = ψ) ∧ ∀ T (R : RootDecomposition D.L T), R.BoxRow e →
      0 < c ∧ IsIntegralWithDenom (c * N ^ 2) e ∧ IsIntegralWithDenom (c * N' ^ 2) e'
end PureShimura2.PadicLevelBounds
