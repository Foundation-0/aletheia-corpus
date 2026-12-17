/- Reading edition
Sets up lattice expressions over seven coordinates mod pⁿ and states the constraints a
distance function must meet, then asserts compatible constants and approximating lattice
models exist for valued geometries.
-/

module

public import P.CoordinateModels.L.LatticeExpressionsAndStageDataPart2

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.CoordinateModels
open GrowthScaleModels

abbrev ExpressionDistance := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ), ℝ →
  LatticeExpression (Constraint (CoordinateFamily (ZMod (p ^ n)))) → LatticeExpression (Constraint (CoordinateFamily (ZMod (p ^ n)))) → ℝ
abbrev ExponentVector := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeCoordinates.ResidueClosureModel p) (n : ℕ), PrimePowerCombination W n → ℝ → Prop

def one2 : Finset (Fin 7) := {0, 1, 4, 5, 6}
def sig {A : Type} [CommRing A] (v : Fin 3) (e : ℕ) (z : Fin 3 → A) : CoordinateFamily A :=
  ![![z 1 ^ e * z 2, z 0, z 1 ^ e * z 2 - z 0] v, ![z 0, z 1 ^ e * z 2, z 0] v, 0, 0, z 1, z 2, z 1]
def pairSignature {A : Type} [CommRing A] (v : Fin 3) (z : Fin 2 → A) : CoordinateFamily A :=
  ![z 0, z 1, z 0, z 1, 0, 0, ![z 0, z 1, z 0 + z 1] v]
def boundedNonnegIntVectors (d B : ℕ) : List (Fin d → ℤ) :=
  (Finset.univ : Finset (Fin d → Fin (B + 1))).toList.map fun z i => ((z i : ℕ) : ℤ)
def up (A : Type) [IntCast A] (x : LatticeExpression (Constraint (CoordinateFamily ℤ))) : LatticeExpression (Constraint (CoordinateFamily A)) :=
  x.map (Constraint.map fun z l => (z l : A))

structure EstimateParameters where
  n : ℕ
  r₀ : ℕ
  B : ℕ
  θ : ℝ
  g : ℕ → ℝ
  alpha : ℝ≥0
  exponent9 : ℝ≥0
  γ₁ : ℝ
  g₂ : ℝ
  γ₂ : ℝ
  twistedBlock : ℝ

namespace EstimateParameters
variable (c : EstimateParameters)
def tailWeights : Fin 7 → ℝ≥0 := ![0, 0, 0, 0, 1, 1, 1]
def w₁ : Fin 7 → ℝ≥0 := ![c.alpha, c.exponent9, 0, 0, 0, 0, 0]
def w₂ : Fin 7 → ℝ≥0 := ![c.alpha, c.exponent9, c.alpha, c.exponent9, 0, 0, 0]
def h {V : Type} : LatticeExpression (Constraint V) := .atom (.c tailWeights c.θ)
def o (γ : ℝ) : LatticeExpression (Constraint (CoordinateFamily ℤ)) := .atom (.t 0 {6} γ)
def a (v : Fin 3) (e : ℕ) : LatticeExpression (Constraint (CoordinateFamily ℤ)) :=
  .joinExpressions (.atom (.t (sig v e 0) one2 (5 * c.θ))) ((boundedNonnegIntVectors 3 c.B).map fun z => .atom (.t (sig v e z) one2 (5 * c.θ)))
def d (v : Fin 3) : LatticeExpression (Constraint (CoordinateFamily ℤ)) :=
  .joinExpressions (.atom (.t (pairSignature v 0) Finset.univ (3 * c.θ)))
    ((boundedNonnegIntVectors 2 c.B).map fun z => .atom (.t (pairSignature v z) Finset.univ (3 * c.θ)))
open Classical in
def types : Finset (Fin 3 × ℕ) := (Finset.univ ×ˢ Finset.Icc 1 (c.r₀ ^ 2)).filter fun q => 0 < c.g q.2
def k₁ : LatticeExpression (Constraint (CoordinateFamily ℤ)) :=
  .joinExpressions (c.h ⊔ .atom (.c c.w₁ c.γ₁)) (c.types.toList.map fun q => c.a q.1 q.2 ⊓ o (c.g q.2 + 4 * c.θ))
def k₂ : LatticeExpression (Constraint (CoordinateFamily ℤ)) :=
  .joinExpressions (c.h ⊔ .atom (.c c.w₂ c.γ₂)) ([1, 2].map fun v => c.k₁ ⊓ c.d v ⊓ o (c.g₂ + 2 * c.θ))

structure DistanceBounds (D : ExpressionDistance) (p : ℕ) [Fact p.Prime] (N : ℝ) : Prop where
  free : ∀ (z z' : CoordinateFamily (ZMod (p ^ c.n))) (T T' : Finset (Fin 7)) θ', T ⊆ T' → (∀ l ∈ T, z l = z' l) → 0 ≤ θ' →
    D p c.n N (.atom (.t z T' θ')) (.atom (.t z' T θ')) = 0
  hFamilyMono : ∀ (z z' : CoordinateFamily (ZMod (p ^ c.n))) (T T' : Finset (Fin 7)) θ', T ⊆ T' → (∀ l ∈ T, (l : ℕ) < 4 → z l = z' l) →
    0 ≤ θ' → D p c.n N (.atom (.t z T' θ')) (.atom (.t z' T (θ' + c.θ)) ⊔ c.h) = 0
  hTypeZero : ∀ q ∈ c.types, ∀ z, D p c.n N (.atom (.t (sig q.1 q.2 z) one2 (4 * c.θ))) (up _ (c.a q.1 q.2)) = 0
  hVertZero : ∀ v z, D p c.n N (.atom (.t (pairSignature v z) Finset.univ (2 * c.θ))) (up _ (c.d v)) = 0
  hUnitAdd : ∀ x y : ZMod (p ^ c.n), IsUnit y → IsUnit (x + y) →
    c.twistedBlock ≤ D p c.n N (.atom (.t ![x, y, x, y, 0, 0, 0] Finset.univ c.θ)) (up _ c.k₂)
end EstimateParameters

def HasUniformConstants (D : ExpressionDistance) : Prop :=
  ∃ C : ℝ, ∀ (r₀ : ℕ) (L : ℝ) (alpha exponent9 : ℝ≥0), 1 ≤ r₀ → alpha ≤ 3 / 5 → 1 / 2 ≤ exponent9 → exponent9 ≤ 3 / 5 →
    ∃ (c : EstimateParameters) (T Λ N₀ P₀ : ℝ), c.r₀ = r₀ ∧ c.alpha = alpha ∧ c.exponent9 = exponent9 ∧ 0 < c.n ∧ 0 < T ∧ L ≤ Λ ∧ 0 < c.θ ∧ 0 < c.twistedBlock ∧
      (∀ e : ℕ, 1 ≤ e → e ≤ r₀ ^ 2 → T * ((e - 1) * Λ - C * e) ≤ c.g e) ∧
      0 ≤ c.γ₁ ∧ c.γ₁ ≤ T * ((alpha + exponent9) * Λ + C) ∧ 0 ≤ c.γ₂ ∧ c.γ₂ < c.g₂ ∧
      ∀ (p : ℕ) [Fact p.Prime] (N : ℝ), P₀ ≤ p → N₀ ≤ N → N ^ 3 ≤ p → c.DistanceBounds D p N

def ApproximatesDistance (X : ExponentVector) (D : ExpressionDistance) : Prop :=
  ∀ (n : ℕ) {V : Type} (𝒲 : List (LatticeExpression (Constraint V) × LatticeExpression (Constraint V))) (η : ℝ), 0 < n →
    (∀ q ∈ 𝒲, q.1.everyAtom Constraint.withinBounds ∧ q.2.everyAtom Constraint.withinBounds) → 0 < η →
    ∃ (s : InfiniteDepthScaling) (v₀ σ₀ : ℝ), 0 < v₀ ∧ ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeCoordinates.ResidueClosureModel p) (ζ : PrimePowerCombination W n) (σ : ℝ)
      (E : IsPlaneNorm n → SampleDomain → ZMod (p ^ n)) (y : V → CoordinateFamily (ZMod (p ^ n))),
      X p W n ζ (σ ^ 2) → Uniform2 (fun ω α => E α ω) → σ₀ ≤ σ → σ ^ 3 ≤ p →
      let val := fun x : LatticeExpression (StageDatum (CoordinateFamily (ZMod (p ^ n))) n) => x.eval (stageSubspace ζ E σ)
      let relationValue := ValuedLattice.rel (val (s.M n)) (val (s.CoordPolynomial n))
      v₀ ≤ relationValue ∧ ∀ q ∈ 𝒲,
        |ValuedLattice.rel (val ((q.1.map (Constraint.map y)).compose_sum (s.S n))) (val ((q.2.map (Constraint.map y)).compose_sum (s.S n))) -
          relationValue * D p n (s.N * σ) (q.1.map (Constraint.map y)) (q.2.map (Constraint.map y))| ≤ η * relationValue

def IsAdmissibleExtension (R : GrowthScale) (τ : Fin 7 → ℝ≥0) (x : CoordinateFamily IntegerSequence) : Prop :=
  ∀ l, R.ExpBounded (x l) ∧ R.budget (fun i => Real.log (max 1 |(x l i : ℝ)|)) < τ l

def upper_companion (i m : ℕ) (x : CoordinateFamily IntegerSequence) : CoordinateFamily (ZMod m) := fun l => (x l i : ZMod m)

structure LatticeModel (X : ExponentVector) (R : GrowthScale) (τ : Fin 7 → ℝ≥0) : Type 1 where
  𝔏 : Type
  [rk : CompleteValuedLattice 𝔏]
  val : StageDatum (CoordinateFamily IntegerSequence) R.n → 𝔏
  Tight : CoordinateFamily IntegerSequence → Set 𝔏
  finiteIndex : (ℕ → ℕ) → ℝ → 𝔏 → 𝔏 → ℝ
  val_inv : ∀ y s t β, IsAdmissibleExtension R τ y → s ≤ t → val ⟨y, s, t, β⟩ = val ⟨0, s, t, β⟩
  corner : ∀ (t : SignedDigitExpansion R.n → ℝ≥0) S, (∀ β, S ≤ val ⟨0, 0, Pi.single β 1, 0⟩) → S ≤ val ⟨0, 0, t, 0⟩
  val_mem_tight : ∀ x : StageDatum (CoordinateFamily IntegerSequence) R.n, IsAdmissibleExtension R τ x.y → x.SlotIndex → val x ∈ Tight x.y
  supMemTight : ∀ z, IsAdmissibleExtension R τ z → ∀ S ∈ Tight z, ∀ S' ∈ Tight z, S ⊔ S' ∈ Tight z
  infMemTight : ∀ z, IsAdmissibleExtension R τ z → ∀ S ∈ Tight z, ∀ S' ∈ Tight z, S ⊓ S' ∈ Tight z
  tight_zero : ∀ y : CoordinateFamily ℤ, Tight (fun l => (y l : IntegerSequence)) = Tight 0
  rel_bound : ∀ u g S S', (Place2.fin u).withinBounds R → 0 ≤ g → finiteIndex u g S S' ≤ (Place2.fin u).depth R * g * ValuedLattice.rel S S'
  finiteIndex_triangle : ∀ u g S S' S'', (Place2.fin u).withinBounds R → 0 ≤ g → finiteIndex u g S S'' ≤ finiteIndex u g S S' + finiteIndex u g S' S''
  supMono : ∀ u g z S', (Place2.fin u).withinBounds R → 0 ≤ g → IsAdmissibleExtension R τ z → ∀ S₁ ∈ Tight z, ∀ S₂ ∈ Tight z,
    finiteIndex u g (S₁ ⊔ S₂) S' ≤ finiteIndex u g S₁ S' + finiteIndex u g S₂ S'
  inf_bound : ∀ u g z S, (Place2.fin u).withinBounds R → 0 ≤ g → IsAdmissibleExtension R τ z → ∀ S₁ ∈ Tight z, ∀ S₂ ∈ Tight z,
    finiteIndex u g S (S₁ ⊓ S₂) ≤ finiteIndex u g S S₁ + finiteIndex u g S S₂
  con : ∀ u g z s β, (Place2.fin u).withinBounds R → 0 < (Place2.fin u).depth R → 2 * (Place2.fin u).depth R < τ 6 → 0 ≤ g → IsAdmissibleExtension R τ z →
    z 6 = constantLift u → (∀ b, s b = if SignedDigitExpansion.slot b = 6 then 1 else 0) → finiteIndex u g (val ⟨z, s, 0, β⟩) (val ⟨0, s, 0, β - g⟩) ≤ 0
  hFiniteEstimate : ∀ {ι : Type} [Fintype ι] (u : ι → ℕ → ℕ) (g : ι → ℝ) z (ω : Fin 7 → ℝ≥0) (γ : ℝ) S K,
    (∀ f, (Place2.fin (u f)).withinBounds R ∧ 0 ≤ g f) → Pairwise (fun f f' => (Place2.fin (u f)).IsCoprime2 R (.fin (u f'))) →
    IsAdmissibleExtension R τ z → (∀ l, ω l = τ l ∨ ω l = 0 ∧ z l = 0) → ω ≠ 0 → 0 ≤ γ → S ∈ Tight z → K ∈ Tight 0 →
    S ≤ val ⟨0, 0, fun β => ω β.slot, 0⟩ → (S ⊔ K) ⊓ val ⟨0, 0, fun β => ω β.slot, γ⟩ ≤ K →
    (∑ f, (Place2.fin (u f)).depth R * g f - γ) * ValuedLattice.rel S K ≤ ∑ f, finiteIndex (u f) (g f) S K
  W : ∀ P : Nat.Primes, PrimeCoordinates.ResidueClosureModel P
  ζ : ∀ p : ℕ × Nat.Primes, PrimePowerCombination (p := p.2) (W p.2) R.n
  σ : ℕ × Nat.Primes → ℝ
  E : ∀ p : ℕ × Nat.Primes, IsPlaneNorm R.n → SampleDomain → ZMod ((p.2 : ℕ) ^ R.n)
  ex : ∀ᶠ p in R.indexedPrimeFilter, X p.2 (W p.2) R.n (ζ p) (σ p ^ 2) ∧ Uniform2 fun ω α => E p α ω
  hundred_le_lam : Tendsto σ R.indexedPrimeFilter atTop
  small : ∀ C : ℝ, ∀ᶠ p in R.indexedPrimeFilter, (C * σ p) ^ 3 ≤ ((p.2 : ℕ) : ℝ)
  red : ∀ x x' : LatticeExpression (StageDatum (CoordinateFamily IntegerSequence) R.n), x.everyAtom (fun a => IsAdmissibleExtension R τ a.y ∧ a.SlotIndex) →
    x'.everyAtom (fun a => IsAdmissibleExtension R τ a.y ∧ a.SlotIndex) →
    Tendsto (fun p : ℕ × Nat.Primes => ValuedLattice.rel ((x.map (StageDatum.map (upper_companion p.1 _))).eval (stageSubspace (ζ p) (E p) (σ p)))
      ((x'.map (StageDatum.map (upper_companion p.1 _))).eval (stageSubspace (ζ p) (E p) (σ p)))) R.indexedPrimeFilter (𝓝 (ValuedLattice.rel (x.eval val) (x'.eval val)))

attribute [instance] LatticeModel.rk

def ModelsExist (X : ExponentVector) : Prop :=
  ∀ (R : GrowthScale) (τ : Fin 7 → ℝ≥0), 0 < R.n → (∀ l, 0 < τ l ∧ τ l < 2 ∧ ∃ q : ℚ, (τ l : ℝ) = q) → Nonempty (LatticeModel X R τ)

end AuxiliaryTheory.CoordinateModels
