/- Reading edition
Defines paired coordinates, weighted stages and constraint expressions, together with a
complete valued lattice model carrying finite index bounds and prime power reductions.
-/

import P.Arithmetic.W.WittRuleSystemDimensionGains
import P.CoordinateModels.P.PrimeLatticeDistanceConstraints
import P.CoordinateModels.S.SpreadPredicateForFrames

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.G
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels
open AuxiliaryTheory.CoordinateModels (LatticeExpression PrimePowerPredicate InfiniteDepthScaling)

section CoordinateDepths
variable {ι : Type} (dep : ι → ℕ)

abbrev SignedDigitExpansion : Type := CoordinateModels.WittPolynomials.CoordIndex dep
def SignedDigitExpansion.slot {dep : ι → ℕ} (β : SignedDigitExpansion dep) : ι := β.1.1
def SignedDigitExpansion.depth3 {dep : ι → ℕ} (β : SignedDigitExpansion dep) : ℕ := β.1.2
abbrev IsPlaneNorm : Type := SignedDigitExpansion dep × Bool

def survives {A M : Type} [SMul A M] [Add M] (y : ι → A) (E : IsPlaneNorm dep → M) : IsPlaneNorm dep → M
  | (β, false) => E (β, false) + y (SignedDigitExpansion.slot β) • E (β, true)
  | (β, true) => E (β, true)

def wt {n : ℕ} (s t : SignedDigitExpansion dep → ℝ≥0) : IsPlaneNorm dep × Fin n → ℝ≥0 := fun q =>
  if (q.2 : ℕ) = SignedDigitExpansion.depth3 q.1.1 then (if q.1.2 then t q.1.1 else s q.1.1) else 0

open Classical in
def coordinateCountOverSlots [Fintype ι] (T : Finset ι) : ℕ := (Finset.univ.filter fun β : SignedDigitExpansion dep => SignedDigitExpansion.slot β ∈ T).card

structure StageDatum (V : Type) where
  y : V
  s : SignedDigitExpansion dep → ℝ≥0
  t : SignedDigitExpansion dep → ℝ≥0
  β : ℝ

variable {dep}
def StageDatum.map {V V' : Type} (f : V → V') (x : StageDatum dep V) : StageDatum dep V' := ⟨f x.y, x.s, x.t, x.β⟩
def StageDatum.SlotIndex {V : Type} (x : StageDatum dep V) : Prop := x.s ≠ 0 ∨ x.t ≠ 0

def stageSubspace [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] [NeZero p]
    {W : PrimeCoordinates.ResidueClosureModel p} {n : ℕ}
    (ζ : GrowthScaleModels.PrimePowerCombination W n) (E : IsPlaneNorm dep → PrimeCoordinates.SampleDomain → ZMod (p ^ n)) (σ : ℝ)
    (x : StageDatum dep (ι → ZMod (p ^ n))) :
    W.M.Sub Unit :=
  (ζ (survives dep x.y E) (wt dep x.s x.t)).step (x.β * σ)

def mapConstraint {V V' : Type} (f : V → V') : Constraint ι V → Constraint ι V'
  | .t z T θ => .t (f z) T θ
  | .c ω γ => .c ω γ

namespace InfiniteDepthScaling
variable (dep) (s : InfiniteDepthScaling) [Fintype ι] [DecidableEq ι] {V : Type} [Zero V]
def volume3 (β : SignedDigitExpansion dep) (α : ℝ) : StageDatum dep V := ⟨0, Pi.single β 1, Pi.single β 1, α⟩
def cut2 (ω : ι → ℝ≥0) (γ : ℝ) : StageDatum dep V := ⟨0, 0, fun β => ω (SignedDigitExpansion.slot β), γ * s.N⟩
def slotSubsetStageDatum (z : V) (T : Finset ι) (θ : ℝ) : StageDatum dep V :=
  ⟨z, fun β => if SignedDigitExpansion.slot β ∈ T then 1 else 0, 0, coordinateCountOverSlots dep T * s.A - θ * s.N⟩
def slotCell (β : SignedDigitExpansion dep) : LatticeExpression (StageDatum dep V) := .atom (volume3 dep β s.A) ⊓ .atom ⟨0, 0, Pi.single β 1, 0⟩
def M : LatticeExpression (StageDatum dep V) :=
  match (Finset.univ : Finset (SignedDigitExpansion dep)).toList with
  | [] => .atom ⟨0, 0, 0, s.A⟩
  | β :: l => .infList (slotCell dep s β) (l.map (slotCell dep s))
def CoordPolynomial : LatticeExpression (StageDatum dep V) :=
  M dep s ⊓ .joinExpressions (.atom (cut2 dep s 1 1)) ((Finset.univ : Finset (SignedDigitExpansion dep)).toList.map fun β =>
    .atom (volume3 dep β (s.A + s.ε * s.N)))
def S : Constraint ι V → LatticeExpression (StageDatum dep V)
  | .t z T θ => (M dep s ⊓ .atom (slotSubsetStageDatum dep s z T θ)) ⊔ CoordPolynomial dep s
  | .c ω γ => (M dep s ⊓ .atom (cut2 dep s ω γ)) ⊔ CoordPolynomial dep s
end InfiniteDepthScaling
end CoordinateDepths

section Setup2
variable {ι : Type}

def HasLogBudgetBelow (R : GrowthScale) (τ : ι → ℝ≥0) (x : ι → IntegerSequence) : Prop :=
  ∀ l, R.ExpBounded (x l) ∧ R.budget (fun i => Real.log (max 1 |(x l i : ℝ)|)) < τ l
def HasZeroLogGrowth (R : GrowthScale) (x : ι → IntegerSequence) : Prop :=
  ∀ l, R.ExpBounded (x l) ∧ R.budget (fun i => Real.log (max 1 |(x l i : ℝ)|)) = 0
def reduceAt (i m : ℕ) (x : ι → IntegerSequence) : ι → ZMod m := fun l => (x l i : ZMod m)

variable [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
structure InfiniteDepthModel (X : PrimePowerPredicate) (R : GrowthScale) (τ : ι → ℝ≥0) : Type 1 where
  𝔏 : Type
  [rk : CompleteValuedLattice 𝔏]
  val : StageDatum dep (ι → IntegerSequence) → 𝔏
  Tight : (ι → IntegerSequence) → Set 𝔏
  finiteIndex : (ℕ → ℕ) → ℝ → 𝔏 → 𝔏 → ℝ
  val_inv : ∀ y s t β, HasLogBudgetBelow R τ y → s ≤ t → val ⟨y, s, t, β⟩ = val ⟨0, s, t, β⟩
  corner : ∀ (t : SignedDigitExpansion dep → ℝ≥0) S, (∀ β, S ≤ val ⟨0, 0, Pi.single β 1, 0⟩) → S ≤ val ⟨0, 0, t, 0⟩
  val_mem_tight : ∀ x : StageDatum dep (ι → IntegerSequence), HasLogBudgetBelow R τ x.y → x.SlotIndex → val x ∈ Tight x.y
  hTightVal : ∀ x : StageDatum dep (ι → IntegerSequence), HasZeroLogGrowth R x.y → x.SlotIndex → val x ∈ Tight 0
  supMemTight : ∀ z, HasLogBudgetBelow R τ z → ∀ S ∈ Tight z, ∀ S' ∈ Tight z, S ⊔ S' ∈ Tight z
  infMemTight : ∀ z, HasLogBudgetBelow R τ z → ∀ S ∈ Tight z, ∀ S' ∈ Tight z, S ⊓ S' ∈ Tight z
  rel_bound : ∀ u g S S', (Place2.fin u).IsAdmissiblePlace R → 0 ≤ g → finiteIndex u g S S' ≤
      (Place2.fin u).depth R * g * ValuedLattice.rel S S'
  finiteIndex_triangle : ∀ u g S S' S'', (Place2.fin u).IsAdmissiblePlace R → 0 ≤ g → finiteIndex u g S S'' ≤ finiteIndex u g S S' + finiteIndex u g S' S''
  supMono : ∀ u g z S', (Place2.fin u).IsAdmissiblePlace R → 0 ≤ g → HasLogBudgetBelow R τ z → ∀ S₁ ∈ Tight z, ∀ S₂ ∈ Tight z,
    finiteIndex u g (S₁ ⊔ S₂) S' ≤ finiteIndex u g S₁ S' + finiteIndex u g S₂ S'
  inf_bound : ∀ u g z S, (Place2.fin u).IsAdmissiblePlace R → 0 ≤ g → HasLogBudgetBelow R τ z → ∀ S₁ ∈ Tight z, ∀ S₂ ∈ Tight z,
    finiteIndex u g S (S₁ ⊓ S₂) ≤ finiteIndex u g S S₁ + finiteIndex u g S S₂
  con : ∀ u g z s β (l : ι), dep l = 1 → (Place2.fin u).IsAdmissiblePlace R → 0 < (Place2.fin u).depth R →
      2 * (Place2.fin u).depth R < τ l →
    0 ≤ g → HasLogBudgetBelow R τ z → z l = asIntegerSequence u → (∀ b, s b = if SignedDigitExpansion.slot b = l then 1 else 0) →
    finiteIndex u g (val ⟨z, s, 0, β⟩) (val ⟨0, s, 0, β - g⟩) ≤ 0
  hFiniteEstimate : ∀ {κ : Type} [Fintype κ] (u : κ → ℕ → ℕ) (g : κ → ℝ) z (ω : ι → ℝ≥0)
      (γ : ℝ) S K,
    (∀ f, (Place2.fin (u f)).IsAdmissiblePlace R ∧ 0 ≤ g f) →
        Pairwise (fun f f' => (Place2.fin (u f)).IsCoprime2 R (.fin (u f'))) →
    HasLogBudgetBelow R τ z → (∀ l, ω l = τ l ∨ ω l = 0 ∧ z l = 0) → ω ≠ 0 → 0 ≤ γ → S ∈ Tight z →
        K ∈ Tight 0 →
    S ≤ val ⟨0, 0, fun β => ω (SignedDigitExpansion.slot β), 0⟩ → (S ⊔ K) ⊓ val ⟨0, 0, fun β => ω (SignedDigitExpansion.slot β), γ⟩ ≤ K →
    (∑ f, (Place2.fin (u f)).depth R * g f - γ) * ValuedLattice.rel S K ≤ ∑ f, finiteIndex (u f) (g f) S K
  W : ∀ P : Nat.Primes, PrimeCoordinates.ResidueClosureModel P
  ζ : ∀ p : ℕ × Nat.Primes, PrimePowerCombination (p := p.2) (W p.2) R.n
  σ : ℕ × Nat.Primes → ℝ
  E : ∀ p : ℕ × Nat.Primes, IsPlaneNorm dep → PrimeCoordinates.SampleDomain → ZMod ((p.2 : ℕ) ^ R.n)
  ex : ∀ᶠ p in R.indexedPrimeFilter, X p.2 (W p.2) R.n (ζ p) (σ p ^ 2) ∧ PrimeCoordinates.Uniform2 fun ω α => E p α ω
  hundred_le_lam : Tendsto σ R.indexedPrimeFilter atTop
  small : ∀ C : ℝ, ∀ᶠ p in R.indexedPrimeFilter, (C * σ p) ^ 3 ≤ ((p.2 : ℕ) : ℝ)
  red : ∀ x x' : LatticeExpression (StageDatum dep (ι → IntegerSequence)), x.everyAtom (fun a => HasLogBudgetBelow R τ a.y ∧ a.SlotIndex) →
    x'.everyAtom (fun a => HasLogBudgetBelow R τ a.y ∧ a.SlotIndex) →
    Tendsto (fun p : ℕ × Nat.Primes => ValuedLattice.rel
        ((x.map (StageDatum.map (reduceAt p.1 _))).eval (stageSubspace (ζ p) (E p) (σ p)))
      ((x'.map (StageDatum.map (reduceAt p.1 _))).eval (stageSubspace (ζ p) (E p) (σ p)))) R.indexedPrimeFilter
      (𝓝 (ValuedLattice.rel (x.eval val) (x'.eval val)))

attribute [instance] InfiniteDepthModel.rk

variable {dep}
def InfiniteDepthModel.eval {X : PrimePowerPredicate} {R : GrowthScale} {τ : ι → ℝ≥0} (W : InfiniteDepthModel dep X R τ) (s : InfiniteDepthScaling)
    {V : Type} (Y : V → ι → IntegerSequence)
    (x : LatticeExpression (Constraint ι V)) : W.𝔏 :=
  (x.substituteAtoms fun a => InfiniteDepthScaling.S dep s (mapConstraint Y a)).eval W.val
end Setup2

section Mod
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
  {W : PrimeCoordinates.ResidueClosureModel p} {n : ℕ}
def evalConstraintExpr (s : InfiniteDepthScaling) (ζ : GrowthScaleModels.PrimePowerCombination W n) (E : IsPlaneNorm dep → PrimeCoordinates.SampleDomain → ZMod (p ^ n)) (σ : ℝ)
    {V : Type}
    (y : V → ι → ℤ) (x : LatticeExpression (Constraint ι V)) : W.M.Sub Unit :=
  (x.substituteAtoms fun a => InfiniteDepthScaling.S dep s (mapConstraint (fun v l => ((y v l : ℤ) : ZMod (p ^ n))) a)).eval
      (stageSubspace ζ E σ)
def stageRelativeDimension (s : InfiniteDepthScaling) (ζ : GrowthScaleModels.PrimePowerCombination W n) (E : IsPlaneNorm dep → PrimeCoordinates.SampleDomain → ZMod (p ^ n)) (σ : ℝ) : ℝ :=
  ValuedLattice.rel ((InfiniteDepthScaling.M dep s (V := ι → ZMod (p ^ n))).eval (stageSubspace ζ E σ))
      ((InfiniteDepthScaling.CoordPolynomial dep s (V := ι → ZMod (p ^ n))).eval (stageSubspace ζ E σ))
end Mod

end ArithmeticCore.G
