import AbcConjecture.NumberFields.AllDegrees.Laws.Collision.Defs
import AbcConjecture.NumberFields.AllDegrees.Laws.TwistedDegree.Statement

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws.TwistB
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer

def GoodComparator : Prop :=
  ∀ A : Host, (∀ S : A.M.Sub Unit, A.Word S → SubobjectWithReductionsWire.Good (subobjectWithBarsWire S)) ∧
    ∀ a b : SubobjectWithReductionsWire A, SubobjectWithReductionsWire.Good a → SubobjectWithReductionsWire.Good b → SubobjectWithReductionsWire.Good (a ⊔ b) ∧ SubobjectWithReductionsWire.Good (a ⊓ b) ∧
      ∀ (w : Nat.Primes → ℝ) (c : ℝ), (∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) →
        ∑' ℓ, w ℓ * (SubobjectWithReductionsWire.index (a ⊔ b) ℓ).toReal + ∑' ℓ, w ℓ * (SubobjectWithReductionsWire.index (a ⊓ b) ℓ).toReal =
          ∑' ℓ, w ℓ * (SubobjectWithReductionsWire.index a ℓ).toReal + ∑' ℓ, w ℓ * (SubobjectWithReductionsWire.index b ℓ).toReal + ∑' ℓ, w ℓ * A.B.supDef ℓ a.1 b.1

def NetworkSum : Prop :=
  ∀ (A : Host) {r : ℕ} {Y Z : ℤ → A.M.Sub Unit}, Merge.IsBoundedRangeChain r Y → Merge.IsBoundedRangeChain r Z → ∀ {q : ℕ},
    2 * r ≤ 2 ^ q → Y (-r) = Z (-r) → (∀ j, A.Word (Y j) ∧ A.Word (Z j)) →
    ∀ (χ : A.M.Sub Unit → ℝ), χ ⊥ = 0 → ∀ {w : Nat.Primes → ℝ} {c : ℝ}, (∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) →
    ∀ {e : ℝ}, (∀ S S', A.Word S → A.Word S' →
      χ S + χ S' + ∑' ℓ, w ℓ * A.B.supDef ℓ S S' - e ≤ χ (S ⊔ S') + χ (S ⊓ S')) →
    ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, (χ (Y i) + χ (Z i)) +
        ∑ i ∈ Finset.Ioc (-(2 * r : ℤ)) (2 * r), ∑' ℓ, w ℓ * (SubobjectWithReductionsWire.index (mergedSubobjectWire r Y Z i) ℓ).toReal -
          2 ^ q * (q + 1) * e ≤
      ∑ i ∈ Finset.Ioc (-(2 * r : ℤ)) (2 * r), χ (Merge.conv r Y Z i)

def ColOnMesh : Prop :=
  ∀ (A : Host) (ℓ : Nat.Primes) {y z : A.M.F} {δ R : ℝ}, 0 < δ → Mesh y δ R → Mesh z δ R →
    A.B.col ℓ y z = δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊),
      ((mergedSubobjectWire ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).index ℓ).toReal

def MergeInequality : Prop :=
  ∀ (A : Host) {y z : A.M.F} {δ R : ℝ}, 0 < δ → δ ≤ R → A.Fin' y → A.Fin' z → Mesh y δ R → Mesh z δ R →
    ∀ (χ : A.M.Sub Unit → ℝ), χ ⊥ = 0 → ∀ (w : Nat.Primes → ℝ) (c : ℝ), (∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) →
    ∀ e : ℝ, 0 ≤ e → (∀ S S', A.Word S → A.Word S' →
      χ S + χ S' + ∑' ℓ, w ℓ * A.B.supDef ℓ S S' - e ≤ χ (S ⊔ S') + χ (S ⊓ S')) →
    δ * ∑ i ∈ Finset.Ioc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊, (χ (y.step (i * δ)) + χ (z.step (i * δ))) +
        ∑' ℓ, w ℓ * A.B.col ℓ y z - 24 * R * Real.log (2 * R / δ) * e ≤
      δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊), χ ((y ⊞₂ z).step (i * δ))

def CollisionAt : Prop :=
  ∀ (A : Host) {y z : A.M.F} {δ R : ℝ}, 0 < δ → A.Fin' y → A.Fin' z → Mesh y δ R → Mesh z δ R →
    ∀ (ℓ : Nat.Primes) (n : A.X ℓ), (A.pl ℓ).vol n = 0 →
      (A.pl ℓ).b y n + (A.pl ℓ).b z n - A.B.col ℓ y z ≤ (A.pl ℓ).b (y ⊞₂ z) n

end AbcNumberFields.DegreeFree.Laws.TwistB
