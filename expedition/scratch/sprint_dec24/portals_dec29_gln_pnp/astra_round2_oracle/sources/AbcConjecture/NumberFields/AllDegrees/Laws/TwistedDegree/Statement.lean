import AbcConjecture.NumberFields.AllDegrees.Laws.TwistStatement

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws.TwistA
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer

def DegreeSupLe : Prop :=
  ∀ (A : Host) (S S' : A.M.Sub Unit), A.Word S → A.Word S' →
    A.deg S + A.deg S' + A.B.iota S S' - 4 ≤ A.deg (S ⊔ S') + A.deg (S ⊓ S')

def SupDefSummable : Prop :=
  ∀ (A : Host) (S S' : A.M.Sub Unit), A.Word S → A.Word S' →
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.B.supDef ℓ S S'

def BusemannSupLe : Prop :=
  ∀ (A : Host) (q : Nat.Primes) (S S' : A.M.Sub Unit) (n : A.X q), A.Word S → A.Word S' →
    A.B.bAt q S n + A.B.bAt q S' n - A.B.supDef q S S' ≤ A.B.bAt q (S ⊔ S') n + A.B.bAt q (S ⊓ S') n

def WindowSplit : Prop :=
  ∀ (A : Host) (y : A.M.F) (R : ℕ), HarderNarasimhan.IsIntegerLabel y R → ∀ (a : ℤ) (L : ℕ) (χ : A.M.Sub Unit → ℝ), χ ⊥ = 0 → χ ⊤ = 0 →
    ∫ c, χ (y.step c) = (∫ c, χ ((Heights.FiltrationInterval.rest (a : ℝ) (L : ℝ≥0) y).step c)) +
      ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ))

end AbcNumberFields.DegreeFree.Laws.TwistA
