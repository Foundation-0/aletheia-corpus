module

public import AbcConjecture.Foundations.HarderNarasimhan.DirectSum
public import AbcConjecture.Foundations.HarderNarasimhan.FormLaws

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
namespace HarderNarasimhan
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}

abbrev Fam (M : FiniteLengthSystem.{0} K) := ∀ e : ℕ, M.Sub (Fin e)
def Fam.Mul (a : Fam M) : Prop := ∀ α β e, (a e).map (mulLin α β e) ≤ a (e + 1)
def Fam.Sat (a : Fam M) : Prop := ∀ α β e, (α, β) ≠ 0 → (a (e + 1)).comap (mulLin α β e) = a e
def Fam.satur (a : Fam M) : Fam M := fun e =>
  ⨆ (m : ℕ) (l : Fin m → K × K) (_ : ∀ i, l i ≠ 0),
    (a (e + m)).comap (mulBy (∏ i, (C (l i).1 * X + C (l i).2)) e (e + m))
def pick (K : Type) [Field K] (q r e : ℕ) : Matrix (Fin ((e + q - 1 - r) / q)) (Fin e) K :=
  fun j i => if (i : ℕ) = q * j + r then 1 else 0
def Fam.pull (q : ℕ) (a : Fam M) : Fam M := fun e => ⨅ r : Fin q, (a _).comap (pick K q r e)
end HarderNarasimhan
end AbcFoundations
