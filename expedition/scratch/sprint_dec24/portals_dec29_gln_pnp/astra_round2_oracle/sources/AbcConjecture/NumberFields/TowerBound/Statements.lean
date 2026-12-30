import AbcConjecture.NumberFields.Plan.Part01
import AbcConjecture.NumberFields.Statement.Explicit
import AbcConjecture.NumberFields.TowerBound.Bounds

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.Tower
open E AbcFoundations AbcFoundations.Heights MvPolynomial UniformInequality
open AbcFoundations.WittJets (LatticeWord Scale)

def MachineBelow (F : ℕ → ℕ → ℕ) : Prop := ∀ (T : Template) (a : ℕ), T.IsWellFormedTemplate → (∀ l, T.τ l ≤ 1) →
  Fintype.card T.ι ≤ a → T.n ≤ a → HoldsQ T (F a T.k) (F a T.k)

def ShapesBelow (C : ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ], ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (F : ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s a k : ℕ), Fintype.card ι ≤ a → Fintype.card κ ≤ a →
    Fintype.card φ ≤ a → 0 < n → n ≤ a → s ≤ a → a ≤ k → C ι κ φ n s k (F a k) (F a k)

def LocalOf : Prop := ∀ F, MachineBelow F → ShapesBelow CalcQ (localBound F)

def HomogOf : Prop := ∀ F, ShapesBelow CalcQ F → ShapesBelow Calc (homogBound F)

def FieldOf : Prop := ∀ B, ShapesBelow Calc B → ∀ d t : ℕ, AbcVojtaHyperbolicity.HeightBoundAtDegree d (1 / (t + 1)) (fieldBound B d t)

def TowerBound : Prop :=
  ∀ d t : ℕ, fieldConstant d t < AbcVojtaHyperbolicity.tower 3 (10 ^ 5 * 2 ^ d * (t + 2) - 1)

def NatTowerOf : Prop := ∀ n A x : ℕ, A < AbcVojtaHyperbolicity.tower 3 x → AbcVojtaHyperbolicity.HeightBoundAtDegree 1 (1 / (n + 1)) A →
  AbcVojtaHyperbolicity.NatAt (1 / (n + 1)) (AbcVojtaHyperbolicity.tower 4 (x + 1) : ℕ)

end AbcNumberFields.Tower
