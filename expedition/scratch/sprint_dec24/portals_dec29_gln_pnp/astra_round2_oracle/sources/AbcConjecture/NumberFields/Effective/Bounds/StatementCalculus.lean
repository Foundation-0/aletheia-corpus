import AbcConjecture.NumberFields.Effective.Bounds.Defs

namespace AbcNumberFields.E.Bounds

def CompPow : Prop := Primrec₂ fun a b : ℕ => a ^ b

def CompClosure : Prop :=
  ∀ (α : Type) [Primcodable α] (f g : α → ℕ), Computable f → Computable g →
    Computable (fun x => f x + g x) ∧ Computable (fun x => f x * g x) ∧ Computable (fun x => f x ^ g x) ∧
      Computable (fun x => max (f x) (g x)) ∧ Computable (fun x => f x - g x)

def CompIter : Prop :=
  ∀ (α : Type) [Primcodable α] (f : ℕ → ℕ) (m n : α → ℕ), Computable f → Computable m → Computable n →
    Computable fun x => f^[m x] (n x)

def TowerComp : Prop := Computable₂ tower

def TowerLaws : Prop :=
  ∀ m m' n n' : ℕ, n ≤ tower m n ∧ (m ≤ m' → n ≤ n' → tower m n ≤ tower m' n') ∧
    tower m (tower m' n) = tower (m + m') n ∧
    ∀ a b : ℕ, a ≤ tower m n → b ≤ tower m n →
      a + b ≤ tower (m + 3) n ∧ a * b ≤ tower (m + 3) n ∧ a ^ b ≤ tower (m + 3) n

end AbcNumberFields.E.Bounds
