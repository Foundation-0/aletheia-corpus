import MLMain

/-! A separate check of the added forcing terminology in the working revision. -/
namespace UniversalDet.Miller
noncomputable section
open ZFSet Forcing Iteration Search.Code
variable {M P R p q A S : Z}

def Maximum (M : Z) : Prop :=
  ∀ P R, Base M P R → ∀ p ∈ P, ∀ (n : ℕ) (φ : Form (Option (Fin n))) (v : Fin n → Z),
  InModel M v → forces M P R p (.ex φ) v → ∃ t ∈ M, forces M P R p φ (bindVar t v)

def Compatible (R p q : Z) : Prop := ∃ z, relates R z p ∧ relates R z q

def Predense (P R p A : Z) : Prop :=
  ∀ q ∈ P, relates R q p → ∃ a ∈ A, Compatible R q a

def Antichain (R A : Z) : Prop := ∀ a ∈ A, ∀ b ∈ A, Compatible R a b → a = b

end
end UniversalDet.Miller
