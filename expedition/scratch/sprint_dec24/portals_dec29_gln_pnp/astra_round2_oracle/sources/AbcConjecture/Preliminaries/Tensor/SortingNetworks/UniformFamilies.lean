module
public import AbcConjecture.Preliminaries.Tensor.SortingNetworks.WeightedNetworks

@[expose] public section

namespace SortingNetworks
open Finset SpectralPoints
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Classical
noncomputable section

structure Ctx (W : Type) (z : ℕ) where
  s : ℕ
  A : ℕ
  S : ℕ
  enc : Fin z ↪ W
  hs : 1 ≤ s

variable {E W O : Type} [Field E] [Fintype W] [Inhabited W] [Inhabited O]
  {Λ Λ' ι α β X X' R R' N : Type} {z : ℕ} [hz : Fact (2 ≤ z)] {c c' : ℕ} {Γ : Ctx W z}

def Ctx.sz (Γ : Ctx W z) (c : ℕ) := 2 ^ c * (Γ.S + z ^ c)
def Ctx.up (Γ : Ctx W z) (c : ℕ) : Ctx W z :=
  ⟨2 ^ c * Γ.s, Γ.A + c, Γ.sz c, Γ.enc, Nat.mul_pos (by positivity) Γ.hs⟩
lemma p2 (h : c ≤ c') : 2 ^ c ≤ 2 ^ c' := Nat.pow_le_pow_right two_pos h
lemma sz_le (h : c ≤ c') : Γ.sz c ≤ Γ.sz c' := Nat.mul_le_mul (p2 h) (by have := base_pow_le_pow_of_le (z := z) h; omega)
lemma le_sz : z ^ c ≤ Γ.sz c := le_trans (by omega) (Nat.le_mul_of_pos_left _ (by positivity))
lemma sz_mul (n) : n * Γ.sz c ≤ Γ.sz (n + c) := by
  unfold Ctx.sz; rw [pow_add 2, mul_assoc]
  have := base_pow_le_pow_of_le (z := z) (c.le_add_left n)
  gcongr; exact Nat.lt_two_pow_self.le
lemma sz_add {a b} (h : a ≤ Γ.sz c) (h' : b ≤ Γ.sz c') : a + b ≤ Γ.sz (2 + (c + c')) := by
  have := sz_le (Γ := Γ) (c.le_add_right c'); have := sz_le (Γ := Γ) (c'.le_add_left c)
  have := sz_mul (Γ := Γ) (c := c + c') 2; omega

variable {T T' : X → (R → O → W) → (Λ → W) → E}

variable {ν : X → (R → O → W) → N}
instance instNeZeroNat : NeZero z := ⟨by have := hz.out; omega⟩

variable {Ri : Type} [Fintype X] [Fintype X'] [Fintype R] [Fintype R'] [Fintype Λ] [Fintype Λ']

variable {val : (Ri → O → W) → E} {Lk : (Ri ⊕ R → O → W) → (X → Λ → W) → E}

end
end SortingNetworks
