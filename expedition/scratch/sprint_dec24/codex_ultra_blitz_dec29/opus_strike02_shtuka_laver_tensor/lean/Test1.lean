import Init

namespace LaverRank
open Lean.Grind

section Test
variable {K : Type} [Field K]

abbrev Vec (K : Type) (n : Nat) := Fin n → K

def Φ (v : Vec K 8) : Vec K 8 := fun i =>
  match i with
  | ⟨0, _⟩ => v 4 - v 0
  | ⟨1, _⟩ => v 5 - v 1
  | ⟨2, _⟩ => v 6 - v 2
  | ⟨3, _⟩ => v 7 - v 3
  | ⟨4, _⟩ => v 0
  | ⟨5, _⟩ => v 1
  | ⟨6, _⟩ => v 2
  | _ => v 3

def lift : (k : Nat) → Fin n → Fin (n+k)
  | 0, i => i
  | k+1, i => (lift k i).succ

theorem lift_val : ∀ (k : Nat) (i : Fin n), (lift k i).val = i.val + k
  | 0, _ => rfl
  | k+1, i => by
    show (lift k i).val + 1 = i.val + (k+1)
    rw [lift_val k i]; omega

theorem phi_lift4 (v : Vec K 8) (i : Fin 4) : (Φ v) (lift 4 i) = v ⟨i.val, by
  have h := i.isLt; omega⟩ := by
  have hcases : i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ ∨ i = ⟨2, by omega⟩ ∨ i = ⟨3, by omega⟩ := by
    revert i; decide
  rcases hcases with (rfl|rfl|rfl|rfl)
  · simp [Φ, lift, lift_val]
  · simp [Φ, lift, lift_val]
  · simp [Φ, lift, lift_val]
  · simp [Φ, lift, lift_val]

-- also need: Phi at lower indices (for the d-part)
theorem phi_low (v : Vec K 8) (i : Fin 4) : (Φ v) ⟨i.val, by
  have h := i.isLt; omega⟩ = v (lift 4 i) - v ⟨i.val, by
  have h := i.isLt; omega⟩ := by
  have hcases : i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ ∨ i = ⟨2, by omega⟩ ∨ i = ⟨3, by omega⟩ := by
    revert i; decide
  rcases hcases with (rfl|rfl|rfl|rfl)
  · simp [Φ, lift, lift_val]
  · simp [Φ, lift, lift_val]
  · simp [Φ, lift, lift_val]
  · simp [Φ, lift, lift_val]

end Test
end LaverRank
