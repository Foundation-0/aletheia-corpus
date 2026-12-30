import Init
open Lean.Grind
variable {K : Type} [Field K]
abbrev Vec (K : Type) (n : Nat) := Fin n → K

def Φ (v : Vec K 8) : Vec K 8 := fun i =>
  if h : i.val < 4 then v ⟨i.val + 4, by omega⟩ - v i
  else v ⟨i.val - 4, by omega⟩

def lift : (k : Nat) → Fin n → Fin (n+k)
  | 0, i => i
  | k+1, i => (lift k i).succ

theorem lift_val : ∀ (k : Nat) (i : Fin n), (lift k i).val = i.val + k
  | 0, _ => rfl
  | k+1, i => by
    show (lift k i).val + 1 = i.val + (k+1)
    rw [lift_val k i]; omega

example (v : Vec K 8) (i : Fin 4) : (Φ v) (lift 4 i) = v ⟨i.val, by
  have h := i.isLt; omega⟩ := by
  have hval : (lift 4 i).val = i.val + 4 := lift_val 4 i
  simp [Φ, hval]
  have hlt : ¬ (i.val + 4 < 4) := by omega
  have hsub : (i.val + 4) - 4 = i.val := by omega
  simp [hlt, hsub]

-- also the low part: Phi at index i (i<4)
example (v : Vec K 8) (i : Fin 4) : (Φ v) ⟨i.val, by
  have h := i.isLt; omega⟩ = v (lift 4 i) - v ⟨i.val, by
  have h := i.isLt; omega⟩ := by
  have hval : (lift 4 i).val = i.val + 4 := lift_val 4 i
  simp [Φ, hval]
  have hlt : i.val < 4 := i.isLt
  simp [hlt]
  -- goal: v ⟨i.val + 4, _⟩ - v ⟨i.val, _⟩ = v (lift 4 i) - v ⟨i.val, _⟩
  -- need: v ⟨i.val + 4, _⟩ = v (lift 4 i)
  -- these are equal by Fin.ext since both have val = i.val + 4
  have heq : (⟨i.val + 4, by omega⟩ : Fin 8) = lift 4 i := by
    apply Fin.ext; rw [hval]
  simp [heq]
