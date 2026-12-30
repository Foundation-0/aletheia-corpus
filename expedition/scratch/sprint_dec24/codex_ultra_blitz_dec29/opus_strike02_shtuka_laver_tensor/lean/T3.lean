import Init
open Lean.Grind
namespace T
variable {K : Type} [Field K]
abbrev Vec (K : Type) (n : Nat) := Fin n → K
def fsum : (n : Nat) → (Fin n → K) → K
  | 0, _ => 0
  | n+1, f => f 0 + fsum n (fun i => f i.succ)
/-- ordinary Laver table A_3 in labels 0..7 (label k is the element k+1) -/
def lvN : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, 1 => 3
  | 0, 2 => 5
  | 0, 3 => 7
  | 0, 4 => 1
  | 0, 5 => 3
  | 0, 6 => 5
  | 0, 7 => 7
  | 1, 0 => 2
  | 1, 1 => 3
  | 1, 2 => 6
  | 1, 3 => 7
  | 1, 4 => 2
  | 1, 5 => 3
  | 1, 6 => 6
  | 1, 7 => 7
  | 2, 0 => 3
  | 2, 1 => 7
  | 2, 2 => 3
  | 2, 3 => 7
  | 2, 4 => 3
  | 2, 5 => 7
  | 2, 6 => 3
  | 2, 7 => 7
  | 3, 0 => 4
  | 3, 1 => 5
  | 3, 2 => 6
  | 3, 3 => 7
  | 3, 4 => 4
  | 3, 5 => 5
  | 3, 6 => 6
  | 3, 7 => 7
  | 4, 0 => 5
  | 4, 1 => 7
  | 4, 2 => 5
  | 4, 3 => 7
  | 4, 4 => 5
  | 4, 5 => 7
  | 4, 6 => 5
  | 4, 7 => 7
  | 5, 0 => 6
  | 5, 1 => 7
  | 5, 2 => 6
  | 5, 3 => 7
  | 5, 4 => 6
  | 5, 5 => 7
  | 5, 6 => 6
  | 5, 7 => 7
  | 6, 0 => 7
  | 6, 1 => 7
  | 6, 2 => 7
  | 6, 3 => 7
  | 6, 4 => 7
  | 6, 5 => 7
  | 6, 6 => 7
  | 6, 7 => 7
  | 7, 0 => 0
  | 7, 1 => 1
  | 7, 2 => 2
  | 7, 3 => 3
  | 7, 4 => 4
  | 7, 5 => 5
  | 7, 6 => 6
  | 7, 7 => 7
  | _, _ => 0
def lv (p q : Fin 8) : Fin 8 := ⟨lvN p.val q.val % 8, Nat.mod_lt _ (by decide)⟩
theorem lv_ld : ∀ a b c : Fin 8, lv a (lv b c) = lv (lv a b) (lv a c) := by decide
theorem lv_gen : ∀ p : Fin 8, (lv p 0).val = (p.val + 1) % 8 := by decide
def LT (x y w : Vec K 8) : K := fsum 8 fun p => fsum 8 fun q => x p * y q * w (lv p q)
theorem LT_expand (x y w : Vec K 8) : LT x y w =
  ((x 0 * y 0 * w 1 + (x 0 * y 1 * w 3 + (x 0 * y 2 * w 5 + (x 0 * y 3 * w 7 + (x 0 * y 4 * w 1 + (x 0 * y 5 * w 3 + (x 0 * y 6 * w 5 + (x 0 * y 7 * w 7 + 0)))))))) + ((x 1 * y 0 * w 2 + (x 1 * y 1 * w 3 + (x 1 * y 2 * w 6 + (x 1 * y 3 * w 7 + (x 1 * y 4 * w 2 + (x 1 * y 5 * w 3 + (x 1 * y 6 * w 6 + (x 1 * y 7 * w 7 + 0)))))))) + ((x 2 * y 0 * w 3 + (x 2 * y 1 * w 7 + (x 2 * y 2 * w 3 + (x 2 * y 3 * w 7 + (x 2 * y 4 * w 3 + (x 2 * y 5 * w 7 + (x 2 * y 6 * w 3 + (x 2 * y 7 * w 7 + 0)))))))) + ((x 3 * y 0 * w 4 + (x 3 * y 1 * w 5 + (x 3 * y 2 * w 6 + (x 3 * y 3 * w 7 + (x 3 * y 4 * w 4 + (x 3 * y 5 * w 5 + (x 3 * y 6 * w 6 + (x 3 * y 7 * w 7 + 0)))))))) + ((x 4 * y 0 * w 5 + (x 4 * y 1 * w 7 + (x 4 * y 2 * w 5 + (x 4 * y 3 * w 7 + (x 4 * y 4 * w 5 + (x 4 * y 5 * w 7 + (x 4 * y 6 * w 5 + (x 4 * y 7 * w 7 + 0)))))))) + ((x 5 * y 0 * w 6 + (x 5 * y 1 * w 7 + (x 5 * y 2 * w 6 + (x 5 * y 3 * w 7 + (x 5 * y 4 * w 6 + (x 5 * y 5 * w 7 + (x 5 * y 6 * w 6 + (x 5 * y 7 * w 7 + 0)))))))) + ((x 6 * y 0 * w 7 + (x 6 * y 1 * w 7 + (x 6 * y 2 * w 7 + (x 6 * y 3 * w 7 + (x 6 * y 4 * w 7 + (x 6 * y 5 * w 7 + (x 6 * y 6 * w 7 + (x 6 * y 7 * w 7 + 0)))))))) + ((x 7 * y 0 * w 0 + (x 7 * y 1 * w 1 + (x 7 * y 2 * w 2 + (x 7 * y 3 * w 3 + (x 7 * y 4 * w 4 + (x 7 * y 5 * w 5 + (x 7 * y 6 * w 6 + (x 7 * y 7 * w 7 + 0)))))))) + 0)))))))) := rfl
end T
