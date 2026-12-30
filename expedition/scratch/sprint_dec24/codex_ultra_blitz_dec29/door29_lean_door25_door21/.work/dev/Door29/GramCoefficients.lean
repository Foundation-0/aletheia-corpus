import Door29.Pencil
import Door29.Targets

/-!
# Coefficientwise proof of the slice laws for both compact tensors

Expand the quadratic identities, combine the two orders of each input
pair, and transport the resulting integer equalities to a field.
-/

namespace Door25.Pencil
open Door25.LA
open Lean.Grind Semiring CommSemiring Ring Field
open AddCommMonoid (zero_add)
open AddCommGroup (sub_eq_zero_iff)

variable {K R : Type} [Field K] [Field R] {n m r : Nat}

abbrev Law := Vec → Vec → Vec

def sumZ : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | n+1, f => f 0 + sumZ (n := n) (fun i => f i.succ)

def basis (op : Law) (rev : Bool) (i a b : Fin n) : Int :=
  if rev then op (unit i) (unit a) b else op (unit i) (unit b) a

def gramCoeff (op : Law) (rev : Bool) (i j a b : Fin n) : Int :=
  sumZ (fun k => basis op rev i k a * basis op rev j k b)

def rhs (c : Int) (i j a b : Fin n) : Int :=
  unit i j * unit a b - c * unit a i * unit b j

abbrev Verified (op : Law) (c : Int) (n : Nat) : Prop :=
  ∀ (rev : Bool) (i j a b : Fin n),
    gramCoeff op rev i j a b + gramCoeff op rev j i a b =
    rhs c i j a b + rhs c j i a b

section
set_option maxHeartbeats 100000000
set_option maxRecDepth 4096

theorem fano_coeff : Verified fano 1 7 := by decide +kernel
theorem compact_coeff : Verified compact 0 8 := by decide +kernel

end
end Door25.Pencil
