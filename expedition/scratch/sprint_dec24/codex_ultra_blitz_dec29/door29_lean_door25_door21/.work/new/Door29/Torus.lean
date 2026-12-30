import Door29.Coxeter

/-! # The group algebra of a finite torus -/
namespace Door21.Torus
open Lean.Grind
attribute [local instance] Ring.intCast
abbrev V (n : Nat) := Fin n → Int
variable {n : Nat}
def zeroV (n : Nat) : V n := fun _ => 0
def plus (v w : V n) : V n := fun i => v i + w i
def neg (v : V n) : V n := fun i => -v i
def smul (c : Int) (v : V n) : V n := fun i => c * v i
def cong (q : Nat) (v w : V n) : Prop := ∀ i, (q : Int) ∣ v i - w i

structure Algebra (n q : Nat) (R : Type) [CommRing R] where
  X : V n → R
  unit : X (zeroV n) = 1
  add : ∀ v w, X (plus v w) = X v * X w
  period : ∀ v, X (smul q v) = 1
  ct : R → R
  ct_add : ∀ a b, ct (a + b) = ct a + ct b
  ct_zero : ct 0 = 0
  ct_hit : ∀ v, cong q v (zeroV n) → ct (X v) = 1
  ct_miss : ∀ v, ¬ cong q v (zeroV n) → ct (X v) = 0
  frob : ∀ a b : R, (a + b)^q = a^q + b^q

def parse (n : Nat) (a : List Nat) : V n := fun i => (a[i.val]?.getD 0 : Int)
def linear {R : Type} [CommRing R] (x : Fin n → R) (a : List Nat) : R :=
  ((List.finRange n).map fun i => Int.cast (parse n a i) * x i).sum
end Door21.Torus

namespace Door21.Torus
variable {n : Nat}
inductive Orbit (s : Fin n → V n → V n) (rho : V n) : V n → Prop where
  | start : Orbit s rho rho
  | step {x : V n} (i : Fin n) : Orbit s rho x → Orbit s rho (s i x)

def dot (v x : V n) := ((List.finRange n).map fun i => v i * x i).sum
def basis (i : Fin n) : V n := fun j => if j=i then 1 else 0
def refl (A : Fin n → V n) (i : Fin n) (x : V n) :=
  plus x (smul (-dot (A i) x) (basis i))
end Door21.Torus

namespace Door21.Torus
variable {n : Nat}
def ht (x : V n) := ((List.finRange n).map x).sum
def peak (P : List (V n)) := P.foldr plus (zeroV n)
end Door21.Torus
