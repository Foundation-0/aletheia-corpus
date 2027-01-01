import Erdos1183.SquareLift
import Erdos1183.QuadraticPair

/-! Main and auxiliary labels on a slot. Scalar widths are measured in
integer numerator units. Coarse rotated coordinates have width L. -/
namespace Erdos1183.Slot
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ} {p : Fin m → ℕ}

open Erdos1183.Row

def amp (b : Choice p) (i : Fin m) : ℤ := (mult b i).val

abbrev MainKey (m : ℕ) := (Fin m → ℤ) × ℤ × ℤ

def main (b : Choice p) (L B C : ℤ) (x : ℤ) : MainKey m :=
  (fun i => modBin (p i) L (amp b i * x),
   modBin (radix p) B (phaseNum b * x),
   modBin (radix p) C (phaseNum b * x^2))

def aux (b : Choice p) (B : ℤ) (x : ℤ) : ℤ × ℤ :=
  (modBin (radix p) B (phaseNum b * x), modBin (radix p) B (phaseNum b * x^2))

structure Tame (b : Choice p) (M q L B C : ℤ) : Prop where
  prime : ∀ i, (p i).Prime
  inj : Function.Injective p
  mpos : 1 ≤ M
  lower : ∀ i, q ≤ p i
  upper : ∀ i, (p i : ℤ) ≤ 2*q
  qpos : 2 < q
  lpos : 0 < L
  bpos : 0 < B
  cpos : 0 < C
  short : 2*M*L < q
  fine : 2*M*B < radix p
  rough : 2*M*C < radix p
  area : m*L^2*(radix p : ℤ) ≤ q*C
  clear : Nonresonant (radix p) (phaseNum b) M B

variable {b : Choice p} {M q L B C : ℤ}

theorem Tame.odd (H : Tame b M q L B C) (i : Fin m) : Nat.Coprime 2 (p i) := by
  have h1 := H.lower i
  have h2 := H.qpos
  exact (Nat.coprime_primes Nat.prime_two (H.prime i)).mpr (by omega)

theorem Tame.odd_radix (H : Tame b M q L B C) : Nat.Coprime 2 (radix p) :=
  Nat.coprime_prod_right_iff.mpr (fun i _ => H.odd i)

theorem Tame.narrow (H : Tame b M q L B C) (i : Fin m) : L ≤ (p i : ℤ) := by
  have hh := H.short.trans_le (H.lower i)
  nlinarith only [H.mpos,H.lpos,hh]

theorem Tame.bsmall (H : Tame b M q L B C) : B ≤ (radix p : ℤ) := by
  nlinarith only [H.mpos,H.bpos,H.fine]

theorem Tame.csmall (H : Tame b M q L B C) : C ≤ (radix p : ℤ) := by
  nlinarith only [H.mpos,H.cpos,H.rough]

def smallVector (b : Choice p) (x y : ℤ) (i : Fin m) : ℤ :=
  delta (p i) (amp b i*x) (amp b i*y)

theorem smallVector_bound {x y : ℤ} (hl : 0 < L)
    (he : main b L B C x = main b L B C y) (i : Fin m) :
    |smallVector b x y i| ≤ L :=
  delta_bound hl (congrFun (congrArg Prod.fst he) i)

theorem smallVector_rep (hp : ∀ i, (p i).Prime) (b : Choice p) (x y : ℤ) :
    Represents b (smallVector b x y) (x-y) := by
  intro i
  have : Fact (p i).Prime := ⟨hp i⟩
  rw [smallVector,delta_cast,coord,amp]
  push_cast
  rw [ZMod.natCast_zmod_val,mul_sub]

theorem Tame.smallValue (H : Tame b M q L B C) {x y : ℤ}
    (he : main b L B C x = main b L B C y) :
    sqValue p (smallVector b x y) ≤ C := by
  apply le_of_mul_le_mul_left _ (by have := H.qpos; omega : 0 < q)
  exact (sq_upper H.lower (smallVector_bound H.lpos he)).trans H.area

theorem same_phase {x y : ℤ} (he : main b L B C x = main b L B C y) :
    modBin (radix p) B (phaseNum b*x) = modBin (radix p) B (phaseNum b*y) :=
  congrArg (fun r => r.2.1) he

theorem same_rough {x y : ℤ} (he : main b L B C x = main b L B C y) :
    modBin (radix p) C (phaseNum b*x^2) = modBin (radix p) C (phaseNum b*y^2) :=
  congrArg (fun r => r.2.2) he

end
end Erdos1183.Slot
