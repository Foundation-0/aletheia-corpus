import Erdos1183.CleanMoments
import Erdos1183.CleanPhase
import Erdos1183.CleanInterpolate
import Mathlib.Data.Fin.VecNotation

/-!
The actual two labels and their exact polynomial expansions.
All carries use bounded moment tags, including on a bin boundary.
-/
namespace Erdos1183.Fast
open Finset

variable {P Q M s k D n m d e : ℕ}

theorem split_floor (hD : 0 < D) (a : Fin k → ℕ) (i : Fin s) :
    dot (monomials s k) a i / D =
      floorWord s k D a i + dot (monomials s k) (fun j => a j / D) i := by
  have h : dot (monomials s k) a i =
      dot (monomials s k) (fun j => a j % D) i +
      D * dot (monomials s k) (fun j => a j / D) i := by
    unfold dot
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rw [mul_left_comm D, ← mul_add, Nat.mod_add_div]
  rw [h, Nat.add_mul_div_left _ _ hD]
  rfl

def phaseVector (P Q d n : ℕ) : Fin 4 → ℕ :=
  ![Q*phase0 P n, Q*phase1 P d n, Q*phase2 P d n, Q*phase3 P d]

def binVector (M d n : ℕ) : Fin 2 → ℕ := ![M*n, M*d]

theorem expand_phase (P Q d n : ℕ) (i : Fin s) :
    Q*phase0 P (n+i.val*d) = dot (monomials s 4) (phaseVector P Q d n) i := by
  rw [phase_expand, dot, Fin.sum_univ_four]
  change _ = i.val^0*(Q*phase0 P n) + i.val^1*(Q*phase1 P d n) +
    i.val^2*(Q*phase2 P d n) + i.val^3*(Q*phase3 P d)
  ring

theorem expand_bin (M d n : ℕ) (i : Fin s) :
    M*(n+i.val*d) = dot (monomials s 2) (binVector M d n) i := by
  rw [dot, Fin.sum_univ_two]
  change _ = i.val^0*(M*n) + i.val^1*(M*d)
  ring

def row (P Q M s n d : ℕ) (i : Fin s) : ZMod Q × ZMod M :=
  let x := n + i.val*d
  ((x : ZMod Q)^4 + ((Q*phase0 P x / P^2 : ℕ) : ZMod Q), ((M*x / Q : ℕ) : ZMod M))

def coeff (P Q d n : ℕ) : Fin 4 → ZMod Q :=
  ![(n : ZMod Q)^4 + ((Q*phase0 P n / P^2 : ℕ) : ZMod Q),
    4*(n : ZMod Q)^3*d + ((Q*phase1 P d n / P^2 : ℕ) : ZMod Q),
    6*(n : ZMod Q)^2*(d : ZMod Q)^2 + ((Q*phase2 P d n / P^2 : ℕ) : ZMod Q),
    cubic Q d ((Q*phase3 P d / P^2 : ℕ) : ZMod Q) n]

theorem coeff_zero (P Q d n : ℕ) :
    coeff P Q d n 0 = (n : ZMod Q)^4 + ((Q*phase0 P n / P^2 : ℕ) : ZMod Q) := rfl
theorem coeff_one (P Q d n : ℕ) :
    coeff P Q d n 1 = 4*(n : ZMod Q)^3*d + ((Q*phase1 P d n / P^2 : ℕ) : ZMod Q) := rfl
theorem coeff_two (P Q d n : ℕ) :
    coeff P Q d n 2 = 6*(n : ZMod Q)^2*(d : ZMod Q)^2 +
      ((Q*phase2 P d n / P^2 : ℕ) : ZMod Q) := rfl
theorem coeff_three (P Q d n : ℕ) :
    coeff P Q d n 3 = cubic Q d ((Q*phase3 P d / P^2 : ℕ) : ZMod Q) n := rfl

def poly (x : Fin k → ZMod Q) (i : ℕ) := ∑ j, (i : ZMod Q)^j.val * x j

def phaseCarry (P Q s n d : ℕ) := floorWord s 4 (P^2) (phaseVector P Q d n)
def binCarry (Q M s n d : ℕ) := floorWord s 2 Q (binVector M d n)

def phaseTag (P Q s n d : ℕ) := momentTag s 4 (P^2) (phaseVector P Q d n)
def binTag (Q M s n d : ℕ) := momentTag s 2 Q (binVector M d n)

theorem phaseCarry_eq (h : phaseTag P Q s n d = phaseTag P Q s m e) :
    phaseCarry P Q s n d = phaseCarry P Q s m e := floorWord_unique h

theorem binCarry_eq (h : binTag Q M s n d = binTag Q M s m e) :
    binCarry Q M s n d = binCarry Q M s m e := floorWord_unique h

theorem row_first (hp : 0 < P) (Q M n d : ℕ) (i : Fin s) :
    (row P Q M s n d i).1 = (phaseCarry P Q s n d i : ZMod Q) +
      poly (coeff P Q d n) i.val + (i.val : ZMod Q)^4 * (d : ZMod Q)^4 := by
  change ((n + i.val*d : ℕ) : ZMod Q)^4 +
    ((Q * phase0 P (n + i.val*d) / P^2 : ℕ) : ZMod Q) = _
  rw [expand_phase P Q d n i, split_floor (pow_pos hp 2), poly, Fin.sum_univ_four]
  rw [dot, Fin.sum_univ_four]
  change _ + (((phaseCarry P Q s n d i +
      (i.val^0*(Q*phase0 P n / P^2) + i.val^1*(Q*phase1 P d n / P^2) +
       i.val^2*(Q*phase2 P d n / P^2) + i.val^3*(Q*phase3 P d / P^2))) : ℕ) : ZMod Q) =
      _ + ((i.val : ZMod Q)^0 * coeff P Q d n 0 + (i.val : ZMod Q)^1 * coeff P Q d n 1 +
           (i.val : ZMod Q)^2 * coeff P Q d n 2 + (i.val : ZMod Q)^3 * coeff P Q d n 3) + _
  rw [coeff_zero, coeff_one, coeff_two, coeff_three, cubic]
  push_cast
  ring

def stepBin (Q M d : ℕ) : ZMod M := ((M*d/Q : ℕ) : ZMod M)

theorem row_second (hq : 0 < Q) (P M n d : ℕ) (i : Fin s) :
    (row P Q M s n d i).2 = (binCarry Q M s n d i : ZMod M) +
      stepBin Q M n + (i.val : ZMod M) * stepBin Q M d := by
  change ((M*(n+i.val*d)/Q : ℕ) : ZMod M) = _
  rw [expand_bin M d n i, split_floor hq, dot, Fin.sum_univ_two]
  change (((binCarry Q M s n d i + (i.val^0*(M*n/Q) + i.val^1*(M*d/Q))) : ℕ) : ZMod M) = _
  unfold stepBin
  push_cast
  ring

theorem stepBin_eq {x y : ℕ} (h : stepBin Q M x = stepBin Q M y) :
    bin Q M x = bin Q M y := by
  have h' := (ZMod.natCast_eq_natCast_iff' _ _ M).mp h
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self,
    mul_comm Q M, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at h'
  exact h'

theorem stepBin_congr {x y : ℕ} (h : x ≡ y [MOD Q]) : stepBin Q M x = stepBin Q M y := by
  apply (ZMod.natCast_eq_natCast_iff' _ _ M).mpr
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self,
    mul_comm Q M, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, show x % Q = y % Q from h]

theorem row_bin {i : Fin s} (h : (row P Q M s n d i).2 = (row P Q M s m e i).2) :
    bin Q M (n+i.val*d) = bin Q M (m+i.val*e) := stepBin_eq h

end Erdos1183.Fast
