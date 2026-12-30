import Door29.SplitCoeffs
import Door29.Square
import Door29.Dimension
import Door29.Trace

/-!
## The split adjoint identity over fields

First cast the integer coefficient equations, then sum with the two
independent vectors. This proves both the normalized inverse identity
and anticommutation for every orthogonal pair.
-/

namespace Door25.Lower
open Door25.LA
open Lean.Grind Semiring CommSemiring Ring Field
open AddCommGroup (add_neg_cancel sub_eq_zero_iff add_left_inj)

attribute [local instance] Ring.intCast Semiring.natCast

variable {K : Type} [Field K]

def splitL (x : Fin 8 → K) : Sq K 8 :=
  ⟨fun u v => fsum fun i => x i * Int.cast (splitLCoeff i u v)⟩

def splitD (x : Fin 8 → K) : Sq K 8 :=
  ⟨fun u v => fsum fun i => x i * Int.cast (splitDCoeff i u v)⟩

def q (x y : Fin 8 → K) := fsum fun i =>
  y i * ((if i.val < 4 then 1 else -1) * x i)

theorem split_id_cast (i j : Fin 8) :
    (Int.cast (if i = j then 1 else 0) : K) = ident i j := by
  unfold ident
  split <;> simp only [intCast_zero, intCast_one]

theorem split_sign_cast (i : Fin 8) :
    (Int.cast (if i.val < 4 then 1 else -1) : K) = (if i.val < 4 then 1 else -1) := by
  split <;> simp only [intCast_neg, intCast_one]

theorem splitL_unit (w : Fin 8 → K) (i : Fin 8) : (splitL w).val i 0 = w i := by
  simp only [splitL, split_unit_coeff, split_id_cast]
  exact fsum_ident_right w i

theorem splitL_zero (w : Fin 8 → K) (h : splitL w = 0) : ∀ i, w i = 0 := by
  intro i
  rw [← splitL_unit w i, h, Sq.val_zero]

theorem splitSumZ_cast {n : Nat} (f : Fin n → Int) :
    (Int.cast (splitSumZ f) : K) = fsum (fun i => Int.cast (f i)) := by
  induction n with
  | zero => exact intCast_zero
  | succ n ih =>
    rw [splitSumZ, intCast_add, ih, fsum]

theorem split_clifford_cast (i j u v : Fin 8) :
    (Int.cast (splitDL i j u v) : K) + Int.cast (splitDL j i u v) =
      ident i j * (2 * (if i.val < 4 then 1 else -1) * ident u v) := by
  rw [← intCast_add, split_clifford_coeff]
  simp only [intCast_mul, split_id_cast, split_sign_cast]
  rw [show (Int.cast 2 : K) = 2 from Ring.intCast_ofNat 2]

theorem exchange_three {n : Nat} (f : Fin n → Fin n → Fin n → K) :
    fsum (fun k => fsum fun i => fsum fun j => f k i j) =
    fsum (fun i => fsum fun j => fsum fun k => f k i j) := by
  rw [fsum_comm (fun k i => fsum (f k i))]
  apply congrArg fsum
  funext i
  exact fsum_comm (fun k j => f k i j)

theorem split_product (x y : Fin 8 → K) (u v : Fin 8) :
    (splitD x * splitL y).val u v =
      fsum fun i => fsum fun j => x i * y j * Int.cast (splitDL i j u v) := by
  simp only [Sq.val_mul, mm, splitD, splitL, splitDL, splitSumZ_cast,
    intCast_mul, ← fsum_mul_right, ← fsum_mul_left]
  rw [exchange_three, fsum_comm]
  apply congrArg fsum
  funext i
  apply congrArg fsum
  funext j
  apply congrArg fsum
  funext k
  simp only [mul_assoc, mul_left_comm]

theorem split_pair (x y : Fin 8 → K) (u v : Fin 8) :
    (splitD x * splitL y).val u v + (splitD y * splitL x).val u v =
    2 * q x y * ident u v := by
  rw [split_product, split_product,
    fsum_comm (fun i j => y i * x j * Int.cast (splitDL i j u v))]
  simp only [← fsum_add, mul_comm (y _) (x _), ← left_distrib, split_clifford_cast]
  calc
    _ = fsum fun i : Fin 8 => fsum fun j =>
        ident i j * (2 * (y j * ((if i.val < 4 then 1 else -1) * x i)) * ident u v) := by
      apply congrArg fsum
      funext i
      apply congrArg fsum
      funext j
      simp only [mul_assoc, mul_left_comm, mul_comm]
    _ = _ := by simp only [fsum_ident, fsum_mul_right, fsum_mul_left, q]

theorem split_cross (x y : Fin 8 → K) (h : q x y = 0) :
    splitD x * splitL y = -(splitD y * splitL x) := by
  apply Sq.ext
  intro i j
  have hp := split_pair x y i j
  rw [h, mul_zero, zero_mul] at hp
  rw [Sq.val_neg, ← add_left_inj ((splitD y * splitL x).val i j), hp,
    AddCommGroup.neg_add_cancel]

variable [IsCharP K 0]

theorem split_left (x : Fin 8 → K) (hx : q x x = 1) :
    splitD x * splitL x = 1 := by
  apply Sq.ext
  intro i j
  have hp := split_pair x x i j
  rw [hx, mul_one] at hp
  rw [Sq.val_one, ← sub_eq_zero_iff]
  apply Or.resolve_left _ (two_ne_zero (K := K))
  apply of_mul_eq_zero
  rw [sub_eq_add_neg, left_distrib, mul_neg]
  have hd (z : K) : 2 * z = z + z := by
    rw [show (2 : K) = 1 + 1 from Semiring.ofNat_add 1 1, right_distrib, one_mul]
  rw [hd, hp, add_neg_cancel]

theorem split_right (x : Fin 8 → K) (hx : q x x = 1) :
    splitL x * splitD x = 1 := by
  have h := congrArg Sq.val (split_left x hx)
  rw [Sq.val_mul, Sq.val_one] at h
  apply Sq.ext
  intro i j
  rw [Sq.val_mul, Sq.val_one, saturated_inverse h]

end Door25.Lower
