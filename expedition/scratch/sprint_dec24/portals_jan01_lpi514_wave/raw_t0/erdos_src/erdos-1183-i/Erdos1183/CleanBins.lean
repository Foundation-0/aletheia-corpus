import Erdos1183.CleanRecover
import Mathlib.Tactic.Ring

/-!
Cyclic bins in the two-digit phase. Subtracting any witness puts
the varying affine coordinate in a common centred interval.
-/
namespace Erdos1183.Fast
open Finset

def phaseIdx (P Q n : ℕ) : ℕ := (Q*n / P^2) % Q

theorem phaseIdx_eq_bin (P Q n : ℕ) : phaseIdx P Q n = bin (P^2) Q n := by
  unfold phaseIdx bin
  rw [← Nat.mod_mul_right_div_self, mul_comm (P^2) Q, Nat.mul_mod_mul_left]

def centered (P B : ℕ) : Finset (ZMod P) :=
  (range (2*B+1)).image (fun x : ℕ => (x : ZMod P) - B)

theorem centered_card (P B : ℕ) : (centered P B).card ≤ 2*B+1 :=
  card_image_le.trans (card_range _).le

variable {P Q B a b u s t : ℕ}

theorem mem_centered (h : t ≤ B) : (t : ZMod P) ∈ centered P B := by
  apply mem_image.mpr
  refine ⟨t+B, mem_range.mpr (by omega), ?_⟩
  simp

theorem centered_neg {x : ZMod P} (h : x ∈ centered P B) : -x ∈ centered P B := by
  obtain ⟨i, hi, rfl⟩ := mem_image.mp h
  have ht := mem_range.mp hi
  apply mem_image.mpr
  refine ⟨2*B-i, mem_range.mpr (by omega), ?_⟩
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring

theorem centered_add {x y : ZMod P} (hx : x ∈ centered P B) (hy : y ∈ centered P B) :
    x + y ∈ centered P (2*B) := by
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  apply mem_image.mpr
  refine ⟨i+j, mem_range.mpr (by omega), ?_⟩
  push_cast
  ring

theorem small_centered (h : Q ≤ P) : Q*(centered P (P/Q)).card ≤ 3*P := by
  have hu := Nat.mul_le_mul_left Q (centered_card P (P/Q))
  have hdiv := Nat.mul_div_le P Q
  nlinarith

theorem large_centered (h : Q ≤ P) : Q*(centered P (2*(P/Q))).card ≤ 5*P := by
  have hu := Nat.mul_le_mul_left Q (centered_card P (2*(P/Q)))
  have hdiv := Nat.mul_div_le P Q
  nlinarith

private theorem shared_low (he : a ≡ u+P*s [MOD P^2])
    (he' : b ≡ u+P*t [MOD P^2]) : a%P^2 ≡ b%P^2 [MOD P] := by
  have ha := (Nat.mod_modEq _ _).trans he
  have hb := (Nat.mod_modEq _ _).trans he'
  have hP : P ∣ P^2 := dvd_pow (dvd_refl _) (by decide)
  have ha' : a%P^2 ≡ u [MOD P] := (ha.of_dvd hP).trans (by simp [Nat.ModEq])
  have hb' : b%P^2 ≡ u [MOD P] := (hb.of_dvd hP).trans (by simp [Nat.ModEq])
  exact ha'.trans hb'.symm

private theorem phase_ordered (hp : 0 < P) (hq : 0 < Q)
    (ha : a ≡ u+P*s [MOD P^2]) (hb : b ≡ u+P*t [MOD P^2])
    (he : phaseIdx P Q a = phaseIdx P Q b) (hle : a%P^2 ≤ b%P^2) :
    (t : ZMod P) - s ∈ centered P (P/Q) := by
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_exists_eq_add hle).mp (shared_low ha hb)
  have hbin : Q*(b%P^2)/P^2 = Q*(a%P^2)/P^2 := by
    rw [phaseIdx_eq_bin, phaseIdx_eq_bin] at he
    exact he.symm
  have hlt := same_bin_lt (pow_pos hp 2) hbin
  rw [hk, mul_add, Nat.add_lt_add_iff_left, pow_two P, mul_left_comm Q P k] at hlt
  have hk' : k ≤ P/Q :=
    (Nat.le_div_iff_mul_le hq).mpr ((Nat.mul_comm _ _).le.trans (Nat.lt_of_mul_lt_mul_left hlt).le)
  have ha' := (Nat.mod_modEq _ _).trans ha
  have hb' := (Nat.mod_modEq _ _).trans hb
  rw [hk] at hb'
  have hsum : u+P*(s+k) ≡ u+P*t [MOD P^2] := by
    rw [mul_add, ← add_assoc]
    exact (ha'.add_right (P*k)).symm.trans hb'
  have hcancel := Nat.ModEq.add_left_cancel' u hsum
  rw [pow_two] at hcancel
  have hc := Nat.ModEq.mul_left_cancel' hp.ne' hcancel
  have hc' := (ZMod.natCast_eq_natCast_iff _ _ P).mpr hc
  rw [← hc', Nat.cast_add, add_sub_cancel_left]
  exact mem_centered hk'

theorem phase_diff (hp : 0 < P) (hq : 0 < Q)
    (ha : a ≡ u+P*s [MOD P^2]) (hb : b ≡ u+P*t [MOD P^2])
    (he : phaseIdx P Q a = phaseIdx P Q b) :
    (s : ZMod P) - t ∈ centered P (P/Q) := by
  rcases le_total (b%P^2) (a%P^2) with h|h
  · exact phase_ordered hp hq hb ha he.symm h
  · simpa using centered_neg (phase_ordered hp hq ha hb he h)

end Erdos1183.Fast
