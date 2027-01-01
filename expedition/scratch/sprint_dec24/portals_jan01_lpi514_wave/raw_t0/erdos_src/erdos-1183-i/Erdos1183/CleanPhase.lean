import Erdos1183.CleanBins
import Mathlib.Data.ZMod.Basic

/-!
The rational perturbation is n³/P + n²/P². Only the three lower
coefficients vary with n. Modulo P² their high digits are affine in n/P.
-/
namespace Erdos1183.Fast

def phase0 (P n : ℕ) := P * n^3 + n^2
def phase1 (P d n : ℕ) := 3*P*n^2*d + 2*n*d
def phase2 (P d n : ℕ) := 3*P*n*d^2 + d^2
def phase3 (P d : ℕ) := P*d^3

theorem phase_expand (P d n i : ℕ) :
    phase0 P (n+i*d) =
    phase0 P n + i*phase1 P d n + i^2*phase2 P d n + i^3*phase3 P d := by
  unfold phase0 phase1 phase2 phase3
  ring

variable {P Q d n m : ℕ}

theorem phase0_digit (P n : ℕ) :
    phase0 P n ≡ phase0 P (n % P) + P*(2*(n%P)*(n/P)) [MOD P^2] := by
  have h (x y : ℕ) : phase0 P (y + P*x) = phase0 P y + P*(2*y*x) +
      P^2*(3*y^2*x + 3*P*y*x^2 + P^2*x^3 + x^2) := by
    unfold phase0
    ring
  have he := h (n/P) (n%P)
  rw [Nat.mod_add_div] at he
  rw [he]
  simp [Nat.ModEq]

theorem phase1_digit (P d n : ℕ) :
    phase1 P d n ≡ phase1 P d (n % P) + P*(2*d*(n/P)) [MOD P^2] := by
  have h (x y : ℕ) : phase1 P d (y + P*x) = phase1 P d y + P*(2*d*x) +
      P^2*(6*d*x*y + 3*P*d*x^2) := by
    unfold phase1
    ring
  have he := h (n/P) (n%P)
  rw [Nat.mod_add_div] at he
  rw [he]
  simp [Nat.ModEq]

theorem phase2_digit (P d n : ℕ) :
    phase2 P d n ≡ d^2 + P*(3*d^2*n) [MOD P^2] := by
  rw [show phase2 P d n = d^2 + P*(3*d^2*n) by unfold phase2; ring]

theorem phase1_mid_digit (P v n : ℕ) :
    phase1 P (P*v) n ≡ 0 + P*(2*v*n) [MOD P^2] := by
  have h : phase1 P (P*v) n = 0 + P*(2*v*n) + P^2*(3*n^2*v) := by
    unfold phase1
    ring
  rw [h]
  simp [Nat.ModEq]

theorem low_cast (P n : ℕ) : ((n%P : ℕ) : ZMod P) = n :=
  (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.mod_modEq _ _)

theorem same_low (h : (n : ZMod P) = (m : ZMod P)) : n%P = m%P :=
  (ZMod.natCast_eq_natCast_iff' _ _ _).mp h

theorem phase0_diff (hp : 0 < P) (hq : 0 < Q)
    (h : (n : ZMod P) = (m : ZMod P))
    (he : phaseIdx P Q (phase0 P n) = phaseIdx P Q (phase0 P m)) :
    (2 : ZMod P) * n * (((n/P : ℕ) : ZMod P) - ((m/P : ℕ) : ZMod P))
      ∈ centered P (P/Q) := by
  have hb := phase0_digit P m
  rw [← same_low h] at hb
  have hd := phase_diff hp hq (phase0_digit P n) hb he
  push_cast at hd
  rwa [low_cast, ← mul_sub] at hd

theorem phase1_diff (hp : 0 < P) (hq : 0 < Q)
    (h : (n : ZMod P) = (m : ZMod P))
    (he : phaseIdx P Q (phase1 P d n) = phaseIdx P Q (phase1 P d m)) :
    (2 : ZMod P) * d * (((n/P : ℕ) : ZMod P) - ((m/P : ℕ) : ZMod P))
      ∈ centered P (P/Q) := by
  have hb := phase1_digit P d m
  rw [← same_low h] at hb
  have hd := phase_diff hp hq (phase1_digit P d n) hb he
  push_cast at hd
  rwa [← mul_sub] at hd

theorem phase2_diff (hp : 0 < P) (hq : 0 < Q)
    (he : phaseIdx P Q (phase2 P d n) = phaseIdx P Q (phase2 P d m)) :
    (3 : ZMod P) * (d : ZMod P)^2 * ((n : ZMod P) - m)
      ∈ centered P (P/Q) := by
  have hd := phase_diff hp hq (phase2_digit P d n) (phase2_digit P d m) he
  push_cast at hd
  rwa [← mul_sub] at hd

theorem phase_mid_diff (hp : 0 < P) (hq : 0 < Q) {v : ℕ}
    (he : phaseIdx P Q (phase1 P (P*v) n) = phaseIdx P Q (phase1 P (P*v) m)) :
    (2 : ZMod P) * v * ((n : ZMod P) - m) ∈ centered P (P/Q) := by
  have hd := phase_diff hp hq (phase1_mid_digit P v n) (phase1_mid_digit P v m) he
  push_cast at hd
  rwa [← mul_sub] at hd

theorem two_digits_unique (hp : 0 < P) (hn : n < P^2) (hm : m < P^2)
    (hl : (n : ZMod P) = (m : ZMod P))
    (hh : ((n/P : ℕ) : ZMod P) = ((m/P : ℕ) : ZMod P)) : n = m := by
  rw [pow_two] at hn hm
  have hh' := same_low hh
  rw [Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul hp).mpr hn),
      Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul hp).mpr hm)] at hh'
  exact (Nat.mod_add_div n P).symm.trans (by rw [same_low hl, hh', Nat.mod_add_div])

end Erdos1183.Fast
