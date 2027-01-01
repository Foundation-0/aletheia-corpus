import Erdos1183.CleanLeading
import Erdos1183.CleanFrequency

/-!
When P divides the step the quadratic and cubic perturbation coefficients
vanish modulo Q. The quartic term and cubic term recover the lower
quartic coefficients at every prime, including primes dividing the step.
-/
namespace Erdos1183.Fast
open Finset

variable {S A : Finset ℕ} {P Q d e n m : ℕ}

theorem pure_lower_prime {p : ℕ} (hp : Nat.Prime p) (hb : 64 ≤ p)
    (h₄ : d^4 ≡ e^4 [MOD p]) (h₃ : 4*d^3*n ≡ 4*e^3*m [MOD p]) :
    n^2*d^2 ≡ m^2*e^2 [MOD p] ∧ n^3*d ≡ m^3*e [MOD p] := by
  by_cases hd : p ∣ d
  · have he : p ∣ e := hp.dvd_of_dvd_pow ((h₄.dvd_iff (dvd_refl p)).mp
      (dvd_pow hd (by decide)))
    have hd' := Nat.mod_eq_zero_of_dvd hd
    have he' := Nat.mod_eq_zero_of_dvd he
    constructor <;> simp [Nat.ModEq, Nat.mul_mod, Nat.pow_mod, hd', he']
  have hfour : p.Coprime 4 := hp.coprime_iff_not_dvd.mpr (by
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 4) h
    omega)
  have hc : p.Coprime (d^4) := (hp.coprime_iff_not_dvd.mpr hd).pow_right 4
  have he : d^3*n ≡ e^3*m [MOD p] := by
    rw [mul_assoc, mul_assoc] at h₃
    exact Nat.ModEq.cancel_left_of_coprime hfour h₃
  constructor
  · apply Nat.ModEq.cancel_right_of_coprime hc
    refine Nat.ModEq.trans ?_ (h₄.symm.mul_left (m^2*e^2))
    rw [show n^2*d^2*d^4 = (d^3*n)^2 by ring, show m^2*e^2*e^4 = (e^3*m)^2 by ring]
    exact he.pow 2
  · apply Nat.ModEq.cancel_right_of_coprime (hc.pow_right 2)
    refine Nat.ModEq.trans ?_ ((h₄.symm.pow 2).mul_left (m^3*e))
    rw [show n^3*d*(d^4)^2 = (d^3*n)^3 by ring,
        show m^3*e*(e^4)^2 = (e^3*m)^3 by ring]
    exact he.pow 3

theorem pure_lower (hs : ∀ p ∈ S, Nat.Prime p ∧ 64 ≤ p)
    (h₄ : d^4 ≡ e^4 [MOD modulus S])
    (h₃ : 4*d^3*n ≡ 4*e^3*m [MOD modulus S]) :
    n^2*d^2 ≡ m^2*e^2 [MOD modulus S] ∧ n^3*d ≡ m^3*e [MOD modulus S] := by
  have aux (p : ℕ) (hp : p ∈ S) := pure_lower_prime (hs p hp).1 (hs p hp).2
    (h₄.of_dvd (prime_dvd_modulus hp)) (h₃.of_dvd (prime_dvd_modulus hp))
  exact ⟨modEq_product (fun p hp => (hs p hp).1) (fun p hp => (aux p hp).1),
    modEq_product (fun p hp => (hs p hp).1) (fun p hp => (aux p hp).2)⟩

theorem no_phase (hP : 0 < P) {r : ℕ} (hd : P^2 ∣ r) :
    ((Q*r/P^2 : ℕ) : ZMod Q) = 0 := by
  obtain ⟨k,rfl⟩ := hd
  rw [mul_left_comm, Nat.mul_div_cancel_left _ (pow_pos hP 2)]
  simp

theorem pure_cubic (hp : 0 < P) (hd : P ∣ d) :
    coeff P Q d n 3 = ((4*d^3*n : ℕ) : ZMod Q) := by
  have ha : P^2 ∣ phase3 P d := by
    unfold phase3
    rw [pow_two]
    exact Nat.mul_dvd_mul_left P (dvd_pow hd (by decide))
  rw [coeff_three, cubic, no_phase hp ha, add_zero]
  push_cast
  rfl

theorem pure_quadratic (hp : 0 < P) (hd : P ∣ d) :
    coeff P Q d n 2 = ((6*(n^2*d^2) : ℕ) : ZMod Q) := by
  have ha : P^2 ∣ phase2 P d n :=
    dvd_add (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hd 2) _) (pow_dvd_pow_of_dvd hd 2)
  rw [coeff_two, no_phase hp ha, add_zero]
  push_cast
  ring

theorem pure_linear (hp : 0 < P) (hd : P^2 ∣ d) :
    coeff P Q d n 1 = ((4*(n^3*d) : ℕ) : ZMod Q) := by
  have ha : P^2 ∣ phase1 P d n :=
    dvd_add (dvd_mul_of_dvd_right hd _) (dvd_mul_of_dvd_right hd _)
  rw [coeff_one, no_phase hp ha, add_zero]
  push_cast
  ring

def nonconstant (P Q t n d : ℕ) (j : Fin t) : ZMod Q :=
  if j.val = 0 then coeff P Q d n 3 else
  if j.val = 1 then coeff P Q d n 1 else coeff P Q d n 2

theorem nonconstant_eq {t : ℕ} (hs : ∀ p ∈ S, Nat.Prime p ∧ 64 ≤ p)
    (hp : 0 < P) (hd : level P d = t) (he : level P e = t)
    (h₄ : d^4 ≡ e^4 [MOD modulus S])
    (ht : nonconstant P (modulus S) t n d = nonconstant P (modulus S) t m e) :
    coeff P (modulus S) d n 1 = coeff P (modulus S) e m 1 ∧
    coeff P (modulus S) d n 2 = coeff P (modulus S) e m 2 ∧
    coeff P (modulus S) d n 3 = coeff P (modulus S) e m 3 := by
  have hpos : 0 < t := by
    rw [← hd]
    exact (mem_Icc.mp (level_range _ _)).1
  have h₃ : coeff P (modulus S) d n 3 = coeff P (modulus S) e m 3 :=
    congrFun ht ⟨0,hpos⟩
  have h₁ (h : 1 < t) : coeff P (modulus S) d n 1 = coeff P (modulus S) e m 1 :=
    congrFun ht ⟨1,h⟩
  by_cases h : 2 < t
  · exact ⟨h₁ (by omega), congrFun ht ⟨2,h⟩, h₃⟩
  have hd' : P ∣ d := by unfold level at hd; split_ifs at hd <;> first | assumption | omega
  have he' : P ∣ e := by unfold level at he; split_ifs at he <;> first | assumption | omega
  refine ⟨?_,?_,h₃⟩
  · by_cases hh : 1 < t
    · exact h₁ hh
    have hd'' : P^2 ∣ d := by unfold level at hd; split_ifs at hd <;> first | assumption | omega
    have he'' : P^2 ∣ e := by unfold level at he; split_ifs at he <;> first | assumption | omega
    rw [pure_cubic hp hd', pure_cubic hp he'] at h₃
    have ha := pure_lower hs h₄ ((ZMod.natCast_eq_natCast_iff _ _ _).mp h₃)
    rw [pure_linear hp hd'', pure_linear hp he'']
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (ha.2.mul_left 4)
  · rw [pure_cubic hp hd', pure_cubic hp he'] at h₃
    have ha := pure_lower hs h₄ ((ZMod.natCast_eq_natCast_iff _ _ _).mp h₃)
    rw [pure_quadratic hp hd', pure_quadratic hp he']
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (ha.1.mul_left 6)


theorem fourth_activity (hs : ∀ p ∈ S, p.Prime)
    (h : d^4 ≡ e^4 [MOD modulus S]) : active S d = active S e := by
  ext p
  simp only [active, mem_filter]
  by_cases hp : p ∈ S
  · have h' := h.dvd_iff (prime_dvd_modulus hp)
    have h₀ : p ∣ d ↔ p ∣ e :=
      ⟨fun hd => (hs p hp).dvd_of_dvd_pow (h'.mp (dvd_pow hd (by decide))),
       fun he => (hs p hp).dvd_of_dvd_pow (h'.mpr (dvd_pow he (by decide)))⟩
    rw [h₀]
  · simp [hp]

end Erdos1183.Fast
