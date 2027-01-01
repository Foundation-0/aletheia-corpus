import Erdos1183.TreeAddress

/-! The arity left after pruning pays for all full child shift
lists. The logarithmic start and length costs use the parent scale,
while the available exponent and the list size use the child scale. -/

namespace Erdos1183.Tree.Address
open Finset Terminal Erdos1183.Tree.Dyadic
open scoped Classical BigOperators

variable {B n m k : ℕ} {F : Profile B} {v : Address}

def bits (n : ℕ) := Nat.log 2 n+1

def arity (F : Profile B) (n : ℕ) := 2^(units (Nat.log 2 n) F.G / 2)

def toll (F : Profile B) (n m : ℕ) := bits n + ((2*bits n+1)*cap F m+2)

theorem arity_pos (F : Profile B) (n : ℕ) : 0 < arity F n := by
  unfold arity
  positivity

theorem bits_upper (n : ℕ) : n < 2^(bits n) :=
  Nat.lt_pow_succ_log_self (by decide) n

theorem proposals_bits (h : v.shifts.card ≤ v.n) (F : Profile B) (m : ℕ) :
    (proposals F v m).card ≤ 2^(toll F v.n m) := by
  have hb := bits_upper v.n
  have hd : v.n*v.n/2^(2*bits v.n) ≤ 1 := by
    have hi := two_mul hb.le hb.le
    rw [← _root_.two_mul] at hi
    exact (Nat.div_le_div_right hi).trans (Nat.div_self (by positivity)).le
  refine (proposals_count h F m).trans (two_mul hb.le ?_)
  exact (binom_bits _ _ (2*bits v.n)).trans (two_mono (by omega))

theorem bits_gap (F : Profile B) (h : n ≤ m^F.c) :
    bits n ≤ F.c*bits m := by
  have hc := F.positive.2.2.1
  have hm : 0 < bits m := Nat.zero_lt_succ _
  have hh := h.trans_lt (Nat.pow_lt_pow_left (bits_upper m) hc.ne')
  rw [← pow_mul,Nat.mul_comm (bits m)] at hh
  exact Nat.log_lt_of_lt_pow' (Nat.mul_pos hc hm).ne' hh

theorem coef (h : F.Large m) : F.c ≤ h.params.a := by
  have hp := F.positive.2.2.1
  have h₁ := h.scales.large
  have h₂ := h.scales.lag_fits
  have hc : 64*F.c ≤ (64*F.c)^2 := by
    rw [sq]
    exact Nat.le_mul_of_pos_right _ (by omega)
  change F.c ≤ Dyadic.units (Nat.log 2 m) F.c
  omega

theorem scale_room (hm : F.Large m) (hn : n ≤ m^F.c) :
    bits n ≤ 2^(3*hm.params.a) := by
  have hu : bits m ≤ F.c*hm.params.a := units_low F.positive.2.2.1 _
  have ha : hm.params.a ≤ 2^hm.params.a :=
    (Nat.le_succ _).trans (Rate.two _)
  have hc := (coef hm).trans ha
  refine ((bits_gap F hn).trans (Nat.mul_le_mul_left _ hu)).trans ?_
  exact (two_mul hc (two_mul hc ha)).trans (two_mono (by omega))

theorem toll_fits {a q z : ℕ} (ha : 4 ≤ a) (hz : z ≤ 2^(3*a)) (hq : 1024*a ≤ q) :
    z + ((2*z+1)*2^a+2) + (z+2) ≤ 2^(q/2) := by
  have h₁ : 2*z+1 ≤ 2^(3*a+2) := by
    have : 0 < (2:ℕ)^(3*a) := by positivity
    rw [pow_add]
    omega
  have h₂ := two_mul h₁ (le_rfl : 2^a ≤ 2^a)
  have h₃ : 2*z+4 ≤ 2^(3*a+2+a) := by
    refine le_trans ?_ (two_mono (show 3*a+3 ≤ 3*a+2+a by omega))
    have : 0 < (2:ℕ)^(3*a) := by positivity
    rw [pow_add]
    omega
  refine le_trans ?_ (two_mono (show 3*a+2+a+1 ≤ q/2 by omega))
  rw [pow_succ]
  omega

theorem size_price (hm : F.Large m) (hn : n ≤ m^F.c) :
    toll F n m + (bits n+2) ≤ arity F m :=
  toll_fits hm.params.scales.fine_fit.large (scale_room hm hn) hm.params.scales.inner

theorem root_price (hn : F.Large n) (hk : k ≤ F.c) : bits n*k ≤ arity F n := by
  have h := size_price hn (show n ≤ n^F.c from Nat.le_self_pow F.positive.2.2.1.ne' _)
  have hk' : k ≤ cap F n := (hk.trans (coef hn)).trans
    ((Nat.le_succ _).trans (Rate.two _))
  refine (Nat.mul_le_mul (show bits n ≤ 2*bits n+1 by omega) hk').trans (le_trans ?_ h)
  unfold toll
  omega

end Erdos1183.Tree.Address

