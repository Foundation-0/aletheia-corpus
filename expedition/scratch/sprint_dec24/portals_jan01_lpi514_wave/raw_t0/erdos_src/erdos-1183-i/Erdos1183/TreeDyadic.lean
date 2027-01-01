import Erdos1183.TreeStep

/-! Standard bands of integer levels in the 512-adic hierarchy.
At scale a the number of levels is a and the cells run from
512^a to 512^(2a-1). -/

namespace Erdos1183.Tree.Dyadic
open Finset Nest
open scoped Classical BigOperators

variable {n a i p b j A : ℕ}

def depth (n : ℕ) := Nat.log 2 n / 9 + 1

def rows (n : ℕ) : Rows where
  N := depth n
  D := fun i => 512^(depth n - i)
  pos := fun _ _ => by positivity
  step := by
    intro i hi
    rw [show depth n-i = (depth n-(i+1))+1 by omega,pow_succ]

theorem base_exp (k : ℕ) : (512:ℕ)^k = 2^(9*k) := (pow_mul (2:ℕ) 9 k).symm

theorem base_low (n : ℕ) : n ≤ (rows n).D 0 := by
  change n ≤ 512^(depth n - 0)
  rw [Nat.sub_zero,base_exp]
  exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le.trans
    (Nat.pow_le_pow_right (by decide) (by unfold depth;omega))

theorem base_high (hn : 0 < n) : (rows n).D 0 ≤ 512*n := by
  change 512^(depth n - 0) ≤ _
  rw [Nat.sub_zero,depth,pow_succ',base_exp]
  exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (by decide)
    (show 9*(Nat.log 2 n/9) ≤ Nat.log 2 n by omega)).trans (Nat.pow_log_le_self 2 hn.ne'))

theorem two_mul (ha : a ≤ 2^i) (hb : b ≤ 2^j) : a*b ≤ 2^(i+j) :=
  (Nat.mul_le_mul ha hb).trans (pow_add _ _ _).symm.le

theorem two_mono (h : i ≤ j) : (2:ℕ)^i ≤ 2^j :=
  Nat.pow_le_pow_right (by decide) h

theorem power_low (hn : 0 < n) (hi : i ≤ Nat.log 2 n) : 2^i ≤ n :=
  (two_mono hi).trans (Nat.pow_log_le_self 2 hn.ne')

structure Fits (n a : ℕ) : Prop where
  large : 4 ≤ a
  room : 18*a ≤ Nat.log 2 n

namespace Fits
variable (h : Fits n a)

def band : Band where
  rows := rows n
  b := depth n - 2*a
  n := a
  deep := by change depth n - 2*a + a ≤ depth n; have := h.room; unfold depth;omega
  many := h.large

include h

theorem pos : 0 < a := by have := h.large;omega

theorem levels : h.band.n = a := rfl

theorem cells (hi : i < a) : h.band.rows.cells h.band.b i = 512^(2*a-(i+1)) := by
  change 512^(depth n-(depth n-2*a+i+1)) = _
  congr 1
  unfold depth
  have := h.room
  omega

theorem low (hi : i < h.band.n) : 2^(9*a) ≤ h.band.rows.cells h.band.b i := by
  rw [h.cells hi,base_exp]
  rw [h.levels] at hi
  exact two_mono (by omega)

theorem high : h.band.period 0 ≤ 2^(18*a) := by
  rw [h.band.at_level h.pos,h.cells h.pos,base_exp]
  refine (two_mul (by decide : 16 ≤ 2^4) le_rfl).trans (two_mono ?_)
  have := h.pos
  omega

theorem last : 16*2^(9*a) ≤ h.band.period (h.band.n-1) := by
  have hi : h.band.n-1 < h.band.n := by have := h.band.many;omega
  rw [h.band.at_level hi]
  exact Nat.mul_le_mul_left _ (h.low hi)

theorem spans (hi : i < h.band.n) : 2^(9*a) ≤ 2*h.band.rows.cells h.band.b i :=
  (h.low hi).trans (Nat.le_mul_of_pos_left _ (by decide))

theorem ample (ha : A ≤ 2^a) (hs : 2*Rate.scale n ≤ a) :
    (2*A+1)*512^(Rate.scale n) ≤ h.band.period (h.band.n-1) := by
  have hA : 2*A+1 ≤ 16*2^a := by
    have : 0 < (2:ℕ)^a := by positivity
    omega
  rw [base_exp]
  refine (Nat.mul_le_mul_right _ hA).trans ?_
  rw [Nat.mul_assoc,← pow_add]
  refine (Nat.mul_le_mul_left _ (two_mono ?_)).trans h.last
  omega

end Fits



theorem gain_bit : (2:ℝ) ≤ gainBase^(2^20) := by
  have := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/2^20 by norm_num) (2^20)
  refine le_trans ?_ this
  norm_num

theorem gain_bits (hp : (2^20)*p ≤ a) : (2:ℝ)^p ≤ gainBase^a := by
  refine (pow_le_pow_left₀ (by norm_num) gain_bit p).trans ?_
  rw [← pow_mul]
  exact pow_le_pow_right₀ gainBase_gt.le hp

def quota (n p : ℕ) := n / 2^p

theorem quota_low (hp : 2^p ≤ n) : n ≤ 2 * (quota n p * 2^p) := by
  have h := Nat.mod_add_div n (2^p)
  have hm := Nat.mod_lt n (by positivity : 0 < 2^p)
  have h₁ : 1 ≤ n / 2^p := (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa)
  have h₂ : 2^p ≤ 2^p*(n/2^p) := Nat.le_mul_of_pos_right _ h₁
  rw [quota,Nat.mul_comm (n / 2^p)]
  omega

theorem quota_high (n p : ℕ) : quota n p * 2^p ≤ n := Nat.div_mul_le_self _ _

theorem gain_quota (hn : 0 < n) (h : Fits n a) (hp : 2^20*(p+12) ≤ a) :
    4*(h.band.rows.D 0 : ℝ) ≤ quota n p * gainBase^h.band.n := by
  have hp' : 2^p ≤ n := power_low hn (by have := h.room;omega)
  have qh : 4*(rows n).D 0 ≤ quota n p * 2^(p+12) := by
    rw [pow_add,← Nat.mul_assoc]
    have := quota_low hp'
    have := base_high hn
    omega
  exact (show 4*(h.band.rows.D 0 : ℝ) ≤ quota n p * (2:ℝ)^(p+12) by exact_mod_cast qh).trans
    (mul_le_mul_of_nonneg_left (gain_bits hp) (Nat.cast_nonneg _))

end Erdos1183.Tree.Dyadic


