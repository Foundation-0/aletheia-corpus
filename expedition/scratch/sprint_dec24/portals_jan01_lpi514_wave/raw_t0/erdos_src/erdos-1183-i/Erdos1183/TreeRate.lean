import Erdos1183.TreeReject
import Erdos1183.TreeExpansion
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Log

/-! A completely discrete choice of relative error. The comparison
between consecutive errors uses only a sixteenth-power contraction. -/

namespace Erdos1183.Tree.Rate
open Finset
open scoped Classical BigOperators

def scale (n : ℕ) := max 2 (Nat.sqrt (Nat.log 2 n))

noncomputable def error (n : ℕ) : ℝ := 1 / (scale n : ℝ)

theorem scale_two (n : ℕ) : 2 ≤ scale n := le_max_left _ _

theorem scale_pos (n : ℕ) : 0 < (scale n : ℝ) :=
  Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) (scale_two n))

theorem low (n : ℕ) : 0 ≤ error n := div_nonneg zero_le_one (scale_pos n).le

theorem high (n : ℕ) : error n ≤ 1/2 :=
  one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast scale_two n)

variable {n m i d B c L R : ℕ}

theorem log_shrink (hm : 0 < m) (he : m^16 ≤ n) :
    16*Nat.log 2 m ≤ Nat.log 2 n := by
  apply Nat.le_log_of_pow_le (by decide)
  rw [Nat.mul_comm,pow_mul]
  exact (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 hm.ne') 16).trans he

theorem scale_shrink (hn : 8 ≤ scale n) (hm : 0 < m) (he : m^16 ≤ n) :
    4*scale m ≤ scale n := by
  have h : 4*Nat.sqrt (Nat.log 2 m) ≤ Nat.sqrt (Nat.log 2 n) := by
    rw [Nat.le_sqrt',mul_pow]
    exact (Nat.mul_le_mul_left 16 (Nat.sqrt_le' _)).trans (log_shrink hm he)
  unfold scale at *
  omega

theorem grows (hn : 8 ≤ scale n) (hm : 0 < m) (he : m^16 ≤ n) :
    4*error n ≤ error m := by
  rw [error,error,← mul_div_assoc,mul_one,div_le_div_iff₀ (scale_pos _) (scale_pos _),one_mul]
  exact_mod_cast scale_shrink hn hm he

theorem overhead (hR : 0 < R) :
    Grid.overhead R ≤ 1 + 9 / (R : ℝ) := by
  have h1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h2 : 1 / (R : ℝ) ≤ 1 := (div_le_iff₀ (zero_lt_one.trans_le h1)).mpr (by simpa)
  have h3 : 0 ≤ 1 / (R : ℝ) := by positivity
  rw [Grid.overhead,show (4 : ℝ) / R = 4 * (1/R) by rw [← mul_div_assoc,mul_one],
    show (9 : ℝ) / R = 9 * (1/R) by rw [← mul_div_assoc,mul_one]]
  nlinarith only [h2,h3]

theorem charges (hR : 0 < R) (hd : 0 < d) (hn : n ≤ 512^B) (hb : (4*B+9)*d ≤ R) :
    Grid.overhead R ≤ 1 + 1 / (d : ℝ) ∧
    (4*(B : ℝ)+3*n*(3/512^B)) / R ≤ 1 / (d : ℝ) := by
  have hr : 0 < (R : ℝ) := Nat.cast_pos.mpr hR
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have h : (4*(B : ℝ)+9)/R ≤ 1/(d : ℝ) := by
    rw [div_le_div_iff₀ hr hd',one_mul]
    exact_mod_cast hb
  refine ⟨(overhead hR).trans (add_le_add_right (le_trans ?_ h) _),le_trans ?_ h⟩
  · exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hr.le
  · apply div_le_div_of_nonneg_right _ hr.le
    apply add_le_add_right
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    have h1 : (n : ℝ) ≤ 512^B := by exact_mod_cast hn
    linarith only [h1]

theorem two (t : ℕ) : t+1 ≤ 2^t := by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ]; omega

/-- If a band contains at least a c-th of the available bit levels,
a lag B of order sqrt(log n)/c gives the required loss and uses only
a subexponential factor of the minimum tile length. -/
def lag (d c : ℕ) := d / (64*c)

theorem lag_large (hc : 0 < c) (hd : (64*c)^2 ≤ d) : 64*c ≤ lag d c := by
  rw [lag,Nat.le_div_iff_mul_le (by omega),← sq]
  exact hd

theorem lag_small (d c : ℕ) : lag d c ≤ d :=
  Nat.div_le_self _ _

theorem power (hB : 64*c ≤ B) (hc : 0 < c) (hl : d / (64*c) = B) :
    (d+1)^2 ≤ 512^B := by
  have h1 : d < (B+1)*(64*c) :=
    (Nat.div_lt_iff_lt_mul (by omega)).mp (by omega)
  have h2 : d+1 ≤ (B+1)^2 := by
    rw [sq]
    exact le_trans h1 (Nat.mul_le_mul_left _ (by omega))
  calc
    _ ≤ ((B+1)^2)^2 := Nat.pow_le_pow_left h2 _
    _ ≤ ((2^B)^2)^2 := Nat.pow_le_pow_left (Nat.pow_le_pow_left (two B) _) _
    _ = 16^B := by rw [← pow_mul,← pow_mul,Nat.mul_comm B,pow_mul,
      show (2 : ℕ)^(2*2) = 16 by decide]
    _ ≤ _ := Nat.pow_le_pow_left (by decide) _

theorem lag_budget (hB : 64*c ≤ B) (hc : 0 < c) (hl : B = lag d c)
    (hd : d^2 ≤ L) (hn : L ≤ c*n) : (4*B+9)*d ≤ n/4 := by
  have h1 : B * (64*c) ≤ d := by rw [hl]; exact Nat.div_mul_le_self _ _
  rw [Nat.le_div_iff_mul_le (by decide)]
  apply Nat.le_of_mul_le_mul_left _ hc
  calc
    _ = (4*(4*B+9)*c)*d := by ring
    _ ≤ (64*B*c)*d := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ = (B*(64*c))*d := by ring
    _ ≤ d*d := Nat.mul_le_mul_right _ h1
    _ ≤ _ := by rw [← sq]; exact hd.trans hn



structure Supports (s : Band) (n A c : ℕ) : Prop where
  pos : 0 < c
  large : (64*c)^2 ≤ scale n
  enough : Nat.log 2 n ≤ c*s.n
  narrow : s.n ≤ Nat.log 2 n
  ample : (2*A+1)*512^(scale n) ≤ s.period (s.n-1)

namespace Supports
variable {s : Band} {A : ℕ} (h : Supports s n A c)
include h

theorem eight : 8 ≤ scale n := by
  have h1 : 8 ≤ (64*c)^2 :=
    le_trans (by decide : 8 ≤ (64*1)^2) (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ h.pos) _)
  exact h1.trans h.large

theorem scale_eq : scale n = Nat.sqrt (Nat.log 2 n) := by
  have := h.eight
  unfold scale at *
  omega

theorem room : s.n+1 ≤ 512^(lag (scale n) c) := by
  have h1 := power (lag_large h.pos h.large) h.pos rfl
  refine le_trans ((Nat.succ_le_succ h.narrow).trans ?_) h1
  rw [h.scale_eq]
  exact Nat.lt_succ_sqrt' _

theorem fits :
    Grid.overhead (s.n/4) ≤ 1 + error n ∧
    (4*(lag (scale n) c : ℝ)+3*s.n*(3/512^(lag (scale n) c))) / ((s.n/4 : ℕ) : ℝ) ≤ error n :=
  charges s.scales.positive (by have := scale_two n; omega)
    ((Nat.le_succ _).trans h.room) (lag_budget (lag_large h.pos h.large) h.pos rfl
      (by rw [h.scale_eq]; exact Nat.sqrt_le' _) h.enough)

theorem bound (hi : i < s.n) :
    (2*A+1)*512^(lag (scale n) c) ≤ s.period i :=
  (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 512)
    (lag_small _ _))).trans (h.ample.trans (s.decreasing (by omega)))

theorem width (hi : i < s.n) : A+s.n/4+1 ≤ s.period i ∧ 2*A+1 ≤ s.period i := by
  have h1 := h.bound hi
  rw [Nat.add_mul,Nat.one_mul] at h1
  have h2 := h.room
  have h3 : 2*A ≤ 2*A*512^(lag (scale n) c) :=
    Nat.le_mul_of_pos_right _ (by positivity)
  omega

end Supports
end Erdos1183.Tree.Rate

