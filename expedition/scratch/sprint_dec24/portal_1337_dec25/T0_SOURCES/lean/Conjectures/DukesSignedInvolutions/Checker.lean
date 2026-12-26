import Conjectures.DukesSignedInvolutions.Reduction
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Bitwise

/-!
# A packed-integer checker for the initial ranks

A row is the pair of numbers `gf n 0 (2^W)`, `gf n 1 (2^W)`.  When the coefficients are
below `2^(W-1)`, the sign conditions on their differences are read from single bits of
one subtraction of packed numbers.  `scan_sound` turns a successful run of the checker
(evaluated by the kernel) into `Centered n` for a whole range of ranks.
-/

namespace DukesSignedInvolutions

open Finset

/-! ### Base `2^W` digits -/

lemma digit_sum (x : ℕ) (hx : 0 < x) (k : ℕ) : ∀ (d : ℕ → ℕ) (m : ℕ), (∀ i, d i < x) → k < m →
    (∑ i ∈ range m, d i * x^i) / x^k % x = d k := by
  have step : ∀ (d : ℕ → ℕ) (m : ℕ), ∑ i ∈ range (m+1), d i * x^i =
      d 0 + x * ∑ i ∈ range m, d (i+1) * x^i := by
    intro d m
    rw [sum_range_succ', mul_sum, add_comm]
    simp only [pow_zero, mul_one, pow_succ]
    congr 1
    exact sum_congr rfl fun i _ => by ring
  induction k with
  | zero =>
    intro d m hd hm
    obtain ⟨m, rfl⟩ : ∃ l, m = l+1 := ⟨m-1, by omega⟩
    rw [step, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hd 0)]
  | succ k ih =>
    intro d m hd hm
    obtain ⟨m, rfl⟩ : ∃ l, m = l+1 := ⟨m-1, by omega⟩
    rw [step, pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hx,
      Nat.div_eq_of_lt (hd 0), zero_add]
    exact ih (fun i => d (i+1)) m (fun i => hd _) (by omega)

lemma testBit_packed (W : ℕ) (d : ℕ → ℕ) (m k : ℕ) (hW : 0 < W) (hd : ∀ i, d i < 2^W)
    (hk : k < m) :
    (∑ i ∈ range m, d i * (2^W)^i).testBit (W*k + (W-1)) = (d k).testBit (W-1) := by
  have h := digit_sum (2^W) (by positivity) k d m hd hk
  have h2 := congrArg (fun z => z.testBit (W-1)) h
  simp only [Nat.testBit_mod_two_pow, ← pow_mul, Nat.testBit_div_two_pow] at h2
  rw [add_comm, ← pow_mul] at *
  simpa [show W - 1 < W by omega, pow_mul, add_comm] using h2

/-- If the guard bits of `D` at positions `[a, b)` are set, the digits there are large. -/
lemma digits_of_land (W : ℕ) (d : ℕ → ℕ) (m a b : ℕ) (hW : 0 < W) (hd : ∀ i, d i < 2^W)
    (hb : b ≤ m) (G : ℕ)
    (hG : G = ∑ i ∈ range m, (if a ≤ i ∧ i < b then 2^(W-1) else 0) * (2^W)^i)
    (h : (∑ i ∈ range m, d i * (2^W)^i) &&& G = G) (k : ℕ) (ha : a ≤ k) (hk : k < b) :
    2^(W-1) ≤ d k := by
  have hg : ∀ i, (if a ≤ i ∧ i < b then 2^(W-1) else 0) < 2^W := by
    intro i
    split_ifs
    · exact Nat.pow_lt_pow_right (by norm_num) (by omega)
    · positivity
  have h1 := congrArg (fun z => z.testBit (W*k + (W-1))) h
  simp only [Nat.testBit_and] at h1
  rw [hG, testBit_packed W d m k hW hd (by omega),
    testBit_packed W _ m k hW hg (by omega), ite_eq_left ⟨ha, hk⟩, Nat.testBit_two_pow_self,
    Bool.and_true] at h1
  exact Nat.ge_two_pow_of_testBit h1

/-! ### The checker -/

/-- `∑ i < m, y^i` for `y = 2^s`. -/
def rep (s m : ℕ) : ℕ := ((1 <<< (s*m)) - 1) / ((1 <<< s) - 1)

lemma rep_eq (s m : ℕ) (hs : 0 < s) : rep s m = ∑ i ∈ range m, (2^s)^i := by
  have h2 : 2 ≤ 2^s := Nat.le_self_pow hs.ne' 2
  rw [rep, Nat.one_shiftLeft, Nat.one_shiftLeft, pow_mul, Nat.geomSum_eq h2]

/-- Guard bits at the digit positions `[a, b)`. -/
def guard (W a b : ℕ) : ℕ := (rep W (b - a)) <<< (W*a + (W-1))

lemma guard_eq (W a b m : ℕ) (hW : 0 < W) (hbm : b ≤ m) :
    guard W a b = ∑ i ∈ range m, (if a ≤ i ∧ i < b then 2^(W-1) else 0) * (2^W)^i := by
  have h1 : ∑ i ∈ range m, (if a ≤ i ∧ i < b then 2^(W-1) else 0) * (2^W)^i =
      ∑ i ∈ Ico a b, 2^(W-1) * (2^W)^i := by
    simp only [ite_mul, zero_mul]
    rw [← sum_filter]
    congr 1
    ext i
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [h1, sum_Ico_eq_sum_range, guard, rep_eq _ _ hW, Nat.shiftLeft_eq, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [pow_add, pow_add, pow_mul]
  ring

/-- The row of rank `n+2` from the rows of ranks `n` and `n+1`. -/
def nextRow (W n : ℕ) (a b : ℕ × ℕ) : ℕ × ℕ :=
  let g := rep (2*W) (n+1)
  let q := (g <<< W) + (g <<< (W*(2*n+1)))
  (b.1 + (b.2 <<< (W*(2*n+2))) + q * a.1, b.2 + (b.1 <<< (W*(2*n+2))) + q * a.2)

/-- The row of rank `n`. -/
noncomputable def row (W n : ℕ) : ℕ × ℕ := (gf n 0 (2^W), gf n 1 (2^W))

lemma sum_pow_split {R : Type*} [CommSemiring R] (n : ℕ) (x : R) :
    (∑ r : Fin (n+1), (x ^ (2*(n - r.val)+1) + x ^ (2*(n - r.val)+1 + 4*r.val))) =
      (x + x^(2*n+1)) * ∑ i ∈ range (n+1), (x^2)^i := by
  rw [Fin.sum_univ_eq_sum_range (fun r => x ^ (2*(n - r)+1) + x ^ (2*(n - r)+1 + 4*r)),
    sum_add_distrib, add_mul, mul_sum, mul_sum]
  congr 1
  · rw [← sum_range_reflect (fun i => x * (x^2)^i)]
    refine sum_congr rfl fun i hi => ?_
    have : n + 1 - 1 - i = n - i := by omega
    rw [this, pow_add, pow_one, pow_mul, mul_comm]
  · refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [← pow_mul, ← pow_add]
    congr 1
    omega

lemma row_next (W n : ℕ) (hW : 0 < W) : nextRow W n (row W n) (row W (n+1)) = row W (n+2) := by
  have h0 := gf_rec (R := ℕ) n 0 (by norm_num) (2^W)
  have h1 := gf_rec (R := ℕ) n 1 (by norm_num) (2^W)
  rw [sum_pow_split] at h0 h1
  have e2 : (2^W : ℕ)^2 = 2^(2*W) := by rw [← pow_mul, mul_comm]
  have eq : (rep (2*W) (n+1) <<< W) + (rep (2*W) (n+1) <<< (W*(2*n+1))) =
      (2^W + (2^W)^(2*n+1)) * ∑ i ∈ range (n+1), ((2^W)^2)^i := by
    rw [rep_eq _ _ (by omega), e2, Nat.shiftLeft_eq, Nat.shiftLeft_eq, ← pow_mul]
    ring
  unfold nextRow row
  have e3 : (2 : ℕ)^(W*(2*n+2)) = (2^W)^(2*n+2) := pow_mul _ _ _
  dsimp only
  rw [eq]
  simp only [Nat.shiftLeft_eq _ (W*(2*n+2)), e3]
  rw [h0, h1]
  simp only [Prod.mk.injEq, Nat.sub_zero, Nat.sub_self]
  constructor <;> ring

lemma row_zero (W : ℕ) : row W 0 = (1, 0) := by
  unfold row
  rw [gf_zero 0 (by norm_num), gf_zero 1 (by norm_num)]
  simp

lemma row_one (W : ℕ) : row W 1 = (1, 1) := by
  unfold row
  rw [gf_one 0 (by norm_num), gf_one 1 (by norm_num)]

/-! ### Bounds on the coefficients -/

/-- The number of signed involutions of rank `n`. -/
def total : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | n+2 => 2 * total (n+1) + 2*(n+1) * total n

lemma gf_total (n : ℕ) : gf n 0 (1:ℕ) + gf n 1 (1:ℕ) = total n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => rw [gf_zero 0 (by norm_num), gf_zero 1 (by norm_num)]; rfl
    | 1, _ => rw [gf_one 0 (by norm_num), gf_one 1 (by norm_num)]; rfl
    | n+2, ih =>
      have h0 := ih n (by omega)
      have h1 := ih (n+1) (by omega)
      rw [gf_rec n 0 (by norm_num), gf_rec n 1 (by norm_num), total, ← h0, ← h1]
      simp only [one_pow, one_mul, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
        Nat.sub_zero, Nat.sub_self]
      ring

lemma freq_le_total (n p k : ℕ) (hp : p < 2) : freq n p k ≤ total n := by
  have h : freq n p k ≤ gf n p (1:ℕ) := by
    rw [freq_eq_card]
    unfold gf
    simp only [one_pow, sum_const, smul_eq_mul, mul_one]
    exact card_filter_le _ _
  rw [← gf_total]
  interval_cases p <;> omega

/-! ### Reading a row -/

/-- The coefficient of rank `n` shifted by two places. -/
noncomputable def coefL (n p i : ℕ) : ℕ := coef n p ((i:ℤ) - 2)

lemma gf_digits (W n p m : ℕ) (hm : n*(n-1) < m) :
    gf n p (2^W : ℕ) = ∑ i ∈ range m, freq n p i * (2^W)^i := by
  rw [gf_eq_sum]
  refine sum_subset (range_mono (by omega)) fun i _ hi => ?_
  have : n*(n-1) < i := by rw [mem_range] at hi; omega
  rw [freq_eq_zero this]
  simp

lemma gf_digits_shift (W n p m : ℕ) (hm : n*(n-1) + 2 < m) :
    gf n p (2^W : ℕ) <<< (2*W) = ∑ i ∈ range m, coefL n p i * (2^W)^i := by
  obtain ⟨m, rfl⟩ : ∃ l, m = l+2 := ⟨m-2, by omega⟩
  have hz : coefL n p 0 = 0 ∧ coefL n p 1 = 0 := by
    constructor <;> simp [coefL, coef]
  have hs : ∀ i, coefL n p (i+2) = freq n p i := by
    intro i
    unfold coefL
    rw [show ((i+2 : ℕ):ℤ) - 2 = i by push_cast; ring, coef_natCast]
  rw [sum_range_succ', sum_range_succ']
  simp only [zero_add, hz.1, hz.2, zero_mul, add_zero, hs]
  rw [gf_digits W n p m (by omega), Nat.shiftLeft_eq, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [show 2*W = W*2 by ring, pow_mul, show i+1+1 = i+2 from rfl, pow_add]
  ring

/-- Guard-bit test that `coefL ≤ coef` at digits `[a, b)` and `coef ≤ coefL` at `[c, d)`. -/
def checkSec (W m P a b c d : ℕ) : Bool :=
  let G := guard W 0 m
  let S := P <<< (2*W)
  (((P + G - S) &&& guard W a b) == guard W a b) &&
  (((S + G - P) &&& guard W c d) == guard W c d)

lemma checkSec_sound (W n p m a b c d : ℕ) (hW : 0 < W) (hp : p < 2)
    (hT : total n < 2^(W-1)) (hm : n*(n-1) + 2 < m)
    (hbm : b ≤ m) (hdm : d ≤ m)
    (h : checkSec W m (gf n p (2^W)) a b c d = true) :
    (∀ i, a ≤ i → i < b → coefL n p i ≤ freq n p i) ∧
    (∀ i, c ≤ i → i < d → freq n p i ≤ coefL n p i) := by
  have hf : ∀ i, freq n p i < 2^(W-1) := fun i => lt_of_le_of_lt (freq_le_total _ _ _ hp) hT
  have hl : ∀ i, coefL n p i < 2^(W-1) := by
    intro i
    unfold coefL coef
    split_ifs
    · positivity
    · exact hf _
  have h2 : 2^W = 2^(W-1) + 2^(W-1) := by
    conv_lhs => rw [show W = (W-1)+1 by omega, pow_succ]
    omega
  simp only [checkSec, Bool.and_eq_true, beq_iff_eq] at h
  have hG : guard W 0 m = ∑ i ∈ range m, 2^(W-1) * (2^W)^i := by
    rw [guard_eq W 0 m m hW le_rfl]
    refine sum_congr rfl fun i hi => ?_
    rw [ite_eq_left ⟨Nat.zero_le _, mem_range.mp hi⟩]
  have hP := gf_digits W n p m (by omega)
  have hS := gf_digits_shift W n p m hm
  have sub : ∀ u v : ℕ → ℕ, (∀ i, v i < 2^(W-1)) →
      (∑ i ∈ range m, u i * (2^W)^i) + (∑ i ∈ range m, 2^(W-1) * (2^W)^i) -
        (∑ i ∈ range m, v i * (2^W)^i) = ∑ i ∈ range m, (u i + 2^(W-1) - v i) * (2^W)^i := by
    intro u v hv
    have : (∑ i ∈ range m, u i * (2^W)^i) + (∑ i ∈ range m, 2^(W-1) * (2^W)^i) =
        (∑ i ∈ range m, (u i + 2^(W-1) - v i) * (2^W)^i) + ∑ i ∈ range m, v i * (2^W)^i := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← add_mul, ← add_mul]
      congr 1
      have := hv i
      omega
    omega
  rw [hS, hG, hP, sub _ _ hl, sub _ _ hf] at h
  constructor
  · intro i hai hib
    have := digits_of_land W _ m a b hW
      (fun i => by have := hf i; have := hl i; omega) hbm _
      (guard_eq W a b m hW hbm) h.1 i hai hib
    have := hl i
    omega
  · intro i hci hid
    have := digits_of_land W _ m c d hW
      (fun i => by have := hf i; have := hl i; omega) hdm _
      (guard_eq W c d m hW hdm) h.2 i hci hid
    have := hf i
    omega

/-- Centering test of one rank. -/
def checkRow (W n : ℕ) (a : ℕ × ℕ) : Bool :=
  let h := n*(n-1)/2
  let m := n*(n-1) + 3
  checkSec W m a.1 0 (h+1) (h+2) m && checkSec W m a.2 0 (h+1) (h+2) m

lemma two_half (n : ℕ) : n*(n-1)/2*2 = n*(n-1) := by
  refine Nat.div_mul_cancel ?_
  rcases n with _ | n
  · simp
  · exact even_iff_two_dvd.mp (by simpa [mul_comm] using Nat.even_mul_succ_self n)

lemma cast_N (n : ℕ) : ((n*(n-1) : ℕ) : ℤ) = (n:ℤ)*(n-1) := by
  rcases n with _ | n
  · simp
  · push_cast; ring

lemma checkRow_sound (W n : ℕ) (hW : 0 < W) (hn : 2 ≤ n) (hT : total n < 2^(W-1))
    (h : checkRow W n (row W n) = true) : Centered n := by
  intro p hp i
  have hN := two_half n
  have h2N : 2 ≤ n*(n-1) := le_trans (by norm_num) (Nat.mul_le_mul hn (by omega : 1 ≤ n-1))
  rw [← cast_N]
  by_cases hi : i < 0
  · have : coef n p i = 0 := by unfold coef; rw [ite_eq_left hi]
    refine ⟨fun _ => by rw [this]; exact Nat.zero_le _, fun h => ?_⟩
    omega
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hi)
  simp only [checkRow, row, Bool.and_eq_true] at h
  have hs : checkSec W (n*(n-1)+3) (gf n p (2^W)) 0 (n*(n-1)/2+1) (n*(n-1)/2+2) (n*(n-1)+3)
      = true := by
    interval_cases p
    · exact h.1
    · exact h.2
  have H := checkSec_sound W n p _ _ _ _ _ hW hp hT (by omega) (by omega) le_rfl hs
  have e1 : coefL n p (k+2) = coef n p (k:ℤ) := by
    unfold coefL; rw [show ((k+2 : ℕ):ℤ) - 2 = k by push_cast; ring]
  have e2 : (freq n p (k+2) : ℕ) = coef n p ((k:ℤ)+2) := by
    rw [show (k:ℤ)+2 = ((k+2 : ℕ):ℤ) by push_cast; ring, coef_natCast]
  rw [← e1, ← e2]
  constructor
  · intro hk
    exact H.1 (k+2) (Nat.zero_le _) (by omega)
  · intro hk
    by_cases hb : k+2 < n*(n-1)+3
    · exact H.2 (k+2) (by omega) hb
    · rw [freq_eq_zero (by omega)]; exact Nat.zero_le _

/-! ### Scanning a range of ranks -/

/-- Forces the evaluation of a number before it is passed on. -/
def force (x : ℕ) (k : ℕ → Bool) : Bool :=
  match x with
  | 0 => k 0
  | y+1 => k (y+1)

lemma force_eq (x : ℕ) (k : ℕ → Bool) : force x k = k x := by
  cases x <;> rfl

/-- Test the ranks of `[n, n+fuel)` that are at least `lo`, from the rows of `n` and `n+1`. -/
def scan (W lo : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _ => true
  | fuel+1, n, a0, a1, b0, b1 =>
    (if n < lo then true else checkRow W n (a0, a1)) &&
      force (nextRow W n (a0, a1) (b0, b1)).1 fun c0 =>
        force (nextRow W n (a0, a1) (b0, b1)).2 fun c1 => scan W lo fuel (n+1) b0 b1 c0 c1

lemma scan_sound (W lo : ℕ) (hW : 0 < W) (hlo : 2 ≤ lo) (fuel : ℕ) : ∀ (n : ℕ),
    scan W lo fuel n (row W n).1 (row W n).2 (row W (n+1)).1 (row W (n+1)).2 = true →
    ∀ m, n ≤ m → m < n + fuel → lo ≤ m → total m < 2^(W-1) → Centered m := by
  induction fuel with
  | zero => intro n _ m h1 h2; omega
  | succ fuel ih =>
    intro n h m h1 h2 h14 hT
    simp only [scan, force_eq, Bool.and_eq_true, Prod.mk.eta, row_next W n hW] at h
    rcases eq_or_lt_of_le h1 with rfl | h1
    · rw [ite_eq_right (by omega : ¬ n < lo)] at h
      exact checkRow_sound W n hW (by omega) hT h.1
    · exact ih (n+1) h.2 m h1 (by omega) h14 hT

lemma total_mono : Monotone total := by
  refine monotone_nat_of_le_succ fun n => ?_
  rcases n with _ | n
  · decide
  · rw [total]; omega

/-- A successful scan from rank zero certifies the ranks `lo, …, K`. -/
theorem centered_of_scan (W lo K : ℕ) (hW : 0 < W) (hlo : 2 ≤ lo) (hT : total K < 2^(W-1))
    (h : scan W lo (K+1) 0 1 0 1 1 = true) (m : ℕ) (h1 : lo ≤ m) (hm : m ≤ K) : Centered m := by
  have h' : scan W lo (K+1) 0 (row W 0).1 (row W 0).2 (row W 1).1 (row W 1).2 = true := by
    simpa [row_zero, row_one] using h
  exact scan_sound W lo hW hlo (K+1) 0 h' m (Nat.zero_le _) (by omega) h1
    (lt_of_le_of_lt (total_mono hm) hT)

/-! ### Direct test of the ranks below fourteen -/

/-- The coefficient of `2^(W*k)` in a packed row. -/
def digit (W P k : ℕ) : ℕ := (P >>> (W*k)) % 2^W

lemma freq_eq_digit (W n p k : ℕ) (hp : p < 2) (hT : total n < 2^W) :
    freq n p k = digit W (gf n p (2^W)) k := by
  have hf : ∀ i, freq n p i < 2^W := fun i => lt_of_le_of_lt (freq_le_total _ _ _ hp) hT
  unfold digit
  rw [Nat.shiftRight_eq_div_pow, pow_mul,
    gf_digits W n p (n*(n-1)+k+1) (by omega),
    digit_sum (2^W) (by positivity) k _ _ hf (by omega)]

/-- Test unimodality of `j ↦ c (2j+q)` with mode `m`, for a profile supported below `N`. -/
def modeAt (c : ℕ → ℕ) (N q m : ℕ) : Bool :=
  (List.range (N+1)).all fun j =>
    if j < m then decide (c (2*j+q) ≤ c (2*(j+1)+q)) else decide (c (2*(j+1)+q) ≤ c (2*j+q))

lemma oneMode_of_modeAt {c : ℕ → ℕ} {N q m : ℕ} (hc : ∀ k, N < k → c k = 0) (hm : m ≤ N+1)
    (h : modeAt c N q m = true) : oneMode (fun j => c (2*j+q)) := by
  unfold modeAt at h
  rw [List.all_eq_true] at h
  refine ⟨m, fun j hj => ?_, fun j hj => ?_⟩
  · by_cases hN : j < N+1
    · have := h j (List.mem_range.mpr hN)
      rw [ite_eq_left hj] at this
      exact of_decide_eq_true this
    · omega
  · by_cases hN : j < N+1
    · have := h j (List.mem_range.mpr hN)
      rw [ite_eq_right (not_lt.mpr hj)] at this
      exact of_decide_eq_true this
    · dsimp only
      rw [hc (2*(j+1)+q) (by omega)]
      exact Nat.zero_le _

/-- The row of rank `n`, by the recurrence. -/
def rowC (W : ℕ) : ℕ → (ℕ × ℕ) × (ℕ × ℕ)
  | 0 => ((1, 0), (1, 1))
  | n+1 => ((rowC W n).2, nextRow W n (rowC W n).1 (rowC W n).2)

lemma rowC_eq (W n : ℕ) (hW : 0 < W) : rowC W n = (row W n, row W (n+1)) := by
  induction n with
  | zero => rw [rowC, row_zero, row_one]
  | succ n ih => rw [rowC, ih]; simp only [row_next W n hW]

/-- Some mode exists for every parity profile of every rank in `[4, 14)`. -/
def smallCheck (W : ℕ) : Bool :=
  (List.range' 4 10).all fun n =>
    [0, 1].all fun p => [0, 1].all fun q =>
      let P := if p = 0 then (rowC W n).1.1 else (rowC W n).1.2
      (List.range (n*(n-1)+2)).any fun m => modeAt (digit W P) (n*(n-1)) q m

theorem oneMode_of_smallCheck (W : ℕ) (hW : 0 < W) (hT : total 13 < 2^W)
    (h : smallCheck W = true) (n p q : ℕ) (hn : 4 ≤ n) (hn' : n < 14) (hp : p < 2) (hq : q < 2) :
    oneMode (fun j => freq n p (2*j+q)) := by
  unfold smallCheck at h
  rw [List.all_eq_true] at h
  have h1 := h n (List.mem_range'_1.mpr ⟨hn, hn'⟩)
  rw [List.all_eq_true] at h1
  have h2 := h1 p (by simp; omega)
  rw [List.all_eq_true] at h2
  have h3 := h2 q (by simp; omega)
  rw [List.any_eq_true] at h3
  obtain ⟨m, hm, h4⟩ := h3
  have hP : (if p = 0 then (rowC W n).1.1 else (rowC W n).1.2) = gf n p (2^W) := by
    rw [rowC_eq W n hW]
    interval_cases p <;> rfl
  have hc : digit W (gf n p (2^W)) = fun k => freq n p k := funext fun k =>
    (freq_eq_digit W n p k hp (lt_of_le_of_lt (total_mono (by omega : n ≤ 13)) hT)).symm
  rw [hP, hc] at h4
  have := List.mem_range.mp hm
  exact oneMode_of_modeAt (c := fun k => freq n p k) (fun k hk => freq_eq_zero hk) (by omega) h4

end DukesSignedInvolutions
