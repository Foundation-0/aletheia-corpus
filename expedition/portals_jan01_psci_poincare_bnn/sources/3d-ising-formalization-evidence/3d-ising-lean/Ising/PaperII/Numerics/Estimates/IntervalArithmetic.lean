import Ising.Shared.Foundations.Prelude

/-!
# Verified rational interval arithmetic (for appendix D of Paper II)

Closed intervals with rational end points and outward rounding to `10^{-40}`; sound enclosures
for `+`, `-`, `·`, `⁻¹`, `/`, `log` (on `(0, 2)`, by the series of `log(1 - x)` with remainder),
`exp` (on `[-1, 1]`, Taylor with remainder), `d`-th roots (integer roots and monotonicity),
`artanh`, and the closed form of the unweighted least-squares intercept. Every operation returns
`Option`; a `some` result encloses the real value. The evaluators are ordinary computable
functions, so a claim "the value lies in `[lo, hi]`" is proved by `decide +kernel` on the
evaluation followed by the soundness lemma (proof by reflection; no `native_decide`).

Adapted from the design prototype of 17 December.
-/

open Finset

namespace NumI

/-! ### Outward rounding -/

def den : ℕ := 10 ^ 40

lemma den_pos : (0 : ℚ) < den := by unfold den; positivity

def rd (q : ℚ) : ℚ := (⌊q * den⌋ : ℚ) / den
def ru (q : ℚ) : ℚ := (⌈q * den⌉ : ℚ) / den

lemma rd_le (q : ℚ) : rd q ≤ q := by
  unfold rd; rw [div_le_iff₀ den_pos]; exact Int.floor_le _

lemma le_ru (q : ℚ) : q ≤ ru q := by
  unfold ru; rw [le_div_iff₀ den_pos]; exact Int.le_ceil _

lemma rd_le' {q : ℚ} {x : ℝ} (h : (q : ℝ) ≤ x) : ((rd q : ℚ) : ℝ) ≤ x :=
  le_trans (by exact_mod_cast rd_le q) h

lemma le_ru' {q : ℚ} {x : ℝ} (h : x ≤ (q : ℝ)) : x ≤ ((ru q : ℚ) : ℝ) :=
  le_trans h (by exact_mod_cast le_ru q)

/-! ### Intervals and their arithmetic -/

/-- A closed interval with rational end points. -/
structure QI where
  lo : ℚ
  hi : ℚ

/-- `x ∈ I`. -/
def QI.Mem (I : QI) (x : ℝ) : Prop := (I.lo : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ)

def QI.pt (q : ℚ) : QI := ⟨q, q⟩

lemma QI.mem_pt (q : ℚ) : (QI.pt q).Mem q := ⟨le_rfl, le_rfl⟩

def QI.add (a b : QI) : QI := ⟨rd (a.lo + b.lo), ru (a.hi + b.hi)⟩

lemma QI.mem_add {a b : QI} {x y : ℝ} (hx : a.Mem x) (hy : b.Mem y) : (a.add b).Mem (x + y) :=
  ⟨rd_le' (by push_cast; linarith [hx.1, hy.1]), le_ru' (by push_cast; linarith [hx.2, hy.2])⟩

def QI.sub (a b : QI) : QI := ⟨rd (a.lo - b.hi), ru (a.hi - b.lo)⟩

lemma QI.mem_sub {a b : QI} {x y : ℝ} (hx : a.Mem x) (hy : b.Mem y) : (a.sub b).Mem (x - y) :=
  ⟨rd_le' (by push_cast; linarith [hx.1, hy.2]), le_ru' (by push_cast; linarith [hx.2, hy.1])⟩

def QI.half (a : QI) : QI := ⟨a.lo / 2, a.hi / 2⟩

lemma QI.mem_half {a : QI} {x : ℝ} (hx : a.Mem x) : a.half.Mem (x / 2) :=
  ⟨by simp only [QI.half]; push_cast; linarith [hx.1],
    by simp only [QI.half]; push_cast; linarith [hx.2]⟩

lemma between {lo hi x c : ℝ} (h1 : lo ≤ x) (h2 : x ≤ hi) :
    min (c * lo) (c * hi) ≤ c * x ∧ c * x ≤ max (c * lo) (c * hi) := by
  rcases le_total 0 c with hc | hc
  · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_left h1 hc),
      le_max_of_le_right (mul_le_mul_of_nonneg_left h2 hc)⟩
  · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_left h2 hc),
      le_max_of_le_left (mul_le_mul_of_nonpos_left h1 hc)⟩

def QI.mul (a b : QI) : QI :=
  ⟨rd (min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi))),
    ru (max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi)))⟩

lemma QI.mem_mul {a b : QI} {x y : ℝ} (hx : a.Mem x) (hy : b.Mem y) : (a.mul b).Mem (x * y) := by
  obtain ⟨h1, h2⟩ := between (c := y) hx.1 hx.2
  obtain ⟨h3, h4⟩ := between (c := (a.lo : ℝ)) hy.1 hy.2
  obtain ⟨h5, h6⟩ := between (c := (a.hi : ℝ)) hy.1 hy.2
  rw [mul_comm y (a.lo : ℝ), mul_comm y (a.hi : ℝ), mul_comm y x] at h1 h2
  constructor
  · apply rd_le'; push_cast
    exact le_trans (min_le_min h3 h5) h1
  · apply le_ru'; push_cast
    exact le_trans h2 (max_le_max h4 h6)

def QI.inv (a : QI) : Option QI :=
  if 0 < a.lo ∨ a.hi < 0 then some ⟨rd a.hi⁻¹, ru a.lo⁻¹⟩ else none

lemma QI.mem_inv {a b : QI} {x : ℝ} (hx : a.Mem x) (h : a.inv = some b) : b.Mem x⁻¹ := by
  unfold QI.inv at h
  split_ifs at h with hc
  cases h
  rcases hc with hc | hc
  · have hlo : (0 : ℝ) < a.lo := by exact_mod_cast hc
    have hxp : 0 < x := lt_of_lt_of_le hlo hx.1
    exact ⟨rd_le' (by push_cast; exact inv_anti₀ hxp hx.2),
      le_ru' (by push_cast; exact inv_anti₀ hlo hx.1)⟩
  · have hhi : (a.hi : ℝ) < 0 := by exact_mod_cast hc
    have hxn : x < 0 := lt_of_le_of_lt hx.2 hhi
    exact ⟨rd_le' (by push_cast; exact (inv_le_inv_of_neg hhi hxn).2 hx.2),
      le_ru' (by push_cast; exact (inv_le_inv_of_neg hxn (lt_of_le_of_lt hx.1 hxn)).2 hx.1)⟩

def QI.div (a b : QI) : Option QI := b.inv.map a.mul

lemma QI.mem_div {a b c : QI} {x y : ℝ} (hx : a.Mem x) (hy : b.Mem y) (h : a.div b = some c) :
    c.Mem (x / y) := by
  unfold QI.div at h
  obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.1 h
  rw [div_eq_mul_inv]; exact QI.mem_mul hx (QI.mem_inv hy hb')

/-! ### Logarithm, exponential, roots -/

/-- Lower bound for `log x`, `0 < x < 2`:
`-Σ_{i<n} u^{i+1}/(i+1) - |u|^{n+1}/(1 - |u|)`, `u = 1 - x`. -/
def logLo (x : ℚ) (n : ℕ) : ℚ :=
  rd (-(∑ i ∈ range n, (1 - x) ^ (i + 1) / (i + 1)) - |1 - x| ^ (n + 1) / (1 - |1 - x|))

def logHi (x : ℚ) (n : ℕ) : ℚ :=
  ru (-(∑ i ∈ range n, (1 - x) ^ (i + 1) / (i + 1)) + |1 - x| ^ (n + 1) / (1 - |1 - x|))

lemma log_bounds {x : ℚ} (n : ℕ) (h0 : 0 < x) (h2 : x < 2) :
    ((logLo x n : ℚ) : ℝ) ≤ Real.log x ∧ Real.log x ≤ ((logHi x n : ℚ) : ℝ) := by
  have hx0 : (0 : ℝ) < x := by exact_mod_cast h0
  have hx2 : (x : ℝ) < 2 := by exact_mod_cast h2
  have hu : |(1 : ℝ) - x| < 1 := by rw [abs_lt]; constructor <;> linarith
  have key := Real.abs_log_sub_add_sum_range_le hu n
  rw [show (1 : ℝ) - (1 - (x : ℝ)) = x by ring, abs_le] at key
  constructor
  · apply rd_le'; push_cast; linarith [key.2]
  · apply le_ru'; push_cast; linarith [key.1]

def QI.log (a : QI) (n : ℕ) : Option QI :=
  if 0 < a.lo ∧ a.hi < 2 then some ⟨logLo a.lo n, logHi a.hi n⟩ else none

lemma QI.mem_log {a b : QI} {x : ℝ} {n : ℕ} (hx : a.Mem x) (h : a.log n = some b) :
    b.Mem (Real.log x) := by
  unfold QI.log at h
  split_ifs at h with hc
  cases h
  have hlo : (0 : ℝ) < a.lo := by exact_mod_cast hc.1
  have hhi : (0 : ℚ) < a.hi := lt_of_lt_of_le hc.1 (by exact_mod_cast hx.1.trans hx.2)
  exact ⟨(log_bounds n hc.1 (lt_of_le_of_lt (by exact_mod_cast hx.1.trans hx.2) hc.2)).1.trans
      (Real.log_le_log hlo hx.1),
    (Real.log_le_log (hlo.trans_le hx.1) hx.2).trans (log_bounds n hhi hc.2).2⟩

/-- Taylor bounds for `exp x`, `|x| ≤ 1` (`Real.exp_bound`). -/
def expLo (x : ℚ) (n : ℕ) : ℚ :=
  rd ((∑ m ∈ range n, x ^ m / m.factorial) - |x| ^ n * ((n.succ : ℚ) / (n.factorial * n)))

def expHi (x : ℚ) (n : ℕ) : ℚ :=
  ru ((∑ m ∈ range n, x ^ m / m.factorial) + |x| ^ n * ((n.succ : ℚ) / (n.factorial * n)))

lemma exp_bounds {x : ℚ} {n : ℕ} (hn : 0 < n) (hx : |x| ≤ 1) :
    ((expLo x n : ℚ) : ℝ) ≤ Real.exp x ∧ Real.exp x ≤ ((expHi x n : ℚ) : ℝ) := by
  have hx' : |(x : ℝ)| ≤ 1 := by exact_mod_cast hx
  have key := Real.exp_bound hx' hn
  rw [abs_le] at key
  push_cast at key
  constructor
  · apply rd_le'; push_cast; linarith [key.1]
  · apply le_ru'; push_cast; linarith [key.2]

def QI.exp (a : QI) (n : ℕ) : Option QI :=
  if 0 < n ∧ -1 ≤ a.lo ∧ a.hi ≤ 1 then some ⟨expLo a.lo n, expHi a.hi n⟩ else none

lemma QI.mem_exp {a b : QI} {x : ℝ} {n : ℕ} (hx : a.Mem x) (h : a.exp n = some b) :
    b.Mem (Real.exp x) := by
  unfold QI.exp at h
  split_ifs at h with hc
  cases h
  obtain ⟨hn, h1, h2⟩ := hc
  have hle : a.lo ≤ a.hi := by exact_mod_cast hx.1.trans hx.2
  exact ⟨(exp_bounds hn (abs_le.2 ⟨h1, hle.trans h2⟩)).1.trans (Real.exp_le_exp.2 hx.1),
    (Real.exp_le_exp.2 hx.2).trans (exp_bounds hn (abs_le.2 ⟨h1.trans hle, h2⟩)).2⟩

/-- Newton iteration for `⌊N^{1/d}⌋` from above (unverified: its result is checked). -/
def irootAux (N d : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | fuel + 1, x =>
    let y := ((d - 1) * x + N / x ^ (d - 1)) / d
    if y < x then irootAux N d fuel y else x

def iroot (N d : ℕ) : ℕ := irootAux N d 200 (2 ^ (Nat.log2 N / d + 1))

/-- The positive `d`-th root on an interval: `A = ⌊lo^{1/d}⌋` at precision `10^{-40}` by Newton,
`B = A + 2·10^{-40}`, accepted only if `A^d ≤ lo` and `hi ≤ B^d`. -/
def QI.root (a : QI) (d : ℕ) : Option QI :=
  let A : ℚ := (iroot ⌊a.lo * (den : ℚ) ^ d⌋.toNat d : ℚ) / den
  let B : ℚ := A + 2 / den
  if 0 < d ∧ 0 ≤ a.lo ∧ 0 ≤ A ∧ A ^ d ≤ a.lo ∧ a.hi ≤ B ^ d then some ⟨A, B⟩ else none

lemma QI.mem_root {a b : QI} {x : ℝ} {d : ℕ} (hx : a.Mem x) (h : a.root d = some b) :
    b.Mem (x ^ ((d : ℝ)⁻¹)) := by
  unfold QI.root at h
  dsimp only at h
  split_ifs at h with hc
  cases h
  obtain ⟨hd, hlo, hA, hAd, hBd⟩ := hc
  set A : ℚ := (iroot ⌊a.lo * (den : ℚ) ^ d⌋.toNat d : ℚ) / den
  have hB : (0 : ℝ) ≤ ((A + 2 / den : ℚ) : ℝ) := by
    have : (0 : ℚ) ≤ A + 2 / den := by have := den_pos; positivity
    exact_mod_cast this
  have hA' : (0 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hd' : d ≠ 0 := hd.ne'
  have hx0 : (0 : ℝ) ≤ x := le_trans (by exact_mod_cast hlo) hx.1
  constructor
  · rw [← Real.pow_rpow_inv_natCast hA' hd']
    exact Real.rpow_le_rpow (by positivity) (le_trans (by exact_mod_cast hAd) hx.1) (by positivity)
  · rw [← Real.pow_rpow_inv_natCast hB hd']
    exact Real.rpow_le_rpow hx0 (le_trans hx.2 (by exact_mod_cast hBd)) (by positivity)

/-- A Boolean check that an evaluation succeeded inside `[lo, hi]`. -/
def checkIn (o : Option QI) (lo hi : ℚ) : Bool :=
  match o with
  | some I => decide (lo ≤ I.lo) && decide (I.hi ≤ hi)
  | none => false

lemma checkIn_sound {o : Option QI} {lo hi : ℚ} {x : ℝ} (hs : ∀ I, o = some I → I.Mem x)
    (h : checkIn o lo hi = true) : (lo : ℝ) ≤ x ∧ x ≤ hi := by
  cases o with
  | none => simp [checkIn] at h
  | some I =>
    simp only [checkIn, Bool.and_eq_true, decide_eq_true_eq] at h
    have := hs I rfl
    exact ⟨le_trans (by exact_mod_cast h.1) this.1, le_trans this.2 (by exact_mod_cast h.2)⟩


/-! ### `artanh` -/

def artanhI (v : ℚ) : Option QI :=
  ((QI.pt (1 + v)).log 40).bind fun a ↦ ((QI.pt (1 - v)).log 40).bind fun b ↦ some (a.sub b).half

lemma artanhI_sound {v : ℚ} (hv : |v| < 1) {I : QI} (h : artanhI v = some I) :
    I.Mem (Real.artanh v) := by
  simp only [artanhI, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨a, ha, b, hb, rfl⟩ := h
  have hv' : |(v : ℝ)| < 1 := by exact_mod_cast hv
  obtain ⟨h1, h2⟩ := abs_lt.1 hv'
  have ha' := QI.mem_log (QI.mem_pt _) ha
  have hb' := QI.mem_log (QI.mem_pt _) hb
  push_cast at ha' hb'
  rw [Real.artanh_eq_half_log ⟨by linarith, by linarith⟩,
    Real.log_div (by linarith) (by linarith), show ∀ t : ℝ, 1 / 2 * t = t / 2 from fun t ↦ by ring]
  exact QI.mem_half (QI.mem_sub ha' hb')

/-! ### Least squares and roots -/

/-- The intercept of the unweighted least-squares line `y = a + b x` through the points
`(x i, y i)`, `i ∈ s`, in closed form. -/
noncomputable def lsInterceptFormula (s : Finset ℕ) (x y : ℕ → ℝ) : ℝ :=
  ((∑ i ∈ s, x i ^ 2) * (∑ i ∈ s, y i) - (∑ i ∈ s, x i) * ∑ i ∈ s, x i * y i) /
    ((s.card : ℝ) * (∑ i ∈ s, x i ^ 2) - (∑ i ∈ s, x i) ^ 2)

/-- `r^{-1-m/d} = (r^{-(d+m)})^{1/d}`. -/
lemma rpow_eq_root {r m d : ℕ} (hr : 0 < r) (hd : 0 < d) :
    (r : ℝ) ^ (-1 - (m : ℝ) / d) = ((1 / (r : ℚ) ^ (d + m) : ℚ) : ℝ) ^ ((d : ℝ)⁻¹) := by
  have hr' : (0 : ℝ) ≤ r := by positivity
  have hd' : (d : ℝ) ≠ 0 := by positivity
  rw [show -1 - (m : ℝ) / d = (-((d + m : ℕ) : ℝ)) * (d : ℝ)⁻¹ by push_cast; field_simp; ring,
    Real.rpow_mul hr', Real.rpow_neg hr', Real.rpow_natCast]
  push_cast; rw [one_div]

def sumI : List QI → QI := List.foldr QI.add (QI.pt 0)

lemma mem_sumI {l : List ℕ} {F : ℕ → QI} {f : ℕ → ℝ} (h : ∀ i ∈ l, (F i).Mem (f i)) :
    (sumI (l.map F)).Mem ((l.map f).sum) := by
  induction l with
  | nil => simpa [sumI] using QI.mem_pt 0
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, sumI, List.foldr_cons] at ih ⊢
    exact QI.mem_add (h a (by simp)) (ih fun i hi ↦ h i (by simp [hi]))

/-- The least-squares intercept on intervals. -/
def lsI (l : List ℕ) (X Y : ℕ → QI) : Option QI :=
  let sx := sumI (l.map X); let sy := sumI (l.map Y)
  let sxx := sumI (l.map fun i ↦ (X i).mul (X i)); let sxy := sumI (l.map fun i ↦ (X i).mul (Y i))
  ((sxx.mul sy).sub (sx.mul sxy)).div (((QI.pt l.length).mul sxx).sub (sx.mul sx))

lemma lsI_sound {l : List ℕ} (hl : l.Nodup) {X Y : ℕ → QI} {x y : ℕ → ℝ}
    (hX : ∀ i ∈ l, (X i).Mem (x i)) (hY : ∀ i ∈ l, (Y i).Mem (y i)) {I : QI}
    (h : lsI l X Y = some I) : I.Mem (lsInterceptFormula l.toFinset x y) := by
  unfold lsInterceptFormula
  simp only [List.sum_toFinset _ hl, List.toFinset_card_of_nodup hl]
  have hsx := mem_sumI hX
  have hsy := mem_sumI hY
  have hsxx := mem_sumI (f := fun i ↦ x i ^ 2) (F := fun i ↦ (X i).mul (X i))
    fun i hi ↦ by rw [sq]; exact QI.mem_mul (hX i hi) (hX i hi)
  have hsxy := mem_sumI (f := fun i ↦ x i * y i) (F := fun i ↦ (X i).mul (Y i))
    fun i hi ↦ QI.mem_mul (hX i hi) (hY i hi)
  have hn : (QI.pt l.length).Mem (l.length : ℝ) := by
    simpa using QI.mem_pt (l.length : ℚ)
  have hden := QI.mem_sub (QI.mem_mul hn hsxx) (QI.mem_mul hsx hsx)
  rw [← sq] at hden
  exact QI.mem_div (QI.mem_sub (QI.mem_mul hsxx hsy) (QI.mem_mul hsx hsxy)) hden h


end NumI
