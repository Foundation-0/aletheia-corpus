import CombinatorialGames.Impartial

/-!
# Subtraction games, Wythoff's game and the golden-ratio Beatty sequence

All games here are values of `IGame`, so the Sprague-Grundy theorem applies to them. The golden
ratio never appears as a real number: `beattyPhi n` is fixed by two integer inequalities.
-/

namespace CombinatorialGames

open IGame

/-! ## Subtraction games -/

/-- The amounts of `S` that can be removed from a heap of size `n`. -/
def legal (S : List Nat) (n : Nat) : List Nat := S.filter fun s => decide (0 < s) && decide (s ≤ n)

theorem mem_legal {S : List Nat} {n s : Nat} : s ∈ legal S n ↔ s ∈ S ∧ 0 < s ∧ s ≤ n := by
  simp [legal]

/-- One heap of size `n`; a move removes some `s ∈ S` with `0 < s ≤ n`. -/
def subGame (S : List Nat) (n : Nat) : IGame :=
  IGame.mk ((legal S n).attach.map fun s => subGame S (n - s.1))
termination_by n
decreasing_by have := (mem_legal.mp s.2).2; omega

/-- The Grundy value of a subtraction game. -/
def subGrundy (S : List Nat) (n : Nat) : Nat := grundy (subGame S n)

theorem subGrundy_eq (S : List Nat) (n : Nat) :
    subGrundy S n = mex ((legal S n).map fun s => subGrundy S (n - s)) := by
  rw [subGrundy, grundy_eq, subGame, opts_mk,
    IGame.map_attach_val (f := fun s => subGame S (n - s)), List.map_map]
  rfl

/-- The Grundy recursion has only one solution. -/
theorem subGrundy_unique {S : List Nat} {v : Nat → Nat}
    (h : ∀ n, v n = mex ((legal S n).map fun s => v (n - s))) (n : Nat) : subGrundy S n = v n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [subGrundy_eq, h n]
    congr 1
    refine List.map_congr_left fun s hs => ih _ ?_
    have := (mem_legal.mp hs).2
    omega

/-- The amounts `1, ..., k`. -/
def upTo (k : Nat) : List Nat := (List.range k).map (· + 1)

theorem mem_upTo {k s : Nat} : s ∈ upTo k ↔ 0 < s ∧ s ≤ k := by
  simp only [upTo, List.mem_map, List.mem_range]
  exact ⟨fun ⟨a, h, e⟩ => by omega, fun h => ⟨s - 1, by omega, by omega⟩⟩

/-- **Removing 1 to `k` stones**: the Grundy value is `n % (k + 1)`, for all `k` and `n`. -/
theorem subGrundy_upTo (k n : Nat) : subGrundy (upTo k) n = n % (k + 1) := by
  refine subGrundy_unique (v := fun n => n % (k + 1)) (fun n => (mex_unique ?_ ?_).symm) n
  · intro h
    obtain ⟨s, hs, he⟩ := List.mem_map.mp h
    obtain ⟨h1, h2, h3⟩ := mem_legal.mp hs
    have h4 := (mem_upTo.mp h1).2
    have h5 := Nat.div_add_mod n (k + 1)
    have h6 := Nat.div_add_mod (n - s) (k + 1)
    have h7 : (k + 1) * (n / (k + 1)) = (k + 1) * ((n - s) / (k + 1)) + s := by
      omega
    have h8 : (k + 1) ∣ s := by
      refine (Nat.dvd_add_right (Nat.dvd_mul_right (k + 1) ((n - s) / (k + 1)))).mp ?_
      rw [← h7]; exact Nat.dvd_mul_right _ _
    have := Nat.le_of_dvd h2 h8
    omega
  · intro r hr
    have h1 := Nat.mod_lt n (show 0 < k + 1 by omega)
    have h2 := Nat.div_add_mod n (k + 1)
    have h3 := Nat.mod_le n (k + 1)
    refine List.mem_map.mpr ⟨n % (k + 1) - r, mem_legal.mpr ⟨mem_upTo.mpr ?_, ?_, ?_⟩, ?_⟩
    · constructor <;> omega
    · omega
    · omega
    · rw [show n - (n % (k + 1) - r) = r + (k + 1) * (n / (k + 1)) by omega,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-- The sequence that follows a table and then repeats its last `p` entries. -/
def periodicSeq (pre p : Nat) (vals : List Nat) (n : Nat) : Nat :=
  vals.getD (if n < pre then n else pre + (n - pre) % p) 0

theorem periodicSeq_zero (p : Nat) (vals : List Nat) (n : Nat) :
    periodicSeq 0 p vals n = vals.getD (n % p) 0 := by
  simp [periodicSeq]

theorem periodicSeq_add {pre p n : Nat} {vals : List Nat} (h : pre ≤ n) :
    periodicSeq pre p vals (n + p) = periodicSeq pre p vals n := by
  rw [periodicSeq, periodicSeq, if_neg_lt (by omega), if_neg_lt (by omega),
    show n + p - pre = n - pre + p by omega, Nat.add_mod_right]
where
  if_neg_lt {a b c d : Nat} (h : b ≤ a) : (if a < b then c else d) = d := by
    split
    · omega
    · rfl

/-- **Period criterion.** A periodic table that satisfies the Grundy recursion on the first
`pre + m + p` positions satisfies it everywhere. Here `m` bounds the amounts in `S`. -/
theorem subGrundy_of_window {S : List Nat} {m p pre : Nat} {vals : List Nat} (hp : 0 < p)
    (hS : ∀ s, s ∈ S → s ≤ m)
    (h : ∀ n, n < pre + m + p → periodicSeq pre p vals n =
      mex ((legal S n).map fun s => periodicSeq pre p vals (n - s))) (n : Nat) :
    subGrundy S n = periodicSeq pre p vals n := by
  refine subGrundy_unique (fun n => ?_) n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rcases Nat.lt_or_ge n (pre + m + p) with hlt | hge
    · exact h n hlt
    · have h1 := ih (n - p) (by omega)
      rw [show n = n - p + p by omega, periodicSeq_add (by omega), h1]
      refine mex_congr fun k => ?_
      simp only [List.mem_map, mem_legal]
      constructor
      · rintro ⟨s, ⟨hs, h0, hle⟩, rfl⟩
        have := hS s hs
        refine ⟨s, ⟨hs, h0, by omega⟩, ?_⟩
        rw [show n - p + p - s = n - p - s + p by omega, periodicSeq_add (by omega)]
      · rintro ⟨s, ⟨hs, h0, hle⟩, rfl⟩
        have := hS s hs
        refine ⟨s, ⟨hs, h0, by omega⟩, ?_⟩
        rw [show n - p + p - s = n - p - s + p by omega, periodicSeq_add (by omega)]

/-- `p` is the least period of `f` from position `pre` on, and `pre` cannot be lowered. -/
structure ExactPeriod (f : Nat → Nat) (pre p : Nat) : Prop where
  pos : 0 < p
  periodic : ∀ n, pre ≤ n → f (n + p) = f n
  least : ∀ q, 0 < q → q < p → ¬ ∀ n, pre ≤ n → f (n + q) = f n
  start : ∀ r, r < pre → ¬ ∀ n, r ≤ n → f (n + p) = f n

theorem subGrundy_1_3_4 (n : Nat) :
    subGrundy [1, 3, 4] n = [0, 1, 0, 1, 2, 3, 2].getD (n % 7) 0 :=
  (subGrundy_of_window (S := [1, 3, 4]) (m := 4) (p := 7) (pre := 0) (vals := [0, 1, 0, 1, 2, 3, 2])
    (by decide) (by decide) (by decide +kernel) n).trans
    (periodicSeq_zero _ _ _)

theorem subGrundy_2_5 (n : Nat) :
    subGrundy [2, 5] n = [0, 0, 1, 1, 0, 2, 1].getD (n % 7) 0 :=
  (subGrundy_of_window (S := [2, 5]) (m := 5) (p := 7) (pre := 0) (vals := [0, 0, 1, 1, 0, 2, 1])
    (by decide) (by decide) (by decide +kernel) n).trans
    (periodicSeq_zero _ _ _)

theorem subGrundy_1_3_6 (n : Nat) :
    subGrundy [1, 3, 6] n = [0, 1, 0, 1, 0, 1, 2, 3, 2].getD (n % 9) 0 :=
  (subGrundy_of_window (S := [1, 3, 6]) (m := 6) (p := 9) (pre := 0) (vals := [0, 1, 0, 1, 0, 1, 2, 3, 2])
    (by decide) (by decide) (by decide +kernel) n).trans
    (periodicSeq_zero _ _ _)

/-- A game with a true preperiod: `{2, 4, 7}` settles to period 3 only from position 8 on. -/
theorem subGrundy_2_4_7 (n : Nat) :
    subGrundy [2, 4, 7] n = periodicSeq 8 3 [0, 0, 1, 1, 2, 2, 0, 3, 1, 0, 2] n :=
  subGrundy_of_window (S := [2, 4, 7]) (m := 7) (by decide) (by decide) (by decide +kernel) n

theorem exactPeriod_of_table {f : Nat → Nat} {p : Nat} {vals : List Nat} (hp : 0 < p)
    (hf : ∀ n, f n = vals.getD (n % p) 0)
    (hl : ∀ q, q < p → 0 < q → ∃ n, n < p ∧ vals.getD ((n + q) % p) 0 ≠ vals.getD (n % p) 0) :
    ExactPeriod f 0 p where
  pos := hp
  periodic n _ := by rw [hf, hf, Nat.add_mod_right]
  least q h0 hq h := by
    obtain ⟨n, _, hn⟩ := hl q hq h0
    have := h n (Nat.zero_le n)
    rw [hf, hf] at this; exact hn this
  start r hr := absurd hr (Nat.not_lt_zero r)

/-- **Exact period 7** for `{1, 3, 4}`. -/
theorem exactPeriod_1_3_4 : ExactPeriod (subGrundy [1, 3, 4]) 0 7 :=
  exactPeriod_of_table (by decide) subGrundy_1_3_4 (by decide +kernel)
/-- **Exact period 7** for `{2, 5}`. -/
theorem exactPeriod_2_5 : ExactPeriod (subGrundy [2, 5]) 0 7 :=
  exactPeriod_of_table (by decide) subGrundy_2_5 (by decide +kernel)
/-- **Exact period 9** for `{1, 3, 6}`. -/
theorem exactPeriod_1_3_6 : ExactPeriod (subGrundy [1, 3, 6]) 0 9 :=
  exactPeriod_of_table (by decide) subGrundy_1_3_6 (by decide +kernel)

/-- **Exact period `k + 1`** for the amounts `1, ..., k`. -/
theorem exactPeriod_upTo (k : Nat) : ExactPeriod (subGrundy (upTo k)) 0 (k + 1) where
  pos := Nat.succ_pos k
  periodic n _ := by rw [subGrundy_upTo, subGrundy_upTo, Nat.add_mod_right]
  least q h0 hq h := by
    have h1 := h 0 (Nat.le_refl 0)
    rw [subGrundy_upTo, subGrundy_upTo, Nat.zero_add, Nat.mod_eq_of_lt hq, Nat.zero_mod] at h1
    omega
  start r hr := absurd hr (Nat.not_lt_zero r)

/-! ## The integer form of the golden ratio -/

/-- The norm form `x ^ 2 - x * n - n ^ 2`. It is negative exactly when `x / n` is below the
golden ratio, for positive `x` and `n`. -/
def goldenForm (x n : Int) : Int := x * x - x * n - n * n

theorem goldenForm_dual (c m : Int) : goldenForm m (c - m) = - goldenForm c m := by
  unfold goldenForm; grind

theorem goldenForm_dual_sq (c m : Int) : goldenForm (c - m) (2 * m - c) = goldenForm c m := by
  unfold goldenForm; grind

theorem goldenForm_mono {x y n : Int} (h0 : 0 ≤ x) (hxy : x ≤ y) (hn : 0 ≤ n)
    (hy : goldenForm y n ≤ 0) : goldenForm x n ≤ 0 := by
  have h3 : 0 ≤ n * n := Int.mul_nonneg hn hn
  rcases Int.le_total x n with h | h
  · have h1 : x * (x - n) ≤ x * 0 := Int.mul_le_mul_of_nonneg_left (by omega) h0
    unfold goldenForm; grind
  · have h1 : x * (x - n) ≤ y * (y - n) :=
      Int.mul_le_mul hxy (by omega) (by omega) (by omega)
    unfold goldenForm at *; grind

/-- The golden ratio is irrational, in integer form. -/
theorem goldenForm_ne_zero (n : Nat) (hn : 0 < n) (x : Nat) : goldenForm x n ≠ 0 := by
  intro h
  have hnn : (0 : Int) < (n : Int) * n := Int.mul_pos (by omega) (by omega)
  have h1 : n < x := by
    refine Nat.lt_of_not_le fun hle => ?_
    have h2 : (x : Int) * (x - n) ≤ x * 0 := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    unfold goldenForm at h; grind
  have h2 : x < 2 * n := by
    refine Nat.lt_of_not_le fun hle => ?_
    have h2 : (2 * n : Int) * n ≤ x * (x - n) :=
      Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
    unfold goldenForm at h; grind
  refine goldenForm_ne_zero (x - n) (by omega) n ?_
  rw [Int.ofNat_sub (Nat.le_of_lt h1), goldenForm_dual, h]; rfl
termination_by n

/-- `a` is the integer part of `n` times the golden ratio, as two integer inequalities. -/
def IsPhiFloor (n a : Nat) : Prop := goldenForm a n ≤ 0 ∧ 0 < goldenForm (a + 1) n

theorem isPhiFloor_iff_nat {n a : Nat} :
    IsPhiFloor n a ↔ a * a ≤ a * n + n * n ∧ (a + 1) * n + n * n < (a + 1) * (a + 1) := by
  unfold IsPhiFloor goldenForm
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · have : ((a * a : Nat) : Int) ≤ ((a * n + n * n : Nat) : Int) := by push_cast; omega
      exact Int.ofNat_le.mp this
    · have : (((a + 1) * n + n * n : Nat) : Int) < (((a + 1) * (a + 1) : Nat) : Int) := by
        push_cast; omega
      exact Int.ofNat_lt.mp this
  · rintro ⟨h1, h2⟩
    have h3 := Int.ofNat_le.mpr h1
    have h4 := Int.ofNat_lt.mpr h2
    push_cast at h3 h4
    omega

theorem isPhiFloor_unique {n a b : Nat} (ha : IsPhiFloor n a) (hb : IsPhiFloor n b) : a = b := by
  refine Nat.le_antisymm (Nat.le_of_not_lt fun h => ?_) (Nat.le_of_not_lt fun h => ?_)
  · have := goldenForm_mono (x := (b : Int) + 1) (y := a) (n := n) (by omega) (by omega)
      (by omega) ha.1
    have := hb.2; omega
  · have := goldenForm_mono (x := (a : Int) + 1) (y := b) (n := n) (by omega) (by omega)
      (by omega) hb.1
    have := ha.2; omega

/-- Integer square root, one binary digit per step. -/
def isqrtAux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n =>
    if (2 * isqrtAux fuel (n / 4) + 1) * (2 * isqrtAux fuel (n / 4) + 1) ≤ n
    then 2 * isqrtAux fuel (n / 4) + 1 else 2 * isqrtAux fuel (n / 4)

/-- Integer square root. -/
def isqrt (n : Nat) : Nat := isqrtAux (n.log2 / 2 + 1) n

theorem isqrtAux_spec (fuel n : Nat) (h : n < 4 ^ fuel) :
    isqrtAux fuel n * isqrtAux fuel n ≤ n ∧ n < (isqrtAux fuel n + 1) * (isqrtAux fuel n + 1) := by
  induction fuel generalizing n with
  | zero => rw [isqrtAux]; rw [Nat.pow_zero] at h; omega
  | succ fuel ih =>
    rw [Nat.pow_succ] at h
    obtain ⟨h1, h2⟩ := ih (n / 4) (by omega)
    rw [isqrtAux]
    generalize isqrtAux fuel (n / 4) = r at *
    have e1 : (2 * r) * (2 * r) = 4 * (r * r) := by grind
    have e2 : (2 * r + 1 + 1) * (2 * r + 1 + 1) = 4 * ((r + 1) * (r + 1)) := by grind
    split
    · rename_i h3
      exact ⟨h3, by omega⟩
    · rename_i h3
      exact ⟨by omega, by omega⟩

theorem isqrt_spec (n : Nat) : isqrt n * isqrt n ≤ n ∧ n < (isqrt n + 1) * (isqrt n + 1) := by
  refine isqrtAux_spec _ n (Nat.lt_of_lt_of_le (Nat.lt_log2_self (n := n)) ?_)
  rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by omega)

/-- The integer part of `n` times the golden ratio, computed with integers only. -/
def beattyPhi (n : Nat) : Nat := (n + isqrt (5 * (n * n))) / 2

/-- **Integer characterization** of `beattyPhi`. -/
theorem beattyPhi_spec (n : Nat) : IsPhiFloor n (beattyPhi n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨by decide, by decide⟩
  obtain ⟨h1, h2⟩ := isqrt_spec (5 * (n * n))
  rw [beattyPhi]
  generalize isqrt (5 * (n * n)) = r at *
  have hr : 1 ≤ r := by
    refine Nat.le_of_not_lt fun h => ?_
    obtain rfl : r = 0 := by omega
    have := Nat.mul_pos hn hn
    omega
  generalize ha : (n + r) / 2 = a
  have h3 : 2 * a ≤ n + r ∧ n + r ≤ 2 * a + 1 := by omega
  have g1 : ((r * r : Nat) : Int) ≤ ((5 * (n * n) : Nat) : Int) := Int.ofNat_le.mpr h1
  have g2 : ((5 * (n * n) : Nat) : Int) < (((r + 1) * (r + 1) : Nat) : Int) := Int.ofNat_lt.mpr h2
  push_cast at g1 g2
  have s1 : (2 * (a : Int) - n) * (2 * a - n) ≤ (r : Int) * r :=
    Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
  have s2 : ((r : Int) + 1) * (r + 1) ≤ (2 * (a + 1) - n) * (2 * (a + 1) - n) :=
    Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
  have e : ∀ x : Int, (2 * x - n) * (2 * x - n) = 4 * goldenForm x n + 5 * (n * n) := by
    intro x; unfold goldenForm; grind
  rw [e] at s1 s2
  exact ⟨by omega, by omega⟩

theorem beattyPhi_eq_iff {n a : Nat} : beattyPhi n = a ↔ IsPhiFloor n a :=
  ⟨fun h => h ▸ beattyPhi_spec n, fun h => isPhiFloor_unique (beattyPhi_spec n) h⟩

/-- For positive `n` both inequalities are strict, as in the usual statement. -/
theorem beattyPhi_strict {n : Nat} (hn : 0 < n) :
    goldenForm (beattyPhi n) n < 0 ∧ 0 < goldenForm (beattyPhi n + 1) n := by
  have h := beattyPhi_spec n
  have := goldenForm_ne_zero n hn (beattyPhi n)
  exact ⟨by have := h.1; omega, h.2⟩

/-- At `n = 0` no natural number satisfies the strict version, so `≤` is needed there. -/
theorem no_strict_phi_floor_zero (a : Nat) : ¬ goldenForm a (0 : Nat) < 0 := by
  have : (0 : Int) ≤ (a : Int) * a := Int.mul_nonneg (by omega) (by omega)
  unfold goldenForm
  simp only [Int.natCast_zero, Int.mul_zero, Int.sub_zero]; omega

theorem beattyPhi_zero : beattyPhi 0 = 0 := by decide

theorem le_beattyPhi_iff {n x : Nat} : x ≤ beattyPhi n ↔ goldenForm x n ≤ 0 := by
  have h := beattyPhi_spec n
  constructor
  · intro hx
    exact goldenForm_mono (by omega) (Int.ofNat_le.mpr hx) (by omega) h.1
  · intro hx
    refine Nat.le_of_not_lt fun hlt => ?_
    have := goldenForm_mono (x := (beattyPhi n : Int) + 1) (y := x) (n := n) (by omega)
      (by omega) (by omega) hx
    have := h.2; omega

theorem self_le_beattyPhi (n : Nat) : n ≤ beattyPhi n := by
  rw [le_beattyPhi_iff]
  have : (0 : Int) ≤ (n : Int) * n := Int.mul_nonneg (by omega) (by omega)
  unfold goldenForm; omega

theorem beattyPhi_lt_two_mul {n : Nat} (hn : 0 < n) : beattyPhi n < 2 * n := by
  refine Nat.lt_of_not_le fun h => ?_
  rw [le_beattyPhi_iff] at h
  have : (0 : Int) < (n : Int) * n := Int.mul_pos (by omega) (by omega)
  have e : goldenForm ((2 * n : Nat) : Int) n = n * n := by
    push_cast; unfold goldenForm; grind
  omega

theorem three_mul_le (n : Nat) : 3 * n ≤ 2 * beattyPhi n + 1 := by
  refine Nat.le_of_not_lt fun h => ?_
  have h2 := (beattyPhi_spec n).2
  generalize beattyPhi n = a at *
  have h3 : (0 : Int) ≤ (3 * n - 2 * (a + 1)) * (2 * (a + 1)) :=
    Int.mul_nonneg (by omega) (by omega)
  have h4 : (0 : Int) ≤ (3 * n - 2 * (a + 1)) * n := Int.mul_nonneg (by omega) (by omega)
  have h5 : (0 : Int) ≤ (n : Int) * n := Int.mul_nonneg (by omega) (by omega)
  have e : (3 * (n : Int) - 2 * (a + 1)) * (2 * (a + 1)) + (3 * n - 2 * (a + 1)) * n + n * n +
      4 * goldenForm (a + 1) n = 0 := by unfold goldenForm; grind
  omega

/-- Consecutive terms differ by one or two. -/
theorem beattyPhi_step (n : Nat) :
    beattyPhi (n + 1) = beattyPhi n + 1 ∨ beattyPhi (n + 1) = beattyPhi n + 2 := by
  have h1 := (beattyPhi_spec n).1
  have h2 := (beattyPhi_spec n).2
  have h3 := three_mul_le n
  have h4 : beattyPhi n ≤ 2 * n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [beattyPhi_zero]; omega
    · exact Nat.le_of_lt (beattyPhi_lt_two_mul hn)
  have l1 : beattyPhi n + 1 ≤ beattyPhi (n + 1) := by
    rw [le_beattyPhi_iff]
    have e : goldenForm ((beattyPhi n + 1 : Nat) : Int) ((n + 1 : Nat) : Int) =
        goldenForm (beattyPhi n) n + beattyPhi n - 3 * n - 1 := by
      push_cast; unfold goldenForm; grind
    omega
  have l2 : ¬ beattyPhi n + 3 ≤ beattyPhi (n + 1) := by
    rw [le_beattyPhi_iff]
    have e : goldenForm ((beattyPhi n + 3 : Nat) : Int) ((n + 1 : Nat) : Int) =
        goldenForm (beattyPhi n + 1) n + 3 * (beattyPhi n + 1) + 1 - 4 * n := by
      push_cast; unfold goldenForm; grind
    omega
  omega

theorem beattyPhi_strictMono {m n : Nat} (h : m < n) : beattyPhi m < beattyPhi n := by
  induction n with
  | zero => omega
  | succ n ih =>
    have := beattyPhi_step n
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl | h1
    · omega
    · have := ih h1; omega

theorem beattyPhi_lt_iff {m n : Nat} : beattyPhi m < beattyPhi n ↔ m < n := by
  refine ⟨fun h => Nat.lt_of_not_le fun hle => ?_, beattyPhi_strictMono⟩
  rcases Nat.eq_or_lt_of_le hle with rfl | h1
  · omega
  · have := beattyPhi_strictMono h1; omega

theorem beattyPhi_inj {m n : Nat} (h : beattyPhi m = beattyPhi n) : m = n := by
  rcases Nat.lt_trichotomy m n with h1 | h1 | h1
  · have := beattyPhi_strictMono h1; omega
  · exact h1
  · have := beattyPhi_strictMono h1; omega

/-- If the sequence jumps by two at `m`, then `m` is a term of the first sequence. -/
theorem beattyPhi_hit_of_jump {m : Nat} (h : beattyPhi (m + 1) = beattyPhi m + 2) :
    beattyPhi (beattyPhi m + 1 - m) = m := by
  have hm := self_le_beattyPhi m
  have h1 := (beattyPhi_spec m).2
  have h2 := (beattyPhi_spec (m + 1)).1
  rw [beattyPhi_eq_iff, IsPhiFloor, Int.ofNat_sub (by omega)]
  have d1 := goldenForm_dual (beattyPhi m + 1) m
  have d2 := goldenForm_dual (beattyPhi m + 2) (m + 1)
  rw [h] at h2
  push_cast at h2 ⊢
  rw [show (beattyPhi m : Int) + 2 - (m + 1) = beattyPhi m + 1 - m by omega] at d2
  have hne := goldenForm_ne_zero (m + 1) (by omega) (beattyPhi m + 2)
  push_cast at hne
  rw [show (beattyPhi m : Int) + 1 + 1 = beattyPhi m + 2 by omega] at h2 hne
  exact ⟨by omega, by omega⟩

/-- If the sequence moves by one at `m`, then `m` is a term of the second sequence. -/
theorem beattyPhi_hit_of_single {m : Nat} (h : beattyPhi (m + 1) = beattyPhi m + 1) :
    beattyPhi (2 * m - beattyPhi m) + (2 * m - beattyPhi m) = m := by
  have hm := self_le_beattyPhi m
  have hm2 : beattyPhi m ≤ 2 * m := by
    rcases Nat.eq_zero_or_pos m with rfl | hn
    · rw [beattyPhi_zero]; omega
    · exact Nat.le_of_lt (beattyPhi_lt_two_mul hn)
  have h1 := (beattyPhi_spec m).1
  have h2 := (beattyPhi_spec (m + 1)).2
  have key : beattyPhi (2 * m - beattyPhi m) = beattyPhi m - m := by
    rw [beattyPhi_eq_iff, IsPhiFloor, Int.ofNat_sub hm, Int.ofNat_sub hm2]
    have d1 := goldenForm_dual_sq (beattyPhi m) m
    have d2 := goldenForm_dual_sq (beattyPhi m + 2) (m + 1)
    rw [h] at h2
    push_cast at h2 ⊢
    rw [show (beattyPhi m : Int) + 2 - (m + 1) = beattyPhi m - m + 1 by omega,
      show 2 * ((m : Int) + 1) - (beattyPhi m + 2) = 2 * m - beattyPhi m by omega] at d2
    rw [show (beattyPhi m : Int) + 1 + 1 = beattyPhi m + 2 by omega] at h2
    exact ⟨by omega, by omega⟩
  omega

/-- **Beatty's theorem for the golden ratio, covering part.** -/
theorem beatty_cover (m : Nat) (hm : 0 < m) :
    (∃ i, 0 < i ∧ beattyPhi i = m) ∨ (∃ j, 0 < j ∧ beattyPhi j + j = m) := by
  have h1 := self_le_beattyPhi m
  have h2 := beattyPhi_lt_two_mul hm
  rcases beattyPhi_step m with h | h
  · exact .inr ⟨_, by omega, beattyPhi_hit_of_single h⟩
  · exact .inl ⟨_, by omega, beattyPhi_hit_of_jump h⟩

/-- **Beatty's theorem for the golden ratio, disjointness part.** -/
theorem beatty_disjoint {i j : Nat} (hi : 0 < i) : beattyPhi i ≠ beattyPhi j + j := by
  intro he
  have hi1 := beattyPhi_strict hi
  have hj := beattyPhi_spec j
  have hjle := self_le_beattyPhi j
  generalize hm : beattyPhi i = m at *
  have hbj : beattyPhi j = m - j := by omega
  rw [hbj, IsPhiFloor, Int.ofNat_sub (by omega)] at hj
  -- lower bound at `m + 1` from the first sequence
  have a1 : beattyPhi m < i + m := by
    refine Nat.lt_of_not_le fun h => ?_
    rw [le_beattyPhi_iff] at h
    have d := goldenForm_dual ((i : Int) + m) m
    rw [show (i : Int) + m - m = i by omega] at d
    push_cast at h; omega
  have a2 : i + m + 1 ≤ beattyPhi (m + 1) := by
    rw [le_beattyPhi_iff]
    have d := goldenForm_dual ((i : Int) + m + 1) (m + 1)
    rw [show (i : Int) + m + 1 - (m + 1) = i by omega] at d
    push_cast; omega
  -- upper bound at `m + 1` from the second sequence
  have b1 : 2 * m - j ≤ beattyPhi m := by
    rw [le_beattyPhi_iff, Int.ofNat_sub (by omega)]
    have d := goldenForm_dual_sq (2 * (m : Int) - j) m
    rw [show 2 * (m : Int) - j - m = m - j by omega,
      show 2 * (m : Int) - (2 * m - j) = j by omega] at d
    push_cast; omega
  have b2 : ¬ 2 * m + 2 - j ≤ beattyPhi (m + 1) := by
    rw [le_beattyPhi_iff, Int.ofNat_sub (by omega)]
    have d := goldenForm_dual_sq (2 * (m : Int) + 2 - j) (m + 1)
    rw [show 2 * (m : Int) + 2 - j - (m + 1) = m - j + 1 by omega,
      show 2 * ((m : Int) + 1) - (2 * m + 2 - j) = j by omega] at d
    push_cast
    rw [show 2 * (m : Int) + 1 + 1 - j = 2 * m + 2 - j by omega]
    omega
  omega

/-- **Beatty's theorem**: every positive integer lies in exactly one of the two sequences, at
exactly one index. -/
theorem beatty_partition (m : Nat) (hm : 0 < m) :
    ((∃ i, 0 < i ∧ beattyPhi i = m ∧ ∀ i', beattyPhi i' = m → i' = i) ∧
      ¬ ∃ j, 0 < j ∧ beattyPhi j + j = m) ∨
    ((∃ j, 0 < j ∧ beattyPhi j + j = m ∧ ∀ j', beattyPhi j' + j' = m → j' = j) ∧
      ¬ ∃ i, 0 < i ∧ beattyPhi i = m) := by
  rcases beatty_cover m hm with ⟨i, hi, he⟩ | ⟨j, hj, he⟩
  · left
    exact ⟨⟨i, hi, he, fun i' h' => beattyPhi_inj (h'.trans he.symm)⟩,
      fun ⟨j, _, hj⟩ => beatty_disjoint hi (he.trans hj.symm)⟩
  · right
    refine ⟨⟨j, hj, he, fun j' h' => ?_⟩, fun ⟨i, hi, h⟩ => beatty_disjoint hi (h.trans he.symm)⟩
    rcases Nat.lt_trichotomy j j' with h1 | h1 | h1
    · have := beattyPhi_strictMono h1; omega
    · exact h1.symm
    · have := beattyPhi_strictMono h1; omega

/-! ## The greedy Wythoff sequences -/

/-- All values `a_k` and `b_k` with `k < n`. -/
def wythoffUsed : Nat → List Nat
  | 0 => []
  | n + 1 => mex (wythoffUsed n) :: (mex (wythoffUsed n) + n) :: wythoffUsed n

/-- `a_n` is the least number not used before. -/
def wythoffA (n : Nat) : Nat := mex (wythoffUsed n)
/-- `b_n = a_n + n`. -/
def wythoffB (n : Nat) : Nat := wythoffA n + n

theorem mem_wythoffUsed {n z : Nat} :
    z ∈ wythoffUsed n ↔ ∃ k, k < n ∧ (z = wythoffA k ∨ z = wythoffB k) := by
  induction n with
  | zero => exact ⟨fun h => (by cases h), fun ⟨k, h, _⟩ => absurd h (Nat.not_lt_zero k)⟩
  | succ n ih =>
    rw [wythoffUsed, List.mem_cons, List.mem_cons, ih]
    constructor
    · rintro (h | h | ⟨k, hk, h⟩)
      · exact ⟨n, by omega, .inl h⟩
      · exact ⟨n, by omega, .inr h⟩
      · exact ⟨k, by omega, h⟩
    · rintro ⟨k, hk, h⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | hk
      · rcases h with h | h
        · exact .inl h
        · exact .inr (.inl h)
      · exact .inr (.inr ⟨k, hk, h⟩)

/-- **The greedy sequence is the golden-ratio Beatty sequence**, for every `n`. -/
theorem wythoffA_eq_beattyPhi (n : Nat) : wythoffA n = beattyPhi n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    refine mex_unique ?_ fun m hm => ?_
    · rw [mem_wythoffUsed]
      rintro ⟨k, hk, h | h⟩
      · rw [ih k hk] at h
        have := beattyPhi_strictMono hk; omega
      · rw [wythoffB, ih k hk] at h
        exact beatty_disjoint (by omega) h
    · rw [mem_wythoffUsed]
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · have h0 : 0 < n := by
          refine Nat.pos_of_ne_zero fun h => ?_
          rw [h, beattyPhi_zero] at hm; omega
        exact ⟨0, h0, .inl rfl⟩
      · rcases beatty_cover m hpos with ⟨i, _, he⟩ | ⟨j, hj, he⟩
        · have hin : i < n := beattyPhi_lt_iff.mp (by omega)
          exact ⟨i, hin, .inl (by rw [ih i hin, he])⟩
        · have hjn : j < n := beattyPhi_lt_iff.mp (by omega)
          exact ⟨j, hjn, .inr (by rw [wythoffB, ih j hjn, he])⟩

theorem wythoffB_eq (n : Nat) : wythoffB n = beattyPhi n + n := by
  rw [wythoffB, wythoffA_eq_beattyPhi]

theorem wythoffA_strictMono {m n : Nat} (h : m < n) : wythoffA m < wythoffA n := by
  rw [wythoffA_eq_beattyPhi, wythoffA_eq_beattyPhi]; exact beattyPhi_strictMono h

theorem wythoffB_strictMono {m n : Nat} (h : m < n) : wythoffB m < wythoffB n := by
  have := wythoffA_strictMono h
  rw [wythoffB, wythoffB]; omega

/-- **No overlap** between the two sequences except at `(0, 0)`. -/
theorem wythoff_disjoint {i j : Nat} (h : wythoffA i = wythoffB j) : i = 0 ∧ j = 0 := by
  rw [wythoffA_eq_beattyPhi, wythoffB_eq] at h
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [beattyPhi_zero] at h; omega
  · exact absurd h (beatty_disjoint hi)

/-- **The two sequences cover the natural numbers.** -/
theorem wythoff_cover (m : Nat) : ∃ n, m = wythoffA n ∨ m = wythoffB n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨0, .inl rfl⟩
  · rcases beatty_cover m hm with ⟨i, _, he⟩ | ⟨j, _, he⟩
    · exact ⟨i, .inl (by rw [wythoffA_eq_beattyPhi, he])⟩
    · exact ⟨j, .inr (by rw [wythoffB_eq, he])⟩

/-! ## Wythoff's game -/

/-- Two heaps. A move lowers one heap, or lowers both by the same positive amount. -/
def wythoff (x y : Nat) : IGame :=
  IGame.mk (((List.range x).attach.map fun k => wythoff k.1 y) ++
    ((List.range y).attach.map fun k => wythoff x k.1) ++
    ((List.range (min x y)).attach.map fun k => wythoff (x - (k.1 + 1)) (y - (k.1 + 1))))
termination_by x + y
decreasing_by
  · have := List.mem_range.mp k.2; omega
  · have := List.mem_range.mp k.2; omega
  · have := List.mem_range.mp k.2; omega

/-- A legal move of Wythoff's game. -/
def WythoffMove (x y x' y' : Nat) : Prop :=
  (x' < x ∧ y' = y) ∨ (x' = x ∧ y' < y) ∨ (∃ d, 0 < d ∧ x' + d = x ∧ y' + d = y)

theorem mem_opts_wythoff {x y : Nat} {g : IGame} :
    g ∈ (wythoff x y).opts ↔ ∃ x' y', WythoffMove x y x' y' ∧ g = wythoff x' y' := by
  rw [wythoff, opts_mk, List.mem_append, List.mem_append, List.mem_map, List.mem_map, List.mem_map]
  constructor
  · rintro ((⟨k, _, rfl⟩ | ⟨k, _, rfl⟩) | ⟨k, _, rfl⟩)
    · exact ⟨k.1, y, .inl ⟨List.mem_range.mp k.2, rfl⟩, rfl⟩
    · exact ⟨x, k.1, .inr (.inl ⟨rfl, List.mem_range.mp k.2⟩), rfl⟩
    · have := List.mem_range.mp k.2
      exact ⟨_, _, .inr (.inr ⟨k.1 + 1, by omega, by omega, by omega⟩), rfl⟩
  · rintro ⟨x', y', ⟨h, rfl⟩ | ⟨rfl, h⟩ | ⟨d, h0, h1, h2⟩, rfl⟩
    · exact .inl (.inl ⟨⟨x', List.mem_range.mpr h⟩, List.mem_attach _ _, rfl⟩)
    · exact .inl (.inr ⟨⟨y', List.mem_range.mpr h⟩, List.mem_attach _ _, rfl⟩)
    · refine .inr ⟨⟨d - 1, List.mem_range.mpr (by omega)⟩, List.mem_attach _ _, ?_⟩
      simp only
      rw [show x - (d - 1 + 1) = x' by omega, show y - (d - 1 + 1) = y' by omega]

/-- The pairs `(a_n, b_n)` and `(b_n, a_n)`. -/
def Cold (x y : Nat) : Prop :=
  ∃ n, (x = wythoffA n ∧ y = wythoffB n) ∨ (x = wythoffB n ∧ y = wythoffA n)

theorem cold_iff {x y : Nat} : Cold x y ↔
    (x ≤ y ∧ x = beattyPhi (y - x)) ∨ (y ≤ x ∧ y = beattyPhi (x - y)) := by
  constructor
  · rintro ⟨n, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> rw [wythoffA_eq_beattyPhi] at * <;> rw [wythoffB_eq] at *
    · left; subst h1 h2
      exact ⟨by omega, by rw [Nat.add_sub_cancel_left]⟩
    · right; subst h1 h2
      exact ⟨by omega, by rw [Nat.add_sub_cancel_left]⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · refine ⟨y - x, .inl ⟨?_, ?_⟩⟩
      · rw [wythoffA_eq_beattyPhi]; exact h2
      · rw [wythoffB_eq]; omega
    · refine ⟨x - y, .inr ⟨?_, ?_⟩⟩
      · rw [wythoffB_eq]; omega
      · rw [wythoffA_eq_beattyPhi]; exact h2

theorem cold_symm {x y : Nat} (h : Cold x y) : Cold y x := by
  obtain ⟨n, h | h⟩ := h
  · exact ⟨n, .inr ⟨h.2, h.1⟩⟩
  · exact ⟨n, .inl ⟨h.2, h.1⟩⟩

theorem wythoffMove_symm {x y x' y' : Nat} (h : WythoffMove x y x' y') : WythoffMove y x y' x' := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨d, h0, h1, h2⟩
  · exact .inr (.inl ⟨h2, h1⟩)
  · exact .inl ⟨h2, h1⟩
  · exact .inr (.inr ⟨d, h0, h2, h1⟩)

/-- A cold pair is determined by either coordinate, and by the difference. -/
theorem cold_no_move {x y x' y' : Nat} (hc : Cold x y) (hm : WythoffMove x y x' y') :
    ¬ Cold x' y' := by
  have main : ∀ {x y x' y' n : Nat}, x = beattyPhi n → y = beattyPhi n + n →
      WythoffMove x y x' y' → ¬ Cold x' y' := by
    intro x y x' y' n hx hy hm hc'
    obtain ⟨k, hk⟩ := hc'
    rw [wythoffA_eq_beattyPhi, wythoffB_eq] at hk
    have hself := self_le_beattyPhi n
    have hinj : beattyPhi k = beattyPhi n → k = n := beattyPhi_inj
    have hlt : k < n → beattyPhi k < beattyPhi n := beattyPhi_strictMono
    have hgt : n < k → beattyPhi n < beattyPhi k := beattyPhi_strictMono
    have d1 : 0 < n → beattyPhi n ≠ beattyPhi k + k := beatty_disjoint
    have d2 : 0 < k → beattyPhi k ≠ beattyPhi n + n := beatty_disjoint
    have z1 : n = 0 → beattyPhi n = 0 := fun h => by rw [h, beattyPhi_zero]
    have z2 : k = 0 → beattyPhi k = 0 := fun h => by rw [h, beattyPhi_zero]
    rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨d, h0, h1, h2⟩ <;>
      rcases Nat.lt_trichotomy k n with h | h | h <;> (try subst h) <;> omega
  obtain ⟨n, h | h⟩ := hc <;> rw [wythoffA_eq_beattyPhi, wythoffB_eq] at h
  · exact main h.1 h.2 hm
  · exact fun hc' => main h.2 h.1 (wythoffMove_symm hm) (cold_symm hc')

/-- An explicit winning reply for a pair `x ≤ y` that is not cold. -/
def wythoffReply (x y : Nat) : Nat × Nat :=
  if beattyPhi (y - x) < x then (beattyPhi (y - x), beattyPhi (y - x) + (y - x))
  else if beattyPhi (x + 1) = beattyPhi x + 2 then (x, x + (beattyPhi x + 1 - x))
  else (x, beattyPhi (2 * x - beattyPhi x))

/-- **The reply is legal and cold.** -/
theorem wythoffReply_spec {x y : Nat} (hxy : x ≤ y) (hc : ¬ Cold x y) :
    WythoffMove x y (wythoffReply x y).1 (wythoffReply x y).2 ∧
      Cold (wythoffReply x y).1 (wythoffReply x y).2 := by
  have hne : x ≠ beattyPhi (y - x) := fun h => hc (cold_iff.mpr (.inl ⟨hxy, h⟩))
  have coldn : ∀ n, Cold (beattyPhi n) (beattyPhi n + n) := fun n =>
    ⟨n, .inl ⟨(wythoffA_eq_beattyPhi n).symm, (wythoffB_eq n).symm⟩⟩
  rw [wythoffReply]
  split
  · rename_i h
    exact ⟨.inr (.inr ⟨x - beattyPhi (y - x), by omega, by omega, by omega⟩), coldn _⟩
  · rename_i h
    have hself := self_le_beattyPhi x
    split
    · rename_i hj
      have hit := beattyPhi_hit_of_jump hj
      have hlt : beattyPhi x + 1 - x < y - x := by
        rw [← beattyPhi_lt_iff, hit]; omega
      refine ⟨.inr (.inl ⟨rfl, by simp only; omega⟩), ?_⟩
      have := coldn (beattyPhi x + 1 - x)
      rw [hit] at this
      exact this
    · rename_i hj
      have hs : beattyPhi (x + 1) = beattyPhi x + 1 := by
        rcases beattyPhi_step x with h | h
        · exact h
        · exact absurd h hj
      have hit := beattyPhi_hit_of_single hs
      refine ⟨.inr (.inl ⟨rfl, ?_⟩), ?_⟩
      · simp only
        rcases Nat.eq_zero_or_pos (2 * x - beattyPhi x) with h0 | h0
        · rw [h0, beattyPhi_zero] at hit ⊢
          refine Nat.pos_of_ne_zero fun hy => hne ?_
          rw [hy, ← hit, Nat.sub_zero, beattyPhi_zero]
        · omega
      · have := cold_symm (coldn (2 * x - beattyPhi x))
        rw [hit] at this
        exact this

/-- **Wythoff's theorem.** The mover loses exactly at the pairs `(a_n, b_n)` and `(b_n, a_n)`. -/
theorem wythoff_theorem (x y : Nat) : PPos (wythoff x y) ↔ Cold x y := by
  rw [pPos_iff]
  constructor
  · intro h
    refine Classical.byContradiction fun hc => ?_
    rcases Nat.le_total x y with hxy | hxy
    · obtain ⟨hm, hcold⟩ := wythoffReply_spec hxy hc
      have hlt : (wythoffReply x y).1 + (wythoffReply x y).2 < x + y := by
        rcases hm with h | h | ⟨d, h⟩ <;> omega
      exact h _ (mem_opts_wythoff.mpr ⟨_, _, hm, rfl⟩) ((wythoff_theorem _ _).mpr hcold)
    · obtain ⟨hm, hcold⟩ := wythoffReply_spec hxy fun h => hc (cold_symm h)
      have hlt : (wythoffReply y x).2 + (wythoffReply y x).1 < x + y := by
        rcases hm with h | h | ⟨d, h⟩ <;> omega
      exact h _ (mem_opts_wythoff.mpr ⟨_, _, wythoffMove_symm hm, rfl⟩)
        ((wythoff_theorem _ _).mpr (cold_symm hcold))
  · intro hc g hg hp
    obtain ⟨x', y', hm, rfl⟩ := mem_opts_wythoff.mp hg
    have hlt : x' + y' < x + y := by rcases hm with h | h | ⟨d, h⟩ <;> omega
    exact cold_no_move hc hm ((wythoff_theorem x' y').mp hp)
termination_by x + y

/-- Wythoff's theorem with the golden ratio in place of the greedy sequence. -/
theorem wythoff_golden (x y : Nat) (h : x ≤ y) :
    PPos (wythoff x y) ↔ x = beattyPhi (y - x) := by
  rw [wythoff_theorem, cold_iff]
  constructor
  · rintro (h1 | ⟨h1, h2⟩)
    · exact h1.2
    · obtain rfl : x = y := by omega
      exact h2
  · intro h1; exact .inl ⟨h, h1⟩

end CombinatorialGames
