import Ising.PaperII.Automata.DigitSeries.Definitions

/-!
# Stage ExAA: balanced residues `bal_m(r) = r - m ⌊r/m + 1/2⌋`

The balanced-residue operation of (ons:residues), `cubic_ising_onsager.tex` (tex 577-585,
inventory entry J37, generic part):

`bal_m(r) = r - m ⌊r/m + 1/2⌋`.

"This is the same balanced-residue operation used in theorem `bulk:recovery`; the formula extends
it to any integer representative of a residue class modulo a positive integer `m`."

* `exAA_bal m r`: the paper's formula, for integers `m`, `r` (the floor is taken in `ℚ`);
* `exAA_bal_modEq`: `bal_m(r) ≡ r` modulo `m`;
* `exAA_bal_range`: `-m ≤ 2 bal_m(r) < m` for `m > 0`;
* `exAA_bal_unique`: the balanced representative is the unique `c ≡ r` with `-m ≤ 2c < m`;
* `exAA_bal_congr`: `bal_m` depends only on the residue class ("any integer representative");
* `exAA_bal_eq_cubAQ_bal`: on the representatives `0 ≤ r < 2^p` it is the library operation
  `cubAQ_bal p` of Theorem `bulk:recovery`;
* `exAA_bal_two_pow_eq`, `exAA_bal_zmod_val`: exact recovery of an integer `c` with
  `2|c| < 2^p` from any representative of its class modulo `2^p`, in the form used by
  (ons:recovery).
-/

set_option autoImplicit false

namespace Ising3D

/-- The balanced residue `bal_m(r) = r - m ⌊r/m + 1/2⌋` of (ons:residues), tex 580, for any
integer representative `r` (the paper uses a positive modulus `m`). -/
def exAA_bal (m r : ℤ) : ℤ := r - m * ⌊(r : ℚ) / m + 1 / 2⌋

/-- `bal_m(r) ≡ r` modulo `m`. -/
theorem exAA_bal_modEq (m r : ℤ) : exAA_bal m r ≡ r [ZMOD m] := by
  unfold exAA_bal
  rw [Int.modEq_iff_dvd]
  exact ⟨⌊(r : ℚ) / m + 1 / 2⌋, by ring⟩

/-- For `m > 0`, `r ≡ c` modulo `m` and `-m ≤ 2c < m` imply `bal_m(r) = c`: the balanced residue
is the unique representative of the class of `r` in `[-m/2, m/2)`. -/
theorem exAA_bal_unique (m r c : ℤ) (hm : 0 < m) (h : r ≡ c [ZMOD m]) (h1 : -m ≤ 2 * c)
    (h2 : 2 * c < m) : exAA_bal m r = c := by
  obtain ⟨k, hk⟩ := (Int.modEq_iff_dvd.1 h.symm)
  have hmq : (0 : ℚ) < m := by exact_mod_cast hm
  have hr : (r : ℚ) = c + m * k := by
    have : r = c + m * k := by linarith
    exact_mod_cast this
  have h1q : -(m : ℚ) ≤ 2 * c := by exact_mod_cast h1
  have h2q : 2 * (c : ℚ) < m := by exact_mod_cast h2
  have hfl : ⌊(r : ℚ) / m + 1 / 2⌋ = k := by
    rw [Int.floor_eq_iff, hr]
    have e : ((c : ℚ) + m * k) / m + 1 / 2 = k + (2 * c + m) / (2 * m) := by
      field_simp
      ring
    rw [e]
    constructor
    · have : 0 ≤ (2 * (c : ℚ) + m) / (2 * m) := div_nonneg (by linarith) (by linarith)
      linarith
    · have : (2 * (c : ℚ) + m) / (2 * m) < 1 := by
        rw [div_lt_one (by linarith)]
        linarith
      linarith
  unfold exAA_bal
  rw [hfl]
  linarith

/-- For `m > 0`: `-m ≤ 2 bal_m(r) < m`, that is `bal_m(r) ∈ [-m/2, m/2)`. -/
theorem exAA_bal_range (m r : ℤ) (hm : 0 < m) :
    -m ≤ 2 * exAA_bal m r ∧ 2 * exAA_bal m r < m := by
  have hmq : (0 : ℚ) < m := by exact_mod_cast hm
  have hle := Int.floor_le ((r : ℚ) / m + 1 / 2)
  have hlt := Int.lt_floor_add_one ((r : ℚ) / m + 1 / 2)
  set q : ℤ := ⌊(r : ℚ) / m + 1 / 2⌋ with hq
  have e : (r : ℚ) / m * m = r := by field_simp
  have hle2 : (q : ℚ) * m ≤ r + m / 2 := by
    have := mul_le_mul_of_nonneg_right hle hmq.le
    rw [add_mul, e] at this
    linarith
  have hlt2 : (r : ℚ) + m / 2 < (q + 1) * m := by
    have := mul_lt_mul_of_pos_right hlt hmq
    rw [add_mul, e] at this
    linarith
  have hb : (exAA_bal m r : ℚ) = r - m * q := by
    unfold exAA_bal
    push_cast
    rw [← hq]
  constructor
  · have : -(m : ℚ) ≤ 2 * (exAA_bal m r : ℚ) := by rw [hb]; linarith
    exact_mod_cast this
  · have : 2 * (exAA_bal m r : ℚ) < m := by rw [hb]; linarith
    exact_mod_cast this

/-- For `m > 0` the balanced residue depends only on the class of the representative modulo `m`
("any integer representative of a residue class", tex 582). -/
theorem exAA_bal_congr (m r s : ℤ) (hm : 0 < m) (h : r ≡ s [ZMOD m]) :
    exAA_bal m r = exAA_bal m s :=
  exAA_bal_unique m r (exAA_bal m s) hm (h.trans (exAA_bal_modEq m s).symm)
    (exAA_bal_range m s hm).1 (exAA_bal_range m s hm).2

/-- **Agreement with Theorem `bulk:recovery`** (tex 582): on the standard representatives
`0 ≤ r < 2^p` of the residues modulo `2^p`, `bal_{2^p}` is the library operation `cubAQ_bal p`
(`r` if `r < 2^{p-1}`, else `r - 2^p`). The hypothesis `1 ≤ p` is the range used in the paper. -/
theorem exAA_bal_eq_cubAQ_bal (p : ℕ) (hp : 1 ≤ p) (r : ℤ) (h0 : 0 ≤ r) (h1 : r < 2 ^ p) :
    exAA_bal (2 ^ p) r = cubAQ_bal p r := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have hpow : (2 : ℤ) ^ (q + 1) = 2 * 2 ^ q := by ring
  have hq : (0 : ℤ) < 2 ^ q := by positivity
  unfold cubAQ_bal
  rw [Nat.add_sub_cancel]
  split_ifs with hr
  · exact exAA_bal_unique _ r r (by positivity) (Int.ModEq.refl _) (by linarith)
      (by rw [hpow]; linarith)
  · have hmod : r ≡ r - 2 ^ (q + 1) [ZMOD 2 ^ (q + 1)] := by
      rw [Int.modEq_iff_dvd]
      exact ⟨-1, by ring⟩
    exact exAA_bal_unique _ r _ (by positivity) hmod (by rw [hpow]; linarith) (by linarith)

/-- **Exact recovery from a residue modulo `2^p`** (the mechanism of (ons:recovery), tex 583-585):
if `r` and `c` have the same class in `ZMod (2^p)` and `2|c| < 2^p`, then `bal_{2^p}(r) = c`. -/
theorem exAA_bal_two_pow_eq (p : ℕ) (r c : ℤ)
    (h : (r : ZMod (2 ^ p)) = (c : ZMod (2 ^ p))) (hc : 2 * |c| < 2 ^ p) :
    exAA_bal (2 ^ p) r = c := by
  have hmod : r ≡ c [ZMOD 2 ^ p] := by
    have := (ZMod.intCast_eq_intCast_iff r c (2 ^ p)).1 h
    simpa using this
  exact exAA_bal_unique _ r c (by positivity) hmod (by linarith [neg_abs_le c])
    (by linarith [le_abs_self c])

/-- Exact recovery from the standard representative `x.val` of a residue `x : ZMod (2^p)`: if
`x` is the class of an integer `c` with `2|c| < 2^p`, then `bal_{2^p}(x.val) = c`. -/
theorem exAA_bal_zmod_val (p : ℕ) (x : ZMod (2 ^ p)) (c : ℤ) (h : (c : ZMod (2 ^ p)) = x)
    (hc : 2 * |c| < 2 ^ p) : exAA_bal (2 ^ p) ((x.val : ℕ) : ℤ) = c := by
  apply exAA_bal_two_pow_eq p _ c _ hc
  have : NeZero (2 ^ p) := ⟨by positivity⟩
  rw [h]
  simp

end Ising3D
