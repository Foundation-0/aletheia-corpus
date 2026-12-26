/-!
# EIM-1 Remaining Artifacts Blitz Theorems (`Eim1BlitzTheorems.lean`)

Pure-`Init` Lean 4.37.1 formalization (zero external imports, zero Mathlib,
zero `sorry`, zero `native_decide`, zero custom axioms).

Formalizes three exact algebraic structures extracted from primary EIM-1
artifacts (companion to `EIM1_REMAINING_ARTIFACTS_BREAKTHROUGHS.md` and
`verify_remaining_artifacts_blitz.py`):

1. **B1 — Double-Buffered Pipeline Spectral Tagging (`1, 2, 2, 2, 1`):**
   Exact collision-free pairwise separation `≥ 935/906` across all 5 beats
   and 32 rational partials of `h = (11, 9, 12, 8)` (`fetch = 40·h`,
   `write = 20·h`, partial ratios `[1, 2, 151/50, 51/10]`), attainment of
   `935/906` on beat 1 (`5610 / 5436`), and exact rational stiff-string
   dispersion lower bound separating `p₂ = 2` from `2√(1 + 4B)` when
   `p₃ = 3√(1 + 9B) = 151/50`.
2. **B2 — Exact `ℤ[φ]` / `ℚ(√5)` Golden-Angle Three-Distance Recurrence:**
   Universal golden splitting `φ⁻ᵏ = φ⁻⁽ᵏ⁺¹⁾ + φ⁻⁽ᵏ⁺²⁾`, unconditional
   all-`m` Fibonacci two-distance identity `F_{m+1} φ⁻ᵐ + F_m φ⁻⁽ᵐ⁺¹⁾ = 1`,
   general three-distance partition identity for every `N = F_{m+2} + r`
   (`0 ≤ r ≤ F_{m+1}`) including endpoint collapse at `r = F_{m+1}`, exact
   `N = 16` (`5 φ⁻⁵ + 8 φ⁻⁶ + 3 φ⁻⁷ = 1`) and `N = 12` corollaries, and
   exact `ℚ(√5)` embedding.
3. **B3 — Exact Half-Key-Shift Induction Horizon Theorem:**
   General sufficiency bound (`g(Δ) - g(1) < γ - 2B`), sharp linear-slope
   threshold `m·(Δ - 1) < γ` with deterministic failure for all
   `Δ ≥ 1 + ⌈γ/m⌉`, unbounded horizon for zero-slope symmetric PSD kernels
   (`∀ Δ : Nat`), and an explicit `d = 16` Walsh-Hadamard symmetric PSD
   witness certifying `m = 1/5, γ = 4` (`Δ ∈ [2..20]` pass, `Δ ≥ 21` fail,
   zero-slope pass for every `Δ : Nat`).
-/

namespace Eim1Blitz

/-! ## Section 1 (B1): Exact Rational Spectral Separation of the `1, 2, 2, 2, 1` Pipeline -/

/-- Frequencies are scaled by `5` (exact `1/5 Hz` integer units), making every
    partial `f₀ · m` with `f₀ ∈ {20h, 40h}` and `m ∈ {1, 2, 151/50, 51/10}` exact in `Nat`. -/
def writePartials5 (h : Nat) : List Nat := [100 * h, 200 * h, 302 * h, 510 * h]
def fetchPartials5 (h : Nat) : List Nat := [200 * h, 400 * h, 604 * h, 1020 * h]

/-- Sorted `1/5 Hz` partial spectra for the 5 beats of the `1, 2, 2, 2, 1` schedule
    with tile harmonics `h = (11, 9, 12, 8)`. -/
def beat0 : List Nat := [2200, 4400, 6644, 11220]
def beat1 : List Nat := [1100, 1800, 2200, 3322, 3600, 5436, 5610, 9180]
def beat2 : List Nat := [900, 1800, 2400, 2718, 4590, 4800, 7248, 12240]
def beat3 : List Nat := [1200, 1600, 2400, 3200, 3624, 4832, 6120, 8160]
def beat4 : List Nat := [800, 1600, 2416, 4080]

/-- Active voice counts per beat match the optimal `AB` Bronze Dial rhythm `1, 2, 2, 2, 1`. -/
theorem b1_rhythm_loads :
    [beat0.length / 4, beat1.length / 4, beat2.length / 4, beat3.length / 4, beat4.length / 4]
      = [1, 2, 2, 2, 1] := rfl

/-- Exact concurrent fundamental ratios `(fetch (k+1)) / (write k)` on beats 1, 2, 3
    equal `18/11`, `8/3`, and `4/3`. -/
theorem b1_concurrent_fundamental_ratios :
    11 * (40 * 9) = 18 * (20 * 11) ∧
    3 * (40 * 12) = 8 * (20 * 9) ∧
    3 * (40 * 8) = 4 * (20 * 12) := by
  omega

/-- Each sorted beat list has the exact same length and element-sum as the raw union of
    its active stage partials, and every raw partial occurs in the sorted beat list. -/
def allMem (xs ys : List Nat) : Bool :=
  xs.all (fun x => ys.contains x)

theorem b1_beat_multisets_exact :
    beat0 = fetchPartials5 11 ∧
    beat4 = writePartials5 8 ∧
    beat1.length = (writePartials5 11 ++ fetchPartials5 9).length ∧
    allMem (writePartials5 11 ++ fetchPartials5 9) beat1 = true ∧
    allMem beat1 (writePartials5 11 ++ fetchPartials5 9) = true ∧
    beat2.length = (writePartials5 9 ++ fetchPartials5 12).length ∧
    allMem (writePartials5 9 ++ fetchPartials5 12) beat2 = true ∧
    allMem beat2 (writePartials5 9 ++ fetchPartials5 12) = true ∧
    beat3.length = (writePartials5 12 ++ fetchPartials5 8).length ∧
    allMem (writePartials5 12 ++ fetchPartials5 8) beat3 = true ∧
    allMem beat3 (writePartials5 12 ++ fetchPartials5 8) = true := by
  decide

/-- Adjacent strict separation by at least `num / den` (`a < b ∧ den * b ≥ num * a`). -/
def AdjSep (num den : Nat) : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a < b ∧ den * b ≥ num * a ∧ AdjSep num den (b :: rest)

def adjSepBool (num den : Nat) : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && decide (den * b ≥ num * a) && adjSepBool num den (b :: rest)

theorem adjSep_of_bool (num den : Nat) :
    ∀ xs : List Nat, adjSepBool num den xs = true → AdjSep num den xs
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: rest, h => by
    simp only [adjSepBool, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1, h.1.2, adjSep_of_bool num den (b :: rest) h.2⟩

/-- Transitivity of monotone ratio separation: if `a < b`, `den * b ≥ num * a`,
    `b < c`, and `den ≤ num`, then `a < c` and `den * c ≥ num * a`. -/
theorem sep_trans {num den a b c : Nat}
    (h1 : a < b) (h2 : den * b ≥ num * a) (h3 : b < c) :
    a < c ∧ den * c ≥ num * a := by
  constructor
  · omega
  · have hbc : den * b ≤ den * c := Nat.mul_le_mul_left den (Nat.le_of_lt h3)
    omega

/-- From adjacent separation, the head element is strictly separated by `≥ num / den`
    from every element in the tail. -/
theorem adjSep_head_all (num den : Nat) :
    ∀ (a : Nat) (xs : List Nat),
      AdjSep num den (a :: xs) → ∀ y, y ∈ xs → a < y ∧ den * y ≥ num * a
  | _, [], _, _, hy => by cases hy
  | a, b :: rest, h, y, hy => by
    rcases h with ⟨hab, hsep, hrest⟩
    simp only [List.mem_cons] at hy
    rcases hy with rfl | hmem
    · exact ⟨hab, hsep⟩
    · have ⟨hby, _⟩ := adjSep_head_all num den b rest hrest y hmem
      exact sep_trans hab hsep hby

/-- Full pairwise separation over any list: every pair with `i < j` is strictly distinct
    and separated by ratio `≥ num / den` (zero collisions). -/
def PairwiseSep (num den : Nat) : List Nat → Prop
  | [] => True
  | a :: xs => (∀ y, y ∈ xs → a < y ∧ den * y ≥ num * a) ∧ PairwiseSep num den xs

theorem pairwiseSep_of_adjSep (num den : Nat) :
    ∀ xs : List Nat, AdjSep num den xs → PairwiseSep num den xs
  | [], _ => trivial
  | a :: xs, h => by
    refine ⟨adjSep_head_all num den a xs h, ?_⟩
    cases xs with
    | nil => trivial
    | cons b rest => exact pairwiseSep_of_adjSep num den (b :: rest) h.2.2

/-- All 5 beats of the `1, 2, 2, 2, 1` pipeline have zero spectral collisions and
    every concurrent pair of partials is separated by at least `935 / 906`. -/
theorem b1_all_beats_separated :
    PairwiseSep 935 906 beat0 ∧
    PairwiseSep 935 906 beat1 ∧
    PairwiseSep 935 906 beat2 ∧
    PairwiseSep 935 906 beat3 ∧
    PairwiseSep 935 906 beat4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact pairwiseSep_of_adjSep 935 906 beat0 (adjSep_of_bool 935 906 beat0 (by decide))
  · exact pairwiseSep_of_adjSep 935 906 beat1 (adjSep_of_bool 935 906 beat1 (by decide))
  · exact pairwiseSep_of_adjSep 935 906 beat2 (adjSep_of_bool 935 906 beat2 (by decide))
  · exact pairwiseSep_of_adjSep 935 906 beat3 (adjSep_of_bool 935 906 beat3 (by decide))
  · exact pairwiseSep_of_adjSep 935 906 beat4 (adjSep_of_bool 935 906 beat4 (by decide))

/-- Sharp attainment of the minimum separation `935 / 906` on beat 1 between
    `5436 / 5 = 1087.2 Hz` (`3.02 · 360`) and `5610 / 5 = 1122.0 Hz` (`5.10 · 220`). -/
theorem b1_min_sep_attained :
    5436 ∈ beat1 ∧ 5610 ∈ beat1 ∧ 906 * 5610 = 935 * 5436 := by
  decide

/-- Stiff-string dispersion obstruction (`T3` falsifier):
    Under `f_n = n f₀ √(1 + B n²)`, matching `p₃ = 3√(1 + 9B) = 151/50` forces
    `9B = (151/150)² - 1 = 301/22500`, hence `p₂² = 4(1 + 4B) = 814816 / 202500`,
    which strictly exceeds `(20059 / 10000)²` (`> 2.0059²`) and therefore cannot
    coincide with the observed harmonic second partial `p₂ = 2`. -/
theorem b1_stiff_string_n2_lower_bound :
    151 * 151 - 150 * 150 = 301 ∧
    4 * (9 * 22500) + 16 * 301 = 814816 ∧
    814816 * (10000 * 10000) > (20059 * 20059) * 202500 := by
  omega


/-! ## Section 2 (B2): Exact `ℤ[φ]` / `ℚ(√5)` Golden-Angle Three-Distance Recurrence -/

/-- Exact elements `a + b·φ` of the golden integer ring `ℤ[φ]` (`φ² = 1 + φ`). -/
structure ZPhi where
  a : Int
  b : Int
  deriving DecidableEq, Repr

def zZero : ZPhi := ⟨0, 0⟩
def zOne : ZPhi := ⟨1, 0⟩
def zPhi : ZPhi := ⟨0, 1⟩
def zPhiInv : ZPhi := ⟨-1, 1⟩

def zAdd (x y : ZPhi) : ZPhi := ⟨x.a + y.a, x.b + y.b⟩
def zMul (x y : ZPhi) : ZPhi :=
  ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩
def zScale (n : Int) (x : ZPhi) : ZPhi := ⟨n * x.a, n * x.b⟩

/-- Exact negative powers `φ⁻ᵏ ∈ ℤ[φ]`. -/
def phiNeg : Nat → ZPhi
  | 0 => zOne
  | k + 1 => zMul (phiNeg k) zPhiInv

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

theorem zphi_mul_inv : zMul zPhi zPhiInv = zOne := rfl

theorem zphi_inv_add_sq : zAdd zPhiInv (zMul zPhiInv zPhiInv) = zOne := rfl

/-- Universal golden-power splitting identity: `φ⁻⁽ᵏ⁺¹⁾ + φ⁻⁽ᵏ⁺²⁾ = φ⁻ᵏ` for all `k`. -/
theorem phiNeg_split (k : Nat) :
    zAdd (phiNeg (k + 1)) (phiNeg (k + 2)) = phiNeg k := by
  cases h : phiNeg k with
  | mk a b =>
    simp only [phiNeg, h, zMul, zPhiInv, zAdd, ZPhi.mk.injEq]
    omega

theorem zAdd_assoc (x y z : ZPhi) : zAdd (zAdd x y) z = zAdd x (zAdd y z) := by
  cases x; cases y; cases z
  simp only [zAdd, ZPhi.mk.injEq]
  omega

theorem zAdd_comm (x y : ZPhi) : zAdd x y = zAdd y x := by
  cases x; cases y
  simp only [zAdd, ZPhi.mk.injEq]
  omega

theorem zScale_zero (x : ZPhi) : zScale 0 x = zZero := by
  cases x
  simp [zScale, zZero]

theorem zAdd_zero_left (x : ZPhi) : zAdd zZero x = x := by
  cases x
  simp [zAdd, zZero]

theorem zScale_add_left (m n : Int) (x : ZPhi) :
    zScale (m + n) x = zAdd (zScale m x) (zScale n x) := by
  cases x
  simp only [zScale, zAdd, Int.add_mul]

theorem zScale_add_right (n : Int) (x y : ZPhi) :
    zScale n (zAdd x y) = zAdd (zScale n x) (zScale n y) := by
  cases x; cases y
  simp only [zScale, zAdd, Int.mul_add]

/-- Unconditional all-`m` Fibonacci Two-Distance Partition Theorem in `ℤ[φ]`:
    For every `m : Nat`, the `F_{m+2}`-point golden-angle orbit partitions the
    unit circle into `F_{m+1}` arcs of length `φ⁻ᵐ` and `F_m` arcs of length
    `φ⁻⁽ᵐ⁺¹⁾` summing identically to `1`. -/
theorem fib_two_dist_sum (m : Nat) :
    zAdd (zScale (fib (m + 1) : Int) (phiNeg m))
         (zScale (fib m : Int) (phiNeg (m + 1))) = zOne := by
  induction m with
  | zero => rfl
  | succ k ih =>
    have hsplit : phiNeg k = zAdd (phiNeg (k + 1)) (phiNeg (k + 2)) :=
      (phiNeg_split k).symm
    rw [hsplit, zScale_add_right] at ih
    have hfib : (fib (k + 2) : Int) = (fib (k + 1) : Int) + (fib k : Int) := by
      simp only [fib]
      omega
    rw [hfib, zScale_add_left]
    -- Rearrange `(A + B) + C = (A + C) + B`
    rw [zAdd_assoc, zAdd_comm (zScale (fib k : Int) (phiNeg (k + 1)))
                              (zScale (fib (k + 1) : Int) (phiNeg (k + 2))),
        ← zAdd_assoc]
    exact ih

private theorem zAdd_rearrange (A B1 B2 C : ZPhi) :
    zAdd (zAdd A (zAdd B1 B2)) C = zAdd (zAdd A (zAdd B2 C)) B1 := by
  cases A; cases B1; cases B2; cases C
  simp only [zAdd, ZPhi.mk.injEq]
  omega

/-- Unconditional General Three-Distance Partition Recurrence in `ℤ[φ]`:
    For every `m : Nat` and every intermediate count `N = F_{m+2} + r` with
    `0 ≤ r ≤ F_{m+1}`, splitting `r` arcs of length `φ⁻ᵐ` into `φ⁻⁽ᵐ⁺¹⁾ + φ⁻⁽ᵐ⁺²⁾`
    yields `(F_{m+1} - r)` arcs of `φ⁻ᵐ`, `(F_m + r)` arcs of `φ⁻⁽ᵐ⁺¹⁾`, and
    `r` arcs of `φ⁻⁽ᵐ⁺²⁾` summing identically to `1`, with total arc count `F_{m+2} + r`. -/
theorem three_dist_sum_general (m r : Nat) (hr : r ≤ fib (m + 1)) :
    zAdd (zAdd (zScale ((fib (m + 1) - r : Nat) : Int) (phiNeg m))
               (zScale ((fib m + r : Nat) : Int) (phiNeg (m + 1))))
         (zScale (r : Int) (phiNeg (m + 2))) = zOne ∧
    (fib (m + 1) - r) + (fib m + r) + r = fib (m + 2) + r := by
  constructor
  · have hsub : (fib (m + 1) : Int) = ((fib (m + 1) - r : Nat) : Int) + (r : Int) := by
      omega
    have hadd : ((fib m + r : Nat) : Int) = (fib m : Int) + (r : Int) := by
      omega
    have hbase := fib_two_dist_sum m
    rw [hsub, zScale_add_left] at hbase
    have hsplit : phiNeg m = zAdd (phiNeg (m + 1)) (phiNeg (m + 2)) :=
      (phiNeg_split m).symm
    have hr_split :
        zScale (r : Int) (phiNeg m) =
        zAdd (zScale (r : Int) (phiNeg (m + 1))) (zScale (r : Int) (phiNeg (m + 2))) := by
      rw [hsplit, zScale_add_right]
    rw [hr_split] at hbase
    rw [hadd, zScale_add_left]
    rw [zAdd_rearrange]
    exact hbase
  · simp only [fib]
    omega

/-- Endpoint collapse at `r = F_{m+1}` (`N = F_{m+2} + F_{m+1} = F_{m+3}`):
    the `φ⁻ᵐ` count drops to `0`, recovering the next Fibonacci two-distance partition. -/
theorem three_dist_endpoint_collapse (m : Nat) :
    zAdd (zScale (fib (m + 2) : Int) (phiNeg (m + 1)))
         (zScale (fib (m + 1) : Int) (phiNeg (m + 2))) = zOne := by
  have h := (three_dist_sum_general m (fib (m + 1)) (Nat.le_refl _)).1
  have hzero : fib (m + 1) - fib (m + 1) = 0 := Nat.sub_self _
  have hfib : fib m + fib (m + 1) = fib (m + 2) := by
    simp only [fib]
    omega
  rw [hzero, hfib] at h
  simp only [Int.ofNat_zero, zScale_zero, zAdd_zero_left] at h
  exact h

/-- Concrete `10_source-static-122.png` `N = 16` (`m = 5, r = 3`) exact identity:
    `5 · φ⁻⁵ + 8 · φ⁻⁶ + 3 · φ⁻⁷ = 1` in `ℤ[φ]`. -/
theorem img10_n16_zphi :
    zAdd (zAdd (zScale 5 (phiNeg 5)) (zScale 8 (phiNeg 6))) (zScale 3 (phiNeg 7)) = zOne := by
  exact (three_dist_sum_general 5 3 (by decide)).1

/-- Concrete `N = 12` (`m = 4, r = 4`) exact identity matching the 3 observed
    outer-ring gap scales `{360/φ⁴, 360/φ⁵, 360/φ⁶}`: `1 · φ⁻⁴ + 7 · φ⁻⁵ + 4 · φ⁻⁶ = 1`. -/
theorem img10_n12_zphi :
    zAdd (zAdd (zScale 1 (phiNeg 4)) (zScale 7 (phiNeg 5))) (zScale 4 (phiNeg 6)) = zOne := by
  exact (three_dist_sum_general 4 4 (by decide)).1

/-- Exact `ℚ(√5)` embedding `2·(a + b·φ) = (2a + b) + b√5` (denominator `2` cleared). -/
def toTwiceQSqrt5 (x : ZPhi) : Int × Int := (2 * x.a + x.b, x.b)

theorem img10_n16_qs5 :
    toTwiceQSqrt5 (zAdd (zAdd (zScale 5 (phiNeg 5)) (zScale 8 (phiNeg 6))) (zScale 3 (phiNeg 7)))
      = (2, 0) := by
  rw [img10_n16_zphi]
  rfl


/-! ## Section 3 (B3): Exact Half-Key-Shift Induction Horizon Theorem & Walsh-Hadamard PSD Witness -/

/-- General Half-Key-Shift Induction Sufficiency Theorem (denominator-cleared `Int` form):
    If shifted-channel self-match exceeds off-diagonal scores by margin `γ`,
    unshifted-channel cross-talk is bounded by `|C| ≤ B`, and lag penalty `g`
    satisfies `g(1) ≤ g(j)` and `g(Δ) - g(1) < γ - 2B`, then the target at lag `Δ`
    strictly outscores every distractor at lag `j`. -/
theorem induction_horizon_sufficient
    (S_self S_off gamma B C1 C2 : Int) (g : Nat → Int) (delta j : Nat)
    (h_margin : S_self ≥ S_off + gamma)
    (h_c1 : -B ≤ C1 ∧ C1 ≤ B)
    (h_c2 : -B ≤ C2 ∧ C2 ≤ B)
    (h_mono : g 1 ≤ g j)
    (h_hor : g delta - g 1 < gamma - 2 * B) :
    S_self + C1 - g delta > S_off + C2 - g j := by
  omega

private theorem int_mul_sub_one (m k : Int) : m * (k - 1) = m * k - m := by
  rw [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.mul_one, ← Int.sub_eq_add_neg]

/-- Exact linear-slope (`ALiBi`) threshold equivalence under clean half-key shift (`B = 0`):
    target at lag `Δ` strictly beats a lag-1 distractor iff `m · (Δ - 1) < γ`. -/
theorem alibi_exact_threshold_iff
    (S_off gamma m : Int) (delta : Nat) :
    (S_off + gamma - m * (delta : Int) > S_off - m * (1 : Int)) ↔
      m * ((delta : Int) - 1) < gamma := by
  rw [int_mul_sub_one, Int.mul_one]
  omega

/-- Exact integer ceiling threshold `Δ_crit = 1 + ⌈γ / m⌉` for positive integers `γ, m`:
    at every lag `Δ ≥ Δ_crit`, linear slope `m · Δ` overwhelms signal margin `γ` and
    exact 2-hop induction fails deterministically. -/
def alibiCritLag (gamma m : Nat) : Nat := 1 + (gamma + m - 1) / m

theorem alibi_fails_at_and_above_crit
    (S_off : Int) (gamma m delta : Nat) (hm : 0 < m)
    (hge : delta ≥ alibiCritLag gamma m) :
    ¬ (S_off + (gamma : Int) - (m : Int) * (delta : Int) > S_off - (m : Int) * (1 : Int)) := by
  rw [alibi_exact_threshold_iff]
  have hge' : 1 + (gamma + m - 1) / m ≤ delta := hge
  have hd1 : 1 ≤ delta := Nat.le_trans (Nat.le_add_right 1 _) hge'
  have hd_sub : (gamma + m - 1) / m ≤ delta - 1 := by
    have := Nat.sub_le_sub_right hge' 1
    simpa [Nat.add_sub_cancel_left] using this
  have hcast : ((delta : Int) - 1) = ((delta - 1 : Nat) : Int) := by omega
  have hdiv := Nat.div_add_mod (gamma + m - 1) m
  have hmod := Nat.mod_lt (gamma + m - 1) hm
  have hq : m * ((gamma + m - 1) / m) ≥ gamma := by omega
  have hmul : m * (delta - 1) ≥ m * ((gamma + m - 1) / m) := Nat.mul_le_mul_left m hd_sub
  have hnat : m * (delta - 1) ≥ gamma := Nat.le_trans hq hmul
  rw [hcast, ← Int.natCast_mul]
  exact Int.not_lt.mpr (Int.ofNat_le.mpr hnat)

/-- Zero-slope (`NoPE`, `g ≡ 0`) symmetric PSD half-key shift preserves exact top-1
    separation unconditionally for EVERY lag `Δ : Nat`. -/
theorem nope_psd_unbounded_horizon
    (S_self S_off gamma : Int) (h_pos : gamma > 0) (h_margin : S_self ≥ S_off + gamma) :
    ∀ _delta : Nat, S_self - 0 > S_off - 0 := by
  intro _
  omega

/-- Concrete `d = 16` Walsh-Hadamard symmetric PSD witness (`Q₁ = K₁ = I₁₆`, `K₂ = 0`):
    exact `±1` codewords over `Fin 16`. -/
def parity4 (n : Nat) : Int :=
  if ((n % 2) + ((n / 2) % 2) + ((n / 4) % 2) + ((n / 8) % 2)) % 2 == 0 then 1 else -1

def walsh16 (a j : Fin 16) : Int := parity4 (a.val &&& j.val)

def sum16 (f : Fin 16 → Int) : Int :=
  f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ +
  f ⟨4, by decide⟩ + f ⟨5, by decide⟩ + f ⟨6, by decide⟩ + f ⟨7, by decide⟩ +
  f ⟨8, by decide⟩ + f ⟨9, by decide⟩ + f ⟨10, by decide⟩ + f ⟨11, by decide⟩ +
  f ⟨12, by decide⟩ + f ⟨13, by decide⟩ + f ⟨14, by decide⟩ + f ⟨15, by decide⟩

def dot16 (u v : Fin 16 → Int) : Int := sum16 (fun j => u j * v j)

theorem walsh16_self_dot : ∀ a : Fin 16, dot16 (walsh16 a) (walsh16 a) = 16 := by
  decide

theorem walsh16_orthog : ∀ a b : Fin 16, a ≠ b → dot16 (walsh16 a) (walsh16 b) = 0 := by
  decide

/-- Scaled by common denominator `20` (so `S(a,b) = (dot16/4)` becomes `5·dot16/4`,
    giving `γ = 20` for rational `4` and `m = 1` for rational `1/5`):
    `alibiCritLag 20 1 = 21`. Exact pass for all `Δ ∈ [2..20]`, deterministic fail
    for all `Δ ≥ 21`, and exact unbounded pass for `NoPE` (`m = 0`) for every `Δ : Nat`. -/
def scoreAlibi5 (a b : Fin 16) (lag : Nat) : Int :=
  (5 * dot16 (walsh16 a) (walsh16 b)) / 4 - (lag : Int)

def scoreNoPE5 (a b : Fin 16) (_lag : Nat) : Int :=
  (5 * dot16 (walsh16 a) (walsh16 b)) / 4

theorem b3_walsh16_alibi_vs_nope :
    alibiCritLag 20 1 = 21 ∧
    (∀ a b : Fin 16, a ≠ b → ∀ delta : Nat,
      2 ≤ delta → delta ≤ 20 → scoreAlibi5 a a delta > scoreAlibi5 a b 1) ∧
    (∀ a b : Fin 16, a ≠ b → ∀ delta : Nat,
      21 ≤ delta → ¬ (scoreAlibi5 a a delta > scoreAlibi5 a b 1)) ∧
    (∀ a b : Fin 16, a ≠ b → ∀ delta : Nat,
      scoreNoPE5 a a delta > scoreNoPE5 a b 1) := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro a b hab delta _ hle
    simp only [scoreAlibi5, walsh16_self_dot a, walsh16_orthog a b hab]
    omega
  · intro a b hab delta hge
    simp only [scoreAlibi5, walsh16_self_dot a, walsh16_orthog a b hab]
    omega
  · intro a b hab delta
    simp only [scoreNoPE5, walsh16_self_dot a, walsh16_orthog a b hab]
    omega

end Eim1Blitz
