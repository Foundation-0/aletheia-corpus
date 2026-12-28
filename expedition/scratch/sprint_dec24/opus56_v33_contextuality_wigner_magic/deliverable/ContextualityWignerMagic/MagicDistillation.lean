import ContextualityWignerMagic.MacWilliams

/-!
# Exact distillation maps

The 15-to-1 map from the punctured Reed-Muller code and the 5-to-1 map from the five-qubit code,
each computed from its stabiliser group, with exact thresholds and comparisons.
-/

namespace ContextualityWignerMagic

/-! ## The 15-to-1 map from the code -/

/-- Accepted error mass: the four `X`-checks of the fifteen-qubit code are satisfied. -/
def bkAccept (p : Rat) : Rat := acceptProb rmX p
/-- Accepted and logically faulty mass: the checks pass and the error has odd weight, that is, it
anticommutes with the logical `X` on all qubits. -/
def bkFault (p : Rat) : Rat :=
  cubeSum 15 (fun e => if isZero (mulVec rmX e) && xsum e then errProb p e else 0)

/-- An accepted error is a stabiliser exactly when its weight is even, so odd weight is precisely
the logical fault condition. -/
theorem bk_fault_condition (e : Bits 15) (h : mulVec rmX e = zeros 4) :
    InRow rmZ e ↔ wt e % 2 = 0 := by
  constructor
  · rintro ⟨c, hc⟩
    have h1 : dot (vecMul c rmZ) (ones 15) = false := by
      rw [← dot_mulVec, rm_logical_pair.1, dot_comm]; exact dot_zeros_left _
    rw [hc, dot_comm, dot_ones] at h1
    have := of_decide_eq_false h1
    omega
  · intro h1
    by_cases h2 : InRow rmZ e
    · exact h2
    · have := logicalZ_odd rmZ_kernel ⟨h, h2⟩; omega

/-- Weights of the sixteen `X`-stabilisers: `A₀ = 1`, `A₈ = 15`. -/
theorem rmX_table : wtTable 4 (fun c => wt (vecMul c rmX))
    = [0, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8] := by decide +kernel
/-- Weights of the 32-word code: `A₀ = 1`, `A₇ = 15`, `A₈ = 15`, `A₁₅ = 1`. -/
theorem rmOnes_table : wtTable 5 (fun c => wt (vecMul c (addOnes rmX)))
    = [0, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8,
       15, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7] := by decide +kernel

/-- `P_acc = (1 + 15 (1-2p)^8) / 16`. -/
theorem bkAccept_eq (p : Rat) : bkAccept p = (1 + 15 * (1 - 2 * p) ^ 8) / 16 := by
  have h := macwilliams rmX p
  rw [cubeSum_pow, rmX_table] at h
  simp only [powSum] at h
  unfold bkAccept
  have h16 : (2 : Rat) ^ 4 = 16 := by decide +kernel
  rw [h16] at h
  grind

/-- `P_fault = (1 - 15 (1-2p)^7 + 15 (1-2p)^8 - (1-2p)^15) / 32`. -/
theorem bkFault_eq (p : Rat) : bkFault p
    = (1 - 15 * (1 - 2 * p) ^ 7 + 15 * (1 - 2 * p) ^ 8 - (1 - 2 * p) ^ 15) / 32 := by
  have h := macwilliams (addOnes rmX) p
  rw [cubeSum_pow, rmOnes_table] at h
  simp only [powSum] at h
  have h32 : (2 : Rat) ^ (4 + 1) = 32 := by decide +kernel
  rw [h32] at h
  have split : bkAccept p = bkFault p + acceptProb (addOnes rmX) p := by
    unfold bkAccept bkFault acceptProb
    rw [← cubeSum_add]
    congr 1; funext e
    have : isZero (mulVec (addOnes rmX) e) = (!xsum e && isZero (mulVec rmX e)) := by
      have h0 : mulVec (addOnes rmX) e 0 = xsum e := by
        change dot (ones 15) e = xsum e
        unfold dot ones; simp
      change (!mulVec (addOnes rmX) e 0 && isZero (mulVec rmX e)) = _
      rw [h0]
    rw [this]
    cases isZero (mulVec rmX e) <;> cases xsum e <;> simp <;> grind
  rw [bkAccept_eq] at split
  grind

/-- The 15-to-1 output error rate. -/
def pout15 (p : Rat) : Rat :=
  (1 - 15 * (1 - 2 * p) ^ 7 + 15 * (1 - 2 * p) ^ 8 - (1 - 2 * p) ^ 15)
    / (2 * (1 + 15 * (1 - 2 * p) ^ 8))

private theorem pow8_nonneg (t : Rat) : 0 ≤ t ^ 8 := by
  have := rat_sq_nonneg (t ^ 4)
  have e : t ^ 8 = t ^ 4 * t ^ 4 := by grind
  rw [e]; exact this

private theorem den15_pos (t : Rat) : 0 < 2 * (1 + 15 * t ^ 8) := by
  have := pow8_nonneg t; grind

theorem bkAccept_pos (p : Rat) : 0 < bkAccept p := by
  rw [bkAccept_eq]; have := pow8_nonneg (1 - 2 * p); grind

private theorem div_eq_of_mul {x y z : Rat} (hy : y ≠ 0) (h : x = z * y) : x / y = z := by
  rw [h]; exact Rat.mul_div_cancel hy

private theorem div_mul_self {x y : Rat} (hy : y ≠ 0) : x / y * y = x := Rat.div_mul_cancel hy

/-- `pout15` is the conditional logical error rate of the code. -/
theorem pout15_is_conditional (p : Rat) : pout15 p = bkFault p / bkAccept p := by
  have h1 := den15_pos (1 - 2 * p)
  have h2 := bkAccept_pos p
  refine div_eq_of_mul (by grind) ?_
  have h3 := div_mul_self (x := bkFault p) (y := bkAccept p) (by grind)
  have h4 : (2 * (1 + 15 * (1 - 2 * p) ^ 8)) = 32 * bkAccept p := by rw [bkAccept_eq]; grind
  rw [h4]
  have h5 : bkFault p / bkAccept p * (32 * bkAccept p) = 32 * bkFault p := by grind
  rw [h5, bkFault_eq]; grind

/-- Cofactor of `p⁴` in `P_fault - 35 p³ P_acc`, an integer polynomial. -/
def cofactor15 (p : Rat) : Rat :=
  105 - 1197 * p + 5320 * p ^ 2 - 11430 * p ^ 3 + 7440 * p ^ 4 + 21280 * p ^ 5 - 62496 * p ^ 6
    + 78960 * p ^ 7 - 58240 * p ^ 8 + 26880 * p ^ 9 - 7680 * p ^ 10 + 1024 * p ^ 11

/-- Exact cubic suppression: `P_fault = 35 p³ P_acc + p⁴ Q(p)` with `Q ∈ ℤ[p]`. -/
theorem cubic_suppression (p : Rat) :
    bkFault p = 35 * p ^ 3 * bkAccept p + p ^ 4 * cofactor15 p := by
  rw [bkFault_eq, bkAccept_eq]; unfold cofactor15; grind

/-! ## Threshold of the 15-to-1 map -/

/-- The palindromic sextic controlling the 15-to-1 fixed points, in `u = (1-2p)²`. -/
def sextic (u : Rat) : Rat := 1 + u + u ^ 2 - 14 * u ^ 3 + u ^ 4 + u ^ 5 + u ^ 6

/-- Fixed-point factorisation. -/
theorem defect15 (p : Rat) :
    (pout15 p - p) * (2 * (1 + 15 * (1 - 2 * p) ^ 8))
      = (1 - 2 * p) * (1 - (1 - 2 * p) ^ 2) * sextic ((1 - 2 * p) ^ 2) := by
  have h1 := den15_pos (1 - 2 * p)
  have h2 := div_mul_self
    (x := 1 - 15 * (1 - 2 * p) ^ 7 + 15 * (1 - 2 * p) ^ 8 - (1 - 2 * p) ^ 15)
    (y := 2 * (1 + 15 * (1 - 2 * p) ^ 8)) (by grind)
  have h3 : (pout15 p - p) * (2 * (1 + 15 * (1 - 2 * p) ^ 8))
      = pout15 p * (2 * (1 + 15 * (1 - 2 * p) ^ 8)) - p * (2 * (1 + 15 * (1 - 2 * p) ^ 8)) := by
    grind
  rw [h3]; unfold pout15; rw [h2]; unfold sextic; grind

/-- The substitution `v = u + 1/u` reduces the sextic to the cubic `v³ + v² - 2v - 16`. -/
theorem sextic_cubic (u w : Rat) (h : u * w = 1) :
    sextic u = u ^ 3 * ((u + w) ^ 3 + (u + w) ^ 2 - 2 * (u + w) - 16) := by
  unfold sextic; grind

private theorem theta_facts {p : Rat} (h0 : 0 < p) (h1 : p < 1 / 2) :
    0 < 1 - 2 * p ∧ 0 < (1 - 2 * p) ^ 2 ∧ (1 - 2 * p) ^ 2 < 1 := by
  have a : 0 < 1 - 2 * p := by grind
  have b := Rat.mul_pos a a
  have c : 0 < p * (1 - p) := Rat.mul_pos h0 (by grind)
  exact ⟨a, by grind, by grind⟩

private theorem pos_of_mul_pos {a b : Rat} (hb : 0 < b) (h : 0 < a * b) : 0 < a :=
  (Rat.mul_pos_iff_of_pos_right hb).mp h

/-- Sign of the defect: below one half, error grows exactly when the sextic is positive. -/
theorem expand15_iff {p : Rat} (h0 : 0 < p) (h1 : p < 1 / 2) :
    p < pout15 p ↔ 0 < sextic ((1 - 2 * p) ^ 2) := by
  obtain ⟨a, _, c⟩ := theta_facts h0 h1
  have d := defect15 p
  have hD := den15_pos (1 - 2 * p)
  have hC : 0 < (1 - 2 * p) * (1 - (1 - 2 * p) ^ 2) := Rat.mul_pos a (by grind)
  constructor
  · intro h
    have := Rat.mul_pos (show 0 < pout15 p - p by grind) hD
    rw [d] at this
    exact (Rat.mul_pos_iff_of_pos_left hC).mp this
  · intro h
    have := Rat.mul_pos hC h
    rw [← d] at this
    have := pos_of_mul_pos hD this
    grind

theorem contract15_iff {p : Rat} (h0 : 0 < p) (h1 : p < 1 / 2) :
    pout15 p < p ↔ sextic ((1 - 2 * p) ^ 2) < 0 := by
  obtain ⟨a, _, c⟩ := theta_facts h0 h1
  have d := defect15 p
  have hD := den15_pos (1 - 2 * p)
  have hC : 0 < (1 - 2 * p) * (1 - (1 - 2 * p) ^ 2) := Rat.mul_pos a (by grind)
  constructor
  · intro h
    have := Rat.mul_pos (show 0 < p - pout15 p by grind) hD
    have e : (p - pout15 p) * (2 * (1 + 15 * (1 - 2 * p) ^ 8))
        = ((1 - 2 * p) * (1 - (1 - 2 * p) ^ 2)) * -sextic ((1 - 2 * p) ^ 2) := by grind
    rw [e] at this
    have := (Rat.mul_pos_iff_of_pos_left hC).mp this
    grind
  · intro h
    have := Rat.mul_pos hC (show 0 < -sextic ((1 - 2 * p) ^ 2) by grind)
    have e : (p - pout15 p) * (2 * (1 + 15 * (1 - 2 * p) ^ 8))
        = ((1 - 2 * p) * (1 - (1 - 2 * p) ^ 2)) * -sextic ((1 - 2 * p) ^ 2) := by grind
    rw [← e] at this
    have := pos_of_mul_pos hD this
    grind

/-- Single crossing on `(0,1)`: once the sextic is non-negative it is positive at smaller `u`. -/
theorem sextic_cut {u v : Rat} (hu : 0 < u) (huv : u < v) (hv : v < 1) (h : 0 ≤ sextic v) :
    0 < sextic u := by
  have hv0 : 0 < v := by grind
  have huv0 : 0 < u * v := Rat.mul_pos hu hv0
  have a1 : 0 < v - u := by grind
  have huv1 : u * v < 1 := by
    have := Rat.mul_lt_mul_of_pos_right huv hv0
    have := Rat.mul_lt_mul_of_pos_right hv hv0
    grind
  have q1 : 0 < 1 - u * v := by grind
  have a2 : 0 < v ^ 2 - u ^ 2 := by
    have := Rat.mul_pos a1 (show 0 < v + u by grind); grind
  have q2 : 0 < 1 - (u * v) ^ 2 := by
    have := Rat.mul_pos q1 (show 0 < 1 + u * v by grind); grind
  have hu2 := Rat.mul_pos hu hu
  have hv2 := Rat.mul_pos hv0 hv0
  have a3 : 0 < v ^ 3 - u ^ 3 := by
    have := Rat.mul_pos a1 (show 0 < v * v + u * v + u * u by grind); grind
  have q3 : 0 < 1 - (u * v) ^ 3 := by
    have s := Rat.mul_pos huv0 huv0
    have := Rat.mul_pos q1 (show 0 < 1 + u * v + (u * v) * (u * v) by grind); grind
  have t1 := Rat.mul_pos (Rat.mul_pos a1 q1) (Rat.mul_pos huv0 huv0)
  have t2 := Rat.mul_pos (Rat.mul_pos a2 q2) huv0
  have t3 := Rat.mul_pos a3 q3
  have hu3 := Rat.mul_pos hu2 hu
  have hv3 := Rat.mul_pos hv2 hv0
  have n := Rat.mul_nonneg h (Rat.le_of_lt hu3)
  have key : sextic u * (v * v * v) = sextic v * (u * u * u)
      + ((v ^ 3 - u ^ 3) * (1 - (u * v) ^ 3) + (v ^ 2 - u ^ 2) * (1 - (u * v) ^ 2) * (u * v)
        + (v - u) * (1 - u * v) * (u * v * (u * v))) := by
    unfold sextic; grind
  refine pos_of_mul_pos hv3 ?_
  rw [key]; grind

private theorem theta_antitone {p q : Rat} (hpq : p < q) (hq : q < 1 / 2) :
    (1 - 2 * q) ^ 2 < (1 - 2 * p) ^ 2 := by
  have := Rat.mul_pos (show 0 < q - p by grind) (show 0 < 1 - q - p by grind)
  grind

/-- Uniqueness of the 15-to-1 threshold as a cut: non-contraction at `p` forces expansion at every
larger `q < 1/2`. -/
theorem threshold15_cut {p q : Rat} (h0 : 0 < p) (hpq : p < q) (hq : q < 1 / 2)
    (h : p ≤ pout15 p) : q < pout15 q := by
  have hp : p < 1 / 2 := by grind
  rw [expand15_iff (by grind) hq]
  refine sextic_cut (theta_facts (by grind) hq).2.1 (theta_antitone hpq hq)
    (theta_facts h0 hp).2.2 ?_
  have hn : ¬ pout15 p < p := Rat.not_lt.mpr h
  rw [contract15_iff h0 hp] at hn
  exact Rat.not_lt.mp hn

/-- Coarse bracket `(141/1000, 142/1000)`. -/
theorem bracket15_coarse : pout15 (141 / 1000) < 141 / 1000 ∧ 142 / 1000 < pout15 (142 / 1000) := by
  constructor
  · rw [contract15_iff (by decide +kernel) (by decide +kernel)]; decide +kernel
  · rw [expand15_iff (by decide +kernel) (by decide +kernel)]; decide +kernel

/-- Bracket of width `10⁻⁶`. -/
theorem bracket15 : pout15 (141480 / 1000000) < 141480 / 1000000 ∧
    141481 / 1000000 < pout15 (141481 / 1000000) := by
  constructor
  · rw [contract15_iff (by decide +kernel) (by decide +kernel)]; decide +kernel
  · rw [expand15_iff (by decide +kernel) (by decide +kernel)]; decide +kernel

/-- Bracket of width `10⁻¹²`. -/
theorem bracket15_fine : pout15 (141480292656 / 10 ^ 12) < 141480292656 / 10 ^ 12 ∧
    141480292657 / 10 ^ 12 < pout15 (141480292657 / 10 ^ 12) := by
  constructor
  · rw [contract15_iff (by decide +kernel) (by decide +kernel)]; decide +kernel
  · rw [expand15_iff (by decide +kernel) (by decide +kernel)]; decide +kernel

/-- The interval `(0.141477, 0.141478)` lies strictly below the threshold. -/
theorem wrong_bracket_rejected : pout15 (141478 / 1000000) < 141478 / 1000000 := by
  rw [contract15_iff (by decide +kernel) (by decide +kernel)]; decide +kernel

/-- Contraction on the whole of `(0, lo]` and expansion on the whole of `[hi, 1/2)`. -/
theorem contract15_below {lo p : Rat} (hlo : lo < 1 / 2) (h : pout15 lo < lo) (h0 : 0 < p)
    (hp : p ≤ lo) : pout15 p < p := by
  by_cases e : p < lo
  · by_cases c : pout15 p < p
    · exact c
    · have := threshold15_cut h0 e hlo (Rat.not_lt.mp c)
      grind
  · have : p = lo := by grind
    rw [this]; exact h

theorem expand15_above {hi p : Rat} (h0 : 0 < hi) (h : hi < pout15 hi) (hp : hi ≤ p)
    (h1 : p < 1 / 2) : p < pout15 p := by
  by_cases e : hi < p
  · exact threshold15_cut h0 e h1 (Rat.le_of_lt h)
  · have : p = hi := by grind
    rw [this]; exact h

/-- Fixed points at `0`, `1/2` and `1`, and the symmetry `p ↦ 1-p`. -/
theorem fixed15 : pout15 0 = 0 ∧ pout15 (1 / 2) = 1 / 2 ∧ pout15 1 = 1 := by decide +kernel

theorem symmetry15 (p : Rat) : pout15 (1 - p) = 1 - pout15 p := by
  have h1 := den15_pos (1 - 2 * p)
  have h2 := div_mul_self
    (x := 1 - 15 * (1 - 2 * p) ^ 7 + 15 * (1 - 2 * p) ^ 8 - (1 - 2 * p) ^ 15)
    (y := 2 * (1 + 15 * (1 - 2 * p) ^ 8)) (by grind)
  have e : 1 - 2 * (1 - p) = -(1 - 2 * p) := by grind
  unfold pout15
  rw [e]
  have e8 : (-(1 - 2 * p)) ^ 8 = (1 - 2 * p) ^ 8 := by grind
  rw [e8]
  refine div_eq_of_mul (by grind) ?_
  have : ∀ x : Rat, (1 - x) * (2 * (1 + 15 * (1 - 2 * p) ^ 8))
      = 2 * (1 + 15 * (1 - 2 * p) ^ 8) - x * (2 * (1 + 15 * (1 - 2 * p) ^ 8)) := by intro x; grind
  rw [this, h2]; grind

/-- `1 - 2 p_out = θ⁷(15 + θ⁸)/(1 + 15θ⁸)`, in product form. -/
theorem theta15 (p : Rat) : (1 - 2 * pout15 p) * (1 + 15 * (1 - 2 * p) ^ 8)
    = (1 - 2 * p) ^ 7 * (15 + (1 - 2 * p) ^ 8) := by
  have h1 := den15_pos (1 - 2 * p)
  have h2 := div_mul_self
    (x := 1 - 15 * (1 - 2 * p) ^ 7 + 15 * (1 - 2 * p) ^ 8 - (1 - 2 * p) ^ 15)
    (y := 2 * (1 + 15 * (1 - 2 * p) ^ 8)) (by grind)
  have : (1 - 2 * pout15 p) * (1 + 15 * (1 - 2 * p) ^ 8)
      = (1 + 15 * (1 - 2 * p) ^ 8) - pout15 p * (2 * (1 + 15 * (1 - 2 * p) ^ 8)) := by grind
  rw [this]; unfold pout15; rw [h2]; grind

/-- The map keeps the open interval `p < 1/2` invariant. -/
theorem pout15_lt_half {p : Rat} (h1 : p < 1 / 2) : pout15 p < 1 / 2 := by
  have a : 0 < 1 - 2 * p := by grind
  have h8 := pow8_nonneg (1 - 2 * p)
  have h7 : 0 < (1 - 2 * p) ^ 7 := Rat.pow_pos a
  have := theta15 p
  have h2 := Rat.mul_pos h7 (show 0 < 15 + (1 - 2 * p) ^ 8 by grind)
  rw [← this] at h2
  have := pos_of_mul_pos (show 0 < 1 + 15 * (1 - 2 * p) ^ 8 by grind) h2
  grind

/-- Iterates. -/
def iter15 (p : Rat) : Nat → Rat
  | 0 => p
  | n + 1 => pout15 (iter15 p n)

/-- Above threshold every iterate stays below `1/2` and the sequence strictly increases, so no
number of rounds reduces the error below its initial value. -/
theorem divergence15 {p : Rat} (h0 : 141481 / 1000000 ≤ p) (h1 : p < 1 / 2) : ∀ n,
    p ≤ iter15 p n ∧ iter15 p n < 1 / 2 ∧ iter15 p n < iter15 p (n + 1)
  | 0 => ⟨Rat.le_refl, h1, expand15_above (by decide +kernel) bracket15.2 h0 h1⟩
  | n + 1 => by
    obtain ⟨a, b, c⟩ := divergence15 h0 h1 n
    have b' : iter15 p (n + 1) < 1 / 2 := pout15_lt_half b
    have a' : p ≤ iter15 p (n + 1) := by grind
    exact ⟨a', b', expand15_above (by decide +kernel) bracket15.2 (by grind) b'⟩

/-- Two rounds from one percent: `p₁ < 4·10⁻⁵` and `p₂ < 2·10⁻¹²`. -/
theorem cascade15 : pout15 (1 / 100) < 4 / 10 ^ 5 ∧ pout15 (pout15 (1 / 100)) < 2 / 10 ^ 12 ∧
    16 / 10 ^ 13 < pout15 (pout15 (1 / 100)) := by decide +kernel

/-! ## The five-qubit code -/

section FiveQubit
open Pauli

/-- Cyclic generators `XZZXI, IXZZX, XIXZZ, ZXIXZ`. -/
def fiveGen : List PStr :=
  [⟨0, [X, Z, Z, X, I]⟩, ⟨0, [I, X, Z, Z, X]⟩, ⟨0, [X, I, X, Z, Z]⟩, ⟨0, [Z, X, I, X, Z]⟩]

/-- All products of subsets of the generators. -/
def subsetProducts : List PStr → List PStr
  | [] => [⟨0, [I, I, I, I, I]⟩]
  | g :: gs => subsetProducts gs ++ (subsetProducts gs).map g.mul

/-- The stabiliser group of the five-qubit code. -/
def fiveStab : List PStr := subsetProducts fiveGen

/-- Number of non-identity tensor factors. -/
def pweight (s : PStr) : Nat := (s.ops.filter (· ≠ I)).length

theorem five_commute : ∀ g ∈ fiveGen, ∀ h ∈ fiveGen, g.commutes h = true := by decide +kernel

/-- Sixteen distinct elements, all with phase `+1`: one of weight 0 and fifteen of weight 4. -/
theorem five_group : fiveStab.length = 16 ∧ fiveStab.Nodup ∧ (∀ s ∈ fiveStab, s.ph = 0) ∧
    (fiveStab.filter (fun s => pweight s = 0)).length = 1 ∧
    (fiveStab.filter (fun s => pweight s = 4)).length = 15 := by decide +kernel

/-- Closure under multiplication. -/
theorem five_closed : ∀ s ∈ fiveStab, ∀ t ∈ fiveStab, s.mul t ∈ fiveStab := by decide +kernel

/-- Transversal logical operators `P^{⊗5}`. -/
def fiveLogical (P : Pauli) : PStr := ⟨0, [P, P, P, P, P]⟩

theorem five_logical : (∀ P ∈ [X, Y, Z], ∀ g ∈ fiveGen, (fiveLogical P).commutes g = true) ∧
    (fiveLogical X).mul (fiveLogical Y) = ⟨1, (fiveLogical Z).ops⟩ := by decide +kernel

/-- Expectation of a Pauli label in the state `(1 + a(X+Y+Z))/2`. -/
def pauliExp (a : Rat) : Pauli → Rat
  | I => 1
  | _ => a

/-- Real and imaginary parts of the density matrix `(1 + a(X+Y+Z))/2`. -/
def blochRho (a : Rat) (r c : Bool) : Rat × Rat :=
  match r, c with
  | false, false => ((1 + a) / 2, 0)
  | false, true => (a / 2, -a / 2)
  | true, false => (a / 2, a / 2)
  | true, true => ((1 - a) / 2, 0)

/-- `Tr(P ρ_a)` computed from matrices equals `pauliExp a P`. -/
theorem pauliExp_trace (a : Rat) (P : Pauli) :
    let term (r c : Bool) : Rat × Rat :=
      ((P.mat r c).re * (blochRho a c r).1 - (P.mat r c).im * (blochRho a c r).2,
        (P.mat r c).re * (blochRho a c r).2 + (P.mat r c).im * (blochRho a c r).1)
    ((term false false).1 + (term false true).1 + (term true false).1 + (term true true).1
        = pauliExp a P) ∧
      (term false false).2 + (term false true).2 + (term true false).2 + (term true true).2 = 0 := by
  cases P <;> simp [Pauli.mat, blochRho, pauliExp] <;> grind

/-- Signed expectation of a Pauli string with phase `±1` in the product state. -/
def strExp (a : Rat) (s : PStr) : Rat :=
  (if s.ph = 0 then 1 else -1) * (s.ops.map (pauliExp a)).foldr (· * ·) 1

/-- Unnormalised expectation of `L` after projecting onto the code space. -/
def projected (a : Rat) (L : PStr) : Rat :=
  ((fiveStab.map fun s => strExp a (L.mul s)).foldr (· + ·) 0) / 16

/-- Phase exponents and weights of the elements of a coset. -/
def signedWeights (L : PStr) : List (Nat × Nat) :=
  fiveStab.map fun s => ((L.mul s).ph, pweight (L.mul s))

private theorem strExp_weight (a : Rat) (s : PStr) :
    strExp a s = (if s.ph = 0 then 1 else -1) * a ^ pweight s := by
  unfold strExp pweight
  congr 1
  induction s.ops with
  | nil => simp
  | cons P l ih =>
    simp only [List.map_cons, List.foldr_cons, ih]
    cases P <;> simp [pauliExp, Rat.pow_succ] <;> grind

private theorem projected_eq (a : Rat) (L : PStr) :
    projected a L = ((signedWeights L).map fun x =>
      (if x.1 = 0 then 1 else -1) * a ^ x.2).foldr (· + ·) 0 / 16 := by
  unfold projected signedWeights
  rw [List.map_map]
  congr 2
  exact List.map_congr_left (fun s _ => strExp_weight a (L.mul s))

theorem table_identity : signedWeights (fiveLogical I)
    = [(0, 0), (0, 4), (0, 4), (0, 4), (0, 4), (0, 4), (0, 4), (0, 4),
       (0, 4), (0, 4), (0, 4), (0, 4), (0, 4), (0, 4), (0, 4), (0, 4)] := by decide +kernel

/-- Every nontrivial logical coset has six elements of weight 5 with sign `+` and ten of weight 3
with sign `-`. -/
theorem table_logical : ∀ P ∈ [X, Y, Z],
    ((signedWeights (fiveLogical P)).filter (· = (0, 5))).length = 6 ∧
    ((signedWeights (fiveLogical P)).filter (· = (2, 3))).length = 10 := by decide +kernel

/-- Success probability `(1 + 15 a⁴)/16`. -/
theorem five_success (a : Rat) : projected a (fiveLogical I) = (1 + 15 * a ^ 4) / 16 := by
  rw [projected_eq, table_identity]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, reduceIte]
  grind

/-- Signed-weight sum depends only on the counts. -/
private theorem count_sum (a : Rat) : ∀ l : List (Nat × Nat),
    (∀ x ∈ l, x = (0, 5) ∨ x = (2, 3)) →
    (l.map fun x => (if x.1 = 0 then 1 else -1) * a ^ x.2).foldr (· + ·) 0
      = ((l.filter (· = (0, 5))).length : Rat) * a ^ 5
        - ((l.filter (· = (2, 3))).length : Rat) * a ^ 3
  | [], _ => by simp; grind
  | x :: l, h => by
    have ih := count_sum a l (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rcases h x (List.mem_cons_self ..) with e | e <;> subst e <;>
      simp only [List.map_cons, List.foldr_cons, ih] <;>
      simp [Rat.natCast_add] <;> grind

theorem table_support : ∀ P ∈ [X, Y, Z], ∀ x ∈ signedWeights (fiveLogical P),
    x = (0, 5) ∨ x = (2, 3) := by decide +kernel

/-- All three logical components equal `(6a⁵ - 10a³)/16`; the output stays on the axis. -/
theorem five_logical_value (a : Rat) (P : Pauli) (hP : P ∈ [X, Y, Z]) :
    projected a (fiveLogical P) = (6 * a ^ 5 - 10 * a ^ 3) / 16 := by
  rw [projected_eq, count_sum a _ (table_support P hP), (table_logical P hP).1,
    (table_logical P hP).2]
  rfl

end FiveQubit

/-- Output Bloch component after the Clifford half-turn `(x,y,z) ↦ (-y,-x,-z)`. -/
def aout5 (a : Rat) : Rat := (10 * a ^ 3 - 6 * a ^ 5) / (1 + 15 * a ^ 4)

private theorem den5a_pos (a : Rat) : 0 < 1 + 15 * a ^ 4 := by
  have := rat_sq_nonneg (a ^ 2)
  have e : a ^ 4 = a ^ 2 * a ^ 2 := by grind
  rw [e]; grind

theorem aout5_from_code (a : Rat) :
    aout5 a = -(projected a (fiveLogical .X)) / projected a (fiveLogical .I) := by
  have h := den5a_pos a
  rw [five_logical_value a .X (by decide), five_success]
  refine div_eq_of_mul (by grind) ?_
  have h2 := div_mul_self (x := -((6 * a ^ 5 - 10 * a ^ 3) / 16)) (y := (1 + 15 * a ^ 4) / 16)
    (by grind)
  have : ∀ z : Rat, z * (1 + 15 * a ^ 4) = 16 * (z * ((1 + 15 * a ^ 4) / 16)) := by intro z; grind
  rw [this, h2]; grind

/-- In the component variable the nontrivial fixed points satisfy `7a² = 1`. -/
theorem aout5_fixed (a : Rat) : (aout5 a - a) * (1 + 15 * a ^ 4)
    = a * (7 * a ^ 2 - 1) * (1 - 3 * a ^ 2) := by
  have h := den5a_pos a
  have h2 := div_mul_self (x := 10 * a ^ 3 - 6 * a ^ 5) (y := 1 + 15 * a ^ 4) (by grind)
  have : (aout5 a - a) * (1 + 15 * a ^ 4)
      = aout5 a * (1 + 15 * a ^ 4) - a * (1 + 15 * a ^ 4) := by grind
  rw [this]; unfold aout5; rw [h2]; grind

/-- Rescaling to the Bloch length: with `σ² = 3` and `r = σ a`, the component map becomes
`r ↦ 2r³(5-r²)/(3+5r⁴)`. Valid in every commutative ring containing such a `σ`. -/
theorem bloch_rescale {K : Type} [Lean.Grind.CommRing K] (s a r : K) (hs : s * s = 3)
    (hr : r = s * a) :
    s * (10 * a ^ 3 - 6 * a ^ 5) * (3 + 5 * r ^ 4)
      = 2 * r ^ 3 * (5 - r ^ 2) * (1 + 15 * a ^ 4) := by
  subst hr; grind

/-- The success probability `(1 + 15a⁴)/16` becomes `(3 + 5r⁴)/48` under the same rescaling. -/
theorem bloch_rescale_success {K : Type} [Lean.Grind.CommRing K] (s a r : K) (hs : s * s = 3)
    (hr : r = s * a) : 3 * (1 + 15 * a ^ 4) = 3 + 5 * r ^ 4 := by
  subst hr; grind

/-- The 5-to-1 output error rate as a function of `p = (1-r)/2`. -/
def pout5 (p : Rat) : Rat :=
  (p ^ 5 + 5 * p ^ 2 * (1 - p) ^ 3)
    / (p ^ 5 + 5 * p ^ 2 * (1 - p) ^ 3 + 5 * p ^ 3 * (1 - p) ^ 2 + (1 - p) ^ 5)
/-- Its denominator. -/
def den5 (p : Rat) : Rat :=
  p ^ 5 + 5 * p ^ 2 * (1 - p) ^ 3 + 5 * p ^ 3 * (1 - p) ^ 2 + (1 - p) ^ 5

/-- `8 den5 = 3 + 5r⁴`, so the success probability `den5/6` equals `(3 + 5r⁴)/48`. -/
theorem den5_eq (p : Rat) : 8 * den5 p = 3 + 5 * (1 - 2 * p) ^ 4 := by unfold den5; grind

theorem den5_pos (p : Rat) : 0 < den5 p := by
  have h := den5_eq p
  have := rat_sq_nonneg ((1 - 2 * p) ^ 2)
  have e : (1 - 2 * p) ^ 4 = (1 - 2 * p) ^ 2 * (1 - 2 * p) ^ 2 := by grind
  rw [e] at h
  generalize (1 - 2 * p) ^ 2 * (1 - 2 * p) ^ 2 = X at h this
  generalize den5 p = D at h ⊢
  grind

private theorem den5_ne (p : Rat) : den5 p ≠ 0 := by
  have := den5_pos p
  generalize den5 p = D at this ⊢
  grind

private theorem pout5_mul (p : Rat) :
    pout5 p * den5 p = p ^ 5 + 5 * p ^ 2 * (1 - p) ^ 3 := div_mul_self (den5_ne p)

/-- `1 - 2 p_out = 2r³(5-r²)/(3+5r⁴)` in product form. -/
theorem theta5 (p : Rat) : (1 - 2 * pout5 p) * (3 + 5 * (1 - 2 * p) ^ 4)
    = 2 * (1 - 2 * p) ^ 3 * (5 - (1 - 2 * p) ^ 2) := by
  have h := pout5_mul p
  have : (1 - 2 * pout5 p) * (8 * den5 p) = 8 * den5 p - 16 * (pout5 p * den5 p) := by grind
  rw [← den5_eq, this, h]; unfold den5; grind

/-- Exact quadratic suppression with coefficient five and an integer cofactor. -/
theorem quadratic_suppression (p : Rat) :
    p ^ 5 + 5 * p ^ 2 * (1 - p) ^ 3
      = 5 * p ^ 2 * den5 p + p ^ 3 * (10 - 60 * p + 96 * p ^ 2 - 50 * p ^ 3) := by
  unfold den5; grind

/-- Fixed-point factorisation: the threshold satisfies `7(1-2p)² = 3`. -/
theorem defect5 (p : Rat) : (pout5 p - p) * (8 * den5 p)
    = 2 * p * (1 - p) * (1 - 2 * p) * (3 - 7 * (1 - 2 * p) ^ 2) := by
  have h := pout5_mul p
  have : (pout5 p - p) * (8 * den5 p) = 8 * (pout5 p * den5 p) - 8 * p * den5 p := by grind
  rw [this, h]; unfold den5; grind

theorem contract5_iff {p : Rat} (h0 : 0 < p) (h1 : p < 1 / 2) :
    pout5 p < p ↔ 3 < 7 * (1 - 2 * p) ^ 2 := by
  have d := defect5 p
  have hD := den5_pos p
  have hC : 0 < p * (1 - p) * (1 - 2 * p) :=
    Rat.mul_pos (Rat.mul_pos h0 (by grind)) (by grind)
  constructor
  · intro h
    have := Rat.mul_pos (show 0 < p - pout5 p by grind) hD
    have e : (p - pout5 p) * den5 p
        = (p * (1 - p) * (1 - 2 * p)) * ((7 * (1 - 2 * p) ^ 2 - 3) / 4) := by grind
    rw [e] at this
    have := (Rat.mul_pos_iff_of_pos_left hC).mp this
    grind
  · intro h
    have := Rat.mul_pos hC (show 0 < (7 * (1 - 2 * p) ^ 2 - 3) / 4 by grind)
    have e : (p - pout5 p) * den5 p
        = (p * (1 - p) * (1 - 2 * p)) * ((7 * (1 - 2 * p) ^ 2 - 3) / 4) := by grind
    rw [← e] at this
    have := pos_of_mul_pos hD this
    grind

theorem expand5_iff {p : Rat} (h0 : 0 < p) (h1 : p < 1 / 2) :
    p < pout5 p ↔ 7 * (1 - 2 * p) ^ 2 < 3 := by
  have d := defect5 p
  have hD := den5_pos p
  have hC : 0 < p * (1 - p) * (1 - 2 * p) :=
    Rat.mul_pos (Rat.mul_pos h0 (by grind)) (by grind)
  have e : (pout5 p - p) * den5 p
      = (p * (1 - p) * (1 - 2 * p)) * ((3 - 7 * (1 - 2 * p) ^ 2) / 4) := by grind
  constructor
  · intro h
    have := Rat.mul_pos (show 0 < pout5 p - p by grind) hD
    rw [e] at this
    have := (Rat.mul_pos_iff_of_pos_left hC).mp this
    grind
  · intro h
    have := Rat.mul_pos hC (show 0 < (3 - 7 * (1 - 2 * p) ^ 2) / 4 by grind)
    rw [← e] at this
    have := pos_of_mul_pos hD this
    grind

/-- Bracket of width `10⁻⁶` for the 5-to-1 threshold. -/
theorem bracket5 : pout5 (172673 / 1000000) < 172673 / 1000000 ∧
    172674 / 1000000 < pout5 (172674 / 1000000) := by
  constructor
  · rw [contract5_iff (by decide +kernel) (by decide +kernel)]; decide +kernel
  · rw [expand5_iff (by decide +kernel) (by decide +kernel)]; decide +kernel

theorem contract5_below {lo p : Rat} (hlo : lo < 1 / 2) (h : pout5 lo < lo) (h0 : 0 < p)
    (hp : p ≤ lo) : pout5 p < p := by
  by_cases e : p < lo
  · rw [contract5_iff h0 (by grind)]
    rw [contract5_iff (by grind) hlo] at h
    have := theta_antitone e hlo
    grind
  · have : p = lo := by grind
    rw [this]; exact h

theorem expand5_above {hi p : Rat} (h0 : 0 < hi) (h : hi < pout5 hi) (hp : hi ≤ p)
    (h1 : p < 1 / 2) : p < pout5 p := by
  by_cases e : hi < p
  · rw [expand5_iff (by grind) h1]
    rw [expand5_iff h0 (by grind)] at h
    have := theta_antitone e h1
    grind
  · have : p = hi := by grind
    rw [this]; exact h

/-- The condition `7(1-2p)² = 1` is not a fixed point of the map in the variable `p`: wherever it
holds with `0 < p < 1/2`, the error strictly grows. -/
theorem wrong_threshold_rejected {p : Rat} (h0 : 0 < p) (h1 : p < 1 / 2)
    (h : 7 * (1 - 2 * p) ^ 2 ≤ 1) : p < pout5 p := by
  rw [expand5_iff h0 h1]; grind

/-! ## Comparison of the two maps -/

/-- The sextic controlling the crossover, in `u = (1-2p)²`. -/
def crossSextic (u : Rat) : Rat :=
  10 + 18 * u - 19 * u ^ 2 - 56 * u ^ 3 - 18 * u ^ 4 - 10 * u ^ 5 - 5 * u ^ 6

/-- Factorised difference of the two maps. -/
theorem crossover_factor (p : Rat) :
    2 * (pout15 p - pout5 p) * ((1 + 15 * (1 - 2 * p) ^ 8) * (3 + 5 * (1 - 2 * p) ^ 4))
      = (1 - 2 * p) ^ 3 * (1 - (1 - 2 * p) ^ 2) ^ 2 * crossSextic ((1 - 2 * p) ^ 2) := by
  have h1 := theta15 p
  have h2 := theta5 p
  have : 2 * (pout15 p - pout5 p) * ((1 + 15 * (1 - 2 * p) ^ 8) * (3 + 5 * (1 - 2 * p) ^ 4))
      = ((1 - 2 * pout5 p) * (3 + 5 * (1 - 2 * p) ^ 4)) * (1 + 15 * (1 - 2 * p) ^ 8)
        - ((1 - 2 * pout15 p) * (1 + 15 * (1 - 2 * p) ^ 8)) * (3 + 5 * (1 - 2 * p) ^ 4) := by grind
  rw [this, h1, h2]
  unfold crossSextic
  generalize 1 - 2 * p = t
  grind

theorem crossover_iff {p : Rat} (h0 : 0 < p) (h1 : p < 1 / 2) :
    (pout15 p < pout5 p ↔ crossSextic ((1 - 2 * p) ^ 2) < 0) ∧
    (pout5 p < pout15 p ↔ 0 < crossSextic ((1 - 2 * p) ^ 2)) := by
  obtain ⟨a, _, c⟩ := theta_facts h0 h1
  have d := crossover_factor p
  have hD : 0 < (1 + 15 * (1 - 2 * p) ^ 8) * (3 + 5 * (1 - 2 * p) ^ 4) := by
    have a1 := den15_pos (1 - 2 * p)
    have a2 := den5_pos p
    rw [← den5_eq]; exact Rat.mul_pos (by grind) (by grind)
  have hC : 0 < (1 - 2 * p) ^ 3 * (1 - (1 - 2 * p) ^ 2) ^ 2 :=
    Rat.mul_pos (Rat.pow_pos a) (Rat.pow_pos (by grind))
  generalize (1 + 15 * (1 - 2 * p) ^ 8) * (3 + 5 * (1 - 2 * p) ^ 4) = D at d hD
  generalize (1 - 2 * p) ^ 3 * (1 - (1 - 2 * p) ^ 2) ^ 2 = C at d hC
  generalize crossSextic ((1 - 2 * p) ^ 2) = E at d ⊢
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · have := Rat.mul_pos (show 0 < 2 * (pout5 p - pout15 p) by grind) hD
    have e : 2 * (pout5 p - pout15 p) * D = C * -E := by grind
    rw [e] at this
    have := (Rat.mul_pos_iff_of_pos_left hC).mp this
    grind
  · have := Rat.mul_pos hC (show 0 < -E by grind)
    have e : 2 * (pout5 p - pout15 p) * D = C * -E := by grind
    rw [← e] at this
    have := pos_of_mul_pos hD this
    grind
  · have := Rat.mul_pos (show 0 < 2 * (pout15 p - pout5 p) by grind) hD
    rw [d] at this
    exact (Rat.mul_pos_iff_of_pos_left hC).mp this
  · have := Rat.mul_pos hC h
    rw [← d] at this
    have := pos_of_mul_pos hD this
    grind

/-- Single crossing of the comparison sextic on positive `u`. -/
theorem crossSextic_cut {u v : Rat} (hu : 0 < u) (huv : u < v) (h : 0 ≤ crossSextic v) :
    0 < crossSextic u := by
  have hv : 0 < v := by grind
  have a1 : 0 < v - u := by grind
  have uv := Rat.mul_pos hu hv
  have uv2 := Rat.mul_pos uv uv
  have uu := Rat.mul_pos hu hu
  have vv := Rat.mul_pos hv hv
  have a2 : 0 < v ^ 2 - u ^ 2 := by
    have := Rat.mul_pos a1 (show 0 < v + u by grind); grind
  have a3 : 0 < v ^ 3 - u ^ 3 := by
    have := Rat.mul_pos a1 (show 0 < v * v + u * v + u * u by grind); grind
  have a4 : 0 < v ^ 4 - u ^ 4 := by
    have := Rat.mul_pos a2 (show 0 < v * v + u * u by grind); grind
  have t1 := Rat.mul_pos uv a1
  have t2 := Rat.mul_pos uv2 a1
  have t3 := Rat.mul_pos uv2 a2
  have t4 := Rat.mul_pos uv2 a3
  have t5 := Rat.mul_pos uv2 a4
  have n := Rat.mul_nonneg h (Rat.le_of_lt uu)
  have key : crossSextic u * (v * v) = crossSextic v * (u * u) + (10 * (v ^ 2 - u ^ 2)
      + 18 * (u * v * (v - u)) + 56 * (u * v * (u * v) * (v - u))
      + 18 * (u * v * (u * v) * (v ^ 2 - u ^ 2)) + 10 * (u * v * (u * v) * (v ^ 3 - u ^ 3))
      + 5 * (u * v * (u * v) * (v ^ 4 - u ^ 4))) := by
    unfold crossSextic; grind
  refine pos_of_mul_pos vv ?_
  rw [key]; grind

/-- Crossover bracket: the 15-to-1 output is smaller on all of `(0, 0.118266]` and the 5-to-1
output is smaller on all of `[0.118267, 1/2)`. -/
theorem crossover_bracket {p : Rat} (h0 : 0 < p) (h1 : p < 1 / 2) :
    (p ≤ 118266 / 1000000 → pout15 p < pout5 p) ∧
    (118267 / 1000000 ≤ p → pout5 p < pout15 p) := by
  constructor
  · intro h
    rw [(crossover_iff h0 h1).1]
    by_cases c : crossSextic ((1 - 2 * p) ^ 2) < 0
    · exact c
    · exfalso
      have lo : crossSextic ((1 - 2 * (118266 / 1000000)) ^ 2) < 0 := by decide +kernel
      by_cases e : p < 118266 / 1000000
      · have := crossSextic_cut (by decide +kernel) (theta_antitone e (by decide +kernel))
          (Rat.not_lt.mp c)
        grind
      · have : p = 118266 / 1000000 := by grind
        rw [this] at c; exact c lo
  · intro h
    rw [(crossover_iff h0 h1).2]
    have hi : 0 < crossSextic ((1 - 2 * (118267 / 1000000)) ^ 2) := by decide +kernel
    by_cases e : 118267 / 1000000 < p
    · exact crossSextic_cut (theta_facts h0 h1).2.1 (theta_antitone e h1) (Rat.le_of_lt hi)
    · have : p = 118267 / 1000000 := by grind
      rw [this]; exact hi

/-- On the whole interval `[0.142, 0.170]` the 5-to-1 map contracts while the 15-to-1 map
expands. -/
theorem regime_separation {p : Rat} (h0 : 142 / 1000 ≤ p) (h1 : p ≤ 170 / 1000) :
    pout5 p < p ∧ p < pout15 p :=
  ⟨contract5_below (lo := 170 / 1000) (by decide +kernel)
      ((contract5_iff (by decide +kernel) (by decide +kernel)).mpr (by decide +kernel))
      (by grind) h1,
    expand15_above (by decide +kernel) bracket15_coarse.2 h0 (by grind)⟩

/-- Cost contrast at one percent: the success probabilities are `P₁₅ > 5/6` and `P₅ < 1/6`, so the
expected number of raw inputs per accepted output is below 18 for 15-to-1 and above 30 for
5-to-1. -/
theorem cost_contrast : 5 / 6 < bkAccept (1 / 100) ∧ den5 (1 / 100) / 6 < 1 / 6 ∧
    15 / bkAccept (1 / 100) < 18 ∧ 30 < 5 / (den5 (1 / 100) / 6) := by
  rw [bkAccept_eq]; decide +kernel

end ContextualityWignerMagic
