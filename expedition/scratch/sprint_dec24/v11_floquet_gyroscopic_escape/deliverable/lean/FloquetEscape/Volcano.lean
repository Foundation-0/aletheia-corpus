import FloquetEscape.Catalysis
open Lean.Grind Std
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace FloquetEscape
section Volcano
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
/-! ### The volcano: one binding strength sets every rate -/

/-- Binding strength `s` favours the occupied site in both channels; `w` is a barrier factor common to
all four rates, free to depend on the phase. Detailed balance holds with the same cycle ratio
`A B / (A' B')` for every `s` and `w`. -/
def bep (A A' B B' s w E : K) : Phase K := ⟨w * (A * s), w * A', w * B, w * (B' * s), E⟩

theorem bep_affinity (A A' B B' s w E : K) :
    (bep A A' B B' s w E).ap * (bep A A' B B' s w E).bp * (A' * B')
      = (bep A A' B B' s w E).am * (bep A A' B B' s w E).bm * (A * B) := by
  simp only [bep]; grind

theorem bep_rate (A A' B B' s w E : K) :
    (bep A A' B B' s w E).rate = w * ((A + B') * s + (A' + B)) := by
  simp only [bep, Phase.rate, Phase.fill, Phase.empty]; grind

theorem bep_share {A A' B B' s w E : K} (h : 0 < (bep A A' B B' s w E).rate) :
    ((A + B') * s + (A' + B)) * (bep A A' B B' s w E).share = B + B' * s := by
  have a : (bep A A' B B' s w E).rate * (bep A A' B B' s w E).share
      = (bep A A' B B' s w E).bp + (bep A A' B B' s w E).bm := mul_div_self h
  have b : (bep A A' B B' s w E).bp + (bep A A' B B' s w E).bm = w * (B + B' * s) := by simp only [bep]; grind
  rw [bep_rate] at h
  rw [bep_rate, b] at a
  generalize (bep A A' B B' s w E).share = x at a ⊢
  have : w ≠ 0 := by intro z; rw [z] at h; grind
  have : w * (((A + B') * s + (A' + B)) * x - (B + B' * s)) = 0 := by grind
  grind

/-- **Static ceiling.** With the symmetric barrier factor `w = 1 / r`, `s = r^2`, the steady turnover is
at most its value at the peak `r = r0`, and only the peak attains it. -/
theorem volcano_ceiling {A A' B B' r r0 E : K} (hA : 0 < A + B') (hr : 0 < r) (h0 : 0 < r0)
    (hG : 0 < A * B - A' * B') (peak : A' + B = (A + B') * (r0 * r0)) :
    (bep A A' B B' (r * r) r⁻¹ E).steady ≤ (A * B - A' * B') / (2 * ((A + B') * r0))
      ∧ ((bep A A' B B' (r * r) r⁻¹ E).steady = (A * B - A' * B') / (2 * ((A + B') * r0)) ↔ r = r0) := by
  have hi := inv_pos hr
  have rr : r⁻¹ * r = 1 := by grind
  have hD : 0 < 2 * ((A + B') * r0) := by have := mul_pos hA h0; grind
  have hR : (bep A A' B B' (r * r) r⁻¹ E).rate = r⁻¹ * ((A + B') * (r * r + r0 * r0)) := by
    rw [bep_rate, peak]; grind
  have pR : 0 < (bep A A' B B' (r * r) r⁻¹ E).rate := by
    rw [hR]; have := mul_pos hr hr; have := mul_pos h0 h0
    exact mul_pos hi (mul_pos hA (by grind))
  have num : (bep A A' B B' (r * r) r⁻¹ E).ap * (bep A A' B B' (r * r) r⁻¹ E).bp
      - (bep A A' B B' (r * r) r⁻¹ E).am * (bep A A' B B' (r * r) r⁻¹ E).bm = A * B - A' * B' := by
    simp only [bep]; grind
  have st := mul_div_self (b := A * B - A' * B') pR
  have e1 : (bep A A' B B' (r * r) r⁻¹ E).steady = (A * B - A' * B') / (bep A A' B B' (r * r) r⁻¹ E).rate := by
    rw [Phase.steady, num]
  have pS : 0 < (bep A A' B B' (r * r) r⁻¹ E).steady := by rw [e1]; exact div_pos hG pR
  have cl := mul_div_self (b := A * B - A' * B') hD
  rw [← e1] at st
  generalize (bep A A' B B' (r * r) r⁻¹ E).steady = J at *
  generalize (A * B - A' * B') / (2 * ((A + B') * r0)) = C at *
  -- D (C - J) = J (rate - D) = J (A + B') (r - r0)^2 / r
  have key : 2 * ((A + B') * r0) * (C - J) = J * (r⁻¹ * ((A + B') * ((r - r0) * (r - r0)))) := by
    have : 2 * ((A + B') * r0) * (C - J) = (bep A A' B B' (r * r) r⁻¹ E).rate * J - 2 * ((A + B') * r0) * J := by grind
    rw [this, hR]; grind
  have q : 0 ≤ J * (r⁻¹ * ((A + B') * ((r - r0) * (r - r0)))) :=
    mul_nonneg (by grind) (mul_nonneg (by grind) (mul_nonneg (by grind) (sq_nonneg _)))
  constructor
  · have := nonneg_of_mul_nonneg hD (by rw [key]; exact q)
    grind
  · constructor
    · intro e
      rw [e] at key
      have z : C * (r⁻¹ * ((A + B') * ((r - r0) * (r - r0)))) = 0 := by rw [← key]; grind
      have z := eq_zero_of_mul (by grind) z
      have z := eq_zero_of_mul hi z
      have z := eq_zero_of_mul hA z
      grind
    · intro e
      have : 2 * ((A + B') * r0) * (C - J) = 0 := by rw [key, e]; grind
      have := eq_zero_of_mul hD this
      grind

/-- Mixing two points of a volcano flank in the rates themselves lands above the flank: this is what
very fast switching sees. -/
theorem blend_above_flank {a1 b1 a2 b2 c : K} (h1 : a1 * b1 = c) (h2 : a2 * b2 = c) :
    (a1 + a2) * (b1 + b2) = 4 * c - (a1 - a2) * (b1 - b2) := by grind

/-- **No pumping.** If all rates share one barrier factor and the reservoirs are in equilibrium, no
schedule of any number of phases makes net product, whatever work is spent. -/
theorem no_pumping {N : Nat} {A A' B B' : K} (hS : 0 < A' + B) (bal : A * B = A' * B') {s w E : Nat → K}
    {h : Nat → K} (c : Closed N (fun t => bep A A' B B' (s t) (w t) (E t)) h) :
    sum N (fun t => (bep A A' B B' (s t) (w t) (E t)).made (h t)) = 0 := by
  rw [gain_identity c]
  have a : sum N (fun t => (bep A A' B B' (s t) (w t) (E t)).steady) = 0 :=
    (sum_congr fun t _ => balanced_steady (by simp only [Balanced, bep]; grind)).trans (sum_zero N)
  have b : sum N (fun t => (bep A A' B B' (s t) (w t) (E t)).share * (h t - h (t + 1)))
      = sum N (fun t => B / (A' + B) * (h t - h (t + 1))) := by
    refine sum_congr fun t ht => ?_
    have r := (c.valid t ht).2.2.2.2.1
    have e := bep_share r
    have d := mul_div_self (b := B) hS
    rw [bep_rate] at r
    have nz : (A + B') * s t + (A' + B) ≠ 0 := by intro z; rw [z] at r; grind
    generalize (bep A A' B B' (s t) (w t) (E t)).share = x at e
    generalize B / (A' + B) = y at d
    have : ((A + B') * s t + (A' + B)) * x = ((A + B') * s t + (A' + B)) * y := by
      have : (A' + B) * (((A + B') * s t + (A' + B)) * x) = (A' + B) * (((A + B') * s t + (A' + B)) * y) := by
        rw [e]
        have : (A' + B) * (((A + B') * s t + (A' + B)) * y) = ((A + B') * s t + (A' + B)) * ((A' + B) * y) := by grind
        rw [this, d]; grind
      grind
    have : x = y := by grind
    rw [this]
  rw [a, b, sum_mul, telescope, c.close]; grind

/-- The only facts about the natural logarithm used below. They hold for the real logarithm; no
function with rational values satisfies them on all positive rationals. -/
structure LogLike (L : K → K) : Prop where
  mul : ∀ x y, 0 < x → 0 < y → L (x * y) = L x + L y
  low : ∀ x, 1 ≤ x → 2 * (x - 1) ≤ (x + 1) * L x

/-- The occupancy curve of one site is at most `1/4` steep in the energy. -/
theorem LogLike.slope {L : K → K} (H : LogLike L) {x y : K} (hx : 0 < x) (h : x ≤ y) :
    4 * (y - x) ≤ (1 + x) * (1 + y) * (L y - L x) := by
  have hy : 0 < y := by grind
  have one : L 1 = 0 := by have := H.mul 1 1 (by grind) (by grind); grind
  have hi := inv_pos hx
  have xi : x * x⁻¹ = 1 := by grind
  have inv : L x⁻¹ = -L x := by have := H.mul x x⁻¹ hx hi; rw [xi] at this; grind
  have pp : 0 < (1 + x) * (1 + y) := mul_pos (by grind) (by grind)
  -- the case where both points lie on one side of 1
  have side : 0 ≤ (1 - x) * (1 - y) → 4 * (y - x) ≤ (1 + x) * (1 + y) * (L y - L x) := by
    intro s
    have e : L (y * x⁻¹) = L y - L x := by rw [H.mul y x⁻¹ hy hi, inv]; grind
    have g : 1 ≤ y * x⁻¹ := by
      have := mul_nonneg (show 0 ≤ y - x by grind) (Std.le_of_lt hi); grind
    have l := H.low _ g
    rw [e] at l
    have l' := mul_le_mul_left (Std.le_of_lt hx) l
    have l2 : 2 * (y - x) ≤ (y + x) * (L y - L x) := by grind
    have d0 : 0 ≤ L y - L x := nonneg_of_mul_nonneg (show 0 < y + x by grind) (by grind)
    have := mul_nonneg s d0
    grind
  rcases lt_or_le x 1 with k | k
  · rcases lt_or_le 1 y with m | m
    · have a := H.low y (by grind)
      have g : 1 ≤ x⁻¹ := by
        have := mul_nonneg (show 0 ≤ 1 - x by grind) (Std.le_of_lt hi); grind
      have b := H.low _ g
      rw [inv] at b
      have b' := mul_le_mul_left (Std.le_of_lt hx) b
      have b2 : 2 * (1 - x) ≤ (1 + x) * -L x := by grind
      have a2 := mul_le_mul_left (show 0 ≤ 1 + x by grind) a
      have b3 := mul_le_mul_left (show 0 ≤ 1 + y by grind) b2
      grind
    · exact side (mul_nonneg (by grind) (by grind))
  · have := mul_nonneg (show 0 ≤ x - 1 by grind) (show 0 ≤ y - 1 by grind)
    exact side (by grind)

theorem bep_ordered {A A' B B' s1 s2 w1 w2 E1 E2 : K} (hA : 0 ≤ A + B') (hA' : 0 ≤ A' + B)
    (hE : E1 < E2) (hw : w1 ≤ w2) (hs : w2 * s2 ≤ w1 * s1) :
    Ordered (bep A A' B B' s1 w1 E1) (bep A A' B B' s2 w2 E2) := by
  refine ⟨hE, ?_, ?_⟩
  · have := mul_le_mul_left hA hs
    simp only [bep, Phase.fill]; grind
  · have := mul_le_mul_left hA' hw
    simp only [bep, Phase.empty]; grind

theorem bep_occ {A A' B B' s w E : K} (h : 0 < (bep A A' B B' s w E).rate) :
    ((A + B') * s + (A' + B)) * (bep A A' B B' s w E).occ = (A + B') * s := by
  have a : (bep A A' B B' s w E).rate * (bep A A' B B' s w E).occ = (bep A A' B B' s w E).fill := mul_div_self h
  have b : (bep A A' B B' s w E).fill = w * ((A + B') * s) := by simp only [bep, Phase.fill]; grind
  rw [bep_rate] at h
  rw [bep_rate, b] at a
  generalize (bep A A' B B' s w E).occ = x at a ⊢
  have : w ≠ 0 := by intro z; rw [z] at h; grind
  have : w * (((A + B') * s + (A' + B)) * x - (A + B') * s) = 0 := by grind
  grind

/-- **Work floor in thermal units.** On a volcano whose phases differ by binding strengths `s2 < s1`, with
energies in units of `kT` so that the swing is `L s1 - L s2`, each extra molecule costs at least `4 kT`,
and at least `4 (A + B')(A' + B) / (A B - A' B')` in general. Any barrier factors `w1`, `w2` are allowed. -/
theorem thermal_floor {L : K → K} (H : LogLike L) {A A' B B' s1 s2 w1 w2 E1 E2 : K} {N : Nat}
    {s : Nat → Bool} {h : Nat → K}
    (c : Closed N (Two (bep A A' B B' s1 w1 E1) (bep A A' B B' s2 w2 E2) s) h)
    (v1 : (bep A A' B B' s1 w1 E1).Valid) (v2 : (bep A A' B B' s2 w2 E2).Valid)
    (hS1 : 0 < A + B') (hS2 : 0 < A' + B) (hG : 0 ≤ A * B - A' * B') (h2 : 0 < s2) (h12 : s2 ≤ s1)
    (hE : E2 - E1 = L s1 - L s2) :
    4 * ((A + B') * (A' + B)) * gain N (Two (bep A A' B B' s1 w1 E1) (bep A A' B B' s2 w2 E2) s) h
      ≤ (A * B - A' * B') * work N (Two (bep A A' B B' s1 w1 E1) (bep A A' B B' s2 w2 E2) s) h := by
  have r1 := v1.2.2.2.2.1
  have r2 := v2.2.2.2.2.1
  have o1 := bep_occ r1; have o2 := bep_occ r2
  have q1 := bep_share r1; have q2 := bep_share r2
  have cl := clausius_nonneg c
  have cz := swing_eq_zero_of_occ_eq c
  rw [two_gain c, two_work c.close]
  have e1 : (bep A A' B B' s1 w1 E1).E = E1 := rfl
  have e2 : (bep A A' B B' s2 w2 E2).E = E2 := rfl
  rw [e1, e2, hE]
  generalize swing N s h = S at *
  generalize (bep A A' B B' s1 w1 E1).occ = c1 at *
  generalize (bep A A' B B' s2 w2 E2).occ = c2 at *
  generalize (bep A A' B B' s1 w1 E1).share = p1 at *
  generalize (bep A A' B B' s2 w2 E2).share = p2 at *
  have h1 : 0 < s1 := by grind
  have g1 : 0 < (A + B') * s1 + (A' + B) := by have := mul_pos hS1 h1; grind
  have g2 : 0 < (A + B') * s2 + (A' + B) := by have := mul_pos hS1 h2; grind
  have g := mul_pos g1 g2
  have ss := mul_pos hS1 hS2
  -- occupancies are ordered like the strengths, so the swing is nonnegative
  have oc : ((A + B') * s1 + (A' + B)) * ((A + B') * s2 + (A' + B)) * (c1 - c2)
      = (A + B') * (A' + B) * (s1 - s2) := by
    have : ((A + B') * s1 + (A' + B)) * ((A + B') * s2 + (A' + B)) * (c1 - c2)
        = ((A + B') * s2 + (A' + B)) * (((A + B') * s1 + (A' + B)) * c1)
          - ((A + B') * s1 + (A' + B)) * (((A + B') * s2 + (A' + B)) * c2) := by grind
    rw [this, o1, o2]; grind
  have sh : ((A + B') * s1 + (A' + B)) * ((A + B') * s2 + (A' + B)) * (p2 - p1)
      = (A * B - A' * B') * (s1 - s2) := by
    have : ((A + B') * s1 + (A' + B)) * ((A + B') * s2 + (A' + B)) * (p2 - p1)
        = ((A + B') * s1 + (A' + B)) * (((A + B') * s2 + (A' + B)) * p2)
          - ((A + B') * s2 + (A' + B)) * (((A + B') * s1 + (A' + B)) * p1) := by grind
    rw [this, q1, q2]; grind
  have cn : 0 ≤ c1 - c2 := nonneg_of_mul_nonneg g (by
    rw [oc]; exact mul_nonneg (Std.le_of_lt ss) (by grind))
  have S0 : 0 ≤ S := by
    by_cases z : c1 = c2
    · rw [cz z]; grind
    · exact nonneg_of_mul_nonneg (show 0 < c1 - c2 by grind) cl
  -- slope bound at the reduced strengths x = (A + B') s / (A' + B)
  have hi := inv_pos hS2
  have ii : (A' + B) * (A' + B)⁻¹ = 1 := by grind
  let u := (A + B') * (A' + B)⁻¹
  have hu : 0 < u := mul_pos hS1 hi
  have sl := H.slope (x := u * s2) (y := u * s1) (mul_pos hu h2) (mul_le_mul_left (Std.le_of_lt hu) h12)
  rw [H.mul u s1 hu h1, H.mul u s2 hu h2] at sl
  have sl2 := mul_le_mul_left (show 0 ≤ (A' + B) * (A' + B) from sq_nonneg _) sl
  have su : (A' + B) * u = A + B' := by show (A' + B) * ((A + B') * (A' + B)⁻¹) = _; grind
  have sl3 : 4 * ((A + B') * (A' + B) * (s1 - s2))
      ≤ ((A + B') * s1 + (A' + B)) * ((A + B') * s2 + (A' + B)) * (L s1 - L s2) := by
    have a1 : (A' + B) * (A' + B) * (4 * (u * s1 - u * s2)) = 4 * (((A' + B) * u) * (A' + B) * (s1 - s2)) := by grind
    have a2 : (A' + B) * (A' + B) * ((1 + u * s2) * (1 + u * s1) * (L u + L s1 - (L u + L s2)))
        = (((A' + B) * u) * s1 + (A' + B)) * (((A' + B) * u) * s2 + (A' + B)) * (L s1 - L s2) := by grind
    rw [a1, a2, su] at sl2; exact sl2
  have m := mul_le_mul_left hG sl3
  have fin : 0 ≤ ((A + B') * s1 + (A' + B)) * ((A + B') * s2 + (A' + B))
      * ((A * B - A' * B') * (L s1 - L s2) - 4 * ((A + B') * (A' + B)) * (p2 - p1)) := by
    have : ((A + B') * s1 + (A' + B)) * ((A + B') * s2 + (A' + B))
        * ((A * B - A' * B') * (L s1 - L s2) - 4 * ((A + B') * (A' + B)) * (p2 - p1))
        = (A * B - A' * B') * (((A + B') * s1 + (A' + B)) * ((A + B') * s2 + (A' + B)) * (L s1 - L s2))
          - 4 * ((A + B') * (A' + B)) * (((A + B') * s1 + (A' + B)) * ((A + B') * s2 + (A' + B)) * (p2 - p1)) := by grind
    rw [this, sh]; grind
  have fin := nonneg_of_mul_nonneg g fin
  have := mul_nonneg fin S0
  grind

/-- The same with the constant `4`. -/
theorem four_kT {L : K → K} (H : LogLike L) {A A' B B' s1 s2 w1 w2 E1 E2 : K} {N : Nat}
    {s : Nat → Bool} {h : Nat → K}
    (c : Closed N (Two (bep A A' B B' s1 w1 E1) (bep A A' B B' s2 w2 E2) s) h)
    (v1 : (bep A A' B B' s1 w1 E1).Valid) (v2 : (bep A A' B B' s2 w2 E2).Valid)
    (pA : 0 ≤ A) (pA' : 0 ≤ A') (pB : 0 ≤ B) (pB' : 0 ≤ B')
    (hS1 : 0 < A + B') (hS2 : 0 < A' + B) (hG : 0 < A * B - A' * B') (h2 : 0 < s2) (h12 : s2 ≤ s1)
    (hE : E2 - E1 = L s1 - L s2)
    (g : 0 ≤ gain N (Two (bep A A' B B' s1 w1 E1) (bep A A' B B' s2 w2 E2) s) h) :
    4 * gain N (Two (bep A A' B B' s1 w1 E1) (bep A A' B B' s2 w2 E2) s) h
      ≤ work N (Two (bep A A' B B' s1 w1 E1) (bep A A' B B' s2 w2 E2) s) h := by
  have t := thermal_floor H c v1 v2 hS1 hS2 (Std.le_of_lt hG) h2 h12 hE
  have a := mul_nonneg pA pA'; have b := mul_nonneg pB pB'; have d := mul_nonneg pA' pB'
  have k := mul_nonneg (show 0 ≤ (A + B') * (A' + B) - (A * B - A' * B') by grind) g
  have : 0 ≤ (A * B - A' * B') * (work N (Two (bep A A' B B' s1 w1 E1) (bep A A' B B' s2 w2 E2) s) h
      - 4 * gain N (Two (bep A A' B B' s1 w1 E1) (bep A A' B B' s2 w2 E2) s) h) := by grind
  have := nonneg_of_mul_nonneg hG this
  grind
end Volcano

/-! ### Two-tick protocols and the witnesses -/

section Witness
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- One tick of `P`, then one tick of `Q`. -/
def first : Nat → Bool := fun t => t == 0
def two (a b : K) : Nat → K := fun t => if t = 1 then b else a

theorem two_tick {P Q : Phase K} {a b : K} (hP : P.Valid) (hQ : Q.Valid) (h1 : b = P.next a) (h2 : a = Q.next b) :
    Closed 2 (Two P Q first) (two a b)
      ∧ sum 2 (fun t => (Two P Q first t).made (two a b t)) = P.made a + Q.made b
      ∧ work 2 (Two P Q first) (two a b) = (Q.E - P.E) * (b - a) := by
  refine ⟨⟨fun t ht => ?_, fun t ht => ?_, rfl⟩, ?_, ?_⟩
  · match t with
    | 0 => exact hP
    | 1 => exact hQ
  · match t with
    | 0 => exact h1
    | 1 => exact h2
  · show 0 + P.made a + Q.made b = _; grind
  · show 0 + (Q.E - P.E) * b + (P.E - Q.E) * a = _; grind

/-- **Volcano escape.** Peak rates `64/289`, reverse rates one sixteenth of that. Switching between
binding strengths `16` and `1/16` makes `3855/9826` per tick; the static ceiling is `30/289 = 1020/9826`.
With energy swing `e` the work per cycle is `15 e / 17`. -/
def strong : Phase K := bep (64 / 289) (4 / 289) (64 / 289) (4 / 289) 16 (1 / 4) 0
def weak (e : K) : Phase K := bep (64 / 289) (4 / 289) (64 / 289) (4 / 289) (1 / 16) 4 e

theorem volcano_escape (e : K) :
    Closed 2 (Two strong (weak e) first) (two (1 / 17) (16 / 17))
      ∧ sum 2 (fun t => (Two strong (weak e) first t).made (two (1 / 17) (16 / 17) t)) = 3855 / 4913
      ∧ work 2 (Two strong (weak e) first) (two (1 / 17) (16 / 17)) = 15 / 17 * e
      ∧ (∀ r x : K, 0 < r → (bep (64 / 289) (4 / 289) (64 / 289) (4 / 289) (r * r) r⁻¹ x).steady ≤ 30 / 289)
      ∧ nat 2 * (30 / 289) < (3855 / 4913 : K) := by
  have v1 : (strong : Phase K).Valid := by
    simp only [Phase.Valid, Phase.rate, Phase.fill, Phase.empty, strong, bep]; grind
  have v2 : (weak e).Valid := by
    simp only [Phase.Valid, Phase.rate, Phase.fill, Phase.empty, weak, bep]; grind
  have t := two_tick (a := 1 / 17) (b := 16 / 17) v1 v2
    (by simp only [Phase.next, Phase.fill, Phase.empty, strong, bep]; grind)
    (by simp only [Phase.next, Phase.fill, Phase.empty, weak, bep]; grind)
  refine ⟨t.1, t.2.1.trans ?_, t.2.2.trans ?_, fun r x hr => ?_, ?_⟩
  · simp only [Phase.made, strong, weak, bep]; grind
  · simp only [strong, weak, bep]; grind
  · have := (volcano_ceiling (A := 64 / 289) (A' := 4 / 289) (B := 64 / 289) (B' := 4 / 289) (r := r) (r0 := 1)
      (E := x) (by grind) hr (by grind) (by grind) (by grind)).1
    grind
  · show (0 + 1 + 1) * (30 / 289) < _; grind

/-- **Boundary 1: gates.** Two phases with equal binding energy that differ only in which channel is open.
The switching work is zero for every energy, yet the run makes `123/250` per cycle where each phase makes
`27/500` per tick, and where no static mixture `w` of the two channels exceeds `3/20` per tick. The bill is
paid by the reactant. -/
def gateIn : Phase K := ⟨18 / 25, 9 / 50, 2 / 25, 1 / 50, 0⟩
def gateOut : Phase K := ⟨2 / 25, 1 / 50, 18 / 25, 9 / 50, 0⟩

theorem gate_escape_without_work :
    Closed 2 (Two (gateIn : Phase K) gateOut first) (two (13 / 50) (37 / 50))
      ∧ sum 2 (fun t => (Two (gateIn : Phase K) gateOut first t).made (two (13 / 50) (37 / 50) t)) = 123 / 250
      ∧ work 2 (Two (gateIn : Phase K) gateOut first) (two (13 / 50) (37 / 50)) = 0
      ∧ (gateIn : Phase K).steady = 27 / 500 ∧ (gateOut : Phase K).steady = 27 / 500
      ∧ (∀ w : K, (⟨w * (4 / 5), w * (1 / 5), (1 - w) * (4 / 5), (1 - w) * (1 / 5), 0⟩ : Phase K).steady ≤ 3 / 20)
      ∧ nat 2 * (3 / 20) < (123 / 250 : K) := by
  have v1 : (gateIn : Phase K).Valid := by
    simp only [Phase.Valid, Phase.rate, Phase.fill, Phase.empty, gateIn]; grind
  have v2 : (gateOut : Phase K).Valid := by
    simp only [Phase.Valid, Phase.rate, Phase.fill, Phase.empty, gateOut]; grind
  have t := two_tick (a := 13 / 50) (b := 37 / 50) v1 v2
    (by simp only [Phase.next, Phase.fill, Phase.empty, gateIn]; grind)
    (by simp only [Phase.next, Phase.fill, Phase.empty, gateOut]; grind)
  refine ⟨t.1, t.2.1.trans ?_, t.2.2.trans ?_, ?_, ?_, fun w => ?_, ?_⟩
  · simp only [Phase.made, gateIn, gateOut]; grind
  · simp only [gateIn, gateOut]; grind
  · simp only [Phase.steady, Phase.rate, Phase.fill, Phase.empty, gateIn]; grind
  · simp only [Phase.steady, Phase.rate, Phase.fill, Phase.empty, gateOut]; grind
  · have := sq_nonneg (w - 1 / 2)
    have r : (⟨w * (4 / 5), w * (1 / 5), (1 - w) * (4 / 5), (1 - w) * (1 / 5), 0⟩ : Phase K).rate = 1 := by
      simp only [Phase.rate, Phase.fill, Phase.empty]; grind
    rw [Phase.steady, r]; dsimp only; grind
  · show (0 + 1 + 1) * (3 / 20) < _; grind

/-- **Boundary 2: reversed ordering.** The strongly bound phase exchanges through the product channel. The
run beats both static regimes and gives work back: the sign of the work is not fixed without `Ordered`. -/
def revStrong : Phase K := ⟨4 / 45, 1 / 90, 18 / 25, 9 / 50, 0⟩
def revWeak (e : K) : Phase K := ⟨18 / 25, 9 / 50, 4 / 45, 1 / 90, e⟩

theorem reversed_escape_returns_work (e : K) :
    Closed 2 (Two revStrong (revWeak e) first) (two (329 / 450) (121 / 450))
      ∧ sum 2 (fun t => (Two revStrong (revWeak e) first t).made (two (329 / 450) (121 / 450) t)) = 1111 / 2250
      ∧ work 2 (Two revStrong (revWeak e) first) (two (329 / 450) (121 / 450)) = -(104 / 225 * e)
      ∧ (revStrong : Phase K).steady = 31 / 500 ∧ (revWeak e).steady = 31 / 500 := by
  have v1 : (revStrong : Phase K).Valid := by
    simp only [Phase.Valid, Phase.rate, Phase.fill, Phase.empty, revStrong]; grind
  have v2 : (revWeak e).Valid := by
    simp only [Phase.Valid, Phase.rate, Phase.fill, Phase.empty, revWeak]; grind
  have t := two_tick (a := 329 / 450) (b := 121 / 450) v1 v2
    (by simp only [Phase.next, Phase.fill, Phase.empty, revStrong]; grind)
    (by simp only [Phase.next, Phase.fill, Phase.empty, revWeak]; grind)
  refine ⟨t.1, t.2.1.trans ?_, t.2.2.trans ?_, ?_, ?_⟩
  · simp only [Phase.made, revStrong, revWeak]; grind
  · simp only [revStrong, revWeak]; grind
  · simp only [Phase.steady, Phase.rate, Phase.fill, Phase.empty, revStrong]; grind
  · simp only [Phase.steady, Phase.rate, Phase.fill, Phase.empty, revWeak]; grind

/-- Reservoirs in equilibrium: both static regimes make nothing, the switched run makes `4/15` per cycle
and pays `e/3`. The two channels need different barrier factors, as `no_pumping` requires. -/
def pumpIn : Phase K := ⟨3 / 5, 3 / 10, 1 / 30, 1 / 15, 0⟩
def pumpOut (e : K) : Phase K := ⟨1 / 30, 1 / 15, 3 / 5, 3 / 10, e⟩

theorem equilibrium_pump (e : K) :
    Closed 2 (Two pumpIn (pumpOut e) first) (two (1 / 3) (2 / 3))
      ∧ sum 2 (fun t => (Two pumpIn (pumpOut e) first t).made (two (1 / 3) (2 / 3) t)) = 4 / 15
      ∧ work 2 (Two pumpIn (pumpOut e) first) (two (1 / 3) (2 / 3)) = 1 / 3 * e
      ∧ (pumpIn : Phase K).steady = 0 ∧ (pumpOut e).steady = 0 := by
  have v1 : (pumpIn : Phase K).Valid := by
    simp only [Phase.Valid, Phase.rate, Phase.fill, Phase.empty, pumpIn]; grind
  have v2 : (pumpOut e).Valid := by
    simp only [Phase.Valid, Phase.rate, Phase.fill, Phase.empty, pumpOut]; grind
  have t := two_tick (a := 1 / 3) (b := 2 / 3) v1 v2
    (by simp only [Phase.next, Phase.fill, Phase.empty, pumpIn]; grind)
    (by simp only [Phase.next, Phase.fill, Phase.empty, pumpOut]; grind)
  refine ⟨t.1, t.2.1.trans ?_, t.2.2.trans ?_, balanced_steady ?_, balanced_steady ?_⟩
  · simp only [Phase.made, pumpIn, pumpOut]; grind
  · simp only [pumpIn, pumpOut]; grind
  · simp only [Balanced, pumpIn]; grind
  · simp only [Balanced, pumpOut]; grind
end Witness
end FloquetEscape
