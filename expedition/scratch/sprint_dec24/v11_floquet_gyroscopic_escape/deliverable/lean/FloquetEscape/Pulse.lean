import FloquetEscape.Volcano
open Lean.Grind Std
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace FloquetEscape
/-! ## 4. Pulsed driving: curvature decides the sign, memory decides the size -/

section Pulse
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

def Convex (f : K → K) : Prop :=
  ∀ x y a b : K, 0 ≤ a → 0 ≤ b → a + b = 1 → f (a * x + b * y) ≤ a * f x + b * f y

/-- A waveform of `n` levels: level `j i` is held for the fraction `w i` of the period. -/
structure Wave (n : Nat) (w : Nat → K) : Prop where
  nonneg : ∀ i, i < n → 0 ≤ w i
  total : sum n w = 1

/-- Time average over the period. -/
def avg (n : Nat) (w f : Nat → K) : K := sum n fun i => w i * f i

theorem jensen_aux {f : K → K} (H : Convex f) {w x : Nat → K} : ∀ {n : Nat}, (∀ i, i < n → 0 ≤ w i) →
    0 < sum n w → sum n w * f (avg n w x / sum n w) ≤ avg n w fun i => f (x i)
  | 0, _, h => by change (0 : K) < 0 at h; grind
  | n + 1, hw, h => by
    have a := sum_nonneg fun i hi => hw i (Nat.lt_succ_of_lt hi)
    have b := hw n (Nat.lt_succ_self n)
    change 0 < sum n w + w n at h
    show (sum n w + w n) * f ((avg n w x + w n * x n) / (sum n w + w n)) ≤ avg n w (fun i => f (x i)) + w n * f (x n)
    by_cases z : sum n w = 0
    · have e : avg n w x = 0 := (sum_congr fun i hi => by
        have := sum_eq_zero (fun i hi => hw i (Nat.lt_succ_of_lt hi)) z i hi
        show w i * x i = 0; rw [this]; grind).trans (sum_zero n)
      have e' : avg n w (fun i => f (x i)) = 0 := (sum_congr fun i hi => by
        have := sum_eq_zero (fun i hi => hw i (Nat.lt_succ_of_lt hi)) z i hi
        show w i * f (x i) = 0; rw [this]; grind).trans (sum_zero n)
      have p : w n ≠ 0 := by rw [z] at h; grind
      rw [e, e', z]
      have : (0 + w n * x n) / (0 + w n) = x n := by grind
      rw [this]; grind
    · have p : 0 < sum n w := by grind
      have i := jensen_aux H (fun i hi => hw i (Nat.lt_succ_of_lt hi)) p (x := x)
      generalize sum n w = S at *
      generalize avg n w x = X at *
      generalize avg n w (fun i => f (x i)) = Y at *
      have n1 : S + w n ≠ 0 := by grind
      have k := H (X / S) (x n) (S / (S + w n)) (w n / (S + w n)) (div_nonneg a h) (div_nonneg b h)
        (by have := mul_div_self (b := S) h; have := mul_div_self (b := w n) h; grind)
      have e : S / (S + w n) * (X / S) + w n / (S + w n) * x n = (X + w n * x n) / (S + w n) := by grind
      rw [e] at k
      have k' := mul_le_mul_left (Std.le_of_lt h) k
      have e2 : (S + w n) * (S / (S + w n) * f (X / S) + w n / (S + w n) * f (x n))
          = S * f (X / S) + w n * f (x n) := by grind
      rw [e2] at k'
      grind

/-- **Jensen for waveforms**, over any ordered field. -/
theorem jensen {f : K → K} (H : Convex f) {n : Nat} {w : Nat → K} (W : Wave n w) (j : Nat → K) :
    f (avg n w j) ≤ avg n w fun i => f (j i) := by
  have := jensen_aux H W.nonneg (x := j) (by rw [W.total]; grind)
  rw [W.total] at this
  have e : avg n w j / 1 = avg n w j := by grind
  rw [e] at this; grind

/-- **Exact scope of the no-pulse rule.** Holding the mean level is never more hazardous than pulsing, for
every waveform, exactly when the hazard is convex. -/
theorem no_pulse_iff_convex (f : K → K) :
    (∀ n (w j : Nat → K), Wave n w → f (avg n w j) ≤ avg n w fun i => f (j i)) ↔ Convex f := by
  constructor
  · intro h x y a b ha hb hab
    have k := h 2 (fun i => if i = 0 then a else b) (fun i => if i = 0 then x else y)
      ⟨fun i _ => by split <;> assumption, by show 0 + a + b = 1; grind⟩
    have e1 : avg 2 (fun i => if i = 0 then a else b) (fun i => if i = 0 then x else y) = a * x + b * y := by
      show 0 + a * x + b * y = _; grind
    have e2 : avg 2 (fun i => if i = 0 then a else b) (fun i => f (if i = 0 then x else y)) = a * f x + b * f y := by
      show 0 + a * f x + b * f y = _; grind
    rw [e1] at k
    exact Std.le_trans k (by rw [e2]; exact Std.le_refl _)
  · intro H n w j W; exact jensen H W j

/-- **No-pulse theorem.** If the hazard is convex and `best` is the largest steady level within the budget,
no waveform within the same average budget has a larger mean. -/
theorem no_pulse_escape {f : K → K} (H : Convex f) {budget best : K} (hb : ∀ j, f j ≤ budget → j ≤ best)
    {n : Nat} {w : Nat → K} (W : Wave n w) (j : Nat → K) (h : avg n w (fun i => f (j i)) ≤ budget) :
    avg n w j ≤ best := hb _ (Std.le_trans (jensen H W j) h)

theorem avg_linear {n : Nat} {w : Nat → K} (W : Wave n w) (a b : K) (j : Nat → K) :
    avg n w (fun i => a * j i + b) = a * avg n w j + b := by
  have e : avg n w (fun i => a * j i + b) = sum n (fun i => a * (w i * j i) + b * w i) :=
    sum_congr fun i _ => by grind
  rw [e, sum_add, sum_mul, sum_mul, W.total]
  show a * avg n w j + b * 1 = _; grind

/-- **Slack identity.** For the hazard `alpha j^2 + beta j + gamma` pulsing costs exactly `alpha` times the
variance of the waveform. -/
theorem quadratic_slack {n : Nat} {w : Nat → K} (W : Wave n w) (α β γ : K) (j : Nat → K) :
    avg n w (fun i => α * (j i * j i) + β * j i + γ)
      - (α * (avg n w j * avg n w j) + β * avg n w j + γ)
      = α * avg n w fun i => (j i - avg n w j) * (j i - avg n w j) := by
  generalize hm : avg n w j = m
  have e : avg n w (fun i => α * (j i * j i) + β * j i + γ)
      = sum n (fun i => α * (w i * ((j i - m) * (j i - m))) + ((2 * α * m + β) * (w i * j i) + (γ - α * m * m) * w i)) :=
    sum_congr fun i _ => by grind
  have hm' : sum n (fun i => w i * j i) = m := hm
  rw [e, sum_add, sum_add, sum_mul, sum_mul, sum_mul, W.total, hm']
  show α * avg n w _ + _ - _ = _
  grind

/-- The same slack as a sum over pairs of levels. -/
theorem variance_pairs {n : Nat} {w : Nat → K} (W : Wave n w) (j : Nat → K) :
    2 * avg n w (fun i => (j i - avg n w j) * (j i - avg n w j))
      = sum n fun i => sum n fun k => w i * w k * ((j i - j k) * (j i - j k)) := by
  generalize hm : avg n w j = m
  have hm' : sum n (fun i => w i * j i) = m := hm
  have inner : ∀ i, sum n (fun k => w i * w k * ((j i - j k) * (j i - j k)))
      = w i * ((j i - m) * (j i - m)) + w i * avg n w (fun k => (j k - m) * (j k - m)) := fun i => by
    have e : sum n (fun k => w i * w k * ((j i - j k) * (j i - j k)))
        = sum n (fun k => w i * ((j i - m) * (j i - m)) * w k
            + ((-2) * w i * (j i - m) * (w k * j k) + (2 * w i * (j i - m) * m * w k
              + w i * (w k * ((j k - m) * (j k - m)))))) := sum_congr fun k _ => by grind
    rw [e, sum_add, sum_add, sum_add, sum_mul, sum_mul, sum_mul, sum_mul, W.total, hm']
    show _ + (_ + (_ + w i * avg n w _)) = _
    grind
  rw [sum_congr fun i _ => inner i, sum_add]
  have f : sum n (fun i => w i * avg n w (fun k => (j k - m) * (j k - m)))
      = avg n w (fun k => (j k - m) * (j k - m)) := by
    have : sum n (fun i => w i * avg n w (fun k => (j k - m) * (j k - m)))
        = sum n (fun i => avg n w (fun k => (j k - m) * (j k - m)) * w i) := sum_congr fun i _ => by grind
    rw [this, sum_mul, W.total]; grind
  rw [f]
  show _ = avg n w _ + _
  grind

/-- With positive curvature the slack vanishes only for a constant level. -/
theorem slack_zero_iff_constant {n : Nat} {w : Nat → K} (W : Wave n w) {α β γ : K} (ha : 0 < α) (j : Nat → K) :
    avg n w (fun i => α * (j i * j i) + β * j i + γ) = α * (avg n w j * avg n w j) + β * avg n w j + γ
      ↔ ∀ i, i < n → w i ≠ 0 → j i = avg n w j := by
  have s := quadratic_slack W α β γ j
  generalize avg n w j = m at *
  have nn : ∀ i, i < n → 0 ≤ w i * ((j i - m) * (j i - m)) := fun i hi => mul_nonneg (W.nonneg i hi) (sq_nonneg _)
  constructor
  · intro e i hi hw
    have z : α * avg n w (fun i => (j i - m) * (j i - m)) = 0 := by rw [← s, e]; grind
    have z := sum_eq_zero nn (eq_zero_of_mul ha z) i hi
    have := eq_zero_of_mul (show 0 < w i by have := W.nonneg i hi; grind) z
    grind
  · intro h
    have z : avg n w (fun i => (j i - m) * (j i - m)) = 0 := (sum_congr fun i hi => by
      by_cases hw : w i = 0
      · show w i * _ = 0; rw [hw]; grind
      · show w i * ((j i - m) * (j i - m)) = 0; rw [h i hi hw]; grind).trans (sum_zero n)
    rw [z] at s; grind

/-- Positive curvature is convex. -/
theorem quadratic_convex {α β γ : K} (ha : 0 ≤ α) : Convex fun j : K => α * (j * j) + β * j + γ := by
  intro x y a b h1 h2 h3
  have b' : b = 1 - a := by grind
  have := mul_nonneg ha (mul_nonneg (mul_nonneg h1 h2) (sq_nonneg (x - y)))
  subst b'
  grind

/-! ### Balances with a peak limit -/

/-- **Conservation obstruction.** A store `z` gains `j` and recovers by `r z` per tick, for any recovery law
at all. If the store must stay in a safe set on which recovery is at most `R`, then so is the mean drive. The
best steady level already reaches `R`, so a peak limit leaves nothing for pulses to gain. -/
theorem storage_no_escape {N : Nat} {z j : Nat → K} {r : K → K} {R : K} {Safe : K → Prop}
    (step : ∀ t, t < N → z (t + 1) = z t + j t - r (z t)) (close : z N = z 0)
    (safe : ∀ t, t < N → Safe (z t)) (hR : ∀ x, Safe x → r x ≤ R) : sum N j ≤ nat N * R := by
  have a : sum N j = sum N (fun t => r (z t)) := by
    have e : sum N j = sum N (fun t => r (z t) + (-1) * (z t - z (t + 1))) :=
      sum_congr fun t ht => by rw [step t ht]; grind
    rw [e, sum_add, sum_mul, telescope, close]; grind
  rw [a, ← sum_const]
  exact sum_le fun t ht => hR _ (safe t ht)

/-- The balance itself: mean drive equals mean recovery. -/
theorem storage_balance {N : Nat} {z j : Nat → K} {r : K → K}
    (step : ∀ t, t < N → z (t + 1) = z t + j t - r (z t)) (close : z N = z 0) :
    sum N j = sum N fun t => r (z t) := by
  have e : sum N j = sum N (fun t => r (z t) + (-1) * (z t - z (t + 1))) :=
    sum_congr fun t ht => by rw [step t ht]; grind
  rw [e, sum_add, sum_mul, telescope, close]; grind

/-! ### Escape by saturation, with its exact limit -/

/-- **Chord limit.** If on `[0, J]` the hazard lies above its chord from the origin, the mean level is at most
`J` times the mean hazard over the hazard at `J`. -/
theorem chord_limit {f : K → K} {J : K} (hc : ∀ j, 0 ≤ j → j ≤ J → j * f J ≤ J * f j)
    {n : Nat} {w : Nat → K} (W : Wave n w) {j : Nat → K} (hj : ∀ i, i < n → 0 ≤ j i ∧ j i ≤ J) :
    avg n w j * f J ≤ J * avg n w fun i => f (j i) := by
  have a : f J * avg n w j = sum n (fun i => f J * (w i * j i)) := (sum_mul _ _ _).symm
  have b : J * avg n w (fun i => f (j i)) = sum n (fun i => J * (w i * f (j i))) := (sum_mul _ _ _).symm
  have c : sum n (fun i => f J * (w i * j i)) ≤ sum n (fun i => J * (w i * f (j i))) := sum_le fun i hi => by
    have := mul_le_mul_left (W.nonneg i hi) (hc _ (hj i hi).1 (hj i hi).2)
    grind
  rw [← a, ← b] at c; grind

/-- On and off: level `J` for the fraction `D`, rest otherwise. -/
def duty (D : K) : Nat → K := fun i => if i = 0 then D else 1 - D
def onOff (J : K) : Nat → K := fun i => if i = 0 then J else 0

theorem duty_wave {D : K} (h0 : 0 ≤ D) (h1 : D ≤ 1) : Wave 2 (duty D) :=
  ⟨fun i _ => by unfold duty; split <;> grind, by show 0 + D + (1 - D) = 1; grind⟩

theorem duty_avg (D J : K) : avg 2 (duty D) (onOff J) = D * J := by
  show 0 + D * J + (1 - D) * 0 = _; grind

theorem duty_hazard {f : K → K} (h0 : f 0 = 0) (D J : K) :
    avg 2 (duty D) (fun i => f (onOff J i)) = D * f J := by
  show 0 + D * f J + (1 - D) * f 0 = _; rw [h0]; grind

/-- The saturating hazard `j / (1 + j)`. -/
def sat (j : K) : K := j / (1 + j)

theorem sat_mul {j : K} (h : 0 ≤ j) : (1 + j) * sat j = j := mul_div_self (by grind)

theorem sat_chord {J : K} (j : K) (h0 : 0 ≤ j) (h1 : j ≤ J) : j * sat J ≤ J * sat j := by
  have a := sat_mul h0
  have b := sat_mul (show 0 ≤ J by grind)
  have p := mul_pos (show 0 < 1 + j by grind) (show 0 < 1 + J by grind)
  have e : (1 + j) * (1 + J) * (J * sat j - j * sat J) = J * j * (J - j) := by
    have : (1 + j) * (1 + J) * (J * sat j - j * sat J)
        = J * (1 + J) * ((1 + j) * sat j) - j * (1 + j) * ((1 + J) * sat J) := by grind
    rw [this, a, b]; grind
  have := nonneg_of_mul_nonneg p (by rw [e]; exact mul_nonneg (mul_nonneg (by grind) h0) (by grind))
  grind

/-- The duty that uses the whole hazard budget of the steady level `j0`. -/
theorem saturation_duty {j0 J : K} (h0 : 0 < j0) (h1 : j0 < J) :
    let D := j0 * (1 + J) / (J * (1 + j0))
    0 < D ∧ D < 1 ∧ avg 2 (duty D) (fun i => sat (onOff J i)) = sat j0
      ∧ avg 2 (duty D) (onOff J) = j0 * ((1 + J) / (1 + j0)) := by
  have p0 : 0 < 1 + j0 := by grind
  have pJ : 0 < 1 + J := by grind
  have hJ : 0 < J := by grind
  have n1 : (1 : K) + J ≠ 0 := by grind
  have n2 : (1 : K) + j0 ≠ 0 := by grind
  have n3 : J ≠ 0 := by grind
  refine ⟨div_pos (mul_pos h0 pJ) (mul_pos hJ p0), ?_, ?_, ?_⟩
  · refine Std.not_le.1 fun k => ?_
    have := (le_div_iff (mul_pos hJ p0)).1 k
    grind
  · rw [duty_hazard (by simp only [sat]; grind)]
    simp only [sat]; grind
  · rw [duty_avg]; grind

/-- **Saturation escape, exact.** At the average hazard of the steady level `j0` and with peak at most `J`,
every waveform has mean at most `j0 (1 + J) / (1 + j0)`. The on-off waveform with duty
`j0 (1 + J) / (J (1 + j0))` attains it, and the gain factor `(1 + J) / (1 + j0)` exceeds one when `J > j0`. -/
theorem saturation_escape {j0 J : K} (h0 : 0 < j0) (h1 : j0 < J) :
    (∀ n (w j : Nat → K), Wave n w → (∀ i, i < n → 0 ≤ j i ∧ j i ≤ J) →
        avg n w (fun i => sat (j i)) ≤ sat j0 → avg n w j ≤ j0 * ((1 + J) / (1 + j0)))
      ∧ (∃ D : K, 0 < D ∧ D < 1 ∧ avg 2 (duty D) (fun i => sat (onOff J i)) = sat j0
          ∧ avg 2 (duty D) (onOff J) = j0 * ((1 + J) / (1 + j0)))
      ∧ 1 < (1 + J) / (1 + j0) := by
  have p0 : 0 < 1 + j0 := by grind
  have pJ : 0 < 1 + J := by grind
  have hJ : 0 < J := by grind
  have a := sat_mul (Std.le_of_lt h0)
  have b := sat_mul (Std.le_of_lt hJ)
  have q := mul_div_self (b := 1 + J) p0
  refine ⟨fun n w j W hj hh => ?_, ⟨_, saturation_duty h0 h1⟩, (lt_div_iff p0).2 (by grind)⟩
  have c := chord_limit (f := sat) sat_chord W hj
  generalize avg n w j = m at *
  generalize avg n w (fun i => sat (j i)) = g at *
  generalize (1 + J) / (1 + j0) = G at *
  have c1 := mul_le_mul_left (Std.le_of_lt pJ) c
  have c2 : (1 + J) * (m * sat J) = m * J := by
    have : (1 + J) * (m * sat J) = m * ((1 + J) * sat J) := by grind
    rw [this, b]
  have c3 := mul_le_mul_left (mul_nonneg (Std.le_of_lt pJ) (Std.le_of_lt hJ)) hh
  have c4 : (1 + J) * J * sat j0 = J * (j0 * G) := by
    have : (1 + J) * J * sat j0 = J * (G * ((1 + j0) * sat j0)) := by rw [← q]; grind
    rw [this, a]; grind
  have : 0 ≤ J * (j0 * G - m) := by grind
  have := nonneg_of_mul_nonneg hJ this
  grind

/-! ### Memory: a relaxing store in front of the hazard -/

/-- The store keeps the fraction `l` of itself and takes the rest from the drive. -/
structure Relax (N : Nat) (l : K) (j z : Nat → K) : Prop where
  l0 : 0 ≤ l
  l1 : l < 1
  step : ∀ t, t < N → z (t + 1) = l * z t + (1 - l) * j t
  close : z N = z 0

theorem relax_mean {N : Nat} {l : K} {j z : Nat → K} (R : Relax N l j z) : sum N z = sum N j := by
  have t := telescope z N
  rw [R.close] at t
  have e : sum N (fun t => z t - z (t + 1)) = sum N (fun t => (1 - l) * (z t + (-1) * j t)) :=
    sum_congr fun t ht => by rw [R.step t ht]; grind
  rw [e, sum_mul, sum_add, sum_mul] at t
  have := eq_zero_of_mul (show 0 < 1 - l by have := R.l1; grind) (show _ = (0 : K) by rw [t]; grind)
  grind

/-- **Memory only shrinks the ripple**, by an exact amount. -/
theorem relax_energy {N : Nat} {l : K} {j z : Nat → K} (R : Relax N l j z) (m : K) :
    sum N (fun t => (z t - m) * (z t - m)) + l * sum N (fun t => (z t - j t) * (z t - j t))
      = sum N fun t => (j t - m) * (j t - m) := by
  have t := telescope (fun t => (z t - m) * (z t - m)) N
  rw [R.close] at t
  have e : sum N (fun t => (z t - m) * (z t - m) - (z (t + 1) - m) * (z (t + 1) - m))
      = sum N (fun t => (1 - l) * (((z t - m) * (z t - m) + l * ((z t - j t) * (z t - j t)))
          + (-1) * ((j t - m) * (j t - m)))) :=
    sum_congr fun t ht => by rw [R.step t ht]; grind
  rw [e, sum_mul, sum_add, sum_add, sum_mul, sum_mul] at t
  have := eq_zero_of_mul (show 0 < 1 - l by have := R.l1; grind) (show _ = (0 : K) by rw [t]; grind)
  grind

theorem uniform_wave {N : Nat} (h : 0 < N) : Wave N fun _ => (nat N : K)⁻¹ := by
  have p := nat_pos (K := K) h
  exact ⟨fun _ _ => Std.le_of_lt (inv_pos p), by rw [sum_const]; grind⟩

/-- **Curvature decides the sign for every waveform and every memory.** A convex hazard behind any
relaxing store is never lowered by pulsing. -/
theorem relax_no_escape {N : Nat} (hN : 0 < N) {l : K} {j z : Nat → K} (R : Relax N l j z) {f : K → K}
    (H : Convex f) :
    f (avg N (fun _ => (nat N)⁻¹) j) ≤ avg N (fun _ => (nat N)⁻¹) fun t => f (z t) := by
  have k := jensen H (uniform_wave hN) z
  have e : avg N (fun _ => (nat N : K)⁻¹) z = avg N (fun _ => (nat N : K)⁻¹) j := by
    show sum N _ = sum N _; rw [sum_mul, sum_mul, relax_mean R]
  rw [e] at k; exact k

/-- And a concave hazard is never raised by pulsing. -/
theorem relax_escape {N : Nat} (hN : 0 < N) {l : K} {j z : Nat → K} (R : Relax N l j z) {f : K → K}
    (H : Convex fun x => -f x) :
    avg N (fun _ => (nat N)⁻¹) (fun t => f (z t)) ≤ f (avg N (fun _ => (nat N)⁻¹) j) := by
  have k := relax_no_escape hN R H
  have e : avg N (fun _ => (nat N : K)⁻¹) (fun t => -f (z t)) = (-1) * avg N (fun _ => (nat N : K)⁻¹) (fun t => f (z t)) := by
    show sum N _ = _ * sum N _; rw [← sum_mul]; exact sum_congr fun t _ => by grind
  rw [e] at k; grind

/-- The square wave `J, 0, J, 0, ...` seen through the store: peak `J / (1 + l)`, trough `l J / (1 + l)`. -/
theorem square_wave {l J : K} (h0 : 0 ≤ l) (h1 : l < 1) :
    Relax 2 l (fun t => if t = 0 then J else 0) (fun t => if t = 1 then J / (1 + l) else l * J / (1 + l)) := by
  have : (1 : K) + l ≠ 0 := by grind
  refine ⟨h0, h1, fun t ht => ?_, rfl⟩
  match t with
  | 0 => show J / (1 + l) = l * (l * J / (1 + l)) + (1 - l) * J; grind
  | 1 => show l * J / (1 + l) = l * (J / (1 + l)) + (1 - l) * 0; grind

/-- **Curvature sets the sign, memory sets the size.** For the hazard `alpha z^2 + beta z` the square wave
changes the mean hazard by exactly `alpha ((1 - l)/(1 + l))^2 (J/2)^2`. The factor tends to one without memory
and to zero with long memory; its sign never changes. -/
theorem square_wave_quadratic {l J : K} (h0 : 0 ≤ l) (α β : K) :
    (α * (J / (1 + l) * (J / (1 + l))) + β * (J / (1 + l))
        + (α * (l * J / (1 + l) * (l * J / (1 + l))) + β * (l * J / (1 + l)))) / 2
      - (α * (J / 2 * (J / 2)) + β * (J / 2))
      = α * (((1 - l) / (1 + l)) * ((1 - l) / (1 + l))) * (J / 2 * (J / 2)) := by
  have : (1 : K) + l ≠ 0 := by grind
  grind

/-- For the saturating hazard and mean level `m`, pulsing through the store lowers the mean hazard by
exactly `(m g)^2 / ((1 + m)((1 + m)^2 - (m g)^2))`, where `g = (1 - l)/(1 + l)`. -/
theorem square_wave_saturating {m g : K} (hm : 0 < m) (h0 : 0 < g) (h1 : g ≤ 1) :
    sat m - (sat (m * (1 + g)) + sat (m * (1 - g))) / 2
      = m * g * (m * g) / ((1 + m) * ((1 + m) * (1 + m) - m * g * (m * g)))
    ∧ (sat (m * (1 + g)) + sat (m * (1 - g))) / 2 < sat m := by
  have a := mul_pos hm h0
  have b := mul_nonneg (Std.le_of_lt hm) (show 0 ≤ 1 - g by grind)
  have p1 : 0 < 1 + m * (1 + g) := by grind
  have p2 : 0 < 1 + m * (1 - g) := by grind
  have p : 0 < (1 + m) * (1 + m) - m * g * (m * g) := by have := mul_pos p1 p2; grind
  have q := mul_pos (show 0 < 1 + m by grind) p
  have e : sat m - (sat (m * (1 + g)) + sat (m * (1 - g))) / 2
      = m * g * (m * g) / ((1 + m) * ((1 + m) * (1 + m) - m * g * (m * g))) := by
    have s0 := sat_mul (Std.le_of_lt hm)
    have s1 := sat_mul (show 0 ≤ m * (1 + g) by grind)
    have s2 := sat_mul b
    have d := mul_div_self (b := m * g * (m * g)) q
    generalize m * g * (m * g) / ((1 + m) * ((1 + m) * (1 + m) - m * g * (m * g))) = X at *
    generalize sat m = x at *
    generalize sat (m * (1 + g)) = y at *
    generalize sat (m * (1 - g)) = z at *
    have f : (1 + m) * ((1 + m) * (1 + m) - m * g * (m * g)) = (1 + m) * ((1 + m * (1 + g)) * (1 + m * (1 - g))) := by grind
    have k : (1 + m) * ((1 + m * (1 + g)) * (1 + m * (1 - g))) * (2 * (x - (y + z) / 2) - 2 * X) = 0 := by
      have : (1 + m) * ((1 + m * (1 + g)) * (1 + m * (1 - g))) * (2 * (x - (y + z) / 2) - 2 * X)
          = 2 * ((1 + m * (1 + g)) * (1 + m * (1 - g))) * ((1 + m) * x)
            - (1 + m) * (1 + m * (1 - g)) * ((1 + m * (1 + g)) * y)
            - (1 + m) * (1 + m * (1 + g)) * ((1 + m * (1 - g)) * z)
            - 2 * ((1 + m) * ((1 + m) * (1 + m) - m * g * (m * g)) * X) := by rw [f]; grind
      rw [this, s0, s1, s2, d]; grind
    have := eq_zero_of_mul (by rw [← f]; exact q) k
    grind
  refine ⟨e, ?_⟩
  have := div_pos (mul_pos a a) q
  rw [← e] at this; grind

/-! ### One pulse, two verdicts -/

/-- **Mean limit or peak limit.** The store recovers by `z^2`. The run `z = 0, 1, 0, 1, ...` driven by
`j = 1, 0, 1, 0, ...` has mean drive `1/2`. At its mean store `1/2` steady operation carries `1/4`, so against a
mean limit the pulse wins by the factor `2`, which is the chord limit. Against the peak limit `z ≤ 1` steady
operation carries `1` and the same pulse loses. -/
theorem one_pulse_two_verdicts :
    let z : Nat → K := fun t => if t = 1 then 1 else 0
    let j : Nat → K := fun t => if t = 0 then 1 else 0
    (∀ t, t < 2 → z (t + 1) = z t + j t - z t * z t) ∧ z 2 = z 0
      ∧ sum 2 j = 1 ∧ sum 2 z = 1
      ∧ (1 / 2 : K) * (1 / 2) < 1 / 2 ∧ (1 / 2 : K) < 1 * 1 := by
  refine ⟨fun t ht => ?_, rfl, ?_, ?_, ?_, ?_⟩
  · match t with
    | 0 => show (1 : K) = 0 + 1 - 0 * 0; grind
    | 1 => show (0 : K) = 1 + 0 - 1 * 1; grind
  · show (0 : K) + 1 + 0 = 1; grind
  · show (0 : K) + 0 + 1 = 1; grind
  · grind
  · grind
end Pulse
end FloquetEscape
