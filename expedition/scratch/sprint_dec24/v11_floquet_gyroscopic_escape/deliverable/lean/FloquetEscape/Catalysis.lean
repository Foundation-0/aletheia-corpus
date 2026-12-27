import FloquetEscape.Switching
open Lean.Grind Std
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace FloquetEscape
/-! ## 3. Dynamic catalysis: gain, work and the volcano ceiling

One site is empty or occupied. In each phase the reactant channel fills the site with rate `ap` and
empties it with rate `am`; the product channel empties it with rate `bp` and refills it with rate `bm`.
`E` is the binding energy of the occupied site in that phase. Time advances in ticks. -/

section Catalysis
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

structure Phase (K : Type) where
  ap : K
  am : K
  bp : K
  bm : K
  E : K
deriving DecidableEq

namespace Phase
def fill (p : Phase K) : K := p.ap + p.bm
def empty (p : Phase K) : K := p.am + p.bp
def rate (p : Phase K) : K := p.fill + p.empty
/-- Occupancy after one tick. -/
def next (p : Phase K) (h : K) : K := h + p.fill * (1 - h) - p.empty * h
/-- Net product made in one tick. -/
def made (p : Phase K) (h : K) : K := p.bp * h - p.bm * (1 - h)
/-- Net reactant used in one tick. -/
def used (p : Phase K) (h : K) : K := p.ap * (1 - h) - p.am * h
/-- Steady occupancy, steady turnover, and share of the exchange that goes through the product channel. -/
def occ (p : Phase K) : K := p.fill / p.rate
def steady (p : Phase K) : K := (p.ap * p.bp - p.am * p.bm) / p.rate
def share (p : Phase K) : K := (p.bp + p.bm) / p.rate
/-- Rates are probabilities per tick and the site does exchange. -/
def Valid (p : Phase K) : Prop :=
  0 ≤ p.ap ∧ 0 ≤ p.am ∧ 0 ≤ p.bp ∧ 0 ≤ p.bm ∧ 0 < p.rate ∧ p.rate ≤ 1

theorem next_occ {p : Phase K} (h : 0 < p.rate) (t : K) : t - p.next t = p.rate * (t - p.occ) := by
  have := mul_div_self (b := p.fill) h
  simp only [next, occ]
  rw [show p.rate * (t - p.fill / p.rate) = p.rate * t - p.rate * (p.fill / p.rate) by grind, this]
  simp only [rate]; grind

/-- **Tick identity.** Product made in a tick is the steady turnover of that phase plus the channel
share times the occupancy lost in the tick. -/
theorem made_tick {p : Phase K} (h : 0 < p.rate) (t : K) :
    p.made t = p.steady + p.share * (t - p.next t) := by
  have a := mul_div_self (b := p.ap * p.bp - p.am * p.bm) h
  have b := mul_div_self (b := p.bp + p.bm) h
  have z : p.rate ≠ 0 := by grind
  have key : p.rate * (p.made t) = p.rate * (p.steady + p.share * (t - p.next t)) := by
    have e : p.rate * (p.steady + p.share * (t - p.next t))
        = p.rate * p.steady + (p.rate * p.share) * (t - p.next t) := by grind
    rw [e, steady, share, a, b]
    simp only [made, next, rate, fill, empty]; grind
  grind

theorem used_tick (p : Phase K) (t : K) : p.used t = p.made t - (t - p.next t) := by
  simp only [used, made, next, fill, empty]; grind

theorem steady_state {p : Phase K} (h : 0 < p.rate) : p.next p.occ = p.occ ∧ p.made p.occ = p.steady := by
  have a := next_occ h p.occ
  have b := made_tick h p.occ
  constructor
  · grind
  · rw [b, a]; grind

theorem share_bounds {p : Phase K} (h : p.Valid) : 0 ≤ p.share ∧ p.share ≤ 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  constructor
  · exact div_nonneg (by grind) h5
  · have a := mul_div_self (b := p.bp + p.bm) h5
    have b : 0 ≤ p.rate * (1 - p.share) := by
      rw [show p.rate * (1 - p.share) = p.rate - p.rate * ((p.bp + p.bm) / p.rate) by simp only [share]; grind, a]
      simp only [rate, fill, empty]; grind
    have := nonneg_of_mul_nonneg h5 b
    grind
end Phase

/-- A closed run of `N` ticks: `p t` is the phase used in tick `t`, `h t` the occupancy before it. -/
structure Closed (N : Nat) (p : Nat → Phase K) (h : Nat → K) : Prop where
  valid : ∀ t, t < N → (p t).Valid
  step : ∀ t, t < N → h (t + 1) = (p t).next (h t)
  close : h N = h 0

/-- Work done on the site by changing the binding energy between ticks. After the last tick the
energy returns to that of the first. -/
def work (N : Nat) (p : Nat → Phase K) (h : Nat → K) : K :=
  sum N fun t => ((if t + 1 = N then p 0 else p (t + 1)).E - (p t).E) * h (t + 1)

/-- Summation by parts: work is the energy of each phase times the occupancy lost in it. -/
theorem work_by_parts {N : Nat} {p : Nat → Phase K} {h : Nat → K} (c : h N = h 0) :
    work N p h = sum N fun t => (p t).E * (h t - h (t + 1)) := by
  have key : ∀ n, n < N → sum n (fun t => ((if t + 1 = N then p 0 else p (t + 1)).E - (p t).E) * h (t + 1))
      = sum n (fun t => (p t).E * (h t - h (t + 1))) + (p n).E * h n - (p 0).E * h 0 := by
    intro n
    induction n with
    | zero => intro _; show (0 : K) = 0 + _ - _; grind
    | succ n ih =>
      intro hn
      show sum n _ + _ = (sum n _ + _) + _ - _
      rw [ih (by omega)]
      dsimp only
      rw [ite_eq_right (by omega : ¬ n + 1 = N)]
      grind
  match N with
  | 0 => rfl
  | n + 1 =>
    show sum n _ + _ = sum n _ + _
    rw [key n (by omega)]
    dsimp only
    rw [ite_eq_left rfl, c]
    grind

/-- **Gain identity**, for any number of phases in any order: a closed run makes the sum of the steady
turnovers plus the sum of channel share times occupancy lost. -/
theorem gain_identity {N : Nat} {p : Nat → Phase K} {h : Nat → K} (c : Closed N p h) :
    sum N (fun t => (p t).made (h t))
      = sum N (fun t => (p t).steady) + sum N (fun t => (p t).share * (h t - h (t + 1))) := by
  rw [← sum_add]
  exact sum_congr fun t ht => by rw [Phase.made_tick (c.valid t ht).2.2.2.2.1, c.step t ht]

/-- Over a closed run the reactant used equals the product made. -/
theorem used_eq_made {N : Nat} {p : Nat → Phase K} {h : Nat → K} (c : Closed N p h) :
    sum N (fun t => (p t).used (h t)) = sum N (fun t => (p t).made (h t)) := by
  have a := sum_add (fun t => (p t).used (h t)) (fun t => h t - h (t + 1)) N
  rw [telescope, c.close] at a
  have b : sum N (fun t => (p t).used (h t) + (h t - h (t + 1))) = sum N (fun t => (p t).made (h t)) :=
    sum_congr fun t ht => by rw [Phase.used_tick, c.step t ht]; grind
  rw [b] at a; grind

/-- Everything a closed run makes beyond the steady turnovers of its phases. -/
def gain (N : Nat) (p : Nat → Phase K) (h : Nat → K) : K :=
  sum N (fun t => (p t).made (h t)) - sum N (fun t => (p t).steady)

/-! ### Two phases in an arbitrary schedule -/

/-- The run uses only phases `P` (where `s t` is true) and `Q`. -/
def Two (P Q : Phase K) (s : Nat → Bool) : Nat → Phase K := fun t => if s t then P else Q

/-- Occupancy lost in total during the ticks of `Q`. Over a closed run it is regained during `P`. -/
def swing (N : Nat) (s : Nat → Bool) (h : Nat → K) : K :=
  sum N fun t => if s t then 0 else h t - h (t + 1)

theorem two_sum {N : Nat} {h : Nat → K} (c : h N = h 0) (s : Nat → Bool) (a b : K) :
    sum N (fun t => (if s t then a else b) * (h t - h (t + 1))) = (b - a) * swing N s h := by
  have t0 := telescope h N
  rw [c] at t0
  have e : sum N (fun t => (if s t then a else b) * (h t - h (t + 1)))
      = sum N (fun t => a * (h t - h (t + 1)) + (b - a) * (if s t then 0 else h t - h (t + 1))) :=
    sum_congr fun t _ => by cases s t <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> grind
  rw [e, sum_add, sum_mul, sum_mul, t0]
  show _ = (b - a) * sum N _
  grind

theorem two_gain {N : Nat} {P Q : Phase K} {s : Nat → Bool} {h : Nat → K} (c : Closed N (Two P Q s) h) :
    gain N (Two P Q s) h = (Q.share - P.share) * swing N s h := by
  rw [gain, gain_identity c, ← two_sum c.close]
  have : sum N (fun t => (Two P Q s t).share * (h t - h (t + 1)))
      = sum N (fun t => (if s t then P.share else Q.share) * (h t - h (t + 1))) :=
    sum_congr fun t _ => by simp only [Two]; cases s t <;> rfl
  rw [this]; grind

theorem two_work {N : Nat} {P Q : Phase K} {s : Nat → Bool} {h : Nat → K} (c : h N = h 0) :
    work N (Two P Q s) h = (Q.E - P.E) * swing N s h := by
  rw [work_by_parts c, ← two_sum c]
  exact sum_congr fun t _ => by simp only [Two]; cases s t <;> rfl

/-- **Gain is proportional to work.** For any schedule of two phases, extra turnover times the energy
swing equals work times the difference of the channel shares. No sign or ordering is assumed. -/
theorem gain_work_law {N : Nat} {P Q : Phase K} {s : Nat → Bool} {h : Nat → K} (c : Closed N (Two P Q s) h) :
    gain N (Two P Q s) h * (Q.E - P.E) = work N (Two P Q s) h * (Q.share - P.share) := by
  rw [two_gain c, two_work c.close]; grind

/-- **Dissipation identity.** The swing times the gap of steady occupancies is a sum of squares, so the
occupancy always moves with the drive. -/
theorem clausius {N : Nat} {P Q : Phase K} {s : Nat → Bool} {h : Nat → K} (c : Closed N (Two P Q s) h) :
    2 * ((P.occ - Q.occ) * swing N s h) = sum N fun t =>
      ((Two P Q s t).rate * (2 - (Two P Q s t).rate))
        * ((h t - (Two P Q s t).occ) * (h t - (Two P Q s t).occ)) := by
  have a := two_sum c.close s P.occ Q.occ
  have b := telescope (fun t => h t * h t) N
  have e := sum_add (fun t => h t * h t - h (t + 1) * h (t + 1))
    (fun t => (-2) * ((if s t then P.occ else Q.occ) * (h t - h (t + 1)))) N
  rw [b, sum_mul, a, c.close] at e
  have f : sum N (fun t => ((Two P Q s t).rate * (2 - (Two P Q s t).rate))
        * ((h t - (Two P Q s t).occ) * (h t - (Two P Q s t).occ)))
      = sum N (fun t => h t * h t - h (t + 1) * h (t + 1)
          + (-2) * ((if s t then P.occ else Q.occ) * (h t - h (t + 1)))) := by
    refine sum_congr fun t ht => ?_
    have o := Phase.next_occ (c.valid t ht).2.2.2.2.1 (h t)
    rw [← c.step t ht] at o
    have g : (if s t then P.occ else Q.occ) = (Two P Q s t).occ := by simp only [Two]; cases s t <;> rfl
    rw [g]
    have : h (t + 1) = h t - (Two P Q s t).rate * (h t - (Two P Q s t).occ) := by grind
    rw [this]; grind
  rw [f, e]; grind

theorem clausius_nonneg {N : Nat} {P Q : Phase K} {s : Nat → Bool} {h : Nat → K}
    (c : Closed N (Two P Q s) h) : 0 ≤ (P.occ - Q.occ) * swing N s h := by
  have := sum_nonneg (n := N) (f := fun t => ((Two P Q s t).rate * (2 - (Two P Q s t).rate))
        * ((h t - (Two P Q s t).occ) * (h t - (Two P Q s t).occ))) fun t ht => by
    have v := c.valid t ht
    exact mul_nonneg (mul_nonneg (Std.le_of_lt v.2.2.2.2.1) (by have := v.2.2.2.2.2; grind)) (sq_nonneg _)
  rw [← clausius c] at this; grind

/-- Without a gap between the steady occupancies nothing moves. -/
theorem swing_eq_zero_of_occ_eq {N : Nat} {P Q : Phase K} {s : Nat → Bool} {h : Nat → K}
    (c : Closed N (Two P Q s) h) (e : P.occ = Q.occ) : swing N s h = 0 := by
  have z := clausius c
  rw [e] at z
  have z' : sum N (fun t => ((Two P Q s t).rate * (2 - (Two P Q s t).rate))
        * ((h t - (Two P Q s t).occ) * (h t - (Two P Q s t).occ))) = 0 := by rw [← z]; grind
  have w := sum_eq_zero (fun t ht => by
    have v := c.valid t ht
    exact mul_nonneg (mul_nonneg (Std.le_of_lt v.2.2.2.2.1) (by have := v.2.2.2.2.2; grind)) (sq_nonneg _)) z'
  refine Eq.trans (sum_congr fun t ht => ?_) (sum_zero N)
  have v := c.valid t ht
  have k : (Two P Q s t).rate * (2 - (Two P Q s t).rate)
      * ((h t - (Two P Q s t).occ) * (h t - (Two P Q s t).occ)) = 0 := w t ht
  have p := mul_pos v.2.2.2.2.1 (show 0 < 2 - (Two P Q s t).rate by have := v.2.2.2.2.2; grind)
  have k2 : (h t - (Two P Q s t).occ) * (h t - (Two P Q s t).occ) = 0 := eq_zero_of_mul p k
  have m : h t - (Two P Q s t).occ = 0 := by grind
  have o := Phase.next_occ v.2.2.2.2.1 (h t)
  rw [← c.step t ht, m] at o
  cases s t <;> simp only [Bool.false_eq_true, ite_true, ite_false]
  rw [o]; grind

/-- `P` binds more strongly and also fills at least as fast and empties at most as fast. This holds
whenever both barriers follow the binding energy with transfer coefficients between 0 and 1. -/
structure Ordered (P Q : Phase K) : Prop where
  energy : P.E < Q.E
  fill : Q.fill ≤ P.fill
  empty : P.empty ≤ Q.empty

theorem Ordered.occ_le {P Q : Phase K} (o : Ordered P Q) (hP : P.Valid) (hQ : Q.Valid) : Q.occ ≤ P.occ := by
  have p := hP.2.2.2.2.1
  have q := hQ.2.2.2.2.1
  refine (le_div_iff p).2 ?_
  have e : Q.occ * P.rate * Q.rate = Q.fill * P.rate := by
    have := mul_div_self (b := Q.fill) q
    simp only [Phase.occ]; grind
  have fq : 0 ≤ Q.fill := by simp only [Phase.fill]; have := hQ.1; have := hQ.2.2.2.1; grind
  have eq : 0 ≤ Q.empty := by simp only [Phase.empty]; have := hQ.2.1; have := hQ.2.2.1; grind
  have a := mul_nonneg fq (show 0 ≤ Q.empty - P.empty by have := o.empty; grind)
  have b := mul_nonneg eq (show 0 ≤ P.fill - Q.fill by have := o.fill; grind)
  have : 0 ≤ Q.rate * (P.fill - Q.occ * P.rate) := by
    have : Q.rate * (P.fill - Q.occ * P.rate) = Q.rate * P.fill - Q.occ * P.rate * Q.rate := by grind
    rw [this, e]; simp only [Phase.rate]; grind
  have := nonneg_of_mul_nonneg q this
  grind

theorem ordered_swing_nonneg {N : Nat} {P Q : Phase K} {s : Nat → Bool} {h : Nat → K}
    (c : Closed N (Two P Q s) h) (hP : P.Valid) (hQ : Q.Valid) (o : Ordered P Q) : 0 ≤ swing N s h := by
  have a := clausius_nonneg c
  have b := o.occ_le hP hQ
  by_cases e : P.occ = Q.occ
  · rw [swing_eq_zero_of_occ_eq c e]; grind
  · exact nonneg_of_mul_nonneg (show 0 < P.occ - Q.occ by grind) a

/-- **Work floor.** With ordered phases the work is nonnegative, and every extra molecule costs at least
the energy swing. -/
theorem work_floor {N : Nat} {P Q : Phase K} {s : Nat → Bool} {h : Nat → K}
    (c : Closed N (Two P Q s) h) (hP : P.Valid) (hQ : Q.Valid) (o : Ordered P Q) :
    0 ≤ work N (Two P Q s) h ∧ (Q.E - P.E) * gain N (Two P Q s) h ≤ work N (Two P Q s) h := by
  have a := ordered_swing_nonneg c hP hQ o
  have e := o.energy
  rw [two_gain c, two_work c.close]
  have b := mul_nonneg (show 0 ≤ Q.E - P.E by grind) a
  have p := Phase.share_bounds hP
  have q := Phase.share_bounds hQ
  have d := mul_nonneg (show 0 ≤ 1 - (Q.share - P.share) by grind) b
  constructor <;> grind

/-- **Escape costs work, strictly.** -/
theorem escape_costs_work {N : Nat} {P Q : Phase K} {s : Nat → Bool} {h : Nat → K}
    (c : Closed N (Two P Q s) h) (hP : P.Valid) (hQ : Q.Valid) (o : Ordered P Q)
    (g : 0 < gain N (Two P Q s) h) : 0 < work N (Two P Q s) h := by
  have := (work_floor c hP hQ o).2
  have := mul_pos (show 0 < Q.E - P.E by have := o.energy; grind) g
  grind

/-- **Zero work means no gain** whenever the two binding energies differ. No ordering is needed. -/
theorem zero_work_no_gain {N : Nat} {P Q : Phase K} {s : Nat → Bool} {h : Nat → K}
    (c : Closed N (Two P Q s) h) (hE : P.E ≠ Q.E) (w : work N (Two P Q s) h = 0) :
    gain N (Two P Q s) h = 0 := by
  have a := gain_work_law c
  rw [w] at a
  have : gain N (Two P Q s) h * (Q.E - P.E) = 0 := by grind
  grind

/-- Consequently a run that beats a common ceiling of its phases has nonzero work. -/
theorem zero_work_below_ceiling {N : Nat} {P Q : Phase K} {s : Nat → Bool} {h : Nat → K} {J : K}
    (c : Closed N (Two P Q s) h) (hE : P.E ≠ Q.E) (w : work N (Two P Q s) h = 0)
    (hP : P.steady ≤ J) (hQ : Q.steady ≤ J) : sum N (fun t => (Two P Q s t).made (h t)) ≤ nat N * J := by
  have g := zero_work_no_gain c hE w
  have a : sum N (fun t => (Two P Q s t).steady) ≤ sum N (fun _ => J) := sum_le fun t _ => by
    simp only [Two]; cases s t <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> assumption
  rw [sum_const] at a
  rw [gain] at g; grind

/-- Turnover above the ceiling is a positive gain, so with ordered phases it is paid for in work. -/
theorem above_ceiling_costs_work {N : Nat} {P Q : Phase K} {s : Nat → Bool} {h : Nat → K} {J : K}
    (c : Closed N (Two P Q s) h) (hP : P.Valid) (hQ : Q.Valid) (o : Ordered P Q)
    (jP : P.steady ≤ J) (jQ : Q.steady ≤ J) (e : nat N * J < sum N (fun t => (Two P Q s t).made (h t))) :
    0 < work N (Two P Q s) h
      ∧ (Q.E - P.E) * (sum N (fun t => (Two P Q s t).made (h t)) - nat N * J) ≤ work N (Two P Q s) h := by
  have a : sum N (fun t => (Two P Q s t).steady) ≤ sum N (fun _ => J) := sum_le fun t _ => by
    simp only [Two]; cases s t <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> assumption
  rw [sum_const] at a
  have g : sum N (fun t => (Two P Q s t).made (h t)) - nat N * J ≤ gain N (Two P Q s) h := by
    rw [gain]; grind
  refine ⟨escape_costs_work c hP hQ o (by grind), ?_⟩
  have := (work_floor c hP hQ o).2
  have := mul_le_mul_left (show 0 ≤ Q.E - P.E by have := o.energy; grind) g
  grind

/-! ### Reservoirs in equilibrium -/

/-- Reactant and product at equal chemical potential: detailed balance around the cycle. -/
def Balanced (p : Phase K) : Prop := p.ap * p.bp = p.am * p.bm

theorem balanced_steady {p : Phase K} (h : Balanced p) : p.steady = 0 := by
  rw [Phase.steady, h]; grind

/-- With reservoirs in equilibrium every static regime makes nothing, and any net product made by
switching between ordered phases is bought with work. -/
theorem equilibrium_turnover_costs_work {N : Nat} {P Q : Phase K} {s : Nat → Bool} {h : Nat → K}
    (c : Closed N (Two P Q s) h) (hP : P.Valid) (hQ : Q.Valid) (o : Ordered P Q)
    (bP : Balanced P) (bQ : Balanced Q) :
    (Q.E - P.E) * sum N (fun t => (Two P Q s t).made (h t)) ≤ work N (Two P Q s) h := by
  have a : sum N (fun t => (Two P Q s t).steady) = 0 := by
    rw [← sum_zero N]
    exact sum_congr fun t _ => by
      simp only [Two]; cases s t
      · exact balanced_steady bQ
      · exact balanced_steady bP
  have := (work_floor c hP hQ o).2
  rw [gain, a] at this; grind
end Catalysis
end FloquetEscape
