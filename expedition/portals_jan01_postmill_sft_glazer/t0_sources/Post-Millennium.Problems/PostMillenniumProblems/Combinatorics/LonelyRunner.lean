/-
Copyright (c) 2026 Stratum Research Group. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Charles Mynhardt
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.WLOG

/-!
# Lonely Runner Conjecture (Problem 10)

Formalizes `LonelyRunnerConjecture` with `k ≥ 1` moving runners (non-zero, distinct
integer speeds) and a stationary observer at `0`: there exists a single time `t : ℝ`
such that every moving runner is at circle distance at least `1 / (k + 1)` from `0`.
Proves (`sorry`-free):
1. `lonelyRunner_one`: the `k = 1` moving runner (2 total runners) case.
-/

namespace PostMillenniumProblems.Combinatorics

/-- **Lonely Runner Conjecture:** for `k ≥ 1` moving runners with distinct non-zero
integer speeds (and a stationary observer at `0`), there exists a single time `t` at which
every moving runner is at circle distance at least `1 / (k + 1)` from `0`. -/
def LonelyRunnerConjecture : Prop :=
  ∀ (k : ℕ), 1 ≤ k → ∀ (v : Fin k → ℤ),
    (∀ i : Fin k, v i ≠ 0) → Function.Injective v →
    ∃ t : ℝ, ∀ i : Fin k, ∀ n : ℤ,
      (1 : ℝ) / (k + 1) ≤ |t * (v i : ℝ) - (n : ℝ)|

/-- The `k = 1` moving runner (2 total runners) case of the Lonely Runner Conjecture. -/
theorem lonelyRunner_one (v : Fin 1 → ℤ) (hv0 : ∀ i : Fin 1, v i ≠ 0) :
    ∃ t : ℝ, ∀ i : Fin 1, ∀ n : ℤ,
      (1 : ℝ) / ((1 : ℕ) + 1) ≤ |t * (v i : ℝ) - (n : ℝ)| := by
  refine ⟨1 / (2 * (v 0 : ℝ)), fun i n => ?_⟩
  have hi : i = 0 := Fin.ext (by omega)
  subst hi
  have hne : (v 0 : ℝ) ≠ 0 := by exact_mod_cast hv0 0
  have hmul : 1 / (2 * (v 0 : ℝ)) * (v 0 : ℝ) = 1 / 2 := by field_simp
  rw [hmul]
  norm_num
  rcases le_or_gt n 0 with hn | hn
  · have : (n : ℝ) ≤ 0 := by exact_mod_cast hn
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [abs_of_nonpos (by linarith)]
    linarith

private lemma dist_ge_third_of_mem_Icc {x : ℝ} (h1 : 1 / 3 ≤ x) (h2 : x ≤ 2 / 3) (n : ℤ) :
    (1 : ℝ) / 3 ≤ |x - (n : ℝ)| := by
  rcases le_or_gt n 0 with hn | hn
  · have : (n : ℝ) ≤ 0 := by exact_mod_cast hn
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [abs_of_nonpos (by linarith)]
    linarith

private lemma exists_dist_ge_third_in_interval {L R : ℝ} (hLR : 2 / 3 ≤ R - L) :
    ∃ x : ℝ, L ≤ x ∧ x ≤ R ∧ ∀ n : ℤ, (1 : ℝ) / 3 ≤ |x - (n : ℝ)| := by
  by_cases hL : ∀ n : ℤ, (1 : ℝ) / 3 ≤ |L - (n : ℝ)|
  · exact ⟨L, le_rfl, by linarith, hL⟩
  · push Not at hL
    obtain ⟨m, hm⟩ := hL
    have hm1 : (m : ℝ) - 1 / 3 < L := by
      rcases abs_lt.mp hm with ⟨h1, _⟩; linarith
    have hm2 : L < (m : ℝ) + 1 / 3 := by
      rcases abs_lt.mp hm with ⟨_, h2⟩; linarith
    refine ⟨(m : ℝ) + 1 / 3, by linarith, by linarith, fun n => ?_⟩
    have h_eq : (m : ℝ) + 1 / 3 - (n : ℝ) = ((m - n : ℤ) : ℝ) + 1 / 3 := by
      push_cast; ring
    rw [h_eq]
    rcases le_or_gt (m - n) 0 with hmn | hmn
    · rcases eq_or_lt_of_le hmn with h0 | hlt
      · rw [h0]; simp
      · have : ((m - n : ℤ) : ℝ) ≤ -1 := by
          have : m - n ≤ -1 := by omega
          exact_mod_cast this
        rw [abs_of_nonpos (by linarith)]; linarith
    · have : (1 : ℝ) ≤ ((m - n : ℤ) : ℝ) := by exact_mod_cast hmn
      rw [abs_of_nonneg (by linarith)]; linarith

/-- The `k = 2` moving runners (3 total runners) case of the Lonely Runner Conjecture. -/
theorem lonelyRunner_two (v : Fin 2 → ℤ) (hv0 : ∀ i : Fin 2, v i ≠ 0) :
    ∃ t : ℝ, ∀ i : Fin 2, ∀ n : ℤ,
      (1 : ℝ) / ((2 : ℕ) + 1) ≤ |t * (v i : ℝ) - (n : ℝ)| := by
  have h_abs_sign : ∀ (t x : ℝ) (n : ℤ),
      |t * (-x) - (n : ℝ)| = |t * x - ((-n : ℤ) : ℝ)| := by
    intro t x n
    have h1 : t * (-x) - (n : ℝ) = -(t * x - ((-n : ℤ) : ℝ)) := by
      push_cast; ring
    rw [h1, abs_neg]
  have h_two_pos : ∀ (a b : ℕ), 1 ≤ a → 1 ≤ b →
      ∃ t : ℝ, (∀ n : ℤ, (1 : ℝ) / 3 ≤ |t * (a : ℝ) - (n : ℝ)|) ∧
               (∀ n : ℤ, (1 : ℝ) / 3 ≤ |t * (b : ℝ) - (n : ℝ)|) := by
    intro a b ha hb
    wlog hab : b ≤ a generalizing a b
    · obtain ⟨t, ht1, ht2⟩ := this b a hb ha (by omega)
      exact ⟨t, ht2, ht1⟩
    have haR : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have hbR : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    have habR : (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast hab
    by_cases h2b : a ≤ 2 * b
    · have h2bR : (a : ℝ) ≤ 2 * (b : ℝ) := by exact_mod_cast h2b
      refine ⟨1 / ((a : ℝ) + (b : ℝ)), fun n => ?_, fun n => ?_⟩
      · apply dist_ge_third_of_mem_Icc
        · rw [one_div_mul_eq_div, le_div_iff₀ (by linarith)]; linarith
        · rw [one_div_mul_eq_div, div_le_iff₀ (by linarith)]; linarith
      · apply dist_ge_third_of_mem_Icc
        · rw [one_div_mul_eq_div, le_div_iff₀ (by linarith)]; linarith
        · rw [one_div_mul_eq_div, div_le_iff₀ (by linarith)]; linarith
    · have h2bR : 2 * (b : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 2 * b < a)
      have hLR : 2 / 3 ≤ (2 * (a : ℝ)) / (3 * (b : ℝ)) - (a : ℝ) / (3 * (b : ℝ)) := by
        have : (2 * (a : ℝ)) / (3 * (b : ℝ)) - (a : ℝ) / (3 * (b : ℝ)) = (a : ℝ) / (3 * (b : ℝ)) := by ring
        rw [this, le_div_iff₀ (by linarith)]
        linarith
      obtain ⟨x, hxL, hxR, hx⟩ := exists_dist_ge_third_in_interval hLR
      refine ⟨x / (a : ℝ), fun n => ?_, fun n => ?_⟩
      · have hmul : (x / (a : ℝ)) * (a : ℝ) = x := by field_simp
        rw [hmul]; exact hx n
      · apply dist_ge_third_of_mem_Icc
        · rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
          have : (a : ℝ) / (3 * (b : ℝ)) ≤ x := hxL
          rw [div_le_iff₀ (by linarith)] at this
          linarith
        · rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
          have : x ≤ 2 * (a : ℝ) / (3 * (b : ℝ)) := hxR
          rw [le_div_iff₀ (by linarith)] at this
          linarith
  obtain ⟨t, ht0, ht1⟩ := h_two_pos (v 0).natAbs (v 1).natAbs
    (Int.natAbs_pos.mpr (hv0 0)) (Int.natAbs_pos.mpr (hv0 1))
  refine ⟨t, fun i n => ?_⟩
  norm_num
  match i with
  | ⟨0, _⟩ =>
    change (1 : ℝ) / 3 ≤ |t * (v 0 : ℝ) - (n : ℝ)|
    rcases Int.natAbs_eq (v 0) with h | h
    · have h' : (v 0 : ℝ) = ((v 0).natAbs : ℝ) := by rw [h]; simp
      rw [h']; exact ht0 n
    · have h' : (v 0 : ℝ) = -((v 0).natAbs : ℝ) := by exact_mod_cast h
      rw [h', h_abs_sign]; exact ht0 (-n)
  | ⟨1, _⟩ =>
    change (1 : ℝ) / 3 ≤ |t * (v 1 : ℝ) - (n : ℝ)|
    rcases Int.natAbs_eq (v 1) with h | h
    · have h' : (v 1 : ℝ) = ((v 1).natAbs : ℝ) := by rw [h]; simp
      rw [h']; exact ht1 n
    · have h' : (v 1 : ℝ) = -((v 1).natAbs : ℝ) := by exact_mod_cast h
      rw [h', h_abs_sign]; exact ht1 (-n)

/-- Package a ratio with a possibly negative denominator as `p / q` with `q > 0`. -/
private lemma ratio_of_mul {t : ℝ} {p q : ℤ} (hq : q ≠ 0) (h : t * (q : ℝ) = (p : ℝ)) :
    ∃ p' q' : ℤ, 0 < q' ∧ (p' : ℝ) / (q' : ℝ) = t := by
  rcases lt_trichotomy q 0 with hlt | heq | hgt
  · have hq' : ((-q : ℤ)) ≠ 0 := by omega
    refine ⟨-p, -q, by omega, ?_⟩
    rw [div_eq_iff (by exact_mod_cast hq')]
    push_cast
    rw [mul_neg, h]
  · exact absurd heq hq
  · refine ⟨p, q, hgt, ?_⟩
    rw [div_eq_iff (by exact_mod_cast hq)]
    exact h.symm

/-- If `t * v` is at exact distance `1/(k+1)` from an integer, then `t` is rational. -/
private lemma rat_of_abs_eq {k : ℕ} {v : ℤ} (hv : v ≠ 0) {t : ℝ} {n : ℤ}
    (h : |t * (v : ℝ) - (n : ℝ)| = 1 / ((k : ℝ) + 1)) :
    ∃ p q : ℤ, 0 < q ∧ (p : ℝ) / (q : ℝ) = t := by
  have hk1 : ((k : ℤ) + 1) ≠ 0 := by omega
  have hq : ((k : ℤ) + 1) * v ≠ 0 := mul_ne_zero hk1 (by exact_mod_cast hv)
  have hcpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  have hmul : ((k : ℝ) + 1) * (1 / ((k : ℝ) + 1)) = 1 := by field_simp
  have key : ∀ s : ℝ, t * (v : ℝ) = (n : ℝ) + s → s = 1 / ((k : ℝ) + 1) →
      t * ((((k : ℤ) + 1) * v : ℤ) : ℝ) = ((((k : ℤ) + 1) * n + 1 : ℤ) : ℝ) := by
    intro s hs hs'
    subst hs'
    push_cast
    nlinarith [hs, hmul]
  have key2 : ∀ s : ℝ, t * (v : ℝ) = (n : ℝ) + s → s = -(1 / ((k : ℝ) + 1)) →
      t * ((((k : ℤ) + 1) * v : ℤ) : ℝ) = ((((k : ℤ) + 1) * n - 1 : ℤ) : ℝ) := by
    intro s hs hs'
    subst hs'
    push_cast
    nlinarith [hs, hmul]
  rcases (abs_eq hcpos.le).mp h with h | h
  · have hs : t * (v : ℝ) = (n : ℝ) + 1 / ((k : ℝ) + 1) := by linarith
    exact ratio_of_mul hq (key _ hs rfl)
  · have hs : t * (v : ℝ) = (n : ℝ) + -(1 / ((k : ℝ) + 1)) := by linarith
    exact ratio_of_mul hq (key2 _ hs rfl)

/-- If some real `t` witnesses the lonely-runner inequality for a fixed speed set, then some
rational `t` does. -/
theorem exists_rat_of_exists_real {k : ℕ} (hk : 1 ≤ k) (v : Fin k → ℤ) (hv : ∀ i, v i ≠ 0)
    (h : ∃ t : ℝ, ∀ (i : Fin k) (n : ℤ), 1 / ((k : ℝ) + 1) ≤ |t * (v i : ℝ) - (n : ℝ)|) :
    ∃ p q : ℤ, 0 < q ∧ ∀ (i : Fin k) (n : ℤ),
      1 / ((k : ℝ) + 1) ≤ |((p : ℝ) / (q : ℝ)) * (v i : ℝ) - (n : ℝ)| := by
  classical
  obtain ⟨t₀, ht₀⟩ := h
  by_cases hrat : ∃ p q : ℤ, 0 < q ∧ (p : ℝ) / (q : ℝ) = t₀
  · obtain ⟨p, q, hq, hpq⟩ := hrat
    exact ⟨p, q, hq, fun i n => by rw [hpq]; exact ht₀ i n⟩
  · push Not at hrat
    have hstrict : ∀ (i : Fin k) (n : ℤ),
        1 / ((k : ℝ) + 1) < |t₀ * (v i : ℝ) - (n : ℝ)| := by
      intro i n
      rcases lt_or_eq_of_le (ht₀ i n) with hlt | heq
      · exact hlt
      · obtain ⟨p, q, hq, hpq⟩ := rat_of_abs_eq (hv i) heq.symm
        exact absurd hpq (hrat p q hq)
    have hex : ∀ i : Fin k, ∃ e : ℝ, 0 < e ∧
        ∀ n : ℤ, 1 / ((k : ℝ) + 1) + e ≤ |t₀ * (v i : ℝ) - (n : ℝ)| := by
      intro i
      refine ⟨|t₀ * (v i : ℝ) - ((round (t₀ * (v i : ℝ)) : ℤ) : ℝ)| - 1 / ((k : ℝ) + 1),
        by linarith [hstrict i (round (t₀ * (v i : ℝ)))], ?_⟩
      intro n
      have := round_le (t₀ * (v i : ℝ)) n
      linarith
    choose ε hεpos hεle using hex
    have hdex : ∀ i : Fin k, ∃ d : ℝ, 0 < d ∧ d * |(v i : ℝ)| ≤ ε i / 2 := by
      intro i
      refine ⟨ε i / (2 * (|(v i : ℝ)| + 1)), div_pos (hεpos i) (by positivity), ?_⟩
      have hε := hεpos i
      have habs : (0:ℝ) ≤ |(v i : ℝ)| := abs_nonneg _
      have hb : (0:ℝ) < 2 * (|(v i : ℝ)| + 1) := by positivity
      field_simp
      nlinarith
    choose d hdpos hdle using hdex
    set D : Finset ℝ := Finset.univ.image d with hDdef
    have hDne : D.Nonempty := ⟨d ⟨0, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    have hDpos : ∀ x ∈ D, 0 < x := by
      intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      exact hdpos i
    set δ : ℝ := D.min' hDne with hδdef
    have hδpos : 0 < δ := hDpos δ (Finset.min'_mem D hDne)
    have hδle : ∀ i : Fin k, δ ≤ d i := by
      intro i
      exact Finset.min'_le D (d i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show t₀ - δ < t₀ + δ by linarith)
    have hrcast : ((r.num : ℝ) / (r.den : ℝ)) = (r : ℝ) := by
      have h1 : ((r.num : ℝ) / (r.den : ℝ)) = ((r.num : ℚ) / (r.den : ℚ) : ℚ) := by
        push_cast; ring
      rw [h1, Rat.num_div_den]
    refine ⟨r.num, (r.den : ℤ), by exact_mod_cast r.pos, ?_⟩
    have hval : ((r.num : ℝ) / (((r.den : ℤ)) : ℝ)) = (r : ℝ) := by
      push_cast
      exact hrcast
    intro i n
    rw [hval]
    have hclose : |(r : ℝ) - t₀| < δ := by
      rw [abs_lt]; constructor <;> linarith
    have h2 : |(r : ℝ) - t₀| * |(v i : ℝ)| ≤ ε i / 2 := by
      have h1 := hδle i
      have h3 := hdle i
      have h4 : |(r : ℝ) - t₀| ≤ δ := le_of_lt hclose
      have h5 : (0:ℝ) ≤ |(v i : ℝ)| := abs_nonneg _
      nlinarith
    have htri : |t₀ * (v i : ℝ) - (n : ℝ)| ≤
        |(r : ℝ) * (v i : ℝ) - (n : ℝ)| + |((r : ℝ) - t₀) * (v i : ℝ)| := by
      have hA : t₀ * (v i : ℝ) - (n : ℝ) =
          ((r : ℝ) * (v i : ℝ) - (n : ℝ)) + (-(((r : ℝ) - t₀) * (v i : ℝ))) := by ring
      calc |t₀ * (v i : ℝ) - (n : ℝ)|
          = |((r : ℝ) * (v i : ℝ) - (n : ℝ)) + (-(((r : ℝ) - t₀) * (v i : ℝ)))| := by rw [hA]
        _ ≤ |(r : ℝ) * (v i : ℝ) - (n : ℝ)| + |((r : ℝ) - t₀) * (v i : ℝ)| := by
          have h := abs_add (((r : ℝ) * (v i : ℝ) - (n : ℝ)) + (-(((r : ℝ) - t₀) * (v i : ℝ))))
            (((r : ℝ) - t₀) * (v i : ℝ))
          simpa [add_comm, add_left_comm, add_assoc] using h
    rw [abs_mul] at htri
    have step : 1 / ((k : ℝ) + 1) + ε i / 2 ≤ |(r : ℝ) * (v i : ℝ) - (n : ℝ)| := by
      linarith [hεle i n, htri, h2]
    linarith [hεpos i, step]

/-- The set of real witnesses for the lonely-runner inequality is closed. -/
private lemma goodSet_closed {k : ℕ} (v : Fin k → ℤ) :
    IsClosed {s : ℝ | ∀ (i : Fin k) (n : ℤ), 1 / ((k : ℝ) + 1) ≤ |s * (v i : ℝ) - (n : ℝ)|} := by
  have hset : {s : ℝ | ∀ (i : Fin k) (n : ℤ),
      1 / ((k : ℝ) + 1) ≤ |s * (v i : ℝ) - (n : ℝ)|}
      = ⋂ (i : Fin k), ⋂ (n : ℤ), {s : ℝ | 1 / ((k : ℝ) + 1) ≤ |s * (v i : ℝ) - (n : ℝ)|} := by
    ext s
    simp
  rw [hset]
  refine isClosed_iInter fun i => isClosed_iInter fun n => ?_
  exact isClosed_le continuous_const ((continuous_id.mul_const _).sub continuous_const).abs

/-- The witness set is invariant under integer translations. -/
private lemma goodSet_shift {k : ℕ} (v : Fin k → ℤ) {s : ℝ} {m : ℤ}
    (hs : s ∈ {s : ℝ | ∀ (i : Fin k) (n : ℤ), 1 / ((k : ℝ) + 1) ≤ |s * (v i : ℝ) - (n : ℝ)|}) :
    s + (m : ℝ) ∈ {s : ℝ | ∀ (i : Fin k) (n : ℤ), 1 / ((k : ℝ) + 1) ≤ |s * (v i : ℝ) - (n : ℝ)|} := by
  intro i n
  have h1 := hs i (n - m * v i)
  have heq : (s + (m : ℝ)) * (v i : ℝ) - (n : ℝ) = s * (v i : ℝ) - ((n - m * v i : ℤ) : ℝ) := by
    push_cast
    ring
  rw [heq]
  exact h1

/-- **Bounded-denominator lonely-runner lemma.** If a real `t` satisfies the lonely-runner
inequality then so does a real `a` whose denominator divides `(k+1) * v i` for some `i`. -/
theorem exists_rat_bounded {k : ℕ} (hk : 1 ≤ k) (v : Fin k → ℤ) (_hv : ∀ i, v i ≠ 0)
    (h : ∃ t : ℝ, ∀ (i : Fin k) (n : ℤ), 1 / ((k : ℝ) + 1) ≤ |t * (v i : ℝ) - (n : ℝ)|) :
    ∃ a : ℝ, (∀ (j : Fin k) (m : ℤ), 1 / ((k : ℝ) + 1) ≤ |a * (v j : ℝ) - (m : ℝ)|) ∧
      ∃ (i : Fin k) (n : ℤ), a * (((k : ℝ) + 1) * (v i : ℝ)) = ((k : ℝ) + 1) * (n : ℝ) + 1 ∨
        a * (((k : ℝ) + 1) * (v i : ℝ)) = ((k : ℝ) + 1) * (n : ℝ) - 1 := by
  classical
  set c : ℝ := 1 / ((k : ℝ) + 1) with hc
  have hcpos : 0 < c := by rw [hc]; positivity
  have hc1 : c ≤ 1 := by
    rw [hc, div_le_one (by positivity)]
    linarith
  set G : Set ℝ := {s : ℝ | ∀ (i : Fin k) (n : ℤ), c ≤ |s * (v i : ℝ) - (n : ℝ)|} with hG
  have hGclosed : IsClosed G := goodSet_closed v
  have hshift : ∀ (s : ℝ) (m : ℤ), s ∈ G → s + (m : ℝ) ∈ G :=
    fun s m hs => goodSet_shift v hs
  have hshift' : ∀ (s : ℝ) (m : ℤ), s + (m : ℝ) ∈ G → s ∈ G := by
    intro s m hs
    have := hshift (s + (m : ℝ)) (-m) hs
    simpa using this
  obtain ⟨t₀, ht₀⟩ := h
  have ht₀G : t₀ ∈ G := ht₀
  have hfrac : t₀ - ((⌊t₀⌋ : ℤ) : ℝ) ∈ G := by
    refine hshift' (t₀ - ((⌊t₀⌋ : ℤ) : ℝ)) ⌊t₀⌋ ?_
    have hsum : t₀ - ((⌊t₀⌋ : ℤ) : ℝ) + ((⌊t₀⌋ : ℤ) : ℝ) = t₀ := by ring
    rw [hsum]
    exact ht₀G
  have hfrac_nonneg : 0 ≤ t₀ - ((⌊t₀⌋ : ℤ) : ℝ) := by
    have := Int.floor_le t₀; linarith
  have hfrac_le : t₀ - ((⌊t₀⌋ : ℤ) : ℝ) ≤ 1 := by
    have := Int.lt_floor_add_one t₀; linarith
  have hzero : (0:ℝ) ∉ G := by
    intro h0
    have h1 := h0 ⟨0, hk⟩ 0
    simp only [Int.cast_zero, zero_mul, sub_zero, abs_zero] at h1
    linarith
  set G1 : Set ℝ := G ∩ Set.Icc 0 1 with hG1
  have hG1ne : G1.Nonempty := ⟨_, hfrac, hfrac_nonneg, hfrac_le⟩
  have hG1closed : IsClosed G1 := hGclosed.inter isClosed_Icc
  have hG1bdd : BddBelow G1 := ⟨0, fun x hx => hx.2.1⟩
  set a : ℝ := sInf G1 with ha
  have haG1 : a ∈ G1 := hG1closed.csInf_mem hG1ne hG1bdd
  have haG : a ∈ G := haG1.1
  have ha0 : 0 ≤ a := haG1.2.1
  have ha1 : a ≤ 1 := haG1.2.2
  have hapos : 0 < a := by
    rcases lt_or_eq_of_le ha0 with hh | hh
    · exact hh
    · exact absurd (hh ▸ haG) hzero
  have hlt : ∀ s : ℝ, 0 ≤ s → s < a → s ∉ G := by
    intro s hs0 hsa hGs
    have h1 : a ≤ s := csInf_le hG1bdd ⟨hGs, hs0, le_trans hsa.le ha1⟩
    linarith
  set V : ℝ := ∑ i, |(v i : ℝ)| with hV
  have hVnn : 0 ≤ V := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have hVle : ∀ i : Fin k, |(v i : ℝ)| ≤ V := fun i =>
    Finset.single_le_sum (f := fun i => |(v i : ℝ)|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
  set M : ℤ := ⌈(|a| + 1) * V⌉ + 2 with hM
  have hMle : (|a| + 1) * V + 1 ≤ (M : ℝ) := by
    have h1 : (|a| + 1) * V ≤ ((⌈(|a| + 1) * V⌉ : ℤ) : ℝ) := Int.le_ceil _
    have h2 : ((⌈(|a| + 1) * V⌉ : ℤ) : ℝ) + 2 = (M : ℝ) := by simp [hM]
    linarith
  set S : Finset (Fin k × ℤ) := Finset.univ.product (Finset.Icc (-M) M) with hS
  set W : Set ℝ := ⋃ p ∈ S, {s : ℝ | |s * (v p.1 : ℝ) - ((p.2 : ℤ) : ℝ)| < c} with hW
  have hseq : ∀ m : ℕ, (a - a / ((m : ℝ) + 1)) ∈ W := by
    intro m
    have hden : (0:ℝ) < (m : ℝ) + 1 := by positivity
    have hq : a / ((m : ℝ) + 1) ≤ a := by
      rw [div_le_iff₀ hden]
      nlinarith [hapos]
    have hqpos : 0 < a / ((m : ℝ) + 1) := div_pos hapos hden
    have hs0 : 0 ≤ a - a / ((m : ℝ) + 1) := by linarith
    have hs : a - a / ((m : ℝ) + 1) < a := by linarith
    have hsG : ¬ ∀ (i : Fin k) (n : ℤ),
        c ≤ |(a - a / ((m : ℝ) + 1)) * (v i : ℝ) - (n : ℝ)| := hlt _ hs0 hs
    simp only [not_forall, not_le] at hsG
    obtain ⟨i, n, hn'⟩ := hsG
    have hsv : |(a - a / ((m : ℝ) + 1)) * (v i : ℝ)| ≤ (|a| + 1) * V := by
      rw [abs_mul]
      have hle1 : a / ((m : ℝ) + 1) ≤ 1 := by
        rw [div_le_one hden]
        linarith
      have h1 : |a - a / ((m : ℝ) + 1)| ≤ |a| + 1 := by
        rw [abs_le]
        constructor
        · have := neg_abs_le a; linarith
        · have := le_abs_self a; linarith
      exact mul_le_mul h1 (hVle i) (abs_nonneg _) (by positivity)
    have hbound : |(n : ℝ)| ≤ (|a| + 1) * V + 1 := by
      have hsplit : |(n : ℝ)| ≤ |(n : ℝ) - (a - a / ((m : ℝ) + 1)) * (v i : ℝ)|
          + |(a - a / ((m : ℝ) + 1)) * (v i : ℝ)| := by
        have hsum : ((n : ℝ) - (a - a / ((m : ℝ) + 1)) * (v i : ℝ))
            + ((a - a / ((m : ℝ) + 1)) * (v i : ℝ)) = (n : ℝ) := by ring
        calc |(n : ℝ)| = |((n : ℝ) - (a - a / ((m : ℝ) + 1)) * (v i : ℝ))
              + ((a - a / ((m : ℝ) + 1)) * (v i : ℝ))| := by rw [hsum]
          _ ≤ |(n : ℝ) - (a - a / ((m : ℝ) + 1)) * (v i : ℝ)|
              + |(a - a / ((m : ℝ) + 1)) * (v i : ℝ)| := abs_add_le _ _
      have h1 : |(n : ℝ) - (a - a / ((m : ℝ) + 1)) * (v i : ℝ)| < c := by
        rw [abs_sub_comm]; exact hn'
      linarith
    have hmem : n ∈ Finset.Icc (-M) M := by
      rw [Finset.mem_Icc]
      have hz : |n| ≤ M := by
        have hcast : ((|n| : ℤ) : ℝ) ≤ (M : ℝ) := by
          rw [Int.cast_abs]
          linarith
        exact_mod_cast hcast
      exact abs_le.mp hz
    rw [hW]
    exact Set.mem_iUnion.mpr ⟨(i, n), Set.mem_iUnion.mpr
      ⟨Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_univ i, hmem⟩), hn'⟩⟩
  have hmem_closure : a ∈ closure W := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (div_pos hε hapos)
    have hden : (0:ℝ) < (m : ℝ) + 1 := by positivity
    refine ⟨a - a / ((m : ℝ) + 1), hseq m, ?_⟩
    rw [Real.dist_eq]
    have hdiff : a - (a - a / ((m : ℝ) + 1)) = a / ((m : ℝ) + 1) := by ring
    rw [hdiff, abs_of_pos (div_pos hapos hden)]
    have h2 : a / ((m : ℝ) + 1) < ε := by
      have h3 := mul_lt_mul_of_pos_left hm hapos
      rw [mul_div_cancel₀ ε (ne_of_gt hapos)] at h3
      have h4 : a * (1 / ((m : ℝ) + 1)) = a / ((m : ℝ) + 1) := by ring
      linarith [h3, h4]
    linarith
  have hclosure_eq : closure W = ⋃ p ∈ S,
      closure {s : ℝ | |s * (v p.1 : ℝ) - ((p.2 : ℤ) : ℝ)| < c} := by
    rw [hW]
    exact Set.Finite.closure_biUnion (Finset.finite_toSet S) _
  rw [hclosure_eq] at hmem_closure
  simp only [Set.mem_iUnion] at hmem_closure
  obtain ⟨p, hpS, hp⟩ := hmem_closure
  have hclosed : IsClosed {s : ℝ | |s * (v p.1 : ℝ) - ((p.2 : ℤ) : ℝ)| ≤ c} :=
    isClosed_le ((continuous_id.mul_const _).sub continuous_const).abs continuous_const
  have hle : |a * (v p.1 : ℝ) - ((p.2 : ℤ) : ℝ)| ≤ c :=
    hclosed.closure_subset (closure_mono (fun s hs => show |s * (v p.1 : ℝ) - ((p.2 : ℤ) : ℝ)| ≤ c from le_of_lt hs) hp)
  have hge : c ≤ |a * (v p.1 : ℝ) - ((p.2 : ℤ) : ℝ)| := haG p.1 p.2
  have heq : |a * (v p.1 : ℝ) - ((p.2 : ℤ) : ℝ)| = c := le_antisymm hle hge
  refine ⟨a, haG, p.1, p.2, ?_⟩
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hfac : ∀ r : ℝ, (r + 1 / ((k : ℝ) + 1)) * ((k : ℝ) + 1) = r * ((k : ℝ) + 1) + 1 := by
    intro r
    field_simp
  have hfac2 : ∀ r : ℝ, (r - 1 / ((k : ℝ) + 1)) * ((k : ℝ) + 1) = r * ((k : ℝ) + 1) - 1 := by
    intro r
    field_simp
  rcases (abs_eq hcpos.le).mp heq with hh | hh
  · left
    rw [hc] at hh
    have hh' : a * (v p.1 : ℝ) = (p.2 : ℝ) + 1 / ((k : ℝ) + 1) := by linarith
    calc a * (((k : ℝ) + 1) * (v p.1 : ℝ)) = (a * (v p.1 : ℝ)) * ((k : ℝ) + 1) := by ring
      _ = ((p.2 : ℝ) + 1 / ((k : ℝ) + 1)) * ((k : ℝ) + 1) := by rw [hh']
      _ = (p.2 : ℝ) * ((k : ℝ) + 1) + 1 := hfac _
      _ = ((k : ℝ) + 1) * (p.2 : ℝ) + 1 := by ring
  · right
    rw [hc] at hh
    have hh' : a * (v p.1 : ℝ) = (p.2 : ℝ) - 1 / ((k : ℝ) + 1) := by linarith
    calc a * (((k : ℝ) + 1) * (v p.1 : ℝ)) = (a * (v p.1 : ℝ)) * ((k : ℝ) + 1) := by ring
      _ = ((p.2 : ℝ) - 1 / ((k : ℝ) + 1)) * ((k : ℝ) + 1) := by rw [hh']
      _ = (p.2 : ℝ) * ((k : ℝ) + 1) - 1 := hfac2 _
      _ = ((k : ℝ) + 1) * (p.2 : ℝ) - 1 := by ring

/-- Rational certificate for the Lonely Runner inequality at `t = p / q`: checking
`q ≤ (k + 1) * (p * v % q)` and `q ≤ (k + 1) * (q - p * v % q)` suffices for all `n : ℤ`. -/
lemma lonelyRunner_rational_cert {k q : ℕ} (hq : 0 < q) (p v : ℤ)
    (h1 : (q : ℤ) ≤ ((k : ℤ) + 1) * (p * v % (q : ℤ)))
    (h2 : (q : ℤ) ≤ ((k : ℤ) + 1) * ((q : ℤ) - p * v % (q : ℤ))) :
    ∀ n : ℤ, (1 : ℝ) / ((k : ℝ) + 1) ≤ |((p : ℝ) / (q : ℝ)) * (v : ℝ) - (n : ℝ)| := by
  intro n
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hkR : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  have hdiv : p * v = (q : ℤ) * (p * v / (q : ℤ)) + p * v % (q : ℤ) :=
    (Int.mul_ediv_add_emod (p * v) (q : ℤ)).symm
  have hsub : p * v - n * (q : ℤ) = (q : ℤ) * (p * v / (q : ℤ) - n) + p * v % (q : ℤ) := by
    rw [mul_sub]
    linarith [hdiv]
  have habs : (q : ℤ) ≤ ((k : ℤ) + 1) * |p * v - n * (q : ℤ)| := by
    by_cases hle : n ≤ p * v / (q : ℤ)
    · have hmul : 0 ≤ (q : ℤ) * (p * v / (q : ℤ) - n) := mul_nonneg (by omega) (by omega)
      have hge : p * v % (q : ℤ) ≤ p * v - n * (q : ℤ) := by rw [hsub]; linarith
      rw [abs_of_nonneg (by
        have : 0 ≤ p * v % (q : ℤ) := Int.emod_nonneg _ hqZ.ne'
        linarith)]
      nlinarith
    · have hmul : (q : ℤ) * (p * v / (q : ℤ) - n) ≤ -(q : ℤ) := by
        have : p * v / (q : ℤ) - n ≤ -1 := by omega
        nlinarith
      have hge : (q : ℤ) - p * v % (q : ℤ) ≤ -(p * v - n * (q : ℤ)) := by rw [hsub]; linarith
      rw [abs_of_nonpos (by
        have : p * v % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos _ hqZ
        linarith)]
      nlinarith
  have habsR : (q : ℝ) ≤ ((k : ℝ) + 1) * |(p : ℝ) * (v : ℝ) - (n : ℝ) * (q : ℝ)| := by
    exact_mod_cast habs
  rw [div_le_iff₀ hkR]
  have key : |(p : ℝ) * (v : ℝ) - (n : ℝ) * (q : ℝ)| / (q : ℝ)
      = |((p : ℝ) / (q : ℝ)) * (v : ℝ) - (n : ℝ)| := by
    calc |(p : ℝ) * (v : ℝ) - (n : ℝ) * (q : ℝ)| / (q : ℝ)
        = |(p : ℝ) * (v : ℝ) - (n : ℝ) * (q : ℝ)| / |(q : ℝ)| := by rw [abs_of_pos hqR]
      _ = |((p : ℝ) * (v : ℝ) - (n : ℝ) * (q : ℝ)) / (q : ℝ)| := (abs_div _ _).symm
      _ = |((p : ℝ) / (q : ℝ)) * (v : ℝ) - (n : ℝ)| := by
          have h : ((p : ℝ) * (v : ℝ) - (n : ℝ) * (q : ℝ)) / (q : ℝ)
              = ((p : ℝ) / (q : ℝ)) * (v : ℝ) - (n : ℝ) := by
            field_simp
          rw [h]
  have h2 : (((k : ℝ) + 1) * |(p : ℝ) * (v : ℝ) - (n : ℝ) * (q : ℝ)|) / (q : ℝ)
      = ((k : ℝ) + 1) * |((p : ℝ) / (q : ℝ)) * (v : ℝ) - (n : ℝ)| := by
    rw [mul_div_assoc, key]
  have h1 : (q : ℝ) / (q : ℝ)
      ≤ (((k : ℝ) + 1) * |(p : ℝ) * (v : ℝ) - (n : ℝ) * (q : ℝ)|) / (q : ℝ) :=
    div_le_div_of_nonneg_right habsR hqR.le
  rw [div_self hqR.ne'] at h1
  rw [h2] at h1
  nlinarith [h1]

/-- Decidable Boolean check for the Lonely Runner rational certificate at `t = p / q`. -/
def lonelyRunnerCertCheck (k q : ℕ) (p v : ℤ) : Bool :=
  decide (0 < q) &&
    decide ((q : ℤ) ≤ ((k : ℤ) + 1) * (p * v % (q : ℤ))) &&
    decide ((q : ℤ) ≤ ((k : ℤ) + 1) * ((q : ℤ) - p * v % (q : ℤ)))

/-- **Reusable finite-search certificate:** if some `(q, p)` with `0 < q ≤ Q` and `p < q`
passes `lonelyRunnerCertCheck` for every runner `v i`, then `v` satisfies the Lonely Runner
inequality. -/
theorem lonelyRunner_of_exists_certCheck {k : ℕ} (Q : ℕ) (v : Fin k → ℤ)
    (h : ∃ q : Fin (Q + 1), 0 < q.1 ∧ ∃ p : Fin (Q + 1), (p.1 : ℤ) < q.1 ∧
      ∀ i : Fin k, lonelyRunnerCertCheck k q.1 p.1 (v i) = true) :
    ∃ t : ℝ, ∀ i : Fin k, ∀ n : ℤ,
      (1 : ℝ) / ((k : ℝ) + 1) ≤ |t * (v i : ℝ) - (n : ℝ)| := by
  obtain ⟨q, hq, p, _, hp⟩ := h
  refine ⟨((p.1 : ℤ) : ℝ) / (q.1 : ℝ), fun i n => ?_⟩
  have hi := hp i
  simp only [lonelyRunnerCertCheck, Bool.and_eq_true, decide_eq_true_eq] at hi
  exact lonelyRunner_rational_cert hq p.1 (v i) hi.1.2 hi.2 n

/-- Verified instance of the machinery: `k = 3` Lonely Runner check for `1 ≤ v i ≤ 4`
via `decide` with `q = 12` and `lonelyRunner_of_exists_certCheck`. -/
theorem lonelyRunner_three_bounded (v : Fin 3 → ℤ)
    (hv : ∀ i : Fin 3, 1 ≤ v i ∧ v i ≤ 4) (hinj : Function.Injective v) :
    ∃ t : ℝ, ∀ i : Fin 3, ∀ n : ℤ,
      (1 : ℝ) / 4 ≤ |t * (v i : ℝ) - (n : ℝ)| := by
  have hdec : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
      ∃ p : Fin 12,
        ((12 : ℤ) ≤ 4 * ((p.1 : ℤ) * ((a.1 : ℤ) + 1) % 12) ∧
          (12 : ℤ) ≤ 4 * (12 - (p.1 : ℤ) * ((a.1 : ℤ) + 1) % 12)) ∧
        ((12 : ℤ) ≤ 4 * ((p.1 : ℤ) * ((b.1 : ℤ) + 1) % 12) ∧
          (12 : ℤ) ≤ 4 * (12 - (p.1 : ℤ) * ((b.1 : ℤ) + 1) % 12)) ∧
        ((12 : ℤ) ≤ 4 * ((p.1 : ℤ) * ((c.1 : ℤ) + 1) % 12) ∧
          (12 : ℤ) ≤ 4 * (12 - (p.1 : ℤ) * ((c.1 : ℤ) + 1) % 12)) := by
    decide
  let a : Fin 4 := ⟨(v 0 - 1).toNat, by have := (hv 0).1; have := (hv 0).2; omega⟩
  let b : Fin 4 := ⟨(v 1 - 1).toNat, by have := (hv 1).1; have := (hv 1).2; omega⟩
  let c : Fin 4 := ⟨(v 2 - 1).toNat, by have := (hv 2).1; have := (hv 2).2; omega⟩
  have ha_eq : ((a.1 : ℕ) : ℤ) + 1 = v 0 := by dsimp [a]; have := (hv 0).1; have := (hv 0).2; omega
  have hb_eq : ((b.1 : ℕ) : ℤ) + 1 = v 1 := by dsimp [b]; have := (hv 1).1; have := (hv 1).2; omega
  have hc_eq : ((c.1 : ℕ) : ℤ) + 1 = v 2 := by dsimp [c]; have := (hv 2).1; have := (hv 2).2; omega
  obtain ⟨p, ⟨ha1, ha2⟩, ⟨hb1, hb2⟩, ⟨hc1, hc2⟩⟩ :=
    hdec a b c
      (fun h => by have h01 : (0 : Fin 3) = 1 := hinj (by have := congrArg Fin.val h; linarith [ha_eq, hb_eq]); exact absurd h01 (by decide))
      (fun h => by have h02 : (0 : Fin 3) = 2 := hinj (by have := congrArg Fin.val h; linarith [ha_eq, hc_eq]); exact absurd h02 (by decide))
      (fun h => by have h12 : (1 : Fin 3) = 2 := hinj (by have := congrArg Fin.val h; linarith [hb_eq, hc_eq]); exact absurd h12 (by decide))
  rw [ha_eq] at ha1 ha2
  rw [hb_eq] at hb1 hb2
  rw [hc_eq] at hc1 hc2
  have hres := lonelyRunner_of_exists_certCheck 12 v ⟨⟨12, Nat.lt_succ_self 12⟩, Nat.zero_lt_succ 11,
    ⟨p.1, Nat.lt_succ_of_lt p.isLt⟩, by exact_mod_cast p.isLt, fun i => by
      simp only [lonelyRunnerCertCheck, Bool.and_eq_true, decide_eq_true_eq]
      fin_cases i
      · exact ⟨⟨Nat.zero_lt_succ 11, ha1⟩, ha2⟩
      · exact ⟨⟨Nat.zero_lt_succ 11, hb1⟩, hb2⟩
      · exact ⟨⟨Nat.zero_lt_succ 11, hc1⟩, hc2⟩⟩
  norm_num at hres
  exact hres

/-- Bounded `k = 7` Lonely Runner check: every injective `v : Fin 7 → ℤ` with
`1 ≤ v i ≤ 10` satisfies the `k = 7` Lonely Runner inequality (via `decide` over the
120 ordered omitted triples `m₁ < m₂ < m₃` in `{1, ..., 10}`). -/
theorem lonelyRunner_seven_le_10 (v : Fin 7 → ℤ)
    (hv : ∀ i : Fin 7, 1 ≤ v i ∧ v i ≤ 10) (hinj : Function.Injective v) :
    ∃ t : ℝ, ∀ i : Fin 7, ∀ n : ℤ,
      (1 : ℝ) / 8 ≤ |t * (v i : ℝ) - (n : ℝ)| := by
  have hdec : ∀ m₁ m₂ m₃ : Fin 10, m₁ < m₂ → m₂ < m₃ →
      ∃ q : Fin 25, 8 ≤ q.1 ∧
      ∃ p : Fin 25, (p.1 : ℤ) < q.1 ∧
        ∀ x : Fin 10, x ≠ m₁ → x ≠ m₂ → x ≠ m₃ →
          ((q.1 : ℤ) ≤ 8 * ((p.1 : ℤ) * ((x.1 : ℤ) + 1) % (q.1 : ℤ)) ∧
            (q.1 : ℤ) ≤ 8 * ((q.1 : ℤ) - (p.1 : ℤ) * ((x.1 : ℤ) + 1) % (q.1 : ℤ))) := by
    decide
  let s : Finset (Fin 10) := Finset.univ.image (fun i : Fin 7 =>
    ⟨(v i - 1).toNat, by have := (hv i).1; have := (hv i).2; omega⟩)
  have hs_card : s.card = 7 := by
    rw [Finset.card_image_of_injective _ (fun i j h => by
      apply hinj
      have h1 := (hv i).1; have h2 := (hv j).1
      have hval := congrArg Fin.val h
      dsimp at hval
      omega)]
    simp
  have hdiff_card : (Finset.univ \ s).card = 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ,
      Fintype.card_fin, hs_card]
  obtain ⟨m₁, m₂, m₃, hm₁₂, hm₁₃, hm₂₃, hm_eq⟩ := Finset.card_eq_three.mp hdiff_card
  have hm₁_not : m₁ ∉ s := by
    have : m₁ ∈ Finset.univ \ s := hm_eq ▸ Finset.mem_insert_self m₁ {m₂, m₃}
    exact (Finset.mem_sdiff.mp this).2
  have hm₂_not : m₂ ∉ s := by
    have : m₂ ∈ Finset.univ \ s := hm_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self m₂ {m₃})
    exact (Finset.mem_sdiff.mp this).2
  have hm₃_not : m₃ ∉ s := by
    have : m₃ ∈ Finset.univ \ s := hm_eq ▸
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self m₃))
    exact (Finset.mem_sdiff.mp this).2
  have hord : ∃ a b c : Fin 10, a < b ∧ b < c ∧
      (∀ x : Fin 10, x ≠ m₁ → x ≠ m₂ → x ≠ m₃ → x ≠ a ∧ x ≠ b ∧ x ≠ c) := by
    rcases lt_or_gt_of_ne hm₁₂ with h12 | h12 <;>
    rcases lt_or_gt_of_ne hm₁₃ with h13 | h13 <;>
    rcases lt_or_gt_of_ne hm₂₃ with h23 | h23
    · exact ⟨m₁, m₂, m₃, h12, h23, fun x h1 h2 h3 => ⟨h1, h2, h3⟩⟩
    · exact ⟨m₁, m₃, m₂, h13, h23, fun x h1 h2 h3 => ⟨h1, h3, h2⟩⟩
    · exact absurd (lt_trans h12 h23) (lt_asymm h13)
    · exact ⟨m₃, m₁, m₂, h13, h12, fun x h1 h2 h3 => ⟨h3, h1, h2⟩⟩
    · exact ⟨m₂, m₁, m₃, h12, h13, fun x h1 h2 h3 => ⟨h2, h1, h3⟩⟩
    · exact absurd (lt_trans h13 h23) (lt_asymm h12)
    · exact ⟨m₂, m₃, m₁, h23, h13, fun x h1 h2 h3 => ⟨h2, h3, h1⟩⟩
    · exact ⟨m₃, m₂, m₁, h23, h12, fun x h1 h2 h3 => ⟨h3, h2, h1⟩⟩
  obtain ⟨a, b, c, hab, hbc, hne_abc⟩ := hord
  obtain ⟨q, hq8, p, hpq, hcheck⟩ := hdec a b c hab hbc
  have hres := lonelyRunner_of_exists_certCheck 24 v ⟨q, by omega, p, hpq, fun i => by
    let x : Fin 10 := ⟨(v i - 1).toNat, by have := (hv i).1; have := (hv i).2; omega⟩
    have hx_ne₁ : x ≠ m₁ := fun h => hm₁_not (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have hx_ne₂ : x ≠ m₂ := fun h => hm₂_not (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have hx_ne₃ : x ≠ m₃ := fun h => hm₃_not (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
    obtain ⟨hx_a, hx_b, hx_c⟩ := hne_abc x hx_ne₁ hx_ne₂ hx_ne₃
    have hx_eq : ((x.1 : ℤ) + 1) = v i := by dsimp [x]; have := (hv i).1; omega
    obtain ⟨h1, h2⟩ := hcheck x hx_a hx_b hx_c
    rw [hx_eq] at h1 h2
    simp only [lonelyRunnerCertCheck, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨by omega, h1⟩, h2⟩⟩
  norm_num at hres
  exact hres
