/- Reading edition
P.M39936 · What do the rules for one threshold step say about all iterates?

ω_N = `thresholdIterate γ e N` is the profile reached from 0 after N steps T (P.M56185).
The rule ω_(N+1) = T ω_N is lines 11–12. Most proofs use induction on N, applying the one-step
rules in P.M92761 or the definition of T. Here γ and e are arbitrary real numbers unless a
condition is given.

· ω_N ≥ 0 (16–19).
· For fixed e, ω_N is nondecreasing in γ (21–26).
· If γ ≤ 0 and e ≥ 0, then ω_N = 0 for every N (28–36). No gain enters, and max(−e, 0) = 0.
· For τ > 0, the iterates for τγ and τe are τ times the iterates for γ and e (38–41).
· 0 ≤ ω_N(i) − ω_N(i + 1) ≤ max(γ, 0) for every i (43–47). The zero profile satisfies this, and T
  keeps it. In particular ω_N is nonincreasing in i (49–50).
· For fixed e, N and i, the value ω_N(i) is continuous in γ (52–66), since each step only uses sums,
  averages and maxima.

P.M08064 compares ω_N with a fixed profile. P.M38359 uses the two monotonicity statements for a
weighted sum of iterates.
-/

module
public import P.ZeroEstimates.T.ThresholdOperatorOrderAndScaling

@[expose] public section

noncomputable section
namespace ZeroEstimates.RectangleRepresentation

open ZeroEstimates.ThresholdIteration

theorem iterateBound_succ (γ e : ℝ) (N : ℕ) : thresholdIterate γ e (N + 1) = doubleLowerThreshold γ e (thresholdIterate γ e N) :=
  Function.iterate_succ_apply' (doubleLowerThreshold γ e) N 0

theorem iterateBound_zero (γ e : ℝ) : thresholdIterate γ e 0 = 0 := rfl

theorem iterateBound_nonneg (γ e : ℝ) (N : ℕ) : 0 ≤ thresholdIterate γ e N := by
  cases N with
  | zero => rw [iterateBound_zero]
  | succ N => rw [iterateBound_succ]; exact doubleLowerThreshold_nonneg _ _ _

theorem iterateBound_monotone_gain (e : ℝ) (N : ℕ) : Monotone fun γ : ℝ => thresholdIterate γ e N := by
  intro γ γ' h
  dsimp only
  induction N with
  | zero => rw [iterateBound_zero, iterateBound_zero]
  | succ N ih => rw [iterateBound_succ, iterateBound_succ]; exact doubleLowerThreshold_mono h ih

theorem iterateBound_zero_of_gain_nonpos {γ e : ℝ} (hγ : γ ≤ 0) (he : 0 ≤ e) (N : ℕ) : thresholdIterate γ e N = 0 := by
  have hm : max (-e) 0 = 0 := max_eq_right (by linarith)
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [iterateBound_succ, ih]
    funext i
    simp only [doubleLowerThreshold, upperThreshold2, lowerThreshold2, shiftedProfile2, Pi.zero_apply, max_eq_right hγ]
    split_ifs <;> simp [hm]

theorem iterateBound_smul {τ : ℝ} (hτ : 0 < τ) (γ e : ℝ) (N : ℕ) : thresholdIterate (τ * γ) (τ * e) N = τ • thresholdIterate γ e N := by
  induction N with
  | zero => rw [iterateBound_zero, iterateBound_zero, smul_zero]
  | succ N ih => rw [iterateBound_succ, iterateBound_succ, ih, doubleLowerThreshold_smul hτ]

theorem iterateBound_difference_bounds (γ e : ℝ) (N i : ℕ) :
    0 ≤ thresholdIterate γ e N i - thresholdIterate γ e N (i + 1) ∧ thresholdIterate γ e N i - thresholdIterate γ e N (i + 1) ≤ max γ 0 := by
  induction N generalizing i with
  | zero => rw [iterateBound_zero]; exact ⟨by simp, by simp⟩
  | succ N ih => rw [iterateBound_succ]; exact threshold_preserves_difference_bounds ih i

theorem iterateBound_antitone (γ e : ℝ) (N : ℕ) : Antitone (thresholdIterate γ e N) :=
  antitone_nat_of_succ_le fun i => by linarith [(iterateBound_difference_bounds γ e N i).1]

theorem iterateBound_continuous_gain (e : ℝ) (N i : ℕ) : Continuous fun γ : ℝ => thresholdIterate γ e N i := by
  induction N generalizing i with
  | zero => simp only [iterateBound_zero, Pi.zero_apply]; exact continuous_const
  | succ N ih =>
    simp only [iterateBound_succ, doubleLowerThreshold, upperThreshold2, lowerThreshold2, shiftedProfile2]
    rcases i with _ | i
    · have h0 := ih 0
      have h1 := ih (0 + 1)
      simp only [↓reduceIte]
      fun_prop
    · have h0 := ih i
      have h1 := ih (i + 1)
      have h2 := ih (i + 1 + 1)
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      fun_prop

end ZeroEstimates.RectangleRepresentation
