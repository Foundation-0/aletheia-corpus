/- Reading edition
Core arithmetic for the threshold iteration, with monotonicity in the profile and error,
homogeneity in the gain, comparison with the error-free iterate, and Lipschitz dependence
on the gain.
-/

module
public import P.ZeroEstimates.T.ThresholdIterationDefinitions
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section
namespace ZeroEstimates.ThresholdIteration.Preliminaries

theorem gain_iterate_zero (γ e : ℝ) : thresholdIterate γ e 0 = 0 := rfl

theorem iterate_succ_eq (γ e : ℝ) (N : ℕ) : thresholdIterate γ e (N + 1) = doubleLowerThreshold γ e (thresholdIterate γ e N) :=
  Function.iterate_succ_apply' _ _ _

theorem clampedPred_zero (γ : ℝ) (om : ℕ → ℝ) : shiftedProfile2 γ om 0 = om 0 + max γ 0 := if_pos rfl

theorem clampedPred_succ (γ : ℝ) (om : ℕ → ℝ) (i : ℕ) : shiftedProfile2 γ om (i + 1) = om i := by
  simp [shiftedProfile2]

theorem max_zero_le_max_zero_add {a b g : ℝ} (hg : 0 ≤ g) (h : a ≤ b + g) : max a 0 ≤ max b 0 + g :=
  max_le (by linarith [le_max_left b 0]) (by linarith [le_max_right b 0])

theorem max_sub_le_max_sub {x c : ℝ} (hc : 0 ≤ c) : max x 0 - c ≤ max (x - c) 0 := by
  have h1 := le_max_left (x - c) 0
  have h2 := le_max_right (x - c) 0
  have : max x 0 ≤ max (x - c) 0 + c := max_le (by linarith) (by linarith)
  linarith

theorem mul_max_zero_of_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (x : ℝ) : max (γ * x) 0 = γ * max x 0 := by
  rw [mul_max_of_nonneg _ _ hγ, mul_zero]

theorem doubleLowerThreshold_nonneg2 (γ e : ℝ) (om : ℕ → ℝ) (i : ℕ) : 0 ≤ doubleLowerThreshold γ e om i := by
  have h1 := le_max_right ((shiftedProfile2 γ om i + om i) / 2 - e) 0
  have h2 := le_max_right ((om i + om (i + 1)) / 2 - e) 0
  simp only [doubleLowerThreshold, upperThreshold2, lowerThreshold2]
  linarith

theorem step_antitone_of_antitone {γ e : ℝ} {om : ℕ → ℝ} (h : Antitone om) : Antitone (doubleLowerThreshold γ e om) := by
  refine antitone_nat_of_succ_le fun i => ?_
  have hp : shiftedProfile2 γ om (i + 1) ≤ shiftedProfile2 γ om i := by
    rw [clampedPred_succ]
    cases i with
    | zero => rw [clampedPred_zero]; linarith [le_max_right γ 0]
    | succ k => rw [clampedPred_succ]; exact h (Nat.le_succ k)
  have h1 : om (i + 1) ≤ om i := h (Nat.le_succ i)
  have h2 : om (i + 1 + 1) ≤ om (i + 1) := h (Nat.le_succ (i + 1))
  have a1 : max ((shiftedProfile2 γ om (i + 1) + om (i + 1)) / 2 - e) 0 ≤ max ((shiftedProfile2 γ om i + om i) / 2 - e) 0 :=
    max_le_max (by linarith) le_rfl
  have a2 : max ((om (i + 1) + om (i + 1 + 1)) / 2 - e) 0 ≤ max ((om i + om (i + 1)) / 2 - e) 0 :=
    max_le_max (by linarith) le_rfl
  simp only [doubleLowerThreshold, upperThreshold2, lowerThreshold2]
  linarith

theorem clampedPred_mono {γ : ℝ} {om majorant : ℕ → ℝ} (h : ∀ i, om i ≤ majorant i) (i : ℕ) : shiftedProfile2 γ om i ≤ shiftedProfile2 γ majorant i := by
  cases i with
  | zero => rw [clampedPred_zero, clampedPred_zero]; linarith [h 0]
  | succ k => rw [clampedPred_succ, clampedPred_succ]; exact h k

theorem threshold_mono {γ e : ℝ} {om majorant : ℕ → ℝ} (h : ∀ i, om i ≤ majorant i) (i : ℕ) :
    doubleLowerThreshold γ e om i ≤ doubleLowerThreshold γ e majorant i := by
  have hp := clampedPred_mono (γ := γ) h i
  have a1 : max ((shiftedProfile2 γ om i + om i) / 2 - e) 0 ≤ max ((shiftedProfile2 γ majorant i + majorant i) / 2 - e) 0 :=
    max_le_max (by linarith [h i]) le_rfl
  have a2 : max ((om i + om (i + 1)) / 2 - e) 0 ≤ max ((majorant i + majorant (i + 1)) / 2 - e) 0 :=
    max_le_max (by linarith [h i, h (i + 1)]) le_rfl
  simp only [doubleLowerThreshold, upperThreshold2, lowerThreshold2]
  linarith

theorem step_antitone_in_error {γ e e' : ℝ} (he : e ≤ e') (om : ℕ → ℝ) (i : ℕ) : doubleLowerThreshold γ e' om i ≤ doubleLowerThreshold γ e om i := by
  have a1 : max ((shiftedProfile2 γ om i + om i) / 2 - e') 0 ≤ max ((shiftedProfile2 γ om i + om i) / 2 - e) 0 :=
    max_le_max (by linarith) le_rfl
  have a2 : max ((om i + om (i + 1)) / 2 - e') 0 ≤ max ((om i + om (i + 1)) / 2 - e) 0 :=
    max_le_max (by linarith) le_rfl
  simp only [doubleLowerThreshold, upperThreshold2, lowerThreshold2]
  linarith

theorem step_zero_sub_error_le_step {γ e : ℝ} (he : 0 ≤ e) (om : ℕ → ℝ) (i : ℕ) : doubleLowerThreshold γ 0 om i - e ≤ doubleLowerThreshold γ e om i := by
  have a1 := max_sub_le_max_sub (x := (shiftedProfile2 γ om i + om i) / 2) he
  have a2 := max_sub_le_max_sub (x := (om i + om (i + 1)) / 2) he
  simp only [doubleLowerThreshold, upperThreshold2, lowerThreshold2, sub_zero]
  linarith

theorem step_sub_const_le_step_of_sub {γ c : ℝ} (hc : 0 ≤ c) (om : ℕ → ℝ) (i : ℕ) :
    doubleLowerThreshold γ 0 om i - c ≤ doubleLowerThreshold γ 0 (fun k => om k - c) i := by
  have hp : shiftedProfile2 γ (fun k => om k - c) i = shiftedProfile2 γ om i - c := by
    cases i with
    | zero => rw [clampedPred_zero, clampedPred_zero]; show om 0 - c + max γ 0 = om 0 + max γ 0 - c; ring
    | succ k => rw [clampedPred_succ, clampedPred_succ]
  have a1 := max_sub_le_max_sub (x := (shiftedProfile2 γ om i + om i) / 2) hc
  have a2 := max_sub_le_max_sub (x := (om i + om (i + 1)) / 2) hc
  rw [show (shiftedProfile2 γ om i + om i) / 2 - c = (shiftedProfile2 γ om i - c + (om i - c)) / 2 by ring] at a1
  rw [show (om i + om (i + 1)) / 2 - c = (om i - c + (om (i + 1) - c)) / 2 by ring] at a2
  simp only [doubleLowerThreshold, upperThreshold2, lowerThreshold2, sub_zero, hp]
  linarith

theorem doubleLowerThreshold_smul2 {γ : ℝ} (hγ : 0 ≤ γ) (om : ℕ → ℝ) (i : ℕ) :
    doubleLowerThreshold γ 0 (fun k => γ * om k) i = γ * doubleLowerThreshold 1 0 om i := by
  have hp : shiftedProfile2 γ (fun k => γ * om k) i = γ * shiftedProfile2 1 om i := by
    cases i with
    | zero =>
      rw [clampedPred_zero, clampedPred_zero, max_eq_left hγ, max_eq_left zero_le_one]
      show γ * om 0 + γ = γ * (om 0 + 1)
      ring
    | succ k => rw [clampedPred_succ, clampedPred_succ]
  simp only [doubleLowerThreshold, upperThreshold2, lowerThreshold2, sub_zero, hp]
  rw [show (γ * shiftedProfile2 1 om i + γ * om i) / 2 = γ * ((shiftedProfile2 1 om i + om i) / 2) by ring,
    show (γ * om i + γ * om (i + 1)) / 2 = γ * ((om i + om (i + 1)) / 2) by ring,
    mul_max_zero_of_nonneg hγ, mul_max_zero_of_nonneg hγ]
  ring

theorem iterate_nonneg (γ e : ℝ) (N i : ℕ) : 0 ≤ thresholdIterate γ e N i := by
  cases N with
  | zero => simp [gain_iterate_zero]
  | succ N => rw [iterate_succ_eq]; exact doubleLowerThreshold_nonneg2 _ _ _ _

theorem iterate_antitone {γ e : ℝ} (he : 0 ≤ e) (N : ℕ) : Antitone (thresholdIterate γ e N) := by
  induction N with
  | zero => intro a b _; simp [gain_iterate_zero]
  | succ N ih => rw [iterate_succ_eq]; exact step_antitone_of_antitone ih

theorem iterate_le_succ_add_gain {γ e : ℝ} (he : 0 ≤ e) (N i : ℕ) : thresholdIterate γ e N i ≤ thresholdIterate γ e N (i + 1) + max γ 0 := by
  have hg : 0 ≤ max γ 0 := le_max_right γ 0
  induction N generalizing i with
  | zero => simp only [gain_iterate_zero, Pi.zero_apply, zero_add]; exact hg
  | succ N ih =>
    have hp : shiftedProfile2 γ (thresholdIterate γ e N) i ≤ shiftedProfile2 γ (thresholdIterate γ e N) (i + 1) + max γ 0 := by
      rw [clampedPred_succ]
      cases i with
      | zero => rw [clampedPred_zero]
      | succ k => rw [clampedPred_succ]; exact ih k
    have a1 := max_zero_le_max_zero_add hg (show (shiftedProfile2 γ (thresholdIterate γ e N) i + thresholdIterate γ e N i) / 2 - e ≤
      (shiftedProfile2 γ (thresholdIterate γ e N) (i + 1) + thresholdIterate γ e N (i + 1)) / 2 - e + max γ 0 by linarith [ih i])
    have a2 := max_zero_le_max_zero_add hg (show (thresholdIterate γ e N i + thresholdIterate γ e N (i + 1)) / 2 - e ≤
      (thresholdIterate γ e N (i + 1) + thresholdIterate γ e N (i + 1 + 1)) / 2 - e + max γ 0 by linarith [ih i, ih (i + 1)])
    rw [iterate_succ_eq]
    simp only [doubleLowerThreshold, upperThreshold2, lowerThreshold2]
    linarith

theorem iterateBound_le_quarter {γ e : ℝ} (hγ : γ ≤ 1) (he : 0 ≤ e) (N i : ℕ) : thresholdIterate γ e N i ≤ N / 4 := by
  have h0 : ∀ N : ℕ, thresholdIterate γ e N 0 ≤ N / 4 := by
    intro N
    induction N with
    | zero => simp [gain_iterate_zero]
    | succ N ih =>
      have n0 := iterate_nonneg γ e N 0
      have n1 := iterate_nonneg γ e N 1
      have a1 : thresholdIterate γ e N 1 ≤ thresholdIterate γ e N 0 := iterate_antitone he N (Nat.zero_le 1)
      have hg : max γ 0 ≤ 1 := max_le hγ zero_le_one
      have hg0 : 0 ≤ max γ 0 := le_max_right γ 0
      have hZeroStepBound : upperThreshold2 γ e (thresholdIterate γ e N) 0 ≤ (thresholdIterate γ e N 0 + max γ 0 + thresholdIterate γ e N 0) / 2 := by
        unfold upperThreshold2; rw [clampedPred_zero]; exact max_le (by linarith) (by linarith)
      have hZeroAverageBound : lowerThreshold2 e (thresholdIterate γ e N) 0 ≤ (thresholdIterate γ e N 0 + thresholdIterate γ e N 1) / 2 := by
        show max ((thresholdIterate γ e N 0 + thresholdIterate γ e N 1) / 2 - e) 0 ≤ _
        exact max_le (by linarith) (by linarith)
      have ht : thresholdIterate γ e (N + 1) 0 = (upperThreshold2 γ e (thresholdIterate γ e N) 0 + lowerThreshold2 e (thresholdIterate γ e N) 0) / 2 := by
        rw [iterate_succ_eq]; rfl
      rw [ht]
      push_cast
      linarith
  exact (iterate_antitone he N (Nat.zero_le i)).trans (h0 N)

theorem iterate_eq_zero_of_gain_nonpos {γ e : ℝ} (hγ : γ ≤ 0) (he : 0 ≤ e) (N : ℕ) : thresholdIterate γ e N = 0 := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [iterate_succ_eq, ih]
    funext i
    have hg : max γ 0 = 0 := max_eq_right hγ
    have hp : shiftedProfile2 γ (0 : ℕ → ℝ) i = 0 := by
      cases i with
      | zero => rw [clampedPred_zero, hg]; simp
      | succ k => rw [clampedPred_succ]; rfl
    have hx : max (((0 : ℝ) + 0) / 2 - e) 0 = 0 := max_eq_right (by linarith)
    show (max ((shiftedProfile2 γ 0 i + 0) / 2 - e) 0 + max ((0 + 0) / 2 - e) 0) / 2 = 0
    rw [hp, hx]
    norm_num

theorem measurable_iterate {γ : ℝ → ℝ} (hγ : Measurable γ) (e : ℝ) (N i : ℕ) :
    Measurable fun μ => thresholdIterate (γ μ) e N i := by
  induction N generalizing i with
  | zero => simp only [gain_iterate_zero, Pi.zero_apply]; exact measurable_const
  | succ N ih =>
    have hp : Measurable fun μ => shiftedProfile2 (γ μ) (thresholdIterate (γ μ) e N) i := by
      cases i with
      | zero => simp only [clampedPred_zero]; exact (ih 0).add (hγ.max measurable_const)
      | succ k => simp only [clampedPred_succ]; exact ih k
    have hx : Measurable fun μ => max ((shiftedProfile2 (γ μ) (thresholdIterate (γ μ) e N) i + thresholdIterate (γ μ) e N i) / 2 - e) 0 :=
      (((hp.add (ih i)).div_const 2).sub_const e).max measurable_const
    have hy : Measurable fun μ => max ((thresholdIterate (γ μ) e N i + thresholdIterate (γ μ) e N (i + 1)) / 2 - e) 0 :=
      ((((ih i).add (ih (i + 1))).div_const 2).sub_const e).max measurable_const
    simp only [iterate_succ_eq, doubleLowerThreshold, upperThreshold2, lowerThreshold2]
    exact (hx.add hy).div_const 2

theorem iterate_bound_smul {γ : ℝ} (hγ : 0 ≤ γ) (N : ℕ) : thresholdIterate γ 0 N = fun i => γ * thresholdIterate 1 0 N i := by
  induction N with
  | zero => funext i; simp [gain_iterate_zero]
  | succ N ih => rw [iterate_succ_eq, iterate_succ_eq, ih]; funext i; exact doubleLowerThreshold_smul2 hγ _ i

theorem iterate_le_iterate_zero_error {γ e : ℝ} (he : 0 ≤ e) (N i : ℕ) : thresholdIterate γ e N i ≤ thresholdIterate γ 0 N i := by
  induction N generalizing i with
  | zero => simp [gain_iterate_zero]
  | succ N ih =>
    rw [iterate_succ_eq, iterate_succ_eq]
    exact (step_antitone_in_error he _ i).trans (threshold_mono ih i)

theorem iterate_zero_error_sub_le_iterate {γ e : ℝ} (he : 0 ≤ e) (N i : ℕ) : thresholdIterate γ 0 N i - e * N ≤ thresholdIterate γ e N i := by
  induction N generalizing i with
  | zero => simp [gain_iterate_zero]
  | succ N ih =>
    have hc : 0 ≤ e * N := mul_nonneg he (Nat.cast_nonneg N)
    have h1 := step_sub_const_le_step_of_sub (γ := γ) hc (thresholdIterate γ 0 N) i
    have h2 := threshold_mono (γ := γ) (e := 0) (om := fun k => thresholdIterate γ 0 N k - e * N) (majorant := thresholdIterate γ e N)
      (fun k => by show thresholdIterate γ 0 N k - e * N ≤ thresholdIterate γ e N k; linarith [ih k]) i
    have h3 := step_zero_sub_error_le_step (γ := γ) he (thresholdIterate γ e N) i
    rw [iterate_succ_eq, iterate_succ_eq]
    push_cast
    linarith

theorem iterate_between_scaled_bounds {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 ≤ e) (N i : ℕ) :
    γ * thresholdIterate 1 0 N i - e * N ≤ thresholdIterate γ e N i ∧ thresholdIterate γ e N i ≤ γ * thresholdIterate 1 0 N i := by
  have hs : thresholdIterate γ 0 N i = γ * thresholdIterate 1 0 N i := by rw [iterate_bound_smul hγ N]
  exact ⟨hs ▸ iterate_zero_error_sub_le_iterate he N i, hs ▸ iterate_le_iterate_zero_error he N i⟩

theorem clampedPred_abs_diff_le {γ γ' D : ℝ} {om majorant : ℕ → ℝ} (h : ∀ i, |om i - majorant i| ≤ D) (i : ℕ) :
    |shiftedProfile2 γ om i - shiftedProfile2 γ' majorant i| ≤ D + |max γ 0 - max γ' 0| := by
  have hδ := abs_nonneg (max γ 0 - max γ' 0)
  cases i with
  | zero =>
    rw [clampedPred_zero, clampedPred_zero, show om 0 + max γ 0 - (majorant 0 + max γ' 0) = (om 0 - majorant 0) + (max γ 0 - max γ' 0) by ring]
    exact (abs_add_le _ _).trans (by linarith [h 0])
  | succ k => rw [clampedPred_succ, clampedPred_succ]; linarith [h k]

theorem step_abs_diff_le {γ γ' e D : ℝ} {om majorant : ℕ → ℝ} (h : ∀ i, |om i - majorant i| ≤ D) (i : ℕ) :
    |doubleLowerThreshold γ e om i - doubleLowerThreshold γ' e majorant i| ≤ D + |max γ 0 - max γ' 0| / 4 := by
  have hp := abs_le.1 (clampedPred_abs_diff_le (γ := γ) (γ' := γ') h i)
  have h0 := abs_le.1 (h i)
  have h1 := abs_le.1 (h (i + 1))
  have m1 := (abs_max_sub_max_le_abs ((shiftedProfile2 γ om i + om i) / 2 - e) ((shiftedProfile2 γ' majorant i + majorant i) / 2 - e) 0).trans
    (abs_le.2 ⟨by linarith, by linarith⟩ :
      |(shiftedProfile2 γ om i + om i) / 2 - e - ((shiftedProfile2 γ' majorant i + majorant i) / 2 - e)| ≤ D + |max γ 0 - max γ' 0| / 2)
  have hMaxDiffBound := (abs_max_sub_max_le_abs ((om i + om (i + 1)) / 2 - e) ((majorant i + majorant (i + 1)) / 2 - e) 0).trans
    (abs_le.2 ⟨by linarith, by linarith⟩ : |(om i + om (i + 1)) / 2 - e - ((majorant i + majorant (i + 1)) / 2 - e)| ≤ D)
  have hFirstDiffBounds := abs_le.1 m1
  have hSecondDiffBounds := abs_le.1 hMaxDiffBound
  simp only [doubleLowerThreshold, upperThreshold2, lowerThreshold2]
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem iterate_abs_diff_le_gain_diff {γ γ' e : ℝ} (he : 0 ≤ e) (N i : ℕ) :
    |thresholdIterate γ e N i - thresholdIterate γ' e N i| ≤ N / 4 * |max γ 0 - max γ' 0| := by
  induction N generalizing i with
  | zero => simp [gain_iterate_zero]
  | succ N ih =>
    rw [iterate_succ_eq, iterate_succ_eq]
    refine (step_abs_diff_le ih i).trans (le_of_eq ?_)
    push_cast
    ring

end ZeroEstimates.ThresholdIteration.Preliminaries
