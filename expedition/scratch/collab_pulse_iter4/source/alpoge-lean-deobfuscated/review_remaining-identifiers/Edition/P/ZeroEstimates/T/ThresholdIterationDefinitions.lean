/- Reading edition
P.M56185 · Which averaging step does the threshold iteration repeat?

A profile is a function f : ℕ → ℝ. One step averages neighbouring values and subtracts a loss e,
but never goes below 0. A gain γ enters at the left end. The definitions allow any real γ and e.

· `shiftedProfile2 γ f` (source line 10) is the left neighbour: f(i − 1) for i ≥ 1, and
  f(0) + max(γ, 0) at i = 0.
· `upperThreshold2 γ e f` (12) averages f(i) with its left neighbour, subtracts e and takes the
  positive part. `lowerThreshold2 e f` (14) does the same with the right neighbour f(i + 1).
· `doubleLowerThreshold γ e f` (16) is the mean of these two. This is the step, called T below.
  Where neither positive part cuts anything off and i ≥ 1,
  T f(i) = (f(i − 1) + 2 f(i) + f(i + 1))/4 − e.
· `thresholdIterate γ e N` (18) is the profile reached from 0 after N steps.
  Thus the next profile is T applied to the current one.

With γ = 2 and e = 1/4 the first two iterates are (3/8, 0, 0, …) and (9/16, 0, 0, …). P.M92761 and
P.M39936 prove the order and scaling rules of T and of its iterates. P.M08064 finds a fixed point,
which for these numbers is (5/4, 1/4, 0, 0, …).
-/

module
public import Mathlib.Data.Real.Basic
public import Mathlib.Logic.Function.Iterate

@[expose] public section

noncomputable section
namespace ZeroEstimates.ThresholdIteration

def shiftedProfile2 (γ : ℝ) (om : ℕ → ℝ) (i : ℕ) : ℝ := if i = 0 then om 0 + max γ 0 else om (i - 1)

def upperThreshold2 (γ e : ℝ) (om : ℕ → ℝ) (i : ℕ) : ℝ := max ((shiftedProfile2 γ om i + om i) / 2 - e) 0

def lowerThreshold2 (e : ℝ) (om : ℕ → ℝ) (i : ℕ) : ℝ := max ((om i + om (i + 1)) / 2 - e) 0

def doubleLowerThreshold (γ e : ℝ) (om : ℕ → ℝ) : ℕ → ℝ := fun i => (upperThreshold2 γ e om i + lowerThreshold2 e om i) / 2

def thresholdIterate (γ e : ℝ) (N : ℕ) : ℕ → ℝ := (doubleLowerThreshold γ e)^[N] 0

end ZeroEstimates.ThresholdIteration
