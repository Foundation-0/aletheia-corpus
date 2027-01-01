import Erdos1183.WorldAssembly
import Erdos1183.TerminalFullChecks
import Erdos1183.TreeCrossBill
import Erdos1183.Explicit

/-!
# The order of the largest guaranteed monochromatic sublattice

The answer to Erdős–Ulam 1183(i) is linear. The upper bound uses only
colourings which are constant on each level of the Boolean lattice.
-/
namespace Erdos1183
open Filter Asymptotics

namespace World
open Tree.Dyadic Tree.Compare.Clock
variable {B D C n : ℕ} {F : Profile B} {A : Setup F} {P : World}

theorem all_trials (z : RowRoom A D C P.H P.B n) :
    AllTrials A P C D n := by
  intro S U N Ω inst μ E X h
  exact h.tests z (fun {_ _ _} a hk hg => h.full_checks z a hk hg) (h.extra z)

theorem ready_for_trials (h : Calibrated A D C) : ReadyForTrials A C D :=
  uniform_trials h (fun _ _ z => all_trials z)

end World

/-- One uniform linear bound on the number of ideals, for every finite
partially ordered set with positive integer weights and every starting rank. -/
theorem linear_words : LinearWords :=
  World.words_of_trials (fun _ _ _ h => World.ready_for_trials h)

/-- Upper bound for the Erdős–Ulam function in all dimensions. -/
theorem linear_upper : ∃ C : ℕ, ∀ n : ℕ, f n ≤ C * (n+1) :=
  linear_of_words linear_words

/-- Part (i) in the Formal Conjectures notation, with answer n. -/
theorem erdos_1183.parts.i :
    (fun n : ℕ ↦ (f n : ℝ)) =Θ[atTop] erdos_1183.parts.i.answer :=
  theta_of_words linear_words

/-- Same conclusion with the two closure operations written out in Explicit.value. -/
theorem explicit_order :
    (fun n : ℕ ↦ (Explicit.value n : ℝ)) =Θ[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  simp only [Explicit.agrees]
  exact erdos_1183.parts.i

end Erdos1183
