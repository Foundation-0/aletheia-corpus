module

public import AbcConjecture.Foundations.HarderNarasimhan.PlaneCountDefs
import AbcConjecture.Foundations.HarderNarasimhan.PlaneUpperBound.OrderFiltration

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard HarderNarasimhan
variable {K : Type} [Field K] [Infinite K] {M : FiniteLengthSystem.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

theorem Plane.intLab_H (P : Plane p M) (j : OnePoint (ZMod p)) : IsIntegerLabel (P.H j) ((p + 1) * P.c.R) :=
  PlaneUpperBound.intLab_H P j
theorem Plane.intLab_Theta (P : Plane p M) : IsIntegerLabel P.Theta ((p ^ 2 + 3 * p + 1) * P.c.R) :=
  ((PlaneUpperBound.intLab_fib P).box (P.c.int'.smul p)).mono (le_of_eq (by ring))
theorem Plane.upper_step (P : Plane p M) (n : ℕ) : FiniteLengthSystem.lg (P.E (n + 1)) ≤ FiniteLengthSystem.lg (P.E n) +
    ∑ i ∈ Finset.range (n + 2), FiniteLengthSystem.lg (P.Theta.step ((p ^ 2 + p + 1) * P.c.R - i)) :=
  (PlaneUpperBound.length_E_le_sum_Theta_steps P (n + 1)).trans (add_le_add (PlaneUpperBound.length_chain_le P) le_rfl)
theorem Plane.upper (P : Plane p M) : ∀ᶠ n : ℕ in atTop, FiniteLengthSystem.lg (P.E n) ≤
    ((n + 2).choose 2 : ℕ) * M.mass - (n + 1) * firstBinomialMoment P.Theta ((p ^ 2 + p + 1) * P.c.R) +
      secondBinomialMoment P.Theta ((p ^ 2 + p + 1) * P.c.R) := by
  have sum : ∀ n, FiniteLengthSystem.lg (P.E n) ≤ ∑ d ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (d + 1),
      FiniteLengthSystem.lg (P.Theta.step ((p ^ 2 + p + 1) * P.c.R - i)) := fun n => by
    induction n with
    | zero => simpa [PlaneUpperBound.chain_zero, FiniteLengthSystem.length_bot₂] using PlaneUpperBound.length_E_le_sum_Theta_steps P 0
    | succ n ih => exact ((P.upper_step n).trans (add_le_add ih le_rfl)).trans_eq (Finset.sum_range_succ _ _).symm
  filter_upwards [eventually_ge_atTop (2 * ((p ^ 2 + 3 * p + 1) * P.c.R))] with n hn
  exact (sum n).trans (HarderNarasimhan.PlaneUpperBound.sum_steps_le P.intLab_Theta (s := 2 * p * P.c.R) (by push_cast; ring) hn)
end AbcFoundations.JetTheory
