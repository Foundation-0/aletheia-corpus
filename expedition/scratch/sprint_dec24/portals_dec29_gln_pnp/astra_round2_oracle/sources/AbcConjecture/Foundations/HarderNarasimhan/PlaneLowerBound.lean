module

public import AbcConjecture.Foundations.HarderNarasimhan.PlaneCountDefs
import AbcConjecture.Foundations.HarderNarasimhan.PlaneLowerBound.Frames

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard HarderNarasimhan
variable {K : Type} [Field K] [Infinite K] {M : FiniteLengthSystem.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

theorem Plane.lower (P : Plane p M) : ∀ᶠ n : ℕ in atTop,
    ((n + 2).choose 2 : ℕ) * M.mass - (n + 1) * (firstBinomialMoment P.c.z P.c.R + ∑ j, ∑ a, firstBinomialMoment (P.z j a) P.c.R) -
      p * (secondBinomialMoment P.c.z P.c.R + ∑ j, ∑ a, secondBinomialMoment (P.z j a) P.c.R) +
      (∑ j, secondBinomialMoment (P.hStar j) ((p + 1) * P.c.R) + ∑ a, ∑ b, secondBinomialMoment (P.hOff a b) ((p + 1) * P.c.R)) ≤
    FiniteLengthSystem.lg (P.E n) := by
  let z : PlaneLowerBound.Line p → M.F := fun l => l.elim P.c.z fun x => P.z x.1 x.2
  have hz : ∀ l, IsIntegerLabel (z l) P.c.R := fun l => by
    cases l with
    | none => exact P.c.int
    | some x => exact P.int x.1 x.2
  have star : ∀ j, (onRat p fun t => z (PlaneLowerBound.lineAt (.inl j) t)) = pencilLabelsAtDirection P.c.z P.z j := fun j =>
    congrArg (onRat p) (funext fun t => by induction t using OnePoint.rec <;> rfl)
  have off : ∀ a b, (onRat p fun t => z (PlaneLowerBound.lineAt (.inr (a, b)) t)) = pencilLabelsAtAffinePoint P.z a b := fun a b =>
    congrArg (onRat p) (funext fun t => by induction t using OnePoint.rec <;> rfl)
  filter_upwards [PlaneLowerBound.lower hz] with n hn
  simp only [Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type, iInf_option, iInf_prod, star, off] at hn
  exact hn
end AbcFoundations.JetTheory
