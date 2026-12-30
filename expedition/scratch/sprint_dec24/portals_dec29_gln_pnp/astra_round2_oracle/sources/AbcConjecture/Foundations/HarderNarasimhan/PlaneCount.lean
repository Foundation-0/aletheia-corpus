module

public import AbcConjecture.Foundations.HarderNarasimhan.PlaneLowerBound
public import AbcConjecture.Foundations.HarderNarasimhan.PlaneUpperBound
public import AbcConjecture.Foundations.HarderNarasimhan.GradedFiber
public import AbcConjecture.Foundations.HarderNarasimhan.StrongCurve
import AbcConjecture.Foundations.HarderNarasimhan.PlaneCount.Means
import AbcConjecture.Foundations.HarderNarasimhan.PlaneCount.Limit

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard HarderNarasimhan
variable {K : Type} [Field K] [Infinite K] {M : FiniteLengthSystem.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

theorem Plane.mean_Theta (P : Plane p M) : P.Theta.mean = P.c.z.mean + ∑ j, ∑ a, (P.z j a).mean :=
  PlaneCount.mean_Theta P P.intLab_H
theorem Plane.mean_points (P : Plane p M) : ∑ j, (P.hStar j).mean + ∑ a, ∑ b, (P.hOff a b).mean =
    (p + 1) * (P.c.z.mean + ∑ j, ∑ a, (P.z j a).mean) := PlaneCount.mean_points P
theorem Plane.count (P : Plane p M) : ∑ j, nrm (P.hStar j) ^ 2 + ∑ a, ∑ b, nrm (P.hOff a b) ^ 2 -
    p * (nrm P.c.z ^ 2 + ∑ j, ∑ a, nrm (P.z j a) ^ 2) ≤ nrm P.Theta ^ 2 := by
  obtain ⟨n, h₁, h₂⟩ := (P.lower.and P.upper).exists
  have h := h₁.trans h₂
  have hc : (Fintype.card (OnePoint (ZMod p)) : ℝ) = p + 1 := by
    have : Fintype.card (OnePoint (ZMod p)) = Fintype.card (Option (ZMod p)) := Fintype.card_congr (Equiv.refl _)
    rw [this, Fintype.card_option, ZMod.card]; push_cast; ring
  have hT := P.mean_Theta
  have hP := P.mean_points
  simp only [firstBinomialMoment, secondBinomialMoment, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, hc, hT] at h
  have e : ∑ a, ∑ b, (P.hOff a b).mean =
      (p + 1) * (P.c.z.mean + ∑ j, ∑ a, (P.z j a).mean) - ∑ j, (P.hStar j).mean := by linarith
  rw [e] at h
  nlinarith [h]
variable [CharP K p] [PerfectRing K p]
theorem plane (f : ℕ) (c : Cells M) (z : OnePoint (ZMod p) → ZMod p → M.F) (s : OnePoint K) :
    let z₀ : M.F := ((Lev.frob K p).Q f)⁻¹ • c.z
    let z₀' : M.F := ((Lev.frob K p).Q f)⁻¹ • c.z'
    ∑ j, nrm (hC p (allRationalNodes p K) (pencilLabelsAtDirection z₀ z j)) ^ 2 + ∑ a, ∑ b, nrm (hC p (allRationalNodes p K) (pencilLabelsAtAffinePoint z a b)) ^ 2 -
        p * (nrm z₀ ^ 2 + ∑ j, ∑ a, nrm (z j a) ^ 2) ≤
      nrm (hInf p (allRationalNodes p K) (onRat p fun j => (hC p (allRationalNodes p K) (pencilLabelsAtDirection z₀ z j)).curveFiltrationGradedFiber f OnePoint.infty c) s ⊞₂
        (p : ℝ≥0) • z₀') ^ 2 := PlaneCount.plane_inequality Plane.count Plane.intLab_H f c z s
end AbcFoundations.JetTheory
