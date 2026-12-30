module

public import AbcConjecture.Foundations.HarderNarasimhan.PlaneCountDefs
import AbcConjecture.Foundations.Preliminaries.Filtrations.GradingInvariants

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
namespace PlaneCount
open HCone HarderNarasimhan
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

theorem onRat_rat (y : OnePoint (ZMod p) → M.F) (t : OnePoint (ZMod p)) : onRat p y (rat p t) = y t :=
  congrArg y (Function.leftInverse_invFun (rat p).injective t)

theorem sum_allRationalNodes (g : OnePoint K → ℝ) : ∑ v ∈ allRationalNodes p K, g v = ∑ t, g (rat p t) := Finset.sum_map ..

theorem sum_onePoint (g : OnePoint (ZMod p) → ℝ) : ∑ t, g t = g OnePoint.infty + ∑ a : ZMod p, g a :=
  Fintype.sum_option g

theorem sum_onePoint_const (c : ℝ) : ∑ _ : OnePoint (ZMod p), c = (p + 1) * c := by
  rw [sum_onePoint, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  ring

theorem sum_off (g : OnePoint (ZMod p) → ZMod p → ℝ) :
    ∑ a, ∑ b, (g OnePoint.infty b + ∑ s : ZMod p, g s (a + s * b)) = p * ∑ j, ∑ a, g j a := by
  have shift : ∀ s b : ZMod p, ∑ a, g s (a + s * b) = ∑ a, g s a := fun s b =>
    Equiv.sum_comp (Equiv.addRight (s * b)) (g s)
  rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib, Finset.sum_comm (f := fun a (s : ZMod p) => g s (a + s * _)), shift,
    Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ← Finset.mul_sum, sum_onePoint, mul_add]

variable [Infinite K]

theorem mean_hFin {y : OnePoint (ZMod p) → M.F} {R : ℕ} (hy : ∀ t, IsIntegerLabel (y t) R) (s : OnePoint K) :
    (hFin (allRationalNodes p K) (onRat p y) R s).mean = ∑ t, (y t).mean := by
  have lab : ∀ v, (ofNodes (allRationalNodes p K) (onRat p y) R).z v = onRat p y ((allRationalNodes p K).equivFin.symm v).1 := fun v =>
    (hy _).intPart
  rw [hFin, Data.mean_fib _ (pt_ne_zero s)]
  simp only [lab]
  rw [(allRationalNodes p K).equivFin.symm.sum_comp fun v => (onRat p y v.1).mean,
    Finset.sum_coe_sort _ fun v => (onRat p y v).mean, sum_allRationalNodes]
  simp only [onRat_rat]

omit [Infinite K] in
theorem mean_gradedFiber (b : Curve M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (c : Cells M) (s : OnePoint K) :
    (b.curveGradedFiber g hg c).mean = (b.fib (pt s)).mean := by
  simp only [Fil.mean_eq_integral_val, Curve.curveGradedFiber, Curve.fib, IsFil.fil_step, FiniteLengthSystem.val_eq_length, Subbundle₂.length_subbundleGradedFiber hg,
    Subbundle₂.length_fiber_eq_rank _ (pt_ne_zero s)]

variable (P : Plane p M)

theorem mean_hStar (j : OnePoint (ZMod p)) : (P.hStar j).mean = P.c.z.mean + ∑ a, (P.z j a).mean :=
  (mean_hFin (fun t => by cases t; exacts [P.c.int, P.int j _]) _).trans (sum_onePoint _)

theorem mean_hOff (a b : ZMod p) :
    (P.hOff a b).mean = (P.z OnePoint.infty b).mean + ∑ s : ZMod p, (P.z s (a + s * b)).mean :=
  (mean_hFin (fun t => by cases t <;> exact P.int _ _) _).trans (sum_onePoint _)

theorem mean_H (j : OnePoint (ZMod p)) : (P.H j).mean = P.c.z.mean + ∑ a, (P.z j a).mean :=
  (mean_gradedFiber _ _ _ OnePoint.infty).trans (mean_hStar P j)

theorem mean_Theta (hH : ∀ j, IsIntegerLabel (P.H j) ((p + 1) * P.c.R)) :
    P.Theta.mean = P.c.z.mean + ∑ j, ∑ a, (P.z j a).mean := by
  rw [Plane.Theta, Fil.mean_box, mean_hFin hH, Fil.mean_smul]
  simp only [mean_H, Finset.sum_add_distrib, sum_onePoint_const, NNReal.coe_natCast]
  linear_combination p * P.c.opp.mean_add

theorem mean_points : ∑ j, (P.hStar j).mean + ∑ a, ∑ b, (P.hOff a b).mean =
    (p + 1) * (P.c.z.mean + ∑ j, ∑ a, (P.z j a).mean) := by
  simp only [mean_hStar, mean_hOff]
  rw [sum_off fun j a => (P.z j a).mean, Finset.sum_add_distrib, sum_onePoint_const]
  ring

end PlaneCount
end AbcFoundations.JetTheory
