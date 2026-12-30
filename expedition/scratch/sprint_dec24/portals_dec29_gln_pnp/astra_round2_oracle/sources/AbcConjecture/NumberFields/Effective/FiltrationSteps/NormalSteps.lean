import AbcConjecture.NumberFields.Effective.FiltrationSteps.NormalIntervals
import AbcConjecture.Foundations.Preliminaries.Filtrations.SublatticeCone
import AbcConjecture.Foundations.Preliminaries.Filtrations.JointLaws
import AbcConjecture.Foundations.Places.BitsToNames.NormalLaws
import AbcConjecture.Foundations.HadamardValuedLattices.ValuedLatticeLemmas

open MeasureTheory
open scoped NNReal

noncomputable section

namespace AbcNumberFields.E.Steps
open AbcFoundations

private theorem val_step_of_normal {L : Type*} [RkLat L] {y : Fil L} {d t : ℝ} (pos : 0 < t)
    (law : y.law = ProbabilityTheory.gaussianReal 0 (d ^ 2).toNNReal) (c : ℝ) :
    val (y.step (c * t)) = normalTail (d / t) c := by
  have scale := ProbabilityTheory.gaussianReal_map_const_mul (μ := 0) (v := 1) d
  rw [mul_zero, mul_one, ← Real.toNNReal_of_nonneg (sq_nonneg d)] at scale
  rw [← Fil.law_Ici, law, ← scale, map_measureReal_apply (by fun_prop) measurableSet_Ici, normalTail]
  congr 1
  ext a
  simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq, div_mul_eq_mul_div, le_div_iff₀ pos]

open AbcFoundations.ValLat

theorem val_step_of_gaussian : NormalLawStepLength := by
  intro L _ y v _ law c
  have hsq : ((Real.sqrt (v : ℝ)) ^ 2).toNNReal = v := by
    rw [Real.sq_sqrt (NNReal.coe_nonneg v), Real.toNNReal_coe]
  have h := val_step_of_normal (y := y) (d := Real.sqrt v) (t := 1) one_pos
    (by rw [hsq]; exact law) c
  rwa [mul_one, div_one] at h

theorem d1_step_le_of_gaussian : NearNormalStepsOf := by
  intro hT hV L _ x w v e r b hv hr law hd
  have hsv : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hv)
  have hval := hV L w v hv law
  have e1 : Real.sqrt (2 * Real.pi * v) = Real.sqrt v * Real.sqrt (2 * Real.pi) := by
    rw [mul_comm (2 * Real.pi), Real.sqrt_mul (NNReal.coe_nonneg v)]
  have gap : ∀ a : ℝ, rel (w.step (a - r)) (w.step a) ≤ r / Real.sqrt (2 * Real.pi * v) := by
    intro a
    have le : w.step a ≤ w.step (a - r) := w.anti (by linarith)
    rw [rel, inf_eq_right.2 le, hval, hval, e1]
    have h := hT (Real.sqrt v) (a - r) a hsv
    rw [show a - r - a = -r by ring, abs_neg, abs_of_pos hr] at h
    exact (le_abs_self _).trans h
  have cheb : ∀ (p q : Fil L) (a : ℝ), dist p q ≤ e → rel (p.step a) (q.step (a - r)) ≤ (e / r) ^ 2 := by
    intro p q a h
    have c := Fil.rel_step_le p q a hr
    have h0 : 0 ≤ dist p q := dist_nonneg
    have h2 : dist p q ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ h0 h 2
    rw [div_pow, le_div_iff₀ (by positivity)]
    linarith
  have h1 : rel (x.step b) (w.step b) ≤ (e / r) ^ 2 + r / Real.sqrt (2 * Real.pi * v) :=
    (rel_triangle _ (w.step (b - r)) _).trans (add_le_add (cheb x w b hd) (gap b))
  have h2 : rel (w.step b) (x.step b) ≤ (e / r) ^ 2 + r / Real.sqrt (2 * Real.pi * v) := by
    have t := rel_triangle (w.step b) (w.step (b + r)) (x.step b)
    have c2 := cheb w x (b + r) (by rwa [dist_comm])
    have g2 := gap (b + r)
    rw [add_sub_cancel_right] at c2 g2
    linarith
  rw [d1_eq, mul_div_assoc]
  linarith

end AbcNumberFields.E.Steps
