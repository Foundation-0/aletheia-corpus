import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open MeasureTheory Real Set
noncomputable section
namespace StableReturns

/- Scalar strip identity for the truncated Abel inverse. The cutoff M is a
   support bound in the radial variable. No integrals are postulated. -/
def stopRadius (J M θ : ℝ) : ℝ := M * J / max J (M * |sin θ|)

theorem stopRadius_pos {J M : ℝ} (hJ : 0 < J) (hM : 0 < M) (θ : ℝ) :
    0 < stopRadius J M θ := by
  exact div_pos (mul_pos hM hJ) (lt_of_lt_of_le hJ (le_max_left _ _))

theorem stopRadius_iff {J M q : ℝ} (hJ : 0 < J) (hM : 0 < M)
    (hq : 0 < q) (θ : ℝ) :
    q ≤ stopRadius J M θ ↔ q ≤ M ∧ |q * sin θ| ≤ J := by
  have hmax : 0 < max J (M * |sin θ|) := lt_of_lt_of_le hJ (le_max_left _ _)
  rw [stopRadius, le_div_iff₀ hmax, mul_max_of_nonneg _ _ hq.le, max_le_iff,
    mul_le_mul_right hJ, abs_mul, abs_of_pos hq,
    show q * (M * |sin θ|) = M * (q * |sin θ|) by ring, mul_le_mul_left hM]

theorem radial_FTC (f g : ℝ → ℝ) (hf : ∀ t, HasDerivAt f (g t) t)
    (hg : Continuous g) {s : ℝ} (hs : 0 < s) :
    (∫ q in Ioc 0 s, q * g (q^2)) = (f (s^2) - f 0) / 2 := by
  have d : ∀ q ∈ uIcc 0 s, HasDerivAt (fun x : ℝ => f (x^2) / 2) (q * g (q^2)) q := by
    intro q _
    have hh := ((hf (q^2)).comp q ((hasDerivAt_id' q).pow 2)).div_const 2
    convert hh using 1
    simp
    ring
  rw [← intervalIntegral.integral_of_le hs.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt d (by
      apply Continuous.intervalIntegrable
      fun_prop)]
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0)]
  ring

/-- Equivalently one fourth of this integral gives the first-quadrant formula. -/
theorem abel_strip (f g : ℝ → ℝ) (hf : ∀ t, HasDerivAt f (g t) t)
    (hg : Continuous g) {J M : ℝ} (hJ : 0 < J) (hM : 0 < M)
    (tail : ∀ t, M^2 < t → g t = 0) :
    (∫ p : ℝ × ℝ, if |p.2| ≤ J then g (p.1^2 + p.2^2) else 0)
      = ∫ θ in Ioo (-π) π, (f (stopRadius J M θ ^ 2) - f 0) / 2 := by
  let b : ℝ × ℝ → ℝ := fun p => if |p.1 * sin p.2| ≤ J then p.1 * g (p.1^2) else 0
  have pol : (fun p : ℝ × ℝ => p.1 •
      (if |(polarCoord.symm p).2| ≤ J then
        g ((polarCoord.symm p).1^2 + (polarCoord.symm p).2^2) else 0)) = b := by
    funext p
    change p.1 * (if |p.1 * sin p.2| ≤ J then
      g ((p.1 * cos p.2)^2 + (p.1 * sin p.2)^2) else 0) = _
    have key : (p.1 * cos p.2)^2 + (p.1 * sin p.2)^2 = p.1^2 := by
      rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
    rw [key]
    unfold b
    split <;> simp
  rw [← integral_comp_polarCoord_symm, pol, Measure.volume_eq_prod]
  change (∫ p in Ioi (0:ℝ) ×ˢ Ioo (-π) π, b p ∂volume.prod volume) = _
  let t : Set (ℝ × ℝ) := {p | p.1 ≤ M}
  have ht : MeasurableSet t := measurableSet_le measurable_fst measurable_const
  have hb : b = t.indicator b := by
    funext p
    by_cases hp : p ∈ t
    · rw [indicator_of_mem hp]
    · rw [indicator_of_not_mem hp]
      have hp' : M < p.1 := lt_of_not_ge hp
      simp [b, tail (p.1^2) (by nlinarith)]
  have hh : (Ioi (0:ℝ) ×ˢ Ioo (-π) π) ∩ t = Ioc 0 M ×ˢ Ioo (-π) π := by
    ext p
    simp [t, and_assoc, and_left_comm, and_comm]
  calc
    _ = (∫ p in (Ioi (0:ℝ) ×ˢ Ioo (-π) π) ∩ t, b p ∂volume.prod volume) := by
      rw [← setIntegral_indicator ht, ← hb]
    _ = (∫ p in Ioo (-π) π ×ˢ Ioc 0 M, b p.swap ∂volume.prod volume) := by
      rw [hh, setIntegral_prod_swap]
    _ = _ := by
      have hint : IntegrableOn (fun p : ℝ × ℝ => b p.swap)
          (Ioo (-π) π ×ˢ Ioc 0 M) (volume.prod volume) := by
        let u : Set (ℝ × ℝ) := {p | |p.2 * sin p.1| ≤ J}
        have hu : MeasurableSet u := measurableSet_le (by fun_prop) measurable_const
        have hi : IntegrableOn (fun p : ℝ × ℝ => p.2 * g (p.2^2))
            (Icc (-π) π ×ˢ Icc 0 M) (volume.prod volume) := by
          apply ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
          fun_prop
        exact (hi.indicator hu).mono_set (Set.prod_mono Ioo_subset_Icc_self Ioc_subset_Icc_self)
      rw [setIntegral_prod _ hint]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro θ _
      have heq : Ioc 0 M ∩ {q | |q * sin θ| ≤ J} = Ioc 0 (stopRadius J M θ) := by
        ext q
        by_cases hq : 0 < q
        · simp [hq, stopRadius_iff hJ hM hq θ]
        · simp [hq]
      have hm : MeasurableSet {q : ℝ | |q * sin θ| ≤ J} :=
        measurableSet_le (by fun_prop) measurable_const
      change (∫ q in Ioc 0 M, {q : ℝ | |q * sin θ| ≤ J}.indicator
        (fun q => q * g (q^2)) q) = _
      rw [setIntegral_indicator hm, heq, radial_FTC f g hf hg (stopRadius_pos hJ hM θ)]


/-- Normalization on the full strip. Symmetry gives -4/π on the quadrant.
    Applied to f(t) = aᵢ(x+t e) and M beyond support of both f and g,
    the angular error here is exactly the remainder in the paper. -/
theorem normalized_strip (f g : ℝ → ℝ) (hf : ∀ t, HasDerivAt f (g t) t)
    (hg : Continuous g) {J M : ℝ} (hJ : 0 < J) (hM : 0 < M)
    (tail : ∀ t, M^2 < t → g t = 0) :
    (-1 / π) * (∫ p : ℝ × ℝ, if |p.2| ≤ J then g (p.1^2 + p.2^2) else 0)
      = f 0 - (∫ θ in Ioo (-π) π, f (stopRadius J M θ ^ 2)) / (2*π) := by
  have cf : Continuous f := continuous_iff_continuousAt.2 (fun t => (hf t).continuousAt)
  have cr : Continuous (stopRadius J M) := by
    unfold stopRadius
    exact continuous_const.div (continuous_const.max
      (continuous_const.mul Real.continuous_sin.abs))
      (fun _ => ne_of_gt (lt_of_lt_of_le hJ (le_max_left _ _)))
  have hi : IntegrableOn (fun θ => f (stopRadius J M θ ^ 2)) (Ioo (-π) π) volume := by
    have hh := (cf.comp (cr.pow 2)).continuousOn
        (s := Icc (-π) π) |>.integrableOn_compact (μ := volume) isCompact_Icc
    exact hh.mono_set Ioo_subset_Icc_self
  have hc : IntegrableOn (fun _ : ℝ => f 0) (Ioo (-π) π) volume :=
    integrableOn_const.mpr (Or.inr (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top))
  rw [abel_strip f g hf hg hJ hM tail, integral_div, integral_sub hi hc, setIntegral_const,
    Real.volume_real_Ioo, max_eq_left (by linarith [Real.pi_pos]), smul_eq_mul]
  field_simp [Real.pi_ne_zero]
  ring

#print axioms radial_FTC
#print axioms abel_strip
#print axioms normalized_strip
end StableReturns
