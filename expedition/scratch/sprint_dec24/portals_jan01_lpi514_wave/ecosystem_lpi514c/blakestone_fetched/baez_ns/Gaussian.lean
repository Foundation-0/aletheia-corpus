import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory Real Set
noncomputable section
namespace ShiftBound
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
/-- Unnormalized density, with no dimension-dependent prefactor. -/
def weight (x : V) : ℝ := exp (-(1/2 : ℝ) * ‖x‖^2)

/-- The value of the normalized standard Gaussian prefactor cancels.
    Pair a displacement and its reflection before integrating. -/
theorem reflected_pair (x z : V) :
    2 * weight z * weight x ≤ weight (z + x) + weight (z - x) := by
  let a : ℝ := -(1/2) * ‖z + x‖^2
  let b : ℝ := -(1/2) * ‖z - x‖^2
  let m : ℝ := -(1/2) * ‖z‖^2 + -(1/2) * ‖x‖^2
  have hm : a + b = 2*m := by
    dsimp [a, b, m]
    nlinarith [parallelogram_law_with_norm ℝ z x]
  have one (y : ℝ) : exp m * (y - m + 1) ≤ exp y := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y-m)) (Real.exp_pos m).le
    rwa [← Real.exp_add, show m + (y - m) = y by ring] at h
  have hs : 2 * exp m ≤ exp a + exp b := by
    nlinarith [one a, one b, congrArg (fun u => exp m * u) hm]
  unfold weight
  rw [mul_assoc, ← Real.exp_add]
  exact hs

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem weight_integrable : Integrable (weight : V → ℝ) volume := by
  have hi := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (b := ((1/2 : ℝ) : ℂ)) (by norm_num) 0 (0 : V)).norm
  simpa only [weight, zero_mul, add_zero, Complex.norm_exp, ← Complex.ofReal_pow,
    ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re] using hi

/-- For every measurable centrally symmetric set in any finite-dimensional
    real Hilbert space, a Gaussian shift costs at most exp(-‖z‖²/2) in
    the lower bound. Both integrals use the same unnormalized density. -/
theorem translated_mass (S : Set V) (hS : MeasurableSet S)
    (symm : ∀ x, -x ∈ S ↔ x ∈ S) (z : V) :
    weight z * (∫ x in S, weight x) ≤ ∫ x in {y | y - z ∈ S}, weight x := by
  let H : V → ℝ := S.indicator weight
  let G : V → ℝ := S.indicator (fun x => weight (z + x))
  have hH : Integrable H volume := weight_integrable.indicator hS
  have hG : Integrable G volume := (weight_integrable.comp_add_left z).indicator hS
  have mono : (fun x => 2 * weight z * H x) ≤ (fun x => G x + G (-x)) := by
    intro x
    by_cases hx : x ∈ S
    · simp only [H, G, indicator_of_mem hx, indicator_of_mem ((symm x).mpr hx)]
      simpa only [sub_eq_add_neg] using reflected_pair x z
    · have hxn : -x ∉ S := mt (symm x).mp hx
      simp only [H, G, indicator_of_not_mem hx, indicator_of_not_mem hxn, mul_zero,
        add_zero, le_refl]
  have h := integral_mono (hH.const_mul (2 * weight z)) (hG.add hG.comp_neg) mono
  change (∫ x, 2 * weight z * H x) ≤ ∫ x, G x + G (-x) at h
  rw [integral_const_mul, integral_add hG hG.comp_neg, integral_neg_eq_self] at h
  have hmeas : MeasurableSet {y : V | y - z ∈ S} := hS.preimage (measurable_id.sub measurable_const)
  have htranslate : (∫ x in {y | y - z ∈ S}, weight x) = ∫ x, G x := by
    rw [← integral_indicator hmeas, ← integral_add_left_eq_self _ z]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ S <;> simp [G, Set.indicator, hx]
  rw [htranslate, ← integral_indicator hS]
  change weight z * (∫ x, H x) ≤ ∫ x, G x
  linarith

#print axioms reflected_pair
#print axioms weight_integrable
#print axioms translated_mass
end ShiftBound
