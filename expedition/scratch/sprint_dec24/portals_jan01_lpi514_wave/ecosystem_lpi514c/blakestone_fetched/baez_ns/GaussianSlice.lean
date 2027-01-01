import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace RareRegularity

/-!
# Adjusting a Gaussian on a finite-dimensional slice

The Hausdorff measure at the real dimension of a normed space is Haar.
Its normalization cancels from the estimates below. In the application
the norm is Euclidean and a common factor in the Gaussian density cancels
as well. No differentiability or global extension of the adjustment is
required. The analytic bounds on the shift and on differences of two
solutions in the no-slip cube are inputs from the paper.
-/

variable {V : Type*} [NormedAddCommGroup V]

/-- Subtracting a correction controlled by the *output* difference
makes the inverse 2-Lipschitz. -/
theorem inverse_bound {x y a b : V}
    (h : ‖(x-a) - (y-b)‖ ≤ ‖a-b‖) : dist x y ≤ 2 * dist a b := by
  rw [dist_eq_norm, dist_eq_norm]
  have e : x-y = (x-a)-(y-b)+(a-b) := by abel
  rw [e, two_mul]
  exact (norm_add_le _ _).trans (add_le_add h le_rfl)

variable [MeasurableSpace V] [BorelSpace V]
variable {s : Set V} {f : V → V}

/-- Pushforward of volume on the starting set, bounded as measures.
Lipschitz control only on the inverse on the image suffices. -/
theorem volume_domination (hs : MeasurableSet s) (hf : ContinuousOn f s)
    (hi : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ 2 * dist (f x) (f y))
    (k : ℕ) :
    Measure.map f ((μH[(k:ℝ)] : Measure V).restrict s) ≤
      (2:ℝ≥0∞)^k • ((μH[(k:ℝ)] : Measure V).restrict (f '' s)) := by
  have inj : InjOn f s := by
    intro x hx y hy e
    have h := hi x hx y hy
    rw [e, dist_self, mul_zero] at h
    exact dist_le_zero.mp h
  let g := Function.invFunOn f s
  have left : LeftInvOn g f s := inj.leftInvOn_invFunOn
  have lip : LipschitzOnWith 2 g (f '' s) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [left hx, left hy]
    simpa using hi x hx y hy
  apply Measure.le_iff.mpr
  intro t ht
  rw [Measure.map_apply_of_aemeasurable (hf.aemeasurable hs) ht,
    Measure.smul_apply, Measure.restrict_apply ht, smul_eq_mul]
  have subset : f ⁻¹' t ∩ s ⊆ g '' (t ∩ f '' s) := by
    rintro x ⟨htx, hsx⟩
    exact ⟨f x, ⟨htx, ⟨x, hsx, rfl⟩⟩, left hsx⟩
  rw [Measure.restrict_apply' hs]
  refine (measure_mono subset).trans ?_
  have b := (lip.mono (inter_subset_right (s := t))).hausdorffMeasure_image_le
    (Nat.cast_nonneg (α := ℝ) k)
  simpa only [ENNReal.rpow_natCast, ENNReal.coe_ofNat] using b

/-- Weighted estimate on a slice. -/
theorem weighted_image (hs : MeasurableSet s) (hf : ContinuousOn f s)
    (hi : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ 2 * dist (f x) (f y))
    (w : V → ℝ≥0∞) (hw : Measurable w) (q : ℝ≥0∞)
    (hq : ∀ x ∈ s, q * w x ≤ w (f x)) (k : ℕ) :
    q * (∫⁻ x in s, w x ∂μH[(k:ℝ)]) ≤
      2^k * (∫⁻ y in f '' s, w y ∂μH[(k:ℝ)]) := by
  let μ : Measure V := μH[(k:ℝ)]
  have bd := volume_domination hs hf hi k
  calc
    _ = ∫⁻ x in s, q * w x ∂μ := (lintegral_const_mul q hw).symm
    _ ≤ ∫⁻ x in s, w (f x) ∂μ := setLIntegral_mono' hs hq
    _ = ∫⁻ y, w y ∂Measure.map f (μ.restrict s) :=
      (lintegral_map' hw.aemeasurable (hf.aemeasurable hs)).symm
    _ ≤ ∫⁻ y, w y ∂((2:ℝ≥0∞)^k • μ.restrict (f '' s)) :=
      lintegral_mono' bd (le_refl w)
    _ = _ := by rw [lintegral_smul_measure, smul_eq_mul]

/-- Gaussian density without its normalizing constant. -/
def gaussian (σ : ℝ) (x : V) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-((‖x‖ / σ)^2 / 2)))

omit [MeasurableSpace V] [BorelSpace V] in
theorem density_bound {x y : V} {B δ σ : ℝ} (hσ : 0 < σ)
    (hx : ‖x‖ / σ ≤ B) (hmove : ‖y-x‖ / σ ≤ δ) :
    ENNReal.ofReal (Real.exp (-(B*δ+δ^2/2))) * gaussian σ x ≤ gaussian σ y := by
  have hy : ‖y‖ / σ ≤ ‖x‖ / σ + δ := by
    have e : y = y-x+x := by abel
    have h : ‖y‖ ≤ ‖y-x‖ + ‖x‖ := by
      calc
        ‖y‖ = ‖y-x+x‖ := congrArg norm e
        _ ≤ _ := norm_add_le _ _
    have k := div_le_div_of_nonneg_right h hσ.le
    rw [add_div] at k
    exact k.trans (by linarith)
  have d0 : 0 ≤ δ := (div_nonneg (norm_nonneg _) hσ.le).trans hmove
  have h2 := pow_le_pow_left₀ (div_nonneg (norm_nonneg y) hσ.le) hy 2
  unfold gaussian
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_right hx d0]

/-- The slice estimate for the adjustment in the paper. The two Gaussian
integrals can both be divided by the same normalizing constant. -/
theorem gaussian_image (hs : IsCompact s) (hf : ContinuousOn f s)
    (hcorr : ∀ x ∈ s, ∀ y ∈ s, ‖(x-f x)-(y-f y)‖ ≤ ‖f x-f y‖)
    {B δ σ : ℝ} (hσ : 0 < σ)
    (hb : ∀ x ∈ s, ‖x‖ / σ ≤ B) (hm : ∀ x ∈ s, ‖f x-x‖ / σ ≤ δ) (k : ℕ) :
    ENNReal.ofReal (Real.exp (-(B*δ+δ^2/2))) *
      (∫⁻ x in s, gaussian σ x ∂μH[(k:ℝ)]) ≤
      2^k * (∫⁻ y in f '' s, gaussian σ y ∂μH[(k:ℝ)]) := by
  have hw : Measurable (gaussian σ : V → ℝ≥0∞) := by
    unfold gaussian
    exact ENNReal.measurable_ofReal.comp (by fun_prop)
  exact weighted_image hs.measurableSet hf
    (fun x hx y hy => inverse_bound (hcorr x hx y hy)) _ hw _
    (fun x hx => density_bound hσ (hb x hx) (hm x hx)) k

#print axioms inverse_bound
#print axioms volume_domination
#print axioms weighted_image
#print axioms density_bound
#print axioms gaussian_image
end RareRegularity
