/- Reading edition
Averages a ℤᵈ-periodic function over the real torus, proves continuity, integrability and
translation invariance of the average, and uses Fourier uniqueness to show suitable
quasi-periodic functions with zero average vanish.
-/

import P.Siegel.T.ThetaTranslationOperatorBasics
set_option autoImplicit false

noncomputable section
namespace Siegel2.GaloisActionOnDomainPoints
open Matrix Complex Filter Topology MeasureTheory UnitAddTorus
variable {d : Type} [Fintype d]

abbrev torusHaar (d : Type) [Fintype d] : Measure (UnitAddTorus d) := Measure.pi fun _ => AddCircle.haarAddCircle
def prob (t : d → ℝ) : UnitAddTorus d := fun i => (t i : UnitAddCircle)
theorem torusProj_isOpenQuotientMap : IsOpenQuotientMap (prob (d := d)) :=
  IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk
def ignoreExtra (x : UnitAddTorus d) : d → ℝ := Function.surjInv torusProj_isOpenQuotientMap.surjective x
theorem exists_int_shift_lift (t : d → ℝ) : ∃ m : d → ℤ, realPeriodCoords (ignoreExtra (prob t)) = realPeriodCoords t + matrixCentralizer m := by
  have h : prob (ignoreExtra (prob t)) = prob t := Function.surjInv_eq _ _
  have : ∀ i, ∃ n : ℤ, ignoreExtra (prob t) i = t i + n := fun i => by
    obtain ⟨n, hn⟩ := (QuotientAddGroup.eq.1 (congrFun h i).symm)
    exact ⟨n, by simp at hn; linarith⟩
  choose m hm using this
  exact ⟨m, by ext i; simp [realPeriodCoords, hm, intVecToComplex_apply]⟩
theorem mFourier_torusProj (n : d → ℤ) (t : d → ℝ) : mFourier n (prob t) = ex (matrixCentralizer n ⬝ᵥ realPeriodCoords t) := by
  simp only [mFourier, prob, ContinuousMap.coe_mk, fourier_coe_apply, ex, dotProduct, Finset.mul_sum, exp_sum]
  congr 1; ext i; congr 1; simp [intVecToComplex_apply, realPeriodCoords, mul_assoc]

def IsLatticePeriodic2 (G : (d → ℂ) → ℂ) : Prop := ∀ z m, G (z + matrixCentralizer m) = G z
def hat (G : (d → ℂ) → ℂ) (w : d → ℂ) (x : UnitAddTorus d) : ℂ := G (w + realPeriodCoords (ignoreExtra x))
def torusAverage (G : (d → ℂ) → ℂ) (w : d → ℂ) : ℂ := ∫ x, hat G w x ∂torusHaar d
variable {G : (d → ℂ) → ℂ}
theorem hat_torusProj (hp : IsLatticePeriodic2 G) (w : d → ℂ) (t : d → ℝ) : hat G w (prob t) = G (w + realPeriodCoords t) := by
  obtain ⟨m, hm⟩ := exists_int_shift_lift t
  rw [hat, hm, ← add_assoc, hp]
theorem continuous_hat (hc : Continuous G) (hp : IsLatticePeriodic2 G) : Continuous fun p : (d → ℂ) × UnitAddTorus d => hat G p.1 p.2 := by
  rw [← (IsOpenQuotientMap.id.prodMap torusProj_isOpenQuotientMap).continuous_comp_iff]
  simp only [Function.comp_def, Prod.map, id, hat_torusProj hp]
  unfold realPeriodCoords; fun_prop
theorem integrable_hat (hc : Continuous G) (hp : IsLatticePeriodic2 G) (w : d → ℂ) : Integrable (hat G w) (torusHaar d) :=
  ((continuous_hat hc hp).comp (Continuous.prodMk_right w)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
theorem torusAverage_real_shift (hp : IsLatticePeriodic2 G) {w : d → ℂ} (hw : IsRealValued w) : torusAverage G w = torusAverage G 0 := by
  rw [torusAverage, torusAverage, ← integral_add_right_eq_self (hat G 0) (prob fun i => (w i).re)]
  congr 1; ext x
  obtain ⟨t, rfl⟩ := torusProj_isOpenQuotientMap.surjective x
  have : prob t + (prob fun i => (w i).re) = prob (t + fun i => (w i).re) := by ext i; simp [prob]
  rw [this, hat_torusProj hp, hat_torusProj hp]; congr 1
  ext i; apply Complex.ext <;> simp [realPeriodCoords, hw i, add_comm]
theorem differentiable_torusAverage_line (he : IsSeparatelyHolomorphic G) (hp : IsLatticePeriodic2 G) (p q : d → ℂ) : Differentiable ℂ fun ζ : ℂ => torusAverage G (p + ζ • q) := by
  intro hParam
  let F : UnitAddTorus d → ℂ → ℂ := fun x ζ => hat G (p + ζ • q) x
  have hF : Continuous F.uncurry :=
    (continuous_hat he.1 hp).comp (f := fun z : UnitAddTorus d × ℂ => (p + z.2 • q, z.1)) (by fun_prop)
  have hd : ∀ x, Differentiable ℂ (F x) := fun x => by
    simpa only [F, hat, add_right_comm p] using he.2 (p + realPeriodCoords (ignoreExtra x)) q
  obtain ⟨C, hC⟩ := (isCompact_univ.prod (isCompact_closedBall hParam 2)).exists_bound_of_continuousOn hF.continuousOn
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := torusHaar d) (F := fun ζ x => F x ζ)
    (F' := fun ζ x => deriv (F x) ζ) (bound := fun _ => C / 1) (Metric.ball_mem_nhds hParam one_pos)
    (Eventually.of_forall fun ζ => (integrable_hat he.1 hp _).1) (integrable_hat he.1 hp _)
    ((measurable_deriv_with_param hF).comp (measurable_prodMk_right)).aestronglyMeasurable
    (Eventually.of_forall fun x ζ hζ => ?_) (integrable_const _)
    (Eventually.of_forall fun x ζ _ => (hd x ζ).hasDerivAt)).2.differentiableAt
  refine norm_deriv_le_of_forall_mem_sphere_norm_le one_pos (hd x).diffContOnCl fun z hz => hC (x, z) ⟨trivial, ?_⟩
  have := dist_triangle z ζ hParam
  rw [Metric.mem_sphere] at hz
  rw [Metric.mem_ball] at hζ
  rw [Metric.mem_closedBall]; linarith
theorem torusAverage_const (he : IsSeparatelyHolomorphic G) (hp : IsLatticePeriodic2 G) (w : d → ℂ) : torusAverage G w = torusAverage G 0 := by
  have := eq_zero_of_real_zero ((differentiable_torusAverage_line he hp (realPeriodCoords fun i => (w i).re) (realPeriodCoords fun i => (w i).im)).sub_const (torusAverage G 0))
    (fun x => sub_eq_zero.2 (torusAverage_real_shift hp fun i => by simp [realPeriodCoords])) I
  convert sub_eq_zero.1 this using 2
  ext i; apply Complex.ext <;> simp [realPeriodCoords]
theorem eq_zero_of_average_zero (he : IsSeparatelyHolomorphic G) (hp : IsLatticePeriodic2 G)
    (H : ∀ n : d → ℤ, ∃ (c : ℂ) (w : d → ℂ), ∀ z, ex (matrixCentralizer n ⬝ᵥ z) * G z = c * G (w + z)) (h0 : torusAverage G 0 = 0) (z : d → ℂ) :
    G z = 0 := by
  refine he.eq_zero_of_real_vanishing (fun y hy => ?_) z
  let f : C(UnitAddTorus d, ℂ) := ⟨hat G 0, (continuous_hat he.1 hp).comp (Continuous.prodMk_right 0)⟩
  have hc : mFourierCoeff f = 0 := by
    ext n
    obtain ⟨c, w, h⟩ := H (-n)
    have : mFourierCoeff f n = ∫ x, c * hat G w x ∂torusHaar d := by
      change ∫ x, mFourier (-n) x • hat G 0 x ∂torusHaar d = _
      congr 1; ext x
      obtain ⟨t, rfl⟩ := torusProj_isOpenQuotientMap.surjective x
      rw [mFourier_torusProj, hat_torusProj hp, hat_torusProj hp, zero_add, smul_eq_mul, h]
    rw [this, integral_const_mul]
    change c * torusAverage G w = 0
    rw [torusAverage_const he hp, h0, mul_zero]
  have hs := hasSum_mFourier_series_of_summable (f := f) (by rw [hc]; exact summable_zero)
  simp only [hc, Pi.zero_apply, zero_smul] at hs
  have : hat G 0 (prob fun i => (y i).re) = 0 := DFunLike.congr_fun (hs.unique hasSum_zero) _
  rwa [hat_torusProj hp, zero_add, ← hy.eq] at this
theorem fourier_coeff_hasSum_zero {Ξ : Type} [DecidableEq d] {b : Ξ → ℂ} (hb : Summable fun ξ => ‖b ξ‖) (n : Ξ → d → ℤ)
    (h : ∀ t : d → ℝ, ∑' ξ, b ξ * ex (matrixCentralizer (n ξ) ⬝ᵥ realPeriodCoords t) = 0) (n₀ : d → ℤ) :
    HasSum (fun ξ => if n₀ = n ξ then b ξ else 0) 0 := by
  have h1 : Summable fun ξ => b ξ • mFourier (n ξ) :=
    Summable.of_norm (by simpa only [norm_smul, mFourier_norm, mul_one] using hb)
  have h2 : ∑' ξ, b ξ • mFourier (n ξ) = 0 := by
    ext x
    obtain ⟨t, rfl⟩ := torusProj_isOpenQuotientMap.surjective x
    rw [← ContinuousMap.tsum_apply h1]
    simpa [mFourier_torusProj] using h t
  have h3 := (h2 ▸ h1.hasSum).mapL ((innerSL ℂ (ContinuousMap.toLp (E := ℂ) 2 (torusHaar d) ℂ (mFourier n₀))).comp
    (ContinuousMap.toLp (E := ℂ) 2 (torusHaar d) ℂ))
  rw [map_zero] at h3
  refine (funext fun ξ => ?_ : (fun ξ => if n₀ = n ξ then b ξ else 0) = _) ▸ h3
  have := orthonormal_iff_ite.1 (orthonormal_mFourier (d := d)) n₀ (n ξ)
  rw [map_smul, smul_eq_mul]
  change _ = b ξ * inner ℂ (mFourierLp 2 n₀) (mFourierLp 2 (n ξ))
  rw [this]; simp

end Siegel2.GaloisActionOnDomainPoints
