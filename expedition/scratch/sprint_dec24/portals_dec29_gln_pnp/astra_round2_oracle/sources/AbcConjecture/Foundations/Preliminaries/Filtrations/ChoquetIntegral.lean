module

public import AbcConjecture.Foundations.Preliminaries.Filtrations.FiniteSteps
public import AbcConjecture.Foundations.Preliminaries.Filtrations.ChoquetFinite

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
namespace Fil
open HCone ValLat
variable {L : Type*} [RkLat L] {χ ψ : L → ℝ} {x y : Fil L}

def integrand (χ : L → ℝ) (x : Fil L) (a : ℝ) : ℝ := χ (x.step a) - if a ≤ 0 then χ ⊤ else 0

theorem choquet_eq_integrand (int : Integrable (integrand χ x)) : choquet χ x = ∫ a, integrand χ x a :=
  choquet_eq_integral int

theorem choquet_zero (h₀ : χ ⊥ = 0) : choquet χ (0 : Fil L) = 0 := by rw [← ind_bot, choquet_ind h₀, h₀]

theorem choquet_const_mul (c : ℝ) (χ : L → ℝ) (x : Fil L) : choquet (fun S => c * χ S) x = c * choquet χ x := by
  simp only [choquet, ← mul_sub, integral_const_mul, mul_add]

private theorem setIntegral_comp_div {s : Set ℝ} (hs : MeasurableSet s) {t : ℝ} (ht : 0 < t)
    (stable : ∀ a, a / t ∈ s ↔ a ∈ s) (f : ℝ → ℝ) : ∫ a in s, f (a / t) = t * ∫ a in s, f a := by
  classical
  rw [← integral_indicator hs, ← integral_indicator hs, ← smul_eq_mul, ← abs_of_pos ht,
    ← Measure.integral_comp_div, abs_of_pos ht]
  exact integral_congr_ae (.of_forall fun a => by simp only [indicator_apply, stable])

theorem choquet_smul (h₀ : χ ⊥ = 0) (t : ℝ≥0) (x : Fil L) : choquet χ (t • x) = t * choquet χ x := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [HCone.zero_smul, choquet_zero h₀, NNReal.coe_zero, zero_mul]
  have pos : (0 : ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
  simp only [choquet, smul_step ht, mul_add]
  rw [setIntegral_comp_div measurableSet_Ioi pos (fun a => by simp [div_pos_iff_of_pos_right pos])
      fun a => χ (x.step a),
    setIntegral_comp_div measurableSet_Iic pos (fun a => by simp [div_le_iff₀ pos]) fun a => χ (x.step a) - χ ⊤]

theorem lintegral_step_smul {ε : L → ℝ≥0∞} (h₀ : ε ⊥ = 0) (h₁ : ε ⊤ = 0) (t : ℝ≥0) (x : Fil L) :
    ∫⁻ a, ε ((t • x).step a) = t * ∫⁻ a, ε (x.step a) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [zero_step, apply_ite ε, h₀, h₁]
  have ht' : (t : ℝ)⁻¹ ≠ 0 := by simpa
  have := lintegral_map_equiv (μ := volume) (fun a => ε (x.step a)) (MeasurableEquiv.mulRight₀ _ ht')
  rw [MeasurableEquiv.coe_mulRight₀, Real.map_volume_mul_right ht', lintegral_smul_measure, inv_inv,
    abs_of_nonneg t.coe_nonneg, ENNReal.ofReal_coe_nnreal, smul_eq_mul] at this
  simp only [smul_step ht, div_eq_mul_inv, this]

theorem choquet_sub_le_of_d1 {C : ℝ} (hC : 0 ≤ C) (lip : ∀ S T, χ S - χ T ≤ C * d1 S T)
    (hx : Integrable (integrand χ x)) (hy : Integrable (integrand χ y)) :
    choquet χ x - choquet χ y ≤ C * √(mass L) * dist x y := by
  rw [choquet_eq_integrand hx, choquet_eq_integrand hy, ← integral_sub hx hy, mul_assoc]
  refine (integral_mono (hx.sub hy) ((integral_d1_le x y).1.const_mul C) fun a => ?_).trans ?_
  · simpa only [Pi.sub_apply, integrand, sub_sub_sub_cancel_right] using lip _ _
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_d1_le x y).2 hC

theorem _root_.AbcFoundations.ValLat.sub_le_d1_of_incr {C : ℝ} (incr : ∀ S T, T ≤ S → |χ S - χ T| ≤ C * (val S - val T))
    (S T : L) : χ S - χ T ≤ C * d1 S T := by
  have h₁ := (abs_le.1 (incr S (S ⊓ T) inf_le_left)).2
  have h₂ := (abs_le.1 (incr T (S ⊓ T) inf_le_right)).1
  rw [d1_eq_add_sub]
  linarith

theorem integrable_integrand_of_le {lo hi : ℝ → ℝ} (meas : Measurable fun a => χ (x.step a))
    (hlo : Integrable fun a => lo a - if a ≤ 0 then χ ⊤ else 0)
    (hhi : Integrable fun a => hi a - if a ≤ 0 then χ ⊤ else 0)
    (le : ∀ a, lo a ≤ χ (x.step a) ∧ χ (x.step a) ≤ hi a) : Integrable (integrand χ x) :=
  integrable_of_le_of_le (meas.sub (Measurable.ite measurableSet_Iic measurable_const
    measurable_const)).aestronglyMeasurable (.of_forall fun a => sub_le_sub_right (le a).1 _)
    (.of_forall fun a => sub_le_sub_right (le a).2 _) hlo hhi

theorem clip_mem_Icc_inf_zero_sup_zero (A : ℝ≥0) (x : Fil L) : x.clip A ∈ Icc (x ⊓ 0) (x ⊔ 0) := by
  refine ⟨fun a => ?_, fun a => ?_⟩
  · rw [step_clip_eq_ite, inf_step, zero_step]
    split_ifs <;> first | exact le_top | exact inf_le_left | exact inf_le_right | linarith [A.coe_nonneg]
  · rw [step_clip_eq_ite, sup_step, zero_step]
    split_ifs <;> first | exact bot_le | exact le_sup_left | exact le_sup_right | linarith [A.coe_nonneg]

end Fil
end AbcFoundations
