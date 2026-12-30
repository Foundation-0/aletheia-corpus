module

public import AbcConjecture.Foundations.JetTheory.Lifts.CurveLattice
import AbcConjecture.Foundations.JetTheory.Lifts.MinimizingCurve.Degree

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone

namespace CurveLat
variable {K : Type} [Field K] [Infinite K] {M : FiniteLengthSystem.{0} K} {hM : M.mass = 1} (L : CurveLat M hM)
variable {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {ϑ π R : ℝ}

private theorem evalFil_step (s : K) (ξ : Fil L.S) (a : ℝ) : (L.evF s ξ).step a = L.ev s (ξ.step a) := rfl

theorem evalFil_constCurve (s : K) (x : M.F) : L.evF s (L.constCurve x) = x :=
  Fil.ext (funext fun a => L.ev_cst s (x.step a))

theorem degreeFil_constCurve (x : M.F) : L.dgF (L.constCurve x) = 0 :=
  (lintegral_congr fun a => L.degree_const₃ (x.step a)).trans lintegral_zero

private theorem evalFil_zero (s : K) : L.evF s 0 = 0 := by
  ext a
  rw [evalFil_step, Fil.zero_step, Fil.zero_step, apply_ite (L.ev s), L.ev_top, L.ev_bot]

private theorem degreeFil_zero : L.dgF 0 = 0 := by
  refine (lintegral_congr fun a => ?_).trans lintegral_zero
  rw [Fil.zero_step, apply_ite L.dg, L.lscSub.top, L.lscSub.bot, ite_self]

theorem evalFil_smul (s : K) (c : ℝ≥0) (ξ : Fil L.S) : L.evF s (c • ξ) = c • L.evF s ξ := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul', zero_smul', evalFil_zero]
  · ext a
    rw [evalFil_step, Fil.smul_step hc, Fil.smul_step hc, evalFil_step]

theorem evalFil_addConst (s : K) (c : ℝ) (ξ : Fil L.S) : L.evF s (ξ.addConst c) = (L.evF s ξ).addConst c := rfl

theorem norm_evalFil (s : K) (ξ : Fil L.S) : nrm (L.evF s ξ) = nrm ξ := (Fil.inner_le_mapVal _ _ _ ξ ξ).2

private theorem inner_le_inner_evF (s : K) (ξ ζ : Fil L.S) : ip ξ ζ ≤ ip (L.evF s ξ) (L.evF s ζ) :=
  (Fil.inner_le_mapVal _ _ _ ξ ζ).1

theorem lipschitz_dist_evalFil_le (s : K) (ξ ζ : Fil L.S) : dist (L.evF s ξ) (L.evF s ζ) ≤ dist ξ ζ := by
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg, dist_sq_eq, dist_sq_eq, norm_evalFil, norm_evalFil]
  linarith [L.inner_le_inner_evF s ξ ζ]

theorem inRange_evalFil (s : K) {ξ : Fil L.S} : InRange (L.evF s ξ) R ↔ InRange ξ R := by
  refine ⟨fun h => ⟨RkLat.eq_top_of_le_val ?_, fun a ha => RkLat.eq_bot_of_val_le ?_⟩, fun h => ⟨?_, fun a ha => ?_⟩⟩
  · rw [mass, ← L.val_ev s, ← L.val_ev s, ← evalFil_step, h.1, L.ev_top]
  · rw [← L.val_ev s, ← evalFil_step, h.2 a ha, RkLat.val_bot]
  · rw [evalFil_step, h.1, L.ev_top]
  · rw [evalFil_step, h.2 a ha, L.ev_bot]

theorem degreeFil_smul (c : ℝ≥0) (ξ : Fil L.S) : L.dgF (c • ξ) = c * L.dgF ξ := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul', degreeFil_zero, ENNReal.coe_zero, zero_mul]
  · have hc' : (c : ℝ)⁻¹ ≠ 0 := inv_ne_zero (NNReal.coe_ne_zero.2 hc)
    have h := lintegral_map (μ := volume) (L.lscSub.measurable_step ξ) (measurable_mul_const (c : ℝ)⁻¹)
    rw [Real.map_volume_mul_right hc', lintegral_smul_measure, inv_inv, NNReal.abs_eq, ENNReal.ofReal_coe_nnreal,
      smul_eq_mul] at h
    simp only [dgF, Fil.smul_step hc, div_eq_mul_inv, h]

theorem degreeFil_addConst (c : ℝ) (ξ : Fil L.S) : L.dgF (ξ.addConst c) = L.dgF ξ :=
  lintegral_sub_right_eq_self (fun a => L.dg (ξ.step a)) c

theorem degreeFil_box_le {ξ ζ : Fil L.S} (hξ : InRange ξ R) (hζ : InRange ζ R) : L.dgF (ξ ⊞₂ ζ) ≤ L.dgF ξ + L.dgF ζ :=
  L.lscSub.lintegral_box_le L.mass_S hξ hζ

private theorem inner_evalFil_sub_inner_ind_le {ξ : Fil L.S} (hR : 0 ≤ R) (hξ : InRange ξ R) (h₁ : L.dgF ξ ≠ ∞) {y : L.S}
    (hy : L.dg y ≠ ∞) (T : Finset K) : ∑ s ∈ T, (ip (Fil.ind (L.ev s y)) (L.evF s ξ) - ip (Fil.ind y) ξ) ≤
      (L.dgF ξ).toReal + 2 * R * (L.dg y).toReal := by
  have int : ∀ s, IntervalIntegrable (fun a => L.loss s (ξ.step a) y) volume (-R) R := fun s =>
    (intervalIntegrable_val_step_inf (L.evF s ξ) (L.ev s y) _ _).sub (intervalIntegrable_val_step_inf ξ y _ _)
  have layer : ∀ s, ip (Fil.ind (L.ev s y)) (L.evF s ξ) - ip (Fil.ind y) ξ = ∫ a in -R..R, L.loss s (ξ.step a) y := by
    intro s
    rw [coneInner_comm, coneInner_comm _ ξ, ((L.inRange_evalFil s).2 hξ).inner_ind_eq_integral hR, hξ.inner_ind_eq_integral hR, L.val_ev, sub_sub_sub_cancel_right,
      ← intervalIntegral.integral_sub (intervalIntegrable_val_step_inf _ _ _ _)
        (intervalIntegrable_val_step_inf _ _ _ _)]
    rfl
  have hD := (integrable_degree_step h₁).intervalIntegrable (a := -R) (b := R)
  have mono := intervalIntegral.integral_mono_ae_restrict (by linarith : -R ≤ R)
    (IntervalIntegrable.sum T fun s _ => int s) (hD.add (intervalIntegrable_const (c := (L.dg y).toReal)))
    (ae_restrict_of_ae ((ae_degree_step_ne_top h₁).mono fun a ha => by
      have := sum_loss_le ha hy T
      rw [Finset.sum_apply]
      linarith [(L.dg (ξ.step a ⊔ y)).toReal_nonneg, (L.dg (ξ.step a ⊓ y)).toReal_nonneg]))
  simp only [Finset.sum_apply] at mono
  rw [intervalIntegral.integral_finsetSum fun s _ => int s, intervalIntegral.integral_add hD intervalIntegrable_const,
    integral_degree_step hξ h₁, intervalIntegral.integral_const, smul_eq_mul] at mono
  simp only [layer]
  linarith

theorem inner_evalFil_sub_inner_le {ξ ζ : Fil L.S} (hR : 0 ≤ R) (hξ : InRange ξ R) (hζ : InRange ζ R) (h₁ : L.dgF ξ ≠ ∞)
    (h₂ : L.dgF ζ ≠ ∞) (T : Finset K) :
    ∑ s ∈ T, (ip (L.evF s ξ) (L.evF s ζ) - ip ξ ζ) ≤ 2 * R * ((L.dgF ξ).toReal + (L.dgF ζ).toReal) := by
  have int : ∀ s, IntervalIntegrable (fun a => ip (Fil.ind (L.ev s (ξ.step a))) (L.evF s ζ) -
      ip (Fil.ind (ξ.step a)) ζ) volume (-R) R := fun s =>
    (Fil.intervalIntegrable_inner_ind_step (L.evF s ξ) _ _ _).sub (Fil.intervalIntegrable_inner_ind_step ξ _ _ _)
  have layer : ∀ s, ip (L.evF s ξ) (L.evF s ζ) - ip ξ ζ =
      ∫ a in -R..R, (ip (Fil.ind (L.ev s (ξ.step a))) (L.evF s ζ) - ip (Fil.ind (ξ.step a)) ζ) := by
    intro s
    have hs := (L.inRange_evalFil s).2 hξ
    rw [Fil.inner_eq_layerCake_integral hR hs.1 hs.2, Fil.inner_eq_layerCake_integral hR hξ.1 hξ.2, evF, evF, Fil.mean_mapVal, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub (Fil.intervalIntegrable_inner_ind_step _ _ _ _)
        (Fil.intervalIntegrable_inner_ind_step _ _ _ _)]
    rfl
  have hD := ((integrable_degree_step h₁).intervalIntegrable (a := -R) (b := R)).const_mul (2 * R)
  have mono := intervalIntegral.integral_mono_ae_restrict (by linarith : -R ≤ R)
    (IntervalIntegrable.sum T fun s _ => int s) ((intervalIntegrable_const (c := (L.dgF ζ).toReal)).add hD)
    (ae_restrict_of_ae ((ae_degree_step_ne_top h₁).mono fun a ha => by
      rw [Finset.sum_apply]
      exact L.inner_evalFil_sub_inner_ind_le hR hζ h₂ ha T))
  simp only [Finset.sum_apply] at mono
  rw [intervalIntegral.integral_finsetSum fun s _ => int s, intervalIntegral.integral_add intervalIntegrable_const hD,
    intervalIntegral.integral_const_mul, integral_degree_step hξ h₁, intervalIntegral.integral_const, smul_eq_mul] at mono
  simp only [layer]
  linarith

theorem drop_mean {ξ ζ : Fil L.S} (hν : Spread ν π) (hR : 0 ≤ R) (hξ : InRange ξ R) (hζ : InRange ζ R)
    (h₁ : L.dgF ξ ≠ ∞) (h₂ : L.dgF ζ ≠ ∞) :
    (𝔼 i, (ip (L.evF (ν i) ξ) (L.evF (ν i) ζ) - ip ξ ζ)) ≤
      π * (2 * R * ((L.dgF ξ).toReal + (L.dgF ζ).toReal)) :=
  hν.expect_le (f := fun s => ip (L.evF s ξ) (L.evF s ζ) - ip ξ ζ) (fun s => sub_nonneg.2 (L.inner_le_inner_evF s ξ ζ))
    (L.inner_evalFil_sub_inner_le hR hξ hζ h₁ h₂)

theorem dist_evalFil_box_sq_le (s : K) (ξ ζ : Fil L.S) : dist (L.evF s (ξ ⊞₂ ζ)) (L.evF s ξ ⊞₂ L.evF s ζ) ^ 2 ≤
    2 * (ip (L.evF s ξ) (L.evF s ζ) - ip ξ ζ) := by
  have half : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have h₁ := Hadamard.dist_geodesic_sq_le ξ ζ ξ half
  have h₂ := Hadamard.dist_geodesic_sq_le ξ ζ ζ half
  have cn := Hadamard.dist_geodesic_sq_le (L.evF s ξ) (L.evF s ζ) (L.evF s (Hadamard.mid ξ ζ)) half
  have l₁ := pow_le_pow_left₀ dist_nonneg (L.lipschitz_dist_evalFil_le s (Hadamard.mid ξ ζ) ξ) 2
  have l₂ := pow_le_pow_left₀ dist_nonneg (L.lipschitz_dist_evalFil_le s (Hadamard.mid ξ ζ) ζ) 2
  have e₁ := dist_sq_eq ξ ζ
  have e₂ := dist_sq_eq (L.evF s ξ) (L.evF s ζ)
  rw [norm_evalFil, norm_evalFil] at e₂
  rw [dist_self, dist_comm ξ (Hadamard.geo _ _ _), ← Hadamard.mid] at h₁
  rw [dist_self, dist_comm ζ (Hadamard.geo _ _ _), dist_comm ζ ξ, ← Hadamard.mid] at h₂
  rw [← Hadamard.mid] at cn
  rw [box, box, evalFil_smul, dist_smul', mul_pow, NNReal.coe_ofNat]
  linarith

private theorem penalizedMeanSquareDistance_eq (z : ι → M.F) (ξ : Fil L.S) :
    L.PenalizedMeanSquareDistance ν ϑ z ξ = (𝔼 i, nrm (z i) ^ 2) / 2 - L.MeanInnerSubDegree ν ϑ z ξ + nrm ξ ^ 2 / 2 := by
  simp only [PenalizedMeanSquareDistance, MeanInnerSubDegree, dist_sq_eq, norm_evalFil, Finset.expect_sub_distrib, Finset.expect_add_distrib,
    Fintype.expect_const, ← Finset.mul_expect]
  ring

private theorem isMin_iff {z : ι → M.F} {ξ : Fil L.S} : L.IsMin ν ϑ z ξ ↔ L.dgF ξ ≠ ∞ ∧
    ∀ ζ, L.dgF ζ ≠ ∞ → L.MeanInnerSubDegree ν ϑ z ζ - ip ζ ξ ≤ L.MeanInnerSubDegree ν ϑ z ξ - nrm ξ ^ 2 := by
  refine and_congr_right fun _ => forall₂_congr fun ζ _ => ?_
  rw [penalizedMeanSquareDistance_eq, penalizedMeanSquareDistance_eq, dist_sq_eq]
  constructor <;> intro h <;> linarith

private theorem inner_ind_top {L : Type*} [RkLat L] (x : Fil L) : ip (Fil.ind ⊤) x = x.mean := by
  have e : (Fil.ind ⊤ : Fil L) = Fil.const 1 := by
    ext a
    rw [Fil.ind_step, Fil.const_step]
    split_ifs with h₀ h₁
    exacts [rfl, absurd (h₀.trans zero_le_one) h₁, rfl, rfl]
  rw [e, Fil.inner_const_left, one_mul]

private theorem intervalIntegrable_inner_ind_eval (s : K) (ξ : Fil L.S) (y : M.F) (a b : ℝ) :
    IntervalIntegrable (fun c => ip (Fil.ind (L.ev s (ξ.step c))) y) volume a b :=
  Fil.intervalIntegrable_inner_ind_step (L.evF s ξ) y a b

omit [Nonempty ι] in
private theorem intervalIntegrable_label_step (z : ι → M.F) (ξ : Fil L.S) (a b : ℝ) :
    IntervalIntegrable (fun c => L.lab ν z (ξ.step c)) volume a b := by
  simp only [lab, Fintype.expect_eq_sum_div_card, coneInner_comm (z _)]
  refine IntervalIntegrable.div_const ?_ _
  rw [← Finset.sum_fn]
  exact IntervalIntegrable.sum _ fun i _ => L.intervalIntegrable_inner_ind_eval (ν i) ξ (z i) a b

omit [Nonempty ι] in
private theorem meanInnerSubDegree_eq_layer (z : ι → M.F) {ξ : Fil L.S} (hR : 0 ≤ R) (hξ : InRange ξ R) (h : L.dgF ξ ≠ ∞) :
    L.MeanInnerSubDegree ν ϑ z ξ = -R * L.lab ν z ⊤ + ∫ a in -R..R, (L.lab ν z (ξ.step a) - ϑ * (L.dg (ξ.step a)).toReal) := by
  have layer : ∀ i, ip (z i) (L.evF (ν i) ξ) =
      -R * ip (z i) (Fil.ind ⊤) + ∫ a in -R..R, ip (Fil.ind (L.ev (ν i) (ξ.step a))) (z i) := fun i => by
    have hs := (L.inRange_evalFil (ν i)).2 hξ
    rw [coneInner_comm, Fil.inner_eq_layerCake_integral hR hs.1 hs.2, coneInner_comm (z i), inner_ind_top]
    rfl
  rw [intervalIntegral.integral_sub (L.intervalIntegrable_label_step z ξ _ _)
    ((integrable_degree_step h).intervalIntegrable.const_mul ϑ), intervalIntegral.integral_const_mul,
    integral_degree_step hξ h, MeanInnerSubDegree, ← add_sub_assoc]
  simp only [layer, lab, L.ev_top, Finset.expect_add_distrib, ← Finset.mul_expect, coneInner_comm (z _) (Fil.ind (L.ev _ _))]
  simp only [Fintype.expect_eq_sum_div_card, intervalIntegral.integral_div]
  rw [intervalIntegral.integral_finsetSum fun i _ => L.intervalIntegrable_inner_ind_eval (ν i) ξ (z i) _ _]

omit [Nonempty ι] in
private theorem meanInnerSubDegree_le_of_bounded (hϑ : 0 ≤ ϑ) {z : ι → M.F} {h : Fil L.S}
    (H : ∀ (ζ : Fil L.S) (A : ℝ≥0), InRange ζ A → L.dgF ζ ≠ ∞ → L.MeanInnerSubDegree ν ϑ z ζ ≤ ip h ζ) {ζ : Fil L.S}
    (hζ : L.dgF ζ ≠ ∞) : L.MeanInnerSubDegree ν ϑ z ζ ≤ ip h ζ := by
  have ev : ∀ s, Continuous (L.evF s) := fun s =>
    (LipschitzWith.mk_one (L.lipschitz_dist_evalFil_le s)).continuous
  have cont : Continuous fun ξ => (𝔼 i, ip (z i) (L.evF (ν i) ξ)) - ϑ * (L.dgF ζ).toReal := by
    simp only [Fintype.expect_eq_sum_div_card]
    exact ((continuous_finsetSum _ fun i _ => (continuous_inner_right₂ _).comp (ev _)).div_const _).sub continuous_const
  refine le_of_tendsto_of_tendsto' ((cont.tendsto ζ).comp (tendsto_clip_atTop₂ ζ))
    (((continuous_inner_right₂ h).tendsto ζ).comp (tendsto_clip_atTop₂ ζ)) fun n => ?_
  refine le_trans ?_ (H _ n (InRange.clip n ζ) (ne_top_of_le_ne_top hζ (degreeF_clip_le n ζ)))
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hζ (degreeF_clip_le n ζ)) hϑ) _

theorem exists_min (hν : Spread ν π) (hϑ : 0 < ϑ) (hR : 0 ≤ R) (hπ : 2 * R * π ≤ ϑ) (z : ι → M.F)
    (hz : ∀ i, InRange (z i) R) : ∃ ξ, L.IsMin ν ϑ z ξ ∧ InRange ξ R := by
  obtain ⟨h, hh, hle, heq⟩ := L.exists_harderNarasimhan_filtration hν hϑ hR hπ hz
  have top : L.lab ν z ⊤ = h.mean := by
    have e := (heq (-R)).2
    rwa [hh.1, L.lscSub.top, ENNReal.toReal_zero, mul_zero, sub_zero, inner_ind_top] at e
  have fin : L.dgF h ≠ ∞ := by
    refine degreeFil_ne_top hh (fun a => (heq a).1) ?_
    have int := ((L.intervalIntegrable_label_step (ν := ν) z h (-R) R).sub
      (Fil.intervalIntegrable_inner_ind_step h h (-R) R)).div_const ϑ
    simpa only [← (heq _).2, sub_sub_cancel, mul_div_cancel_left₀ _ hϑ.ne'] using int
  have self : L.MeanInnerSubDegree ν ϑ z h = nrm h ^ 2 := by
    simp only [L.meanInnerSubDegree_eq_layer z hR hh fin, ← coneInner_self, Fil.inner_eq_layerCake_integral hR hh.1 hh.2, top, (heq _).2]
  refine ⟨h, L.isMin_iff.2 ⟨fin, fun ζ hζ => ?_⟩, hh⟩
  rw [self, sub_self, sub_nonpos, coneInner_comm]
  refine L.meanInnerSubDegree_le_of_bounded hϑ.le (fun ζ A hA hζ => ?_) hζ
  rw [L.meanInnerSubDegree_eq_layer z A.coe_nonneg hA hζ, coneInner_comm, Fil.inner_eq_layerCake_integral A.coe_nonneg hA.1 hA.2, top]
  refine add_le_add le_rfl (intervalIntegral.integral_mono_ae_restrict (by linarith [A.coe_nonneg])
    ((L.intervalIntegrable_label_step z ζ _ _).sub ((integrable_degree_step hζ).intervalIntegrable.const_mul ϑ))
    (Fil.intervalIntegrable_inner_ind_step ζ h _ _) ?_)
  exact ae_restrict_of_ae ((ae_degree_step_ne_top hζ).mono fun a ha => hle _ ha)

variable {L} {z z' : ι → M.F} {ξ ξ' : Fil L.S}

theorem IsMin.meanInnerSubDegree_self (h : L.IsMin ν ϑ z ξ) : L.MeanInnerSubDegree ν ϑ z ξ = nrm ξ ^ 2 := by
  obtain ⟨fin, h⟩ := L.isMin_iff.1 h
  have h₀ := h 0 (by rw [degreeFil_zero]; exact ENNReal.zero_ne_top)
  have h₂ := h ((2 : ℝ≥0) • ξ) (by rw [degreeFil_smul]; exact ENNReal.mul_ne_top ENNReal.coe_ne_top fin)
  have e₀ : L.MeanInnerSubDegree ν ϑ z 0 = 0 := by simp [MeanInnerSubDegree, evalFil_zero, degreeFil_zero, coneInner_zero_right]
  have e₂ : L.MeanInnerSubDegree ν ϑ z ((2 : ℝ≥0) • ξ) = 2 * L.MeanInnerSubDegree ν ϑ z ξ := by
    simp only [MeanInnerSubDegree, evalFil_smul, degreeFil_smul, coneInner_smul_right, ← Finset.mul_expect, ENNReal.toReal_mul, ENNReal.coe_toReal,
      NNReal.coe_ofNat]
    ring
  rw [e₀, coneInner_zero_left] at h₀
  rw [e₂, coneInner_smul_left, coneInner_self, NNReal.coe_ofNat] at h₂
  linarith

theorem IsMin.meanInnerSubDegree_le (h : L.IsMin ν ϑ z ξ) {ζ : Fil L.S} (hζ : L.dgF ζ ≠ ∞) : L.MeanInnerSubDegree ν ϑ z ζ ≤ ip ζ ξ := by
  linarith [(L.isMin_iff.1 h).2 ζ hζ, h.meanInnerSubDegree_self]

theorem IsMin.penalizedMeanSquareDistance_le (h : L.IsMin ν ϑ z ξ) : L.PenalizedMeanSquareDistance ν ϑ z ξ ≤ (𝔼 i, nrm (z i) ^ 2) / 2 := by
  rw [penalizedMeanSquareDistance_eq, h.meanInnerSubDegree_self]
  linarith [sq_nonneg (nrm ξ)]

theorem IsMin.lip (h : L.IsMin ν ϑ z ξ) (h' : L.IsMin ν ϑ z' ξ') : dist ξ ξ' ≤ 𝔼 i, dist (z i) (z' i) := by
  have quad : (𝔼 i, (ip (z i) (L.evF (ν i) ξ) - ip (z' i) (L.evF (ν i) ξ) - ip (z i) (L.evF (ν i) ξ') +
      ip (z' i) (L.evF (ν i) ξ'))) ≤ 𝔼 i, dist (z i) (z' i) * dist ξ ξ' :=
    Finset.expect_le_expect fun i _ =>
      (ip_quadrilateral_le₂ _ _ _ _).trans (mul_le_mul_of_nonneg_left (L.lipschitz_dist_evalFil_le _ _ _) dist_nonneg)
  simp only [Finset.expect_add_distrib, Finset.expect_sub_distrib, ← Finset.expect_mul] at quad
  have h₁ := h.meanInnerSubDegree_le h'.1
  have h₂ := h'.meanInnerSubDegree_le h.1
  have h₃ := h.meanInnerSubDegree_self
  have h₄ := h'.meanInnerSubDegree_self
  have sq : dist ξ ξ' * dist ξ ξ' ≤ (𝔼 i, dist (z i) (z' i)) * dist ξ ξ' := by
    rw [← sq, dist_sq_eq]
    rw [coneInner_comm] at h₁
    simp only [MeanInnerSubDegree] at h₁ h₂ h₃ h₄
    linarith
  rcases (dist_nonneg (x := ξ) (y := ξ')).eq_or_lt with e | pos
  · exact e.ge.trans (Finset.expect_nonneg fun i _ => dist_nonneg)
  · exact le_of_mul_le_mul_right sq pos

omit [Infinite K] in
private theorem dist_mapFil_of_length_eq (φ : M.toPP.Hom M.toPP) (hφ : ∀ A : M.Sub Unit, FiniteLengthSystem.lg (M := M) (φ.app Unit A) = FiniteLengthSystem.lg A)
    (x y : M.F) : dist (FiniteLengthSystem.mapFiltration₂ φ hφ x) (FiniteLengthSystem.mapFiltration₂ φ hφ y) = dist x y :=
  Fil.dist_mapVal _ _ _ (map_inf (φ.app Unit)) x y

private theorem exists_push (L : CurveLat M hM) (φ : M.toPP.Hom M.toPP)
    (hφ : ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), FiniteLengthSystem.lg (M := M) (φ.app ι A) = FiniteLengthSystem.lg A) :
    ∃ Ψ : Fil L.S → Fil L.S, Isometry Ψ ∧ (∀ ζ s, L.evF s (Ψ ζ) = FiniteLengthSystem.mapFiltration₂ φ (hφ Unit) (L.evF s ζ)) ∧
      (∀ ζ, L.dgF (Ψ ζ) ≤ L.dgF ζ) ∧ ∀ ζ R, InRange ζ R → InRange (Ψ ζ) R := by
  obtain ⟨ψ, hv, hev, hdg⟩ := L.push φ hφ
  refine ⟨Fil.mapVal (⟨ψ, OrderHomClass.mono ψ⟩ : L.S →o L.S) hv ψ.map_top',
    Isometry.of_dist_eq (Fil.dist_mapVal _ _ _ (map_inf ψ)), fun ζ s => Fil.ext (funext fun a => hev s _),
    fun ζ => lintegral_mono fun a => hdg _, fun ζ R h => ⟨?_, fun a ha => ?_⟩⟩
  · rw [Fil.mapVal_step, h.1]; exact ψ.map_top'
  · rw [Fil.mapVal_step, h.2 a ha]; exact ψ.map_bot'

theorem exists_pushforward_curve (L : CurveLat M hM) (φ φ' : M.toPP.Hom M.toPP)
    (hφ : ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), FiniteLengthSystem.lg (M := M) (φ.app ι A) = FiniteLengthSystem.lg A)
    (hφ' : ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), FiniteLengthSystem.lg (M := M) (φ'.app ι A) = FiniteLengthSystem.lg A)
    (inv : ∀ A : M.Sub Unit, φ'.app Unit (φ.app Unit A) = A) :
    ∃ Ψ : Fil L.S → Fil L.S, Isometry Ψ ∧ (∀ ζ s, L.evF s (Ψ ζ) = FiniteLengthSystem.mapFiltration₂ φ (hφ Unit) (L.evF s ζ)) ∧
      (∀ ζ, L.dgF (Ψ ζ) ≤ L.dgF ζ) ∧ (∀ ζ R, InRange ζ R → InRange (Ψ ζ) R) ∧
      ∀ {ι : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (ϑ : ℝ) (z : ι → M.F) (ζ ζ' : Fil L.S), 0 ≤ ϑ →
        L.IsMin ν ϑ z ζ → L.IsMin ν ϑ (fun i => FiniteLengthSystem.mapFiltration₂ φ (hφ Unit) (z i)) ζ' → ζ' = Ψ ζ := by
  obtain ⟨Ψ, iso, ev, dg, range⟩ := L.exists_push φ hφ
  obtain ⟨Ψ', -, ev', dg', -⟩ := L.exists_push φ' hφ'
  refine ⟨Ψ, iso, ev, dg, range, fun ν ϑ z ζ ζ' hϑ h h' => ?_⟩
  have back : ∀ x, FiniteLengthSystem.mapFiltration₂ φ' (hφ' Unit) (FiniteLengthSystem.mapFiltration₂ φ (hφ Unit) x) = x := fun x =>
    Fil.ext (funext fun a => inv _)
  have h₁ : L.PenalizedMeanSquareDistance ν ϑ (fun i => FiniteLengthSystem.mapFiltration₂ φ (hφ Unit) (z i)) (Ψ ζ) ≤ L.PenalizedMeanSquareDistance ν ϑ z ζ := by
    simp only [PenalizedMeanSquareDistance, ev, dist_mapFil_of_length_eq]
    gcongr
    exacts [h.1, dg ζ]
  have h₂ : L.PenalizedMeanSquareDistance ν ϑ z (Ψ' ζ') ≤ L.PenalizedMeanSquareDistance ν ϑ (fun i => FiniteLengthSystem.mapFiltration₂ φ (hφ Unit) (z i)) ζ' := by
    simp only [PenalizedMeanSquareDistance, ev', ← dist_mapFil_of_length_eq φ' (hφ' Unit) (FiniteLengthSystem.mapFiltration₂ φ (hφ Unit) _), back]
    gcongr
    exacts [h'.1, dg' ζ']
  have h₃ := h.2 (Ψ' ζ') (ne_top_of_le_ne_top h'.1 (dg' ζ'))
  have h₄ := h'.2 (Ψ ζ) (ne_top_of_le_ne_top h.1 (dg ζ))
  have h₅ : dist (Ψ ζ) ζ' ^ 2 ≤ 0 := by linarith [sq_nonneg (dist (Ψ' ζ') ζ)]
  exact (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (h₅.antisymm (sq_nonneg _)))).symm

end CurveLat

end AbcFoundations.JetTheory
