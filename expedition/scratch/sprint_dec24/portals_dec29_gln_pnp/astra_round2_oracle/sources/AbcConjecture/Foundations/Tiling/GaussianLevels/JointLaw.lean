module

public import AbcConjecture.Foundations.Tiling.GaussianLevels.Telescoping
public import AbcConjecture.Foundations.Preliminaries.Probability.ExponentialMoments

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace AbcFoundations.Tiling.GaussianLevels

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : HeightedRankFunction E E}
  (h : Framed r) {ρ : LengthRealization r} (W : LevelSubquotient ρ)
include h

theorem level_smul_step (e : E) {y : ℝ} (hy : 0 < y) (b : ℝ) :
    (level h W (y • e)).step b = (level h W e).step (b / y) := by
  rw [level_step, level_step, ← part_smul ρ e hy, mul_div_cancel₀ b hy.ne']

theorem law2_level_smul (ξ η : E) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    Fil.law2 (level h W (s • ξ)) (level h W (t • η)) =
      (Fil.law2 (level h W ξ) (level h W η)).map fun p => (s * p.1, t * p.2) :=
  Fil.jointLaw_unique _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), level_smul_step h W ξ hs,
      level_smul_step h W η ht, ← Fil.jointLaw_Ici_prod_Ici]
    congr 1
    ext p
    simp only [mem_preimage, mem_prod, mem_Ici, div_le_iff₀' hs, div_le_iff₀' ht]

theorem law_level_smul (e : E) {y : ℝ} (hy : 0 < y) : (level h W (y • e)).law = (level h W e).law.map (y * ·) :=
  Fil.law_unique _ fun b => by
    rw [map_measureReal_apply (by fun_prop) measurableSet_Ici, level_smul_step h W e hy, ← Fil.law_Ici]
    congr 1
    ext x
    simp [div_le_iff₀' hy]

theorem law_level_neg (e : E) : (level h W (-e)).law = (level h W e).law.map fun x => -x := by
  have tail_neg : ∀ c, ((level h W e).law.map fun x => -x).real (Ici c) = (level h W e).law.real (Iic (-c)) :=
    fun c => by
      rw [map_measureReal_apply (by fun_prop) measurableSet_Ici]
      congr 1
      ext x
      simp
  have lower : ∀ b, (level h W e).law.real (Iio b) = 1 - tail ρ e b := fun b => by
    rw [Fil.law_Iio, mass_sub_unit_eq_one h, level_step, val_read_part]
  refine measure_ext_of_Ici_shift (fun c c' hc => ?_) fun c c' hc => ?_
  · have := tail_add_le_one h ρ e (neg_lt_neg hc)
    rw [neg_neg] at this
    rw [law_level_Ici, tail_neg]
    exact le_trans (by rw [lower]; linarith) (measureReal_mono Iio_subset_Iic_self)
  · have := one_le_tail_add h ρ e (-c)
    rw [neg_neg] at this
    rw [law_level_Ici, tail_neg]
    exact (measureReal_mono (Iic_subset_Iio.2 (neg_lt_neg hc))).trans (by rw [lower]; linarith)

theorem lintegral_exp_mul_level (e : E) (t : ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂(level h W e).law = ENNReal.ofReal (Real.exp ((t * ‖e‖) ^ 2 / 2)) := by
  have pos : ∀ (e : E) {t : ℝ}, 0 < t → ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂(level h W e).law =
      ENNReal.ofReal (Real.exp ((t * ‖e‖) ^ 2 / 2)) := fun e t ht => by
    have := lintegral_exp_level h W (t • e)
    rwa [law_level_smul h W e ht, lintegral_map (by fun_prop) (by fun_prop), norm_smul, Real.norm_of_nonneg ht.le]
      at this
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have := pos (-e) (neg_pos.2 ht)
    rw [law_level_neg, lintegral_map (by fun_prop) (by fun_prop)] at this
    simpa using this
  · simp
  · exact pos e ht

theorem integrable_exp_mul_level (e : E) (t : ℝ) : Integrable (fun x => Real.exp (t * x)) (level h W e).law :=
  (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) (ae_of_all _ fun _ => (Real.exp_pos _).le)).1
    (by rw [lintegral_exp_mul_level]; exact ENNReal.ofReal_ne_top)

theorem integral_exp_mul_level (e : E) (t : ℝ) :
    ∫ x, Real.exp (t * x) ∂(level h W e).law = Real.exp ((t * ‖e‖) ^ 2 / 2) := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le) (by fun_prop),
    lintegral_exp_mul_level, ENNReal.toReal_ofReal (Real.exp_pos _).le]

theorem law_level (e : E) : (level h W e).law = (gaussianReal 0 1).map (‖e‖ * ·) := by
  refine Measure.map_id.symm.trans (map_eq_of_mgf_eq measurable_id (by fun_prop) (integrable_exp_mul_level h W e)
    (funext fun t => ?_))
  simp only [mgf, id, ← mul_assoc]
  rw [integral_exp_mul_level, integral_exp_mul_normal]

theorem mean_level (e : E) : (level h W e).mean = 0 := by
  rw [Fil.mean, law_level, integral_map (by fun_prop) (by fun_prop), integral_const_mul, integral_id_gaussianReal,
    mul_zero]

theorem level_step_inf (ξ η : E) (a b : ℝ) : (level h W ξ).step a ⊓ (level h W η).step b =
    W.read Unit (ρ.part ξ a ⟨0, 0⟩ ⊓ ρ.part η b ⟨0, 0⟩) :=
  (read_inf W (K_le_part ρ _ _ _) (part_le_plain ρ _ _ _) (K_le_part ρ _ _ _) (part_le_plain ρ _ _ _)).symm

theorem law_level_add (ξ η : E) :
    (level h W (ξ + η)).law = (Fil.law2 (level h W ξ) (level h W η)).map fun p => p.1 + p.2 := by
  refine Fil.law_eq_map_add (fun a b => ?_) (by simp [mean_level])
  rw [level_step_inf, level_step]
  exact (W.read Unit).mono (h.part_add ρ ξ η 0 a b)

theorem mgf₂_level (ξ η : E) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    mgf₂ (Fil.law2 (level h W ξ) (level h W η)) s t = Real.exp (‖s • ξ + t • η‖ ^ 2 / 2) := by
  have := integral_exp_mul_level h W (s • ξ + t • η) 1
  rw [law_level_add, law2_level_smul h W ξ η hs ht, integral_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop)] at this
  simpa only [one_mul, mgf₂] using this

theorem allExp_level (ξ η : E) : AllExp (Fil.law2 (level h W ξ) (level h W η)) := by
  refine allExp_of_marginals (fun s => ?_) fun t => ?_
  · have := integrable_exp_mul_level h W ξ s
    rw [← Fil.map_fst_jointLaw _ (level h W η)] at this
    exact this.comp_measurable measurable_fst
  · have := integrable_exp_mul_level h W η t
    rw [← Fil.map_snd_jointLaw (level h W ξ)] at this
    exact this.comp_measurable measurable_snd

theorem law2_level_eq_normalPair (ξ η : E) {p q s : ℝ} (hp : p ^ 2 = ‖ξ‖ ^ 2) (hq : p * q = inner ℝ ξ η)
    (hs : q ^ 2 + s ^ 2 = ‖η‖ ^ 2) : Fil.law2 (level h W ξ) (level h W η) = normalPair p q s := by
  refine measure_ext_of_mgf₂ (allExp_level h W ξ η) (allExp_normalPair p q s) fun a ha b hb => ?_
  rw [mgf₂_level h W ξ η ha hb, mgf₂_normalPair, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    real_inner_smul_right, mul_pow, mul_pow, ← hp, ← hq, ← hs, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  congr 2
  ring

end AbcFoundations.Tiling.GaussianLevels
