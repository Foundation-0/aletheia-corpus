import AbcConjecture.NumberFields.AllDegrees.Homogenisation.Balancing.FieldStatement

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Homog.Balance
open AbcFoundations NumberField UniformInequality

namespace Pick

variable {F : Type} [Field F] [NumberField F]

theorem two_le_placeRadius : 2 ≤ placeRadius F := by
  have hd : (1 : ℝ) ≤ Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hr : 0 ≤ logRootDisc F :=
    div_nonneg (Real.log_nonneg hD) (by positivity)
  have he : 1 ≤ Real.exp (logRootDisc F) := Real.one_le_exp hr
  unfold placeRadius
  nlinarith [one_le_pow₀ (n := 2) hd]

theorem logNorm_nonneg (x : 𝓞 F) : 0 ≤ logNorm x :=
  div_nonneg (Real.log_nonneg (le_max_left _ _)) (by positivity)

theorem norm_ne_zero {x : 𝓞 F} (hx : x ≠ 0) : Algebra.norm ℤ x ≠ 0 := by
  intro h
  have h' : Algebra.norm ℚ (x : F) = 0 := by
    rw [← Algebra.coe_norm_int, h, Int.cast_zero]
  exact hx (by simpa using (Algebra.norm_eq_zero_iff (R := ℚ)).mp h')

theorem lp_norm_eq {x : 𝓞 F} (hx : x ≠ 0) :
    lp (Algebra.norm ℤ x) = Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  unfold lp
  rw [max_eq_right]
  exact_mod_cast Int.one_le_abs (norm_ne_zero hx)

theorem logNorm_mul {a b : 𝓞 F} (ha : a ≠ 0) (hb : b ≠ 0) :
    logNorm (a * b) = logNorm a + logNorm b := by
  unfold logNorm
  rw [lp_norm_eq (mul_ne_zero ha hb), lp_norm_eq ha, lp_norm_eq hb, ← add_div, map_mul, Int.cast_mul,
    abs_mul, Real.log_mul]
  · exact abs_ne_zero.mpr (by exact_mod_cast norm_ne_zero ha)
  · exact abs_ne_zero.mpr (by exact_mod_cast norm_ne_zero hb)

theorem abs_norm_le (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ Module.finrank ℚ F := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hd : 0 < Module.finrank ℚ F := Module.finrank_pos
  have hN : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖Algebra.norm ℚ (x : F)‖ := by
    rw [← Algebra.coe_norm_int, ← Rat.norm_cast_real, Real.norm_eq_abs, Rat.cast_intCast]
  rw [hN]
  calc ‖Algebra.norm ℚ (x : F)‖ ≤ ‖σ x‖ * house (x : F) ^ (Module.finrank ℚ F - 1) :=
        norm_norm_le_norm_mul_house_pow _ σ
    _ ≤ house (x : F) * house (x : F) ^ (Module.finrank ℚ F - 1) :=
        mul_le_mul_of_nonneg_right (norm_embedding_le_house _ σ) (pow_nonneg (house_nonneg _) _)
    _ = house (x : F) ^ Module.finrank ℚ F := by
        rw [← pow_succ', Nat.sub_add_cancel hd]

theorem logNorm_le_logarithmic_house (x : 𝓞 F) : logNorm x ≤ lh x := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold logNorm lp lh
  rw [div_le_iff₀ hd]
  have hle : max 1 |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ max 1 (house (x : F)) ^ Module.finrank ℚ F :=
    max_le (one_le_pow₀ (le_max_left _ _))
      ((abs_norm_le x).trans (pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _))
  calc Real.log (max 1 |((Algebra.norm ℤ x : ℤ) : ℝ)|)
      ≤ Real.log (max 1 (house (x : F)) ^ Module.finrank ℚ F) :=
        Real.log_le_log (lt_max_of_lt_left one_pos) hle
    _ = Real.log (max 1 (house (x : F))) * Module.finrank ℚ F := by
        rw [Real.log_pow, mul_comm]

theorem place_le_house (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_embedding_le_house x _

theorem house_le_of_forall {x : F} {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) : house x ≤ B := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hB : 0 ≤ B := (AbsoluteValue.nonneg _ _).trans (h (InfinitePlace.mk σ))
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).mpr fun φ => ?_
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _

theorem logHouse_le_of_house_le₃ {x : 𝓞 F} {B : ℝ} (hB : 1 ≤ B) (h : house (x : F) ≤ B) : lh x ≤ Real.log B :=
  Real.log_le_log (lt_max_of_lt_left one_pos) (max_le hB h)

theorem log_mul_exp {c : ℝ} (hc : 0 < c) (t : ℝ) : Real.log (c * Real.exp t) = Real.log c + t := by
  rw [Real.log_mul hc.ne' (Real.exp_pos t).ne', Real.log_exp]

end Pick

open Pick in
theorem balancedPick (h₁ : BalancedMultiple) (h₂ : BalancedLaws) : BalancedPick := by
  intro F _ _ u hu
  obtain ⟨v, hv, hU⟩ := h₁ F u hu
  obtain ⟨V, hV, hM⟩ := h₁ F v hv
  have hμ : 2 ≤ placeRadius F := two_le_placeRadius
  have hcu : 1 ≤ Real.exp (logNorm u) := Real.one_le_exp (logNorm_nonneg u)
  have hcv : 1 ≤ Real.exp (logNorm v) := Real.one_le_exp (logNorm_nonneg v)
  obtain ⟨hUb, hUh, hUlo, hUhi⟩ := h₂ F (u * v) _ (by nlinarith) hU
  obtain ⟨-, hMh, -, hMhi⟩ := h₂ F (v * V) _ (by nlinarith) hM
  have hμ0 : 0 < placeRadius F := by linarith
  have hv3 : logNorm v ≤ Real.log (3 * placeRadius F) := by
    have := hUhi
    rw [logNorm_mul hu hv, log_mul_exp (by positivity)] at this
    linarith
  have hcv3 : Real.exp (logNorm v) ≤ 3 * placeRadius F := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < 3 * placeRadius F)]
    exact Real.exp_le_exp.mpr hv3
  have hM9 : 3 * placeRadius F * Real.exp (logNorm v) ≤ 9 * placeRadius F ^ 2 := by nlinarith
  have hlog : Real.log (3 * placeRadius F) ≤ Real.log (9 * placeRadius F) :=
    Real.log_le_log (by positivity) (by linarith)
  refine ⟨u * v, V, v * V, by ring, mul_ne_zero hv hV, hUb, ?_, ?_, ?_, ?_, ?_⟩
  ·
    rw [log_mul_exp hμ0] at hUlo
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ placeRadius F)
    linarith
  ·
    have h := logHouse_le_of_house_le₃ (by nlinarith) hUh
    rw [log_mul_exp (by positivity)] at h
    linarith [logNorm_le_logarithmic_house u]
  ·
    set m := max 1 (house (u : F)) with hm
    have hm1 : 1 ≤ m := le_max_left _ _
    have hVw : ∀ w : InfinitePlace F, w (V : F) ≤ 9 * placeRadius F * m := by
      intro w
      have hUw := (hU w).1
      have hMw := (hM w).2
      have hwu : w (u : F) ≤ m := (place_le_house w _).trans (le_max_right _ _)
      have hwv : 0 ≤ w (v : F) := AbsoluteValue.nonneg _ _
      have hwV : 0 ≤ w (V : F) := AbsoluteValue.nonneg _ _
      push_cast at hUw hMw
      rw [map_mul] at hUw hMw
      have h1 : placeRadius F ≤ m * w (v : F) := by nlinarith [mul_le_mul_of_nonneg_right hwu hwv]
      have h2 : placeRadius F * w (V : F) ≤ placeRadius F * (9 * placeRadius F * m) := by
        nlinarith [mul_le_mul_of_nonneg_right h1 hwV]
      exact le_of_mul_le_mul_left h2 hμ0
    have h := logHouse_le_of_house_le₃ (by nlinarith) (house_le_of_forall hVw)
    rw [Real.log_mul (by positivity) (by positivity)] at h
    exact h.trans_eq (add_comm _ _)
  · exact logHouse_le_of_house_le₃ (by nlinarith) (hMh.trans hM9)
  · exact hMhi.trans (Real.log_le_log (by positivity) hM9)

end AbcNumberFields.DegreeFree.Homog.Balance
