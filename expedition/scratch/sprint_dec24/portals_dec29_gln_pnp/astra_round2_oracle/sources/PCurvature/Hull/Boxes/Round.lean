import Mathlib.NumberTheory.NumberField.House

noncomputable section
namespace PCurvatureTheory.Hull.Boxes
open Filter Topology NumberField InfinitePlace Real ComplexConjugate

variable {F : Type} [Field F] [NumberField F] {ι : F →+* ℂ}

variable (F) in
theorem exists_round : ∃ C > 0, ∀ z : InfinitePlace F → ℂ, (∀ w, w.IsReal → (z w).im = 0) → ∃ x : 𝓞 F, ∀ w, ‖w.embedding x - z w‖ ≤ C := by
  classical
  let B := mixedEmbedding.latticeBasis F
  refine ⟨∑ i, ‖B i‖ + 1, by positivity, fun z hz => ?_⟩
  let y : mixedEmbedding.mixedSpace F := (fun w => (z w).re, fun w => z w)
  obtain ⟨x, hx⟩ := (mixedEmbedding.mem_span_latticeBasis F).1 (ZSpan.floor B y).2
  have h : ‖mixedEmbedding F x - y‖ ≤ ∑ i, ‖B i‖ + 1 := by
    rw [show mixedEmbedding F x = _ from hx, norm_sub_rev]
    exact (ZSpan.norm_fract_le B y).trans (by simp)
  refine ⟨x, fun w => le_trans ?_ h⟩
  obtain hw | hw := w.isReal_or_isComplex
  · refine le_of_eq_of_le ?_ ((norm_le_pi_norm _ ⟨w, hw⟩).trans (norm_fst_le _))
    rw [← embedding_of_isReal_apply hw, show z w = (z w).re from Complex.ext rfl (hz w hw), ← Complex.ofReal_sub, Complex.norm_real]
    simp [y]
  · refine le_of_eq_of_le ?_ ((norm_le_pi_norm _ ⟨w, hw⟩).trans (norm_snd_le _))
    simp [y]

theorem exists_round_at (hι : ¬ComplexEmbedding.IsReal ι) :
    ∃ C > 0, ∀ z : ℂ, ∃ x : 𝓞 F, ‖ι x - z‖ ≤ C ∧ ∀ w ≠ InfinitePlace.mk ι, w x ≤ C := by
  classical
  obtain ⟨C, hC, h⟩ := exists_round F
  have h (z : ℂ) : ∃ x : 𝓞 F, ‖(InfinitePlace.mk ι).embedding x - z‖ ≤ C ∧ ∀ w ≠ InfinitePlace.mk ι, w x ≤ C := by
    obtain ⟨x, hx⟩ := h (Pi.single (.mk ι) z) fun w hw => by
      rw [Pi.single_eq_of_ne (by rintro rfl; exact hι (isReal_mk_iff.1 hw))]; rfl
    exact ⟨x, by simpa using hx (.mk ι), fun w hw => by simpa [hw, norm_embedding_eq] using hx w⟩
  refine ⟨C, hC, fun z => ?_⟩
  obtain e | e := embedding_mk_eq ι
  · simpa only [e] using h z
  · simpa only [e, ComplexEmbedding.conjugate_coe_eq, ← map_sub, RCLike.norm_conj] using h (conj z)

theorem denseRange (hι : ¬ComplexEmbedding.IsReal ι) : DenseRange ι := by
  obtain ⟨C, hC, h⟩ := exists_round_at hι
  refine Metric.denseRange_iff.2 fun z r hr => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (C / r)
  have h0 : 0 < n := by exact_mod_cast (div_pos hC hr).trans hn
  obtain ⟨x, hx, -⟩ := h (n * z)
  refine ⟨x / n, ?_⟩
  rw [dist_comm, dist_eq_norm, map_div₀, map_natCast, div_sub' (by simpa using h0.ne'), norm_div, Complex.norm_natCast,
    div_lt_iff₀' (by positivity)]
  exact hx.trans_lt ((div_lt_iff₀ hr).1 hn)

theorem exists_sizes (t : InfinitePlace F → ℝ) {D : ℕ} (hD : 0 < D) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a : ℝ in atTop, ∃ x : 𝓞 F, x ≠ 0 ∧ ↑D ∣ x ∧ ∀ w : InfinitePlace F, |log (w x) - (a - t w)| ≤ ε := by
  obtain ⟨C, hC, h⟩ := exists_round F
  obtain ⟨δ, hδ, hl⟩ := Metric.eventually_nhds_iff.1 ((eventually_gt_nhds one_pos).and
    ((continuousAt_log one_ne_zero).eventually (eventually_abs_sub_lt _ hε)))
  have (w : InfinitePlace F) : ∀ᶠ a : ℝ in atTop, D * C / exp (a - t w) < δ :=
    (tendsto_const_nhds.div_atTop (tendsto_exp_atTop.comp (tendsto_atTop_add_const_right _ (-t w) tendsto_id))).eventually_lt_const hδ
  filter_upwards [eventually_all.2 this] with a ha
  obtain ⟨x, hx⟩ := h (fun w => (exp (a - t w) / D : ℝ)) fun w _ => Complex.ofReal_im _
  have key (w : InfinitePlace F) := hl (y := w (D * x : 𝓞 F) / exp (a - t w)) <| by
    have := (abs_norm_sub_norm_le _ _).trans (hx w)
    rw [norm_embedding_eq, Complex.norm_real, norm_of_nonneg (by positivity)] at this
    refine lt_of_le_of_lt ?_ (ha w)
    have e : w (D * x : 𝓞 F) / exp (a - t w) - 1 = D * (w x - exp (a - t w) / D) / exp (a - t w) := by simp; field_simp
    rw [Real.dist_eq, e, abs_div, abs_mul, abs_exp, Nat.abs_cast]
    gcongr
  refine ⟨D * x, fun h0 => ?_, dvd_mul_right _ _, fun w => ?_⟩
  · simpa [h0] using (key (Classical.arbitrary _)).1
  · have := (key w).2.le
    rwa [log_one, sub_zero, log_div (div_ne_zero_iff.1 (key w).1.ne').1 (exp_ne_zero _), log_exp] at this

end PCurvatureTheory.Hull.Boxes
