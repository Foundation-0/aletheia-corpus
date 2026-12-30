import AbcConjecture.NumberFields.AllDegrees.GeometryOfNumbers.CoveringOfDual
import AbcConjecture.NumberFields.AllDegrees.GeometryOfNumbers.CodifferentBound

noncomputable section
namespace AbcNumberFields.DegreeFree
open NumberField Module NumberField.InfinitePlace NumberField.mixedEmbedding Submodule
open scoped nonZeroDivisors Classical

variable {F : Type} [Field F] [NumberField F]

private def scaleMap (N : InfinitePlace F → ℝ) : mixedSpace F →ₗ[ℝ] euclidean.mixedSpace F :=
  (euclidean.toMixed F).symm.toLinearEquiv.toLinearMap ∘ₗ
    LinearMap.mulLeft ℝ ((fun w ↦ (N w.1)⁻¹, fun w ↦ ((N w.1)⁻¹ : ℂ)) : mixedSpace F)

private lemma normAtPlace_le_mul_norm {N : InfinitePlace F → ℝ} (hN : ∀ w, 0 < N w) (w : InfinitePlace F)
    (x : mixedSpace F) : normAtPlace w x ≤ N w * ‖scaleMap N x‖ := by
  have hw := hN w
  rw [← div_le_iff₀' hw]
  by_cases hr : IsReal w
  · calc normAtPlace w x / N w = ‖(scaleMap N x).fst ⟨w, hr⟩‖ := by
          rw [normAtPlace_apply_of_isReal hr]
          simp [scaleMap, euclidean.toMixed, abs_of_pos hw, div_eq_inv_mul]
      _ ≤ ‖(scaleMap N x).fst‖ := PiLp.norm_apply_le _ _
      _ ≤ ‖scaleMap N x‖ := WithLp.norm_fst_le (x := scaleMap N x)
  · have hc := not_isReal_iff_isComplex.mp hr
    calc normAtPlace w x / N w = ‖(scaleMap N x).snd ⟨w, hc⟩‖ := by
          rw [normAtPlace_apply_of_isComplex hc]
          simp [scaleMap, euclidean.toMixed, abs_of_pos hw, div_eq_inv_mul]
      _ ≤ ‖(scaleMap N x).snd‖ := PiLp.norm_apply_le _ _
      _ ≤ ‖scaleMap N x‖ := WithLp.norm_snd_le (x := scaleMap N x)

private lemma card_basisIndex (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    Fintype.card (Free.ChooseBasisIndex ℤ I) = finrank ℚ F :=
  (finrank_eq_card_basis (basisOfFractionalIdeal F I)).symm

private def idealBasis (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : Basis (Fin (finrank ℚ F)) ℚ F :=
  (basisOfFractionalIdeal F I).reindex (Fintype.equivFinOfCardEq (card_basisIndex I))

private lemma exp_neg_logRootDisc_le {a P : ℝ} (ha : 0 < a) (hP : a ≤ P) :
    Real.exp (-logRootDisc F) ≤ (P / (a * |(discr F : ℝ)|)) ^ (finrank ℚ F : ℝ)⁻¹ := by
  have hD : 0 < |(discr F : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero F)
  have h1 : Real.exp (-logRootDisc F) = |(discr F : ℝ)|⁻¹ ^ (finrank ℚ F : ℝ)⁻¹ := by
    rw [Real.rpow_def_of_pos (inv_pos.mpr hD), Real.log_inv, logRootDisc]
    congr 1; ring
  rw [h1]
  refine Real.rpow_le_rpow (inv_nonneg.mpr hD.le) ?_ (by positivity)
  rw [le_div_iff₀ (by positivity)]
  calc |(discr F : ℝ)|⁻¹ * (a * |(discr F : ℝ)|) = a := by field_simp
    _ ≤ P := hP

private theorem covering (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {N : InfinitePlace F → ℝ} (hN : ∀ w, 0 < N w)
    (hnorm : ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ≤ ∏ w, N w ^ w.mult)
    (x : mixedSpace F) : ∃ u ∈ (I : FractionalIdeal (𝓞 F)⁰ F), ∀ w,
      normAtPlace w (x - mixedEmbedding F u) ≤ coverRadius F * N w := by
  set d := finrank ℚ F
  set l := logRootDisc F
  set b : Fin d → euclidean.mixedSpace F := fun i ↦ scaledEmbedding F N (idealBasis I i)
  have hd : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr finrank_pos
  have hsd : 0 < √(d : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hl := Real.exp_pos l
  have hli : LinearIndependent ℝ b :=
    linearIndependent_scaledEmbedding F N (fun w ↦ (hN w).ne') _ (idealBasis I).linearIndependent
  have hspan : span ℤ (Set.range b) =
      (span ℤ (Set.range (idealBasis I))).map (scaledEmbedding F N).toIntLinearMap := by
    rw [← span_image, ← Set.range_comp]; rfl
  have hsub : scaledEmbedding F N '' (I : Set F) ⊆ span ℤ (Set.range b) := by
    rintro _ ⟨u, hu, rfl⟩
    rw [hspan]
    refine mem_map_of_mem ?_
    rw [idealBasis, Basis.range_reindex]
    exact (mem_span_basisOfFractionalIdeal F).mpr hu
  have hI0 : (0 : ℝ) < ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) := by
    have h0 := FractionalIdeal.absNorm_nonneg (I : FractionalIdeal (𝓞 F)⁰ F)
    have h1 : FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 :=
      fun h ↦ Units.ne_zero I (FractionalIdeal.absNorm_eq_zero_iff.mp h)
    exact_mod_cast lt_of_le_of_ne h0 (Ne.symm h1)
  set ρ := Real.exp l / √(d : ℝ)
  have hρ : ∀ y ∈ span ℝ (Set.range b), y ≠ 0 → IsDualVector (span ℤ (Set.range b)) y → 1 ≤ ρ * ‖y‖ := by
    intro y _ hy0 hyd
    have hyd' : IsDualVector (span ℤ (scaledEmbedding F N '' (I : Set F))) y :=
      fun z hz ↦ hyd z (span_le.mpr hsub hz)
    have key := le_norm_of_isDualVector F I (Units.ne_zero I) N hN y hy0 hyd'
    have hexp := exp_neg_logRootDisc_le (F := F) hI0 hnorm
    calc (1 : ℝ) = ρ * (√(d : ℝ) * Real.exp (-l)) := by
          simp only [ρ, Real.exp_neg]; field_simp
      _ ≤ ρ * ‖y‖ := by
          refine mul_le_mul_of_nonneg_left (le_trans ?_ key) (by positivity)
          exact mul_le_mul_of_nonneg_left hexp hsd.le
  have hx : scaleMap N x ∈ span ℝ (Set.range b) := by
    rw [hli.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, euclidean.finrank])]
    exact mem_top
  obtain ⟨v, hv, hxv⟩ := exists_mem_span_int_norm_sub_le _ hli ρ hρ _ hx
  rw [hspan] at hv
  obtain ⟨z, hz, rfl⟩ := hv
  rw [idealBasis, Basis.range_reindex] at hz
  refine ⟨z, (mem_span_basisOfFractionalIdeal F).mp hz, fun w ↦ ?_⟩
  have hw := hN w
  have hxv' : ‖scaleMap N (x - mixedEmbedding F z)‖ ≤ d * √(d : ℝ) * ρ / 2 := by
    rw [map_sub]; exact hxv
  have hr : (d : ℝ) * √(d : ℝ) * ρ / 2 = d * Real.exp l / 2 := by simp only [ρ]; field_simp
  have hc : (d : ℝ) * Real.exp l / 2 ≤ coverRadius F := by
    have h1 : (d : ℝ) ≤ d ^ 2 := by nlinarith
    have h2 := mul_le_mul_of_nonneg_right h1 hl.le
    have h3 : 0 ≤ (d : ℝ) * Real.exp l := by positivity
    rw [coverRadius]
    show (d : ℝ) * Real.exp l / 2 ≤ 2 * (d : ℝ) ^ 2 * Real.exp l
    linarith
  calc normAtPlace w (x - mixedEmbedding F z) ≤ N w * ‖scaleMap N (x - mixedEmbedding F z)‖ :=
        normAtPlace_le_mul_norm hN w _
    _ ≤ N w * (d * √(d : ℝ) * ρ / 2) := mul_le_mul_of_nonneg_left hxv' hw.le
    _ ≤ coverRadius F * N w := by rw [hr, mul_comm]; exact mul_le_mul_of_nonneg_right hc hw.le

theorem idealCovering : IdealCovering := by
  intro F _ _ I N hI hN hnorm x
  exact covering (Units.mk0 I hI) hN hnorm x

end AbcNumberFields.DegreeFree
