/- Reading edition
Uses two-sided estimates for the vanishing order of an analytic determinant and descent
along power maps to bound coordinates and Gram determinants near zero.
-/

import P.GeometricBounds.C.CuspGrowthAndMarkedMassInterfaces

noncomputable section

namespace ArithmeticCore.MilnorWood2.StepBounds.Size2

open Set Filter Topology Metric
open Genus2 (small PowerConditionProperties)
open FiltrationDifferentials (columnMinor nthGap IsDifferentialGramMatrix)
open Genus2 (small PowerConditionProperties)
open FiltrationDifferentials (columnMinor nthGap IsDifferentialGramMatrix)

namespace size_bound_of_equivariant_changes

theorem exists_norm_pow_bounds_of_analytic_at {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hNonzero : ∀ᶠ s in 𝓝[≠] (0 : ℂ), f s ≠ 0) :
    ∃ m : ℕ, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∀ᶠ s in 𝓝 (0 : ℂ),
      a * ‖s‖ ^ m ≤ ‖f s‖ ∧ ‖f s‖ ≤ b * ‖s‖ ^ m := by
  have hnz : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), f z = 0 := by
    intro h
    obtain ⟨z, hz⟩ := (hNonzero.and (nhdsWithin_le_nhds h)).exists
    exact hz.1 hz.2
  obtain ⟨n, u, hu, hu0, hfu⟩ := hf.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hnz
  have hpos : 0 < ‖u 0‖ := norm_pos_iff.mpr hu0
  have hc := hu.continuousAt.norm
  have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), ‖u 0‖ / 2 < ‖u z‖ := hc.eventually (lt_mem_nhds (by linarith))
  have h2 : ∀ᶠ z in 𝓝 (0 : ℂ), ‖u z‖ < 2 * ‖u 0‖ := hc.eventually (gt_mem_nhds (by linarith))
  refine ⟨n, ‖u 0‖ / 2, by positivity, 2 * ‖u 0‖, by positivity, ?_⟩
  filter_upwards [hfu, h1, h2] with z hz hzBound13 hz2
  rw [hz, sub_zero, smul_eq_mul, norm_mul, norm_pow]
  have := pow_nonneg (norm_nonneg z) n
  constructor <;> nlinarith

theorem exists_root_of_pow_eq {N : ℕ} (hN : 0 < N) {P : ℂ → Prop} (h : ∀ᶠ s in 𝓝[≠] (0 : ℂ), P (s ^ N)) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), P t := by
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h ⊢
  obtain ⟨ε, hε, hP⟩ := h
  refine ⟨ε ^ N, by positivity, fun t ht htSmall => ?_⟩
  obtain ⟨s, rfl⟩ := IsAlgClosed.exists_pow_nat_eq t hN
  refine hP ?_ ?_
  · rw [dist_zero_right] at ht ⊢
    rw [norm_pow] at ht
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le hN.ne').mp ht
  · simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at htSmall ⊢
    rintro rfl
    exact htSmall (zero_pow hN.ne')

theorem rpow_mul_add_div_eq_pow_mul {q : ℝ} (hq : 0 < q) {N : ℕ} (hN : 0 < N) (w m : ℕ) (e : ℤ) :
    (q ^ N) ^ ((w : ℝ) * ((e : ℝ) / N + (m : ℝ) / N)) = (q ^ (e : ℝ) * q ^ m) ^ w := by
  rw [← Real.rpow_natCast_mul hq.le]
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have : (N : ℝ) * ((w : ℝ) * ((e : ℝ) / N + (m : ℝ) / N)) = ((e : ℝ) + (m : ℝ)) * (w : ℕ) := by
    field_simp
  rw [this, Real.rpow_mul_natCast hq.le, Real.rpow_add hq, Real.rpow_natCast]

theorem rpow_sub_div_mul_sq_eq {q : ℝ} (hq : 0 < q) {N : ℕ} (hN : 0 < N) (P m : ℕ) (e : ℤ) :
    (q ^ N) ^ (2 * ((P : ℝ) * ((e : ℝ) / N) - (m : ℝ) / N)) * (q ^ m) ^ 2 =
      (q ^ (e : ℝ)) ^ (2 * P) := by
  rw [← Real.rpow_natCast_mul hq.le, ← Real.rpow_mul_natCast hq.le, ← pow_mul,
    ← Real.rpow_natCast q (m * 2), ← Real.rpow_add hq]
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  congr 1
  push_cast
  field_simp
  ring

theorem eventually_weighted_norm_le_of_pow_pullback {N : ℕ} (hN : 0 < N) {e : ℤ} {m k : ℕ} {a B : ℝ} (ha : 0 < a)
    {y growthFactor sp : ℂ → ℂ} (hNormSp : ∀ s : ℂ, s ≠ 0 → ‖sp s‖ = ‖s‖ ^ (e : ℝ))
    (hB : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖(sp s * growthFactor s) ^ k * y (s ^ N)‖ ≤ B)
    (hmi : ∀ᶠ s in 𝓝[≠] (0 : ℂ), a * ‖s‖ ^ m ≤ ‖growthFactor s‖) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), ‖y t‖ * ‖t‖ ^ ((k : ℝ) * ((e : ℝ) / N + (m : ℝ) / N)) ≤ B / a ^ k := by
  refine exists_root_of_pow_eq hN ?_
  filter_upwards [hB, hmi, self_mem_nhdsWithin] with s hs hab hs0
  have hsNeZero : s ≠ 0 := hs0
  have hq : 0 < ‖s‖ := norm_pos_iff.mpr hsNeZero
  rw [norm_pow, rpow_mul_add_div_eq_pow_mul hq hN, le_div_iff₀ (by positivity)]
  calc ‖y (s ^ N)‖ * (‖s‖ ^ (e : ℝ) * ‖s‖ ^ m) ^ k * a ^ k
      = ‖y (s ^ N)‖ * (‖s‖ ^ (e : ℝ) * (a * ‖s‖ ^ m)) ^ k := by ring
    _ ≤ ‖y (s ^ N)‖ * (‖s‖ ^ (e : ℝ) * ‖growthFactor s‖) ^ k := by gcongr
    _ = ‖(sp s * growthFactor s) ^ k * y (s ^ N)‖ := by
        rw [norm_mul, norm_pow, norm_mul, hNormSp s hsNeZero]; ring
    _ ≤ B := hs

end size_bound_of_equivariant_changes

theorem size_bound_of_equivariant_changes : LocalGrowthOfGramAndCoordinates := by
  intro hE hFamily g n N e M M' hg hM hC
  obtain ⟨hN, r, hr, hdiff, hRegular, Φ, hcont, hiso⟩ := hM
  set μ : ℂ → ℂˣ := fun s => if h : s = 0 then 1 else Units.mk0 s h ^ e with hμ
  have hNormMu : ∀ s : ℂ, s ≠ 0 → ‖((μ s : ℂˣ) : ℂ)‖ = ‖s‖ ^ (e : ℝ) := by
    intro s hs
    simp only [hμ, hs, ↓reduceDIte, Units.val_zpow_eq_zpow_val, Units.val_mk0, norm_zpow,
      Real.rpow_intCast]
  have hZeroPow : M ((0 : ℂ) ^ N) = M 0 := by rw [zero_pow hN.ne']
  have hNearZero : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ≠ 0 ∧ ‖s‖ < r := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hr)]
      with s hs hs'
    exact ⟨hs, by simpa using hs'⟩
  have hIso : ∀ s : ℂ, s ≠ 0 → ‖s‖ < r → (M (s ^ N)).EquivariantBasisChanges (M' s) (μ s) (Φ s) := by
    intro s hs hsr
    have := hiso (Units.mk0 s hs) hsr
    simpa [hμ, hs] using this
  have hdisc : FiltrationDifferentials.IsAnalyticFixedGapFamily fun s => (M' s).toSaturatedFiltration :=
    ⟨r, hr, fun j w => hdiff (Sum.inl (j, w)), fun s hs => ⟨(hRegular s hs).1, (hRegular s hs).2.1⟩⟩
  have hFamilySpec := fun j w => hE.heightInput6 g (fun s => (M (s ^ N)).toSaturatedFiltration)
    (fun s => (M' s).toSaturatedFiltration) μ j w hg hdisc (by
      filter_upwards [hNearZero] with s hs
      have hf := (hC (s ^ N)).1.1
      refine ⟨hf.1, hf.2.1, hf.2.2.1, ?_, Φ s, (hIso s hs.1 hs.2).1⟩
      simp only [hZeroPow]; exact hf.2.2.2)
  obtain ⟨han, -⟩ := hFamilySpec 0 0
  obtain ⟨m, a, ha, b, hb, hab⟩ := size_bound_of_equivariant_changes.exists_norm_pow_bounds_of_analytic_at han (by
    obtain ⟨B, hB⟩ := (hFamilySpec 0 0).2
    exact hB.mono fun s hs => hs.1)
  simp only [hZeroPow] at hab
  have hmi : ∀ᶠ s in 𝓝[≠] (0 : ℂ), a * ‖s‖ ^ m ≤ ‖columnMinor (M' s).toSaturatedFiltration (M 0).toSaturatedFiltration‖ := by
    filter_upwards [nhdsWithin_le_nhds hab] with s hs using hs.1
  have hEntryBound11 := fun i j => hFamily g n (fun s => M (s ^ N)) M' μ r i j hg hr hdiff hRegular (by
      filter_upwards [hNearZero] with s hs
      refine ⟨?_, Φ s, hIso s hs.1 hs.2⟩
      simp only [hZeroPow]; exact (hC _).1)
  have hDiscEq : ∀ s, columnMinor (M' s).toSaturatedFiltration (M (s ^ N)).toSaturatedFiltration =
      columnMinor (M' s).toSaturatedFiltration (M 0).toSaturatedFiltration := by
    intro s; simp only [columnMinor, nthGap, (hC (s ^ N)).1.1.2.2.2]
  have hpos : ∀ s, ∑ a, nthGap (M (s ^ N)).toSaturatedFiltration a = ∑ a, nthGap (M 0).toSaturatedFiltration a := by
    intro s; simp only [nthGap, (hC (s ^ N)).1.1.2.2.2]
  refine ⟨(m : ℝ) / N, by positivity, fun p => ?_, ?_⟩
  · rcases p with ⟨j, w⟩ | ⟨i, j⟩
    · rcases lt_or_ge w 0 with hw | hw
      · refine ⟨0, Filter.Eventually.of_forall fun s => ?_⟩
        have h0 : (M s).coordinate9 (Sum.inl (j, w)) = 0 := (hC s).1.1.2.1 j w hw
        rw [h0, norm_zero, zero_mul]
      · obtain ⟨w', rfl⟩ := Int.eq_ofNat_of_zero_le hw
        obtain ⟨-, B, hB⟩ := hFamilySpec j w'
        have hw' : (PointedFiltrationCoord.lossWeight (Sum.inl (j, (w' : ℤ)) : PointedFiltrationCoord n)).toNat = w' := by
          simp [PointedFiltrationCoord.lossWeight]
        refine ⟨B / a ^ w', ?_⟩
        rw [hw']
        refine size_bound_of_equivariant_changes.eventually_weighted_norm_le_of_pow_pullback hN ha (y := fun t => (M t).coordinate9 (Sum.inl (j, (w' : ℤ))))
          (sp := fun s => ((μ s : ℂˣ) : ℂ)) hNormMu ?_ hmi
        filter_upwards [hB] with s hs
        simp only [hZeroPow] at hs
        exact hs.2
    · obtain ⟨B, hB⟩ := hEntryBound11 i j
      have hw' : (PointedFiltrationCoord.lossWeight (Sum.inr (i, j) : PointedFiltrationCoord n)).toNat = j := by
        simp [PointedFiltrationCoord.lossWeight]
      refine ⟨B / a ^ j, ?_⟩
      rw [hw']
      refine size_bound_of_equivariant_changes.eventually_weighted_norm_le_of_pow_pullback hN ha (y := fun t => (M t).coordinate9 (Sum.inr (i, j)))
        (sp := fun s => ((μ s : ℂˣ) : ℂ)) hNormMu ?_ hmi
      filter_upwards [hB] with s hs
      simp only [hZeroPow] at hs
      exact hs
  · obtain ⟨c, hc, hcSpec⟩ := hE.dualEstimates g (fun s => (M' s).toSaturatedFiltration) hg hdisc
    refine ⟨c / b ^ 2, by positivity, size_bound_of_equivariant_changes.exists_root_of_pow_eq hN ?_⟩
    obtain ⟨-, B, hB⟩ := hFamilySpec 0 0
    filter_upwards [hB, hNearZero, nhdsWithin_le_nhds hab, nhdsWithin_le_nhds hcSpec]
      with s hs hs' hab' hUniform23 H hH
    simp only [hZeroPow] at hs
    have hq : 0 < ‖s‖ := norm_pos_iff.mpr hs'.1
    have hsr : s ∈ ball (0 : ℂ) r := mem_ball_zero_iff.mpr hs'.2
    have hf := (hC (s ^ N)).1.1
    have hiS := hIso s hs'.1 hs'.2
    have hint' : IsIntegrallyClosed (M' s).ring := by
      have h1 := (hC (s ^ N)).2
      rw [← hiS.1.2]
      exact @IsIntegrallyClosed.of_equiv _ _ _ _
        ((Φ s).subalgebraMap (M (s ^ N)).ring).toRingEquiv h1
    obtain ⟨H', hHPrimeSpec⟩ := (hE.jointEstimate g (M' s).toSaturatedFiltration (hRegular s hsr).2.1 hint').1
    have heq := (hE.jointEstimate g (M (s ^ N)).toSaturatedFiltration hf.1 (hC _).2).2 (M' s).toSaturatedFiltration (μ s) (Φ s)
      H H' hf.2.1 (hRegular s hsr).2.1 hiS.1 hH hHPrimeSpec
    rw [hDiscEq, hpos, hNormMu s hs'.1] at heq
    have hc' := hUniform23 H' hHPrimeSpec
    have hDiscPos : 0 < ‖columnMinor (M' s).toSaturatedFiltration (M 0).toSaturatedFiltration‖ := norm_pos_iff.mpr hs.1
    have key := size_bound_of_equivariant_changes.rpow_sub_div_mul_sq_eq hq hN (∑ a, nthGap (M 0).toSaturatedFiltration a) m e
    rw [norm_pow]
    set X := (‖s‖ ^ N) ^ (2 * (((∑ a, nthGap (M 0).toSaturatedFiltration a : ℕ) : ℝ) * ((e : ℝ) / N)
      - (m : ℝ) / N))
    set Y := ‖s‖ ^ m
    set A2 := (‖s‖ ^ (e : ℝ)) ^ (2 * ∑ a, nthGap (M 0).toSaturatedFiltration a)
    set minorNorm := ‖columnMinor (M' s).toSaturatedFiltration (M 0).toSaturatedFiltration‖
    have hA : A2 * c ≤ A2 * H'.det.re := mul_le_mul_of_nonneg_left hc' (by positivity)
    have hSqLe : minorNorm ^ 2 ≤ (b * Y) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hab'.2 2
    have hbNeZero : b ≠ 0 := hb.ne'
    refine le_of_mul_le_mul_right ?_ (pow_pos hDiscPos 2)
    calc c / b ^ 2 * X * minorNorm ^ 2 ≤ c / b ^ 2 * X * (b * Y) ^ 2 := by gcongr
      _ = c * (X * Y ^ 2) := by field_simp
      _ = A2 * c := by rw [key]; ring
      _ ≤ A2 * H'.det.re := hA
      _ = H.det.re * minorNorm ^ 2 := heq.symm

end ArithmeticCore.MilnorWood2.StepBounds.Size2
