/- Reading edition
Shows that functions with small quotient are closed under sums, differences, max, min,
finite infima and rational scaling. It proves square thickenings are log-ratio definable,
so weights have small quotient.
-/

import P.SurfaceInequalities.P.ParameterSetWeightsAndVolume

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.CyclicGraphData.IsAdmissible9

open Module ValuedFunctionFields IntermediateField HasDefinableGraph HasBoundedFibers Filter Coordinates4 Val
open scoped Classical NNReal

section

variable {K : Type} [Field K] {A : Subfield K} (tr : LogRatioRules A) {f g : ValuedPoint K → ℝ}

theorem IsRationalLogRatio.of_log_ratio (h : IsLogRatioDefinable A f) : IsRationalLogRatio A f := ⟨1, one_ne_zero, by simpa using h⟩

include tr

theorem IsRationalLogRatio.all {ι : Type} [Finite ι] {f : ι → ValuedPoint K → ℝ} (h : ∀ i, IsRationalLogRatio A (f i)) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ i, IsLogRatioDefinable A fun τ => n * f i τ := by
  have := Fintype.ofFinite ι
  choose n h0 h using h
  refine ⟨∏ i, n i, Finset.prod_ne_zero_iff.mpr fun i _ => h0 i, fun i => ?_⟩
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem n (Finset.mem_univ i)
  convert tr.int _ c (h i) using 2
  rw [hc]
  push_cast
  ring

theorem IsRationalLogRatio.exists_common_denominator19 (hf : IsRationalLogRatio A f) (hg : IsRationalLogRatio A g) :
    ∃ n : ℕ, n ≠ 0 ∧ (IsLogRatioDefinable A fun τ => n * f τ) ∧ IsLogRatioDefinable A fun τ => n * g τ :=
  (IsRationalLogRatio.all tr (f := ![f, g]) (Fin.forall_fin_two.mpr ⟨hf, hg⟩)).imp fun _ h => ⟨h.1, h.2 0, h.2 1⟩

theorem IsRationalLogRatio.add (hf : IsRationalLogRatio A f) (hg : IsRationalLogRatio A g) : IsRationalLogRatio A fun τ => f τ + g τ :=
  (hf.exists_common_denominator19 tr hg).imp fun _ h => ⟨h.1, by simpa only [mul_add] using tr.add _ _ h.2.1 h.2.2⟩

theorem IsRationalLogRatio.sub2 (hf : IsRationalLogRatio A f) (hg : IsRationalLogRatio A g) : IsRationalLogRatio A fun τ => f τ - g τ := (hf.exists_common_denominator19 tr hg).imp fun _ h =>
  ⟨h.1, by simpa only [sub_eq_add_neg, mul_add, mul_neg] using tr.add _ _ h.2.1 (tr.neg _ h.2.2)⟩

theorem IsRationalLogRatio.max3 (hf : IsRationalLogRatio A f) (hg : IsRationalLogRatio A g) : IsRationalLogRatio A fun τ => max (f τ) (g τ) := (hf.exists_common_denominator19 tr hg).imp fun n h =>
  ⟨h.1, by simpa only [mul_max_of_nonneg _ _ (Nat.cast_nonneg (α := ℝ) n)] using tr.max _ _ h.2.1 h.2.2⟩

theorem IsRationalLogRatio.min3 (hf : IsRationalLogRatio A f) (hg : IsRationalLogRatio A g) : IsRationalLogRatio A fun τ => min (f τ) (g τ) := (hf.exists_common_denominator19 tr hg).imp fun n h =>
  ⟨h.1, by simpa only [mul_min_of_nonneg _ _ (Nat.cast_nonneg (α := ℝ) n)] using tr.min _ _ h.2.1 h.2.2⟩

theorem IsRationalLogRatio.finite_i_inf {ι : Type} [Finite ι] {f : ι → ValuedPoint K → ℝ} (h : ∀ i, IsRationalLogRatio A (f i)) : IsRationalLogRatio A fun τ => ⨅ i, f i τ :=
  (IsRationalLogRatio.all tr h).imp fun n h =>
    ⟨h.1, by simpa only [Real.mul_iInf_of_nonneg (Nat.cast_nonneg n)] using tr.inf _ _ h.2⟩

theorem IsRationalLogRatio.rat_mul (hf : IsRationalLogRatio A f) (q : ℚ) {c : ℝ} (e : c = q) : IsRationalLogRatio A fun τ => c * f τ := by
  obtain ⟨n, h0, h⟩ := hf
  refine ⟨q.den * n, mul_ne_zero q.den_ne_zero h0, ?_⟩
  convert tr.int _ q.num h using 2
  rw [e, Rat.cast_def]
  push_cast
  field_simp

end

theorem square_thickening_log_definable (hEstimates12 : HasDefinableGraph.BoxEstimates) {S : AuxiliaryParameters2} {K : Type} [Field K] {A : Subfield K} {z : LaurentFiltrations K S} (ν : ℕ)
    (m : ℕ → ℕ) (hz : z.HasEntriesIn A) : IsLogRatioDefinable A fun τ => (z.map τ.φ).squareThickening τ.v ν m := by
  obtain ⟨m1, hSecondDvd, hFirstDvd, hThirdDvd, hFourthDvd, hAtom3, -⟩ := hz
  have al := hEstimates12.alg K A
  have hMono32 := hEstimates12.mon K A
  have a0 : IsRegularFamily2 A fun _ => 0 := by simpa using al.nat 0
  have h1 (i t) : IsRegularFamily2 A fun τ => (z.map τ.φ).coneGenerators ν i t := by
    rcases t with t | t | t
    · exact al.mul _ _ (al.sub _ _ (al.mul _ _ (al.atom _ (hFirstDvd _ _).1) (al.atom _ (hFirstDvd _ _).2))
        (al.mul _ _ (al.atom _ (hFirstDvd _ _).1) (al.atom _ (hFirstDvd _ _).2))) (al.atom _ (hThirdDvd _ _))
    · simp only [LaurentFiltrations.coneGenerators, Matrix.of_apply, Sum.elim_inr, Sum.elim_inl]
      split_ifs
      exacts [al.mul _ _ (al.atom _ (hSecondDvd _ _)) (al.atom _ (hFourthDvd _ _)), a0]
    · exact al.mul _ _ (al.atom _ m1) (al.atom _ (hAtom3 _ _))
  refine (hEstimates12.trop K A).log _ (hMono32.max _ _ hMono32.one (hMono32.sup _ _ fun ⟨t, j⟩ => hMono32.mul _ _ (hMono32.atom _ (al.div _ _
    (al.det _ _ fun i l => ?_) (al.det _ _ fun i l => al.atom _ (hAtom3 _ _)))) ?_))
  · simp only [Matrix.updateRow_apply]
    split_ifs
    exacts [h1 _ _, al.atom _ (hAtom3 _ _)]
  · rcases t with t | t | t
    exacts [hMono32.inv _ (hMono32.pow _ _ (hMono32.atom _ (al.atom _ m1))), hMono32.inv _ (hMono32.atom _ (al.atom _ m1)), hMono32.zero]

theorem weights_have_small_quotient (hEstimates12 : HasDefinableGraph.BoxEstimates) (ce : LogRatioDefinability2) (hThreshold11 : ThresholdDefinability) : WeightsHaveSmallQuotient := by
  intro K _ A S z J ⟨m1, hSecondDvd, hFirstDvd, hThirdDvd, hFourthDvd, hAtom3, hKeyBound, hRest⟩
  have al := hEstimates12.alg K A
  have hMono32 := hEstimates12.mon K A
  have tr := hEstimates12.trop K A
  have h1 := (hThreshold11 K A).1
  have h2 (n) : IsRationalLogRatio A fun τ => logSupDividedDifferenceDet τ.v (z.map τ.φ).b (z.map τ.φ).u n := .of_log_ratio <|
    tr.log _ (hMono32.sup _ _ fun q => hMono32.sup _ _ fun σ => hMono32.atom _ (al.det _ _ fun i j => al.div _ _
      (al.sub _ _ (al.atom _ (hSecondDvd _ _)) (al.atom _ (hSecondDvd _ _))) (al.sub _ _ (al.atom _ (m1 _)) (al.atom _ (m1 _)))))
  have h3 (x) : IsRationalLogRatio A fun τ => (z.map τ.φ).candidateWeight J τ.v x := by
    obtain ⟨ν, κ⟩ := x
    obtain ⟨c1, c2⟩ := ce S K A (z.c ν) κ.ν (fun τ => wt τ.v (z.map τ.φ).b (z.map τ.φ).ξ) (hRest ν)
      fun w j => h1 _ _ w _ _ m1 hFirstDvd j
    have hSmallQuotient : IsRationalLogRatio A fun τ => localContribution2 τ.v ((z.map τ.φ).c ν).q :=
      .of_log_ratio (tr.max _ _ tr.zero (tr.neg _ (tr.log _ (hMono32.atom _ (al.atom _ (hRest ν).1)))))
    have hEmbedFirst := hSmallQuotient.rat_mul tr ((κ.2.2 : ℕ) / (J + 1)) (c := κ.α) (by simp [SpreadIndex.α])
    have hEmbedSecond := hSmallQuotient.rat_mul tr (3 * (((κ.2.2 : ℕ) / (J + 1)) ^ 2 * ∑ i ∈ Finset.range κ.ν, (1 / κ.m i : ℚ))) (c := 3 * κ.z)
      (by simp [SpreadIndex.z, SpreadIndex.α])
    exact ((((((IsRationalLogRatio.of_log_ratio c1).max3 tr ((h2 1).sub2 tr hEmbedFirst)).add tr (h2 _)).sub2 tr (h2 1)).rat_mul tr (2 * S.g - 2)
      (by simp)).add tr hEmbedSecond).add tr ((IsRationalLogRatio.of_log_ratio (tr.add _ _ c2 (square_thickening_log_definable hEstimates12 κ.ν κ.m (hRest ν)))).rat_mul tr S.A (by simp))
  have h4 : IsRationalLogRatio A fun τ => (z.map τ.φ).minWeight2 J τ.v := ((h2 _).rat_mul tr (2 * S.g - 2) (by simp)).min3 tr (.finite_i_inf tr h3)
  exact ⟨h4, ((h4.rat_mul tr (S.m * (S.m - 1) / 2) (by simp)).add tr (.of_log_ratio
    (tr.log _ (hEstimates12.mat K _ A _ (fun τ => z.V.map τ.φ) _ (fun i j => al.atom _ (hAtom3 i j)) (h1 _ _ _ _ _ m1 hThirdDvd)).1))).sub2 tr
    (.of_log_ratio (tr.log _ (hEstimates12.mat K _ A _ (fun τ => z.V₁.map τ.φ) _ (fun i j => al.atom _ (hKeyBound i j)) (h1 _ _ _ _ _ m1 hFourthDvd)).1))⟩

theorem global_height_lower_bound (ad : NormMeanDegreeAxioms) (hEstimates11 : HasDefinableGraph.BoxEstimates) (sp : HasBoundedFibers.BoxEstimates) (hProductFormula4 : ProductFormulaAxioms) (hThreshold11 : WeightsHaveSmallQuotient) (ta : DerivationDependence) (first_moment_nonneg_of_local_bounds : AuxiliaryFirstMomentNonneg)
    (hDescent14 : AdmissibleSpecialization2) : EventualGlobalHeightLowerBound := by
  intro I U K _ _ _ φ κ _ a hφ halg S F _ _ _ D J n' p A hD hn htan hmem ε hε
  obtain ⟨h0, n, n0, h⟩ := hThreshold11 K A S D.toAuxiliaryCoordinates J hmem
  have n1 : (0 : ℝ) < n := by positivity
  obtain ⟨C, Z, hZSpec, hC⟩ := hEstimates11.transfer I U K φ κ a hφ halg A _ h (fun L Ω _ _ _ t hB i => by
    have := hB.closed
    have hMean := ad.mean L Ω t hB
    have hFiniteSteps {f} (h : IsRationalLogRatio A f) : IsAdmissiblePlaceFunction fun b : NormalizedPlace L t => f ⟨Ω, i, valuationToAbsoluteValue b.1⟩ := by
      obtain ⟨n, n0, h⟩ := h
      have := (hEstimates11.area_mean_value_inequalities2 K L Ω t hB i).1 A _ h
      simpa [n0] using hMean.map₂ (fun a _ => (n : ℝ)⁻¹ * a) _ _ (by simp) this this
    obtain ⟨F', _, _, _, j, hl⟩ := (sp.extend K F).1 Ω i
    obtain ⟨X, hX⟩ := sp.frames _ _ K F Ω _ _ _ hl D.X
    obtain ⟨σ, hσ⟩ := sp.slot_optional_label_card_le _ _ K F Ω _ _ _ hl
    obtain ⟨x, ⟨h1, h2⟩, h3⟩ := ((hDescent14 _ _ K F Ω _ _ _ hl D.X X σ hX hσ S D rfl hD).and
      ((ta K S.s S.r n' p D.b D.u).2 _ Ω _ _ hl.const)).exists
    have h4 := first_moment_nonneg_of_local_bounds S Ω F' _ h1 L t J n' p hB hn (h3.mpr htan)
    rw [h2] at h4
    exact (mul_nonneg n1.le (h4 (hFiniteSteps h0))).trans_eq (hMean.linear2.smul n _ (hFiniteSteps ⟨n, n0, h⟩)).symm) (n * ε) (by positivity)
  refine ⟨C / n, Z, hZSpec, hC.mono fun i hi E _ _ _ T hT => ?_⟩
  obtain ⟨h1, h2⟩ := hi E T hT
  have h3 : HasFinitePlaceSupport T fun v => (D.toAuxiliaryCoordinates.map (φ i)).volumeDeficit2 J v := h1.subset fun v hvMem => mul_ne_zero n1.ne' hvMem
  refine ⟨h3, le_of_mul_le_mul_left (le_of_eq_of_le ?_ (h2.trans_eq ((hProductFormula4 E T).2.2.1 _ n h3).2)) n1⟩
  field_simp

end ArithmeticCore.BogomolovMiyaokaYauTheory.CyclicGraphData.IsAdmissible9
