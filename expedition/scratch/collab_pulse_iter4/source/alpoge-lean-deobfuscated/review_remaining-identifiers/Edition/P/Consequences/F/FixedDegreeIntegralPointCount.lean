/- Reading edition
Combines small weighted mass estimates with bounds for points having both coordinates
nonzero to obtain a uniform integral point count in fixed degree.
-/

module
public import P.Consequences.S.SmallPointCountAndSortedEnumeration
public import P.Consequences.I.IntermediateFieldChainStabilization
public import P.Consequences.I.IntegralityUnderPlaceExtension
public import P.Consequences.I.IntegralPointCountUniformBound

@[expose] public section

noncomputable section
namespace ArithmeticResults.Integral
open NumberField Height Module Polynomial ArithmeticCore.V StatementData ArithmeticResults.Curves2

theorem adjoin_preimage_generators_eq_top {F : Type} [Field F] [NumberField F] (S : Set F) :
    IntermediateField.adjoin ℚ (((↑) : IntermediateField.adjoin ℚ S → F) ⁻¹' S) = ⊤ := by
  apply IntermediateField.lift_injective
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top]
  congr 1
  ext z
  exact ⟨by rintro ⟨w, hw, rfl⟩; exact hw, fun hz => ⟨⟨z, IntermediateField.subset_adjoin ℚ S hz⟩, hz, rfl⟩⟩

private theorem ht_nonneg4 {F : Type} [Field F] [NumberField F] (z : F) : 0 ≤ ht z :=
  div_nonneg (zero_le_logHeight₁ z) (Nat.cast_nonneg _)

private theorem nonzero_coordinate_finset_card_le (hMassHeight : WeightedMassHeightProperties) (facts : NumberFieldHeightFacts)
    (sum : ∀ d, SmallWeightedMassPointBound {d} fun C L => L + C) (d c : ℕ) (hc : c ≠ 0) : ∃ L : ℕ,
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ a b : F, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
      ∀ s : Finset (F × F), (∀ p ∈ s, p ∈ integralPointsAwayFrom a b (c : F) ∧ p.1 * p.2 ≠ 0) →
        s.card ≤ d * (L + 1) := by
  obtain ⟨chartConst, hChartProp, hh⟩ := id hMassHeight
  obtain ⟨L, hL⟩ := integral_points_encard_bounded hMassHeight facts sum d c hc (chartConst + chartConst ^ 2)
  refine ⟨L, fun F _ _ hd a b hΔ s hs => ?_⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨P, hPInj, hPs, hPMono⟩ := exists_monotone_enumeration (fun p : F × F => weightedPointHeight2 a b p.1) s
  have hn : 0 < s.card := by omega
  have hPCurve : ∀ i, (P i).2 ^ 2 = (P i).1 ^ 3 + a * (P i).1 + b := fun i => (hs _ (hPs i)).1.1
  have hWeightMono : ∀ i j, i ≤ j → weightedPointHeight2 a b (P i).1 ≤ weightedPointHeight2 a b (P j).1 :=
    fun i j hij => hPMono hij
  set u := (P ⟨0, hn⟩).1 / (P ⟨0, hn⟩).2 with huDef
  have hu : u ≠ 0 := by
    have h0 := (hs _ (hPs ⟨0, hn⟩)).2
    exact div_ne_zero (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0)
  set a' := u ^ 4 * a with haScaled
  set b' := u ^ 6 * b with hbScaled
  have hDiscNe : 4 * a' ^ 3 + 27 * b' ^ 2 ≠ 0 := by
    have : 4 * a' ^ 3 + 27 * b' ^ 2 = u ^ 12 * (4 * a ^ 3 + 27 * b ^ 2) := by ring
    rw [this]
    exact mul_ne_zero (pow_ne_zero _ hu) hΔ
  let Q : Fin s.card → F × F := fun i => (u ^ 2 * (P i).1, u ^ 3 * (P i).2)
  have hQCurve : ∀ i, (Q i).2 ^ 2 = (Q i).1 ^ 3 + a' * (Q i).1 + b' := fun i => by
    simp only [Q, a', b']
    linear_combination u ^ 6 * hPCurve i
  have hWeightEq : ∀ i, weightedPointHeight2 a' b' (Q i).1 = weightedPointHeight2 a b (P i).1 := fun i =>
    (hh F a b _ _ (hPCurve i) hΔ).2.2.1 u hu
  have hHeightBound : ∀ H, weightedPointHeight2 a b (P ⟨0, hn⟩).1 ≤ H → ht a' + ht b' ≤ chartConst * (1 + H) := by
    intro H hH
    calc ht a' + ht b' ≤ chartConst * (1 + weightedPointHeight2 a b (P ⟨0, hn⟩).1) :=
          (hh F a b _ _ (hPCurve ⟨0, hn⟩) hΔ).2.2.2.1
      _ ≤ chartConst * (1 + H) := mul_le_mul_of_nonneg_left (by linarith) hChartProp
  have hMassBound : ∀ i H, weightedPointHeight2 a b (P ⟨0, hn⟩).1 ≤ H → weightedPointHeight2 a b (P i).1 ≤ H →
      ht (Q i).1 + ht (Q i).2 ≤ (chartConst + chartConst ^ 2) * (1 + H) := by
    intro i H h0 hi
    have h := (hh F a' b' _ _ (hQCurve i) hDiscNe).2.1
    rw [hWeightEq] at h
    have hm := hHeightBound H h0
    calc ht (Q i).1 + ht (Q i).2 ≤ chartConst * (1 + ht a' + ht b' + weightedPointHeight2 a b (P i).1) := h
      _ ≤ chartConst * (1 + chartConst * (1 + H) + H) := mul_le_mul_of_nonneg_left (by linarith) hChartProp
      _ = (chartConst + chartConst ^ 2) * (1 + H) := by ring
  let S : ℕ → Set F := fun i => {a', b'} ∪ {z | ∃ j : Fin s.card, j.val < i ∧ (z = (Q j).1 ∨ z = (Q j).2)}
  let adjoinedFields : ℕ → IntermediateField ℚ F := fun i => IntermediateField.adjoin ℚ (S i)
  have hmono : Monotone adjoinedFields := by
    intro i i' hii'
    apply IntermediateField.adjoin.mono
    rintro z (hz | ⟨j, hj, hz⟩)
    · exact Or.inl hz
    · exact Or.inr ⟨j, lt_of_lt_of_le hj hii', hz⟩
  obtain ⟨j, hj, hjProp⟩ := exists_stable_intermediateField_step adjoinedFields hmono (L + 1)
  rw [hd] at hj
  have h2 : j * (L + 1) + L + 1 = (j + 1) * (L + 1) := by ring
  have h1 : (j + 1) * (L + 1) ≤ d * (L + 1) := Nat.mul_le_mul_right _ hj
  set i₀ := j * (L + 1) with hiStart
  have hi₀ : i₀ + L < s.card := by omega
  set K := adjoinedFields i₀ with hKDef7
  have hQMem : ∀ i : Fin s.card, i.val ≤ i₀ + L → (Q i).1 ∈ K ∧ (Q i).2 ∈ K := by
    intro i hi
    have hlt : i.val < (j + 1) * (L + 1) := by omega
    have hm : (Q i).1 ∈ adjoinedFields ((j + 1) * (L + 1)) ∧ (Q i).2 ∈ adjoinedFields ((j + 1) * (L + 1)) :=
      ⟨IntermediateField.subset_adjoin _ _ (Or.inr ⟨i, hlt, Or.inl rfl⟩),
        IntermediateField.subset_adjoin _ _ (Or.inr ⟨i, hlt, Or.inr rfl⟩)⟩
    rw [← hjProp] at hm
    exact hm
  have haMem : a' ∈ K := IntermediateField.subset_adjoin _ _ (Or.inl (Set.mem_insert _ _))
  have hbMem : b' ∈ K := IntermediateField.subset_adjoin _ _ (Or.inl (Set.mem_insert_of_mem _ rfl))
  let aK : K := ⟨a', haMem⟩
  let bInK : K := ⟨b', hbMem⟩
  let idx : Fin (L + 1) → Fin s.card := fun k => ⟨i₀ + k.val, by have := k.isLt; omega⟩
  have hidx : ∀ k, (idx k).val ≤ i₀ + L := fun k => by have := k.isLt; simp only [idx]; omega
  let pt : Fin (L + 1) → K × K := fun k =>
    (⟨(Q (idx k)).1, (hQMem _ (hidx k)).1⟩, ⟨(Q (idx k)).2, (hQMem _ (hidx k)).2⟩)
  have hinj : Function.Injective pt := by
    intro k k' h
    simp only [pt, Prod.mk.injEq, Subtype.mk.injEq, Q] at h
    have e1 : (P (idx k)).1 = (P (idx k')).1 := mul_left_cancel₀ (pow_ne_zero 2 hu) h.1
    have e2 : (P (idx k)).2 = (P (idx k')).2 := mul_left_cancel₀ (pow_ne_zero 3 hu) h.2
    have := congrArg Fin.val (hPInj (Prod.ext e1 e2))
    simp only [idx] at this
    exact Fin.ext (by omega)
  set H := weightedPointHeight2 a b (P (idx 0)).1 with hHDef5
  have hMassZeroLe2 : weightedPointHeight2 a b (P ⟨0, hn⟩).1 ≤ H := hWeightMono _ _ (by simp [Fin.le_def, idx])
  have hMassMono : ∀ k, H ≤ weightedPointHeight2 a b (P (idx k)).1 := fun k => hWeightMono _ _ (by simp [Fin.le_def, idx])
  have hHtCast : ∀ z : K, ht z = ht (z : F) := fun z => (facts.2.2 K F (algebraMap K F) z).symm
  have hab : ht aK + ht bInK ≤ (chartConst + chartConst ^ 2) * (1 + H) := by
    rw [hHtCast, hHtCast]
    have := hHeightBound H hMassZeroLe2
    nlinarith [sq_nonneg chartConst, ht_nonneg4 (F := F) a', (hh F a b _ _ (hPCurve (idx 0)) hΔ).1]
  have hDiscK : 4 * aK ^ 3 + 27 * bInK ^ 2 ≠ 0 := by
    intro h
    apply hDiscNe
    have hnum (m : ℕ) [m.AtLeastTwo] : ((OfNat.ofNat m : K) : F) = OfNat.ofNat m :=
      map_ofNat (algebraMap K F) m
    have h' := congrArg (fun z : K => (z : F)) h
    push_cast at h'
    rw [hnum, hnum] at h'
    exact h'
  have key := hL K aK bInK (((↑) : K → F) ⁻¹' S i₀) (Set.range pt) H
    (hd ▸ Submodule.finrank_le K.toSubalgebra.toSubmodule) hDiscK (adjoin_preimage_generators_eq_top (S i₀))
    (hh F a b _ _ (hPCurve (idx 0)) hΔ).1 ?_ hab ?_
  · rw [hinj.encard_range] at key
    simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin] at key
    norm_cast at key
    omega
  ·
    intro z hz
    rw [hHtCast]
    rcases hz with hz | ⟨i, hi, hz | hz⟩
    · have hm := hHeightBound H hMassZeroLe2
      have hHtBound := (hh F a b _ _ (hPCurve (idx 0)) hΔ).1
      rcases hz with hz | hz <;> rw [hz] <;>
        nlinarith [sq_nonneg chartConst, ht_nonneg4 a', ht_nonneg4 b']
    · have hq := hMassBound i H hMassZeroLe2 (hWeightMono _ _ (by simp [Fin.le_def, idx]; omega))
      rw [hz]
      linarith [ht_nonneg4 (Q i).2]
    · have hq := hMassBound i H hMassZeroLe2 (hWeightMono _ _ (by simp [Fin.le_def, idx]; omega))
      rw [hz]
      linarith [ht_nonneg4 (Q i).1]
  ·
    rintro _ ⟨k, rfl⟩
    have hPtCurve : (pt k).2 ^ 2 = (pt k).1 ^ 3 + aK * (pt k).1 + bInK := by
      apply Subtype.ext
      simpa [pt, aK, bInK] using hQCurve (idx k)
    refine ⟨hPtCurve, ?_, fun w hValBounds hWeightLeFour ha hb hDeltaBound => ?_⟩
    · have hw := (hh K aK bInK _ _ hPtCurve hDiscK).2.2.2.2 F (algebraMap K F)
      rw [← hw]
      change H ≤ weightedPointHeight2 a' b' (Q (idx k)).1
      rw [hWeightEq]
      exact hMassMono k
    · exact integral_x_of_scaled_model K (hs _ (hPs (idx k))).1.2 (a' := aK) (b' := bInK) (x' := (pt k).1)
        rfl rfl (by simp) rfl w hValBounds hWeightLeFour ha hb hDeltaBound

theorem fixed_degree_bound_of_small_mass : SmallMassImpliesFixedDegreeBound := by
  intro hMassHeight facts sum d c hc
  obtain ⟨L, hL⟩ := nonzero_coordinate_finset_card_le hMassHeight facts sum d c hc
  refine ⟨d * (L + 1) + 5, fun F _ _ hd a b hΔ => ?_⟩
  have hsub : integralPointsAwayFrom a b (c : F) ⊆ {p ∈ integralPointsAwayFrom a b (c : F) | p.1 * p.2 ≠ 0} ∪
      {p : F × F | p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b ∧ p.1 * p.2 = 0} := by
    intro p hp
    by_cases h : p.1 * p.2 = 0
    · exact Or.inr ⟨hp.1, h⟩
    · exact Or.inl ⟨hp, h⟩
  have hCardBound : {p ∈ integralPointsAwayFrom a b (c : F) | p.1 * p.2 ≠ 0}.encard ≤ (d * (L + 1) : ℕ) := by
    by_contra hlt
    push Not at hlt
    obtain ⟨t, htSub, htc⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hlt)
    have htf : t.Finite := Set.finite_of_encard_eq_coe htc
    have hcard := hL F hd a b hΔ htf.toFinset (fun p hp => htSub ((Set.Finite.mem_toFinset htf).mp hp))
    have he : t.encard = (htf.toFinset.card : ℕ∞) := htf.encard_eq_coe_toFinset_card
    rw [htc] at he
    norm_cast at he
    omega
  calc (integralPointsAwayFrom a b (c : F)).encard
      ≤ ({p ∈ integralPointsAwayFrom a b (c : F) | p.1 * p.2 ≠ 0} ∪
          {p : F × F | p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b ∧ p.1 * p.2 = 0}).encard := Set.encard_mono hsub
    _ ≤ _ := Set.encard_union_le _ _
    _ ≤ (d * (L + 1) : ℕ) + 5 := add_le_add hCardBound (encard_axis_points_le_five a b)
    _ = ((d * (L + 1) + 5 : ℕ) : ℕ∞) := by push_cast; ring

end ArithmeticResults.Integral
