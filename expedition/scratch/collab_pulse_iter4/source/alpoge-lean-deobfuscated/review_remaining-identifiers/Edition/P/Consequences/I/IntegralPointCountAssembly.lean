/- Reading edition
Combines height comparison, summation and fibre count hypotheses to bound the number of
points with nonzero coordinates in the normalized point set by the degree times an
explicit growth bound.
-/

module
public import P.Consequences.H.HeightInvarianceUnderEmbeddings
public import P.Consequences.L.LargeHeightIntegralPointsBound
public import P.Consequences.F.FixedDegreeIntegralPointCount

@[expose] public section

noncomputable section
namespace ArithmeticResults.Integral
open NumberField Height Module Polynomial StatementData ArithmeticCore.V.Vojta ArithmeticResults.RelativeHeightBounds ArithmeticResults.Curves2

private theorem card_nonzero_points_le (hMassHeight : WeightedMassHeightProperties) (hExplicitMass : ExplicitWeightedMassHeightBounds)
    (sum : FibreImpliesExplicitSmallMass) {G : ℕ → ℕ} (hG : Good G) (facts : DiscriminantAndHeightCountBound G) (fibre : BoundedDegreeDenseHeightBound G)
    {F : Type} [Field F] [NumberField F] (a b c : F) (H : ℕ) (hc : c ≠ 0) (hHtLe8 : ht c ≤ H)
    (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (s : Finset (F × F))
    (hs : ∀ p ∈ s, p ∈ integralPointsAwayFrom a b c ∧ p.1 * p.2 ≠ 0) :
    s.card ≤ finrank ℚ F * (auxComplexityBound G (finrank ℚ F) H + 1) := by
  obtain ⟨constC, hCNonneg, hh⟩ := id hMassHeight
  set d := finrank ℚ F with hd
  set L := auxComplexityBound G d H with hL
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
  have hnn : ∀ z : F, 0 ≤ ht z := fun z => div_nonneg (zero_le_logHeight₁ z) (Nat.cast_nonneg _)
  have hHtBound : ∀ W, weightedPointHeight2 a b (P ⟨0, hn⟩).1 ≤ W → ht a' + ht b' ≤ 100 * (1 + W) := by
    intro W hW
    calc ht a' + ht b' ≤ 100 * (1 + weightedPointHeight2 a b (P ⟨0, hn⟩).1) :=
          (hExplicitMass F a b _ _ (hPCurve ⟨0, hn⟩) hΔ).2
      _ ≤ 100 * (1 + W) := by linarith
  have hWeightBound : ∀ i W, weightedPointHeight2 a b (P ⟨0, hn⟩).1 ≤ W → weightedPointHeight2 a b (P i).1 ≤ W →
      ht (Q i).1 + ht (Q i).2 ≤ 10100 * (1 + W) := by
    intro i W h0 hi
    have h := (hExplicitMass F a' b' _ _ (hQCurve i) hDiscNe).1
    rw [hWeightEq] at h
    have hm := hHtBound W h0
    linarith
  let S : ℕ → Set F := fun i => {a', b', c} ∪ {z | ∃ j : Fin s.card, j.val < i ∧ (z = (Q j).1 ∨ z = (Q j).2)}
  let adjoinedFields : ℕ → IntermediateField ℚ F := fun i => IntermediateField.adjoin ℚ (S i)
  have hmono : Monotone adjoinedFields := by
    intro i i' hii'
    apply IntermediateField.adjoin.mono
    rintro z (hz | ⟨j, hj, hz⟩)
    · exact Or.inl hz
    · exact Or.inr ⟨j, lt_of_lt_of_le hj hii', hz⟩
  obtain ⟨j, hj, hStable⟩ := exists_stable_intermediateField_step adjoinedFields hmono (L + 1)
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
    rw [← hStable] at hm
    exact hm
  have haMem : a' ∈ K := IntermediateField.subset_adjoin _ _ (Or.inl (Set.mem_insert _ _))
  have hbMem : b' ∈ K :=
    IntermediateField.subset_adjoin _ _ (Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  have hcMem : c ∈ K :=
    IntermediateField.subset_adjoin _ _ (Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))
  let aK : K := ⟨a', haMem⟩
  let bK : K := ⟨b', hbMem⟩
  let cK : K := ⟨c, hcMem⟩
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
  set W := weightedPointHeight2 a b (P (idx 0)).1 with hWDef2
  have hWNonneg : 0 ≤ W := (hh F a b _ _ (hPCurve (idx 0)) hΔ).1
  have hMassZeroLe : weightedPointHeight2 a b (P ⟨0, hn⟩).1 ≤ W := hWeightMono _ _ (by simp [Fin.le_def, idx])
  have hWLe : ∀ k, W ≤ weightedPointHeight2 a b (P (idx k)).1 := fun k => hWeightMono _ _ (by simp [Fin.le_def, idx])
  have hHtCoe : ∀ z : K, ht z = ht (z : F) := fun z => (ht_map_eq hMassHeight (algebraMap K F) z).symm
  have hm := hHtBound W hMassZeroLe
  have hab : ht aK + ht bK ≤ 10100 * (1 + W) := by
    rw [hHtCoe, hHtCoe]
    change ht a' + ht b' ≤ _
    linarith
  have hDiscK : 4 * aK ^ 3 + 27 * bK ^ 2 ≠ 0 := by
    intro h
    apply hDiscNe
    have hnum (m : ℕ) [m.AtLeastTwo] : ((OfNat.ofNat m : K) : F) = OfNat.ofNat m :=
      map_ofNat (algebraMap K F) m
    have h' := congrArg (fun z : K => (z : F)) h
    push_cast at h'
    rw [hnum, hnum] at h'
    exact h'
  have hcKNe : cK ≠ 0 := fun h => hc (congrArg Subtype.val h)
  have hWidthHeight : ht cK ≤ H := by rw [hHtCoe]; exact hHtLe8
  have key := large_mass_points_encard_le hExplicitMass sum hG facts fibre d H aK bK cK (((↑) : K → F) ⁻¹' S i₀)
    (Set.range pt) W (Submodule.finrank_le K.toSubalgebra.toSubmodule) hcKNe hWidthHeight hDiscK
    (adjoin_preimage_generators_eq_top (S i₀)) hWNonneg ?_ hab ?_
  · rw [hinj.encard_range] at key
    simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin] at key
    norm_cast at key
    omega
  ·
    intro z hz
    rw [hHtCoe]
    have hHNonneg : (0 : ℝ) ≤ H := Nat.cast_nonneg H
    rcases hz with hz | ⟨i, hi, hz | hz⟩
    · rcases hz with hz | hz | hz <;> rw [hz]
      · linarith [hnn b']
      · linarith [hnn a']
      · linarith
    · have hq := hWeightBound i W hMassZeroLe (hWeightMono _ _ (by simp [Fin.le_def, idx]; omega))
      rw [hz]
      linarith [hnn (Q i).2]
    · have hq := hWeightBound i W hMassZeroLe (hWeightMono _ _ (by simp [Fin.le_def, idx]; omega))
      rw [hz]
      linarith [hnn (Q i).1]
  ·
    rintro _ ⟨k, rfl⟩
    have hPtCurve : (pt k).2 ^ 2 = (pt k).1 ^ 3 + aK * (pt k).1 + bK := by
      apply Subtype.ext
      simpa [pt, aK, bK] using hQCurve (idx k)
    refine ⟨hPtCurve, ?_, fun w hValBounds hWeightLeFour ha hb hDeltaBound => ?_⟩
    · have hw := (hh K aK bK _ _ hPtCurve hDiscK).2.2.2.2 F (algebraMap K F)
      rw [← hw]
      change W ≤ weightedPointHeight2 a' b' (Q (idx k)).1
      rw [hWeightEq]
      exact hWLe k
    · exact integral_x_of_scaled_model K (hs _ (hPs (idx k))).1.2 (a' := aK) (b' := bK) (c' := cK)
        (x' := (pt k).1) rfl rfl rfl rfl w hValBounds hWeightLeFour ha hb hDeltaBound

theorem integral_points_count_bound : LiftedIntegralPointBound := by
  intro hMassHeight hExplicitMass sum G G' hGG' facts fibre F _ _ a b c H hc hHtLe8 hΔ
  set L := auxComplexityBound G (finrank ℚ F) H with hL
  have hsub : integralPointsAwayFrom a b c ⊆ {p ∈ integralPointsAwayFrom a b c | p.1 * p.2 ≠ 0} ∪
      {p : F × F | p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b ∧ p.1 * p.2 = 0} := by
    intro p hp
    by_cases h : p.1 * p.2 = 0
    · exact Or.inr ⟨hp.1, h⟩
    · exact Or.inl ⟨hp, h⟩
  have hCardBound : {p ∈ integralPointsAwayFrom a b c | p.1 * p.2 ≠ 0}.encard ≤ (finrank ℚ F * (L + 1) : ℕ) := by
    by_contra hlt
    push Not at hlt
    obtain ⟨t, htSub, htc⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hlt)
    have htf : t.Finite := Set.finite_of_encard_eq_coe htc
    have hcard : htf.toFinset.card ≤ finrank ℚ F * (L + 1) := card_nonzero_points_le hMassHeight hExplicitMass sum hGG'.1 facts fibre a b c H hc hHtLe8 hΔ htf.toFinset
      (fun p hp => htSub ((Set.Finite.mem_toFinset htf).mp hp))
    have he : t.encard = (htf.toFinset.card : ℕ∞) := htf.encard_eq_coe_toFinset_card
    rw [htc] at he
    norm_cast at he
    omega
  calc (integralPointsAwayFrom a b c).encard
      ≤ ({p ∈ integralPointsAwayFrom a b c | p.1 * p.2 ≠ 0} ∪
          {p : F × F | p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b ∧ p.1 * p.2 = 0}).encard := Set.encard_mono hsub
    _ ≤ _ := Set.encard_union_le _ _
    _ ≤ (finrank ℚ F * (L + 1) : ℕ) + 5 := add_le_add hCardBound (encard_axis_points_le_five a b)
    _ = ((finrank ℚ F * (L + 1) + 5 : ℕ) : ℕ∞) := by push_cast; ring
    _ ≤ (G' (finrank ℚ F + H) : ℕ∞) := Nat.cast_le.mpr (auxComplexityBound_le_lift hGG' _ H)

end ArithmeticResults.Integral
