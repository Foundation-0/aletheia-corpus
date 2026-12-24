/- Reading edition
Combines local arithmetic and evaluation ratio estimates using explicit inequalities that
absorb auxiliary height contributions into larger polynomial bounds.
-/

module
public import P.Consequences.L.LocalRestrictionAndPointHeightInputs
public import P.Consequences.L.LocalBoundsPipelineStatements
import P.Consequences.P.ParameterBoundsForDerivationEstimates
import P.Consequences.R.ResidueRatioHeightBound
import P.Consequences.A.AuxiliaryParameterCountAssembly

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open NumberField Module Polynomial IntermediateField ArithmeticCore.V ArithmeticCore.V.Vojta StatementData ArithmeticResults.RelativeHeightBounds Finset
  ArithmeticResults.Curves2.QuotientSizeBounds

private theorem absorb_auxiliary_height_terms {T₀ T a mCard C Hc ℓ κ H₀ H E growthLow growthHigh kSucc : ℝ}
    (hT₀ : 1 ≤ T₀) (hT0LeT : T₀ ≤ T) (ha : a ≤ T₀) (hParamNonneg3 : 0 ≤ mCard) (hCardNonneg9 : mCard ≤ T₀) (hCNonneg : 0 ≤ C)
    (hC : C ≤ 2 * T₀ ^ 2) (hHcNonneg4 : 0 ≤ Hc) (hHcBound3 : Hc ≤ 4 * T₀ ^ 2 * (1 + H)) (hLogNonneg75 : 0 ≤ ℓ) (hℓ : ℓ ≤ T)
    (hκ : κ ≤ 8 * T₀ ^ 4) (hInitialHeightNonneg : 0 ≤ H₀) (hH : 0 ≤ H) (hE : 0 ≤ E) (hk : 1 ≤ kSucc)
    (hLowerLarge : 1000 * T₀ ^ 10 ≤ growthLow) (hUpperLarge : 1000 * T ^ 10 ≤ growthHigh) :
    a * (1 + H₀ + (E + mCard * (C * Hc / kSucc + 2 * ℓ))) ≤ growthLow * (1 + H₀ + E + H / kSucc) + growthHigh ∧
      κ * (E + (C * Hc / kSucc + 2 * ℓ)) ≤ growthLow * (E + H / kSucc) + growthHigh := by
  have hStepPos : 0 < kSucc := by linarith
  have hh' : 0 ≤ H / kSucc := div_nonneg hH hStepPos.le
  have hInvStepLe : 1 / kSucc ≤ 1 := by rw [div_le_one hStepPos]; exact hk
  have hInvNonneg5 : 0 ≤ 1 / kSucc := by positivity
  have hTZeroNonneg : 0 ≤ T₀ := by linarith
  have hCHcLe : C * Hc ≤ 8 * T₀ ^ 4 * (1 + H) := by
    calc C * Hc ≤ (2 * T₀ ^ 2) * (4 * T₀ ^ 2 * (1 + H)) := mul_le_mul hC hHcBound3 hHcNonneg4 (by positivity)
      _ = 8 * T₀ ^ 4 * (1 + H) := by ring
  have hRatioNonneg : 0 ≤ C * Hc / kSucc := by positivity
  have hX : C * Hc / kSucc ≤ 8 * T₀ ^ 4 * (1 + H / kSucc) := by
    calc C * Hc / kSucc ≤ 8 * T₀ ^ 4 * (1 + H) / kSucc := div_le_div_of_nonneg_right hCHcLe hStepPos.le
      _ = 8 * T₀ ^ 4 * (1 / kSucc + H / kSucc) := by ring
      _ ≤ 8 * T₀ ^ 4 * (1 + H / kSucc) := by gcongr
  have hPowFourLe : T₀ ^ 4 ≤ T₀ ^ 10 := pow_le_pow_right₀ hT₀ (by norm_num)
  have hPowSixLe : T₀ ^ 6 ≤ T₀ ^ 10 := pow_le_pow_right₀ hT₀ (by norm_num)
  have hPowEightLe : T₀ ^ 8 ≤ T₀ ^ 10 := pow_le_pow_right₀ hT₀ (by norm_num)
  have hTLePow : T₀ ≤ T₀ ^ 10 := by simpa using pow_le_pow_right₀ hT₀ (show 1 ≤ 10 by norm_num)
  have hOneLeT : 1 ≤ T := hT₀.trans hT0LeT
  have hPowFiveLe : T ^ 5 ≤ T ^ 10 := pow_le_pow_right₀ hOneLeT (by norm_num)
  have hT0FourLe : T₀ ^ 4 * T ≤ T ^ 5 := by
    calc T₀ ^ 4 * T ≤ T ^ 4 * T := by gcongr
      _ = T ^ 5 := by ring
  have hT0SqLe : T₀ ^ 2 * T ≤ T ^ 5 := by
    calc T₀ ^ 2 * T ≤ T ^ 2 * T := by gcongr
      _ = T ^ 3 := by ring
      _ ≤ T ^ 5 := pow_le_pow_right₀ hOneLeT (by norm_num)
  have hPowTenNonneg : 0 ≤ T ^ 10 := by positivity
  constructor
  · have hQ : 0 ≤ 1 + H₀ + E + H / kSucc := by positivity
    have hinner : 1 + H₀ + (E + mCard * (C * Hc / kSucc + 2 * ℓ)) ≤
        (1 + H₀ + E) + T₀ * (8 * T₀ ^ 4 * (1      + H / kSucc)) + 2 * T₀ * T := by
      have : mCard * (C * Hc / kSucc + 2 * ℓ) ≤ T₀ * (8 * T₀ ^ 4 * (1 + H / kSucc) + 2 * T) :=
        mul_le_mul hCardNonneg9 (by linarith) (by positivity) hTZeroNonneg
      linarith
    have hRhsNonneg2 : 0 ≤ 1 + H₀ + (E + mCard * (C * Hc / kSucc + 2 * ℓ)) := by positivity
    calc a * (1 + H₀ + (E + mCard * (C * Hc / kSucc + 2 * ℓ)))
        ≤ T₀ * ((1 + H₀ + E) + T₀ * (8 * T₀ ^     4 * (1 + H / kSucc)) + 2 * T₀ * T) :=
          mul_le_mul ha hinner hRhsNonneg2 hTZeroNonneg
      _ = T₀ * (1 + H₀ + E) + 8 * T₀ ^ 6 * (1     + H / kSucc) + 2 * (T₀ ^ 2 * T) := by ring
      _ ≤ 9 * T₀ ^ 10 * (1 + H₀ + E + H / kSucc) + 2 * T ^ 5 := by
          have e1 : T₀ * (1 + H₀ + E) ≤ T₀ ^      10 * (1 + H₀ + E + H / kSucc) :=
            mul_le_mul hTLePow (by linarith) (by  positivity) (by positivity)
          have e2 : 8 * T₀ ^ 6 * (1 + H / kSucc) ≤ 8 * T₀ ^ 10 * (1 + H₀ + E + H / kSucc) := by
            have : 1 + H / kSucc ≤ 1 + H₀ + E + H / kSucc := by linarith
            have := mul_le_mul hPowSixLe this (by positivity) (by positivity)
            linarith
          linarith
      _ ≤ growthLow * (1 + H₀ + E + H / kSucc) + growthHigh := by
          have : 9 * T₀ ^ 10 ≤ growthLow := by linarith [pow_nonneg hTZeroNonneg 10]
          have := mul_le_mul_of_nonneg_right      this hQ
          linarith
  · have hinner : E + (C * Hc / kSucc + 2 * ℓ) ≤ E + 8 * T₀ ^ 4 * (1 + H / kSucc) + 2 * T := by linarith
    have hRhsNonneg2 : 0 ≤ E + (C * Hc / kSucc + 2 * ℓ) := by positivity
    calc κ * (E + (C * Hc / kSucc + 2 * ℓ)) ≤ 8 * T₀ ^ 4 * (E + 8 * T₀ ^ 4 * (1 + H / kSucc) + 2 * T) :=
          mul_le_mul hκ hinner hRhsNonneg2 (by positivity)
      _ = 8 * T₀ ^ 4 * E + 64 * T₀ ^ 8 * (H / kSucc) + (64 * T₀ ^ 8 + 16 * (T₀ ^ 4 * T)) := by     ring
      _ ≤ growthLow * (E + H / kSucc) + growthHigh := by
          have e1 : 8 * T₀ ^ 4 * E ≤ growthLow * E := by
            apply mul_le_mul_of_nonneg_right _ hE; linarith [pow_nonneg hTZeroNonneg 10]
          have e2 : 64 * T₀ ^ 8 * (H / kSucc) ≤ growthLow * (H / kSucc) := by
            apply mul_le_mul_of_nonneg_right _ hh'; linarith [pow_nonneg hTZeroNonneg 10]
          have hMainLe : 64 * T₀ ^ 8 + 16 * (T₀ ^ 4 * T) ≤ growthHigh := by
            have : T₀ ^ 8 ≤ T ^ 10 := hPowEightLe.trans (pow_le_pow_left₀ hTZeroNonneg hT0LeT 10)
            linarith
          linarith

private theorem auxiliary_factor_le_explicit (mCard I : ℕ) : heightConstant2 mCard I ≤ 10 ^ 6 * (1 + I * 2 ^ I) * (mCard + 1) ^ 2 := by
  unfold heightConstant2
  have h1 : (0 : ℝ) ≤ 1 + I * 2 ^ I := by positivity
  have h2 : (1 : ℝ) ≤ mCard + 1 := by linarith [(Nat.cast_nonneg mCard : (0 : ℝ) ≤ mCard)]
  have h3 : (mCard + 1 : ℝ) ≤ (mCard + 1) ^ 2 := by nlinarith
  calc (100 : ℝ) * (1 + I * 2 ^ I) * (mCard + 1) ≤ 10 ^ 6 * (1 + I * 2 ^ I) * (mCard + 1) := by gcongr; norm_num
    _ ≤ 10 ^ 6 * (1 + I * 2 ^ I) * (mCard + 1) ^ 2 := by gcongr

private theorem ht_nonneg8 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (by positivity)

private theorem model_height_nonneg2 {F : Type} [Field F] [NumberField F] (G : F[X][X]) : 0 ≤ height2 G :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ht_nonneg8 _

set_option maxHeartbeats 4000000 in
theorem assemble_local_height_estimates : MainPipelineReduction := by
  intro hpf hFactor3 hDivBound hFactorBound hSeparation5 hUltrametric hMaximal exists_step_family hgauge eval_bound_of_lift cover_bound_of_gauge low_bound_of_cover
    hbl hBaseLemma2 hpe hee hLe3 hGaugeLe hgd hLift67 hgs hGrowthMono4 hQuot3 G G' hIndexJ hrep hcov hFiberBound6 hfh hTailBound7 heAux
  classical
  have hLift : Lift G G^[99] := ⟨hIndexJ.1, fun _ => le_rfl⟩
  have hEvalBound := eval_bound_of_lift hbl hQuot3 hBaseLemma2 hgd hLift67 G G^[99] hLift hrep
  have hCoverBound3 := cover_bound_of_gauge hgauge hFactor3 hbl hpe hee hLe3 hGaugeLe hgd hgs hGrowthMono4 G G^[99] hLift hrep hcov hFiberBound6 hfh hTailBound7 heAux
  have hLowBound := low_bound_of_cover hbl hBaseLemma2 hGaugeLe G G^[99] hLift hrep hcov
  intro F K _ _ _ _ 𝓑 P₀ y g k H₀ H q M _ _ P j o a₀ a₁ hLogHeightLe hIterAux hq hqAux hM ho ha
  have hI2 : 2 ≤ Fintype.card 𝓑.Index2 := Fintype.one_lt_card_iff.2 ⟨a₀, a₁, ha⟩
  have hgen : 2 ≤ genus2 F K := by rw [(hGaugeLe F K 𝓑).2.2.2.1 hLogHeightLe.smooth]; exact hI2
  have hg2 : 2 ≤ g := hI2.trans hLogHeightLe.card_le
  have hInitialHeightNonneg : 0 ≤ H₀ := (model_height_nonneg2 P₀).trans hLogHeightLe.height_le
  have hH : 0 ≤ H := hInitialHeightNonneg.trans hIterAux
  have hLeIter : g ≤ G^[99] g := ((hbl G hIndexJ.1).2.2.2.1 0 99 g g (by norm_num) le_rfl)
  obtain ⟨n₁, Φ₁, hPhiSpec, B₁, hn₁, hΦ₁, hCurveMem, hB₁, hGood⟩ :=
    hEvalBound F K 𝓑 P₀ y g H₀ H q M P j o a₀ a₁ hLogHeightLe hIterAux hq hqAux hM ho ha
  obtain ⟨n₂, Φ₂, Λ, secondSet, Sc, exceptionalSets, h, r, N, B₂, hn₂, hΦ₂, hSecondSpec, hΛ, hLambdaMem3, hScCard, hScSpec, hQuotRule, hh,
    hr, hNPos42, hN, hB₂, hch⟩ := hCoverBound3 F K 𝓑 P₀ y g k H₀ H q M P j hLogHeightLe hIterAux hq hqAux ⟨a₀⟩ hM
  obtain ⟨candidates, S₀, B₃, hCandCard, hCandidatesMem, hSZero, hBoundG, hlo⟩ := hLowBound F K 𝓑 P₀ y g H₀ hLogHeightLe hgen
  obtain ⟨coverSet, IsIrreducibleClosed, hCoverCard3, hDerivCompat4, hCoverProp, hCoverBound⟩ := hcov F K 𝓑 P₀ y g H₀ hLogHeightLe
  have hExceptional4 : ∀ f ∈ Λ, ∃ exceptionalSet4 : Set (points2 F K), exceptionalSet4.encard ≤ G (G^[99] g) ∧ ∀ O ∉ exceptionalSet4,
      ht (residueValue O f) ≤ G (G^[99] g) * (1 + G^[99] g * (1 + H) + ht (residueValue O 𝓑.t) + ht (residueValue O y)) :=
    fun f hf => (derivative_compatible_and_value_bound hrep hLogHeightLe hLeIter (by
      have h1 : (1 : ℝ) ≤ (G^[99] g : ℝ) := by exact_mod_cast (show 1 ≤ G^[99] g by omega)
      nlinarith) (hΛ f hf).2).2
  choose! exceptSet hBAux9 hExceptSpec using hExceptional4
  set coverWithT : Finset K := insert 𝓑.t coverSet with hAuxSet
  set closureSet : Finset K := (candidates ∪ coverWithT) ∪ (candidates ∪ coverWithT).image 𝓑.D with hAuxDef7
  set Ψ : Finset K := (Finset.univ.image 𝓑.s ∪ Finset.univ.image fun a => 𝓑.D (𝓑.s a)) ∪ closureSet with hΨ
  set Φ : Fin (n₁ + n₂ + Ψ.card) → K :=
    Fin.append (Fin.append Φ₁ Φ₂) fun i => (Ψ.equivFin.symm i : K) with hΦ
  have hPhiFirst : ∀ f, Φ (Fin.castAdd Ψ.card (Fin.castAdd n₂ f)) = Φ₁ f := fun f => by simp [hΦ]
  have hPhiSecond : ∀ f, Φ (Fin.castAdd Ψ.card (Fin.natAdd n₁ f)) = Φ₂ f := fun f => by simp [hΦ]
  have hPhiNatAdd : ∀ f (hf : f ∈ Ψ), Φ (Fin.natAdd (n₁ + n₂) (Ψ.equivFin ⟨f, hf⟩)) = f := fun f hf => by simp [hΦ]
  have hPartialNe : ∀ i, ∀ u ∈ exceptionalSets i, u ∈ P.sub2 (insert (.inr i) (Set.range Sum.inl)) ∧ P.pd (.inr i) u ≠ 0 :=
    fun i u hu => ⟨IntermediateField.adjoin.mono _ _ _ (Set.biUnion_subset_biUnion_left (by simp))
      (hQuotRule i u hu).2.2, (hLambdaMem3 _ (hQuotRule i u hu).2.1).1⟩
  have hDNe : ∀ u ∈ coverWithT, 𝓑.D u ≠ 0 := fun u hu => by
    rcases Finset.mem_insert.1 hu with rfl | hu
    · rw [𝓑.hTrans4]; exact one_ne_zero
    · exact (hDerivCompat4 u hu).1
  obtain ⟨Ξ, hXiSpec, hT, hT', hsub, hdiff, hStepProp, hStepBound⟩ := exists_step_family hLift67 F K hLogHeightLe.saturated_of_lift_base 𝓑 hLogHeightLe.smooth M P j o a₀ a₁ ho
    ha exceptionalSets candidates coverWithT hPartialNe (fun u hu => (hCandidatesMem u hu).1) hDNe
  set dt : P.L := (Matrix.of fun b c => coordinateValue P (.inr (j c)) b).det with hdt
  set U : Finset P.L :=
    ((Finset.univ ×ˢ closureSet).image fun p : M × K => P.x (.inr p.1) p.2) ∪
    ((Finset.univ.filter fun p : M × M => p.1 ≠ p.2).image fun p =>
      P.x (.inr p.1) 𝓑.t - P.x (.inr p.2) 𝓑.t) ∪ {1, dt} ∪
    ((Finset.univ.filter fun i => i ∉ insert o (Set.range j)).image fun i => relativeEvalRatio P j o a₀ a₁ i) ∪
    ((Finset.univ.filter fun i => i ∉ insert o (Set.range j)).image fun i =>
      P.pd (.inr i) (relativeEvalRatio P j o a₀ a₁ i)) ∪
    ((Finset.univ.filter fun i => i ∉ insert o (Set.range j)).image fun i => normalizedFactor2 P j o a₀ a₁ i) ∪
    ((Finset.univ ×ˢ Finset.univ.filter fun i => i ∉ Set.range j).image fun p : 𝓑.Index2 × M =>
      normalizedEvaluation P j p.1 p.2) with hU
  set 𝒰 : Finset P.L := hPhiSpec ∪ secondSet ∪ U with h𝒰
  set S : Finset F := Sc ∪ IsIrreducibleClosed ∪ S₀ ∪ {(N : F)} with hS
  set B : Set (points2 F K) := B₁ ∪ B₂ ∪ B₃ ∪ ⋃ f ∈ Λ, exceptSet f with hB
  have hAuxMemU : ∀ i, ∀ f ∈ closureSet, P.x (.inr i) f ∈ U := fun i f hf => by
    rw [hU]; simp only [Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Finset.mem_image.2
      ⟨(i, f), Finset.mem_product.2 ⟨Finset.mem_univ _, hf⟩, rfl⟩))))))
  have hDiffMemU : ∀ i l, i ≠ l → P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t ∈ U := fun i l hNe => by
    rw [hU]; simp only [Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_image.2
      ⟨(i, l), Finset.mem_filter.2 ⟨Finset.mem_univ _, hNe⟩, rfl⟩))))))
  have hOneMemU : (1 : P.L) ∈ U := by
    rw [hU]; simp only [Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (by simp)))))
  have hOffRangeMemU : ∀ i ∉ insert o (Set.range j), relativeEvalRatio P j o a₀ a₁ i ∈ U ∧ P.pd (.inr i) (relativeEvalRatio P j o a₀ a₁ i) ∈ U :=
    fun i hi => by
    rw [hU]; simp only [Finset.mem_union]
    exact ⟨Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_image.2
      ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩, rfl⟩)))), Or.inl (Or.inl (Or.inr (Finset.mem_image.2
      ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩, rfl⟩)))⟩
  have hUSub6 : ∀ u ∈ U, u ∈ 𝒰 := fun u hu => by rw [h𝒰]; exact Finset.mem_union_right _ hu
  have hRightSub : ∀ u ∈ secondSet, u ∈ 𝒰 := fun u hu => by
    rw [h𝒰]; exact Finset.mem_union_left _ (Finset.mem_union_right _ hu)
  have hXiSub : ∀ i, ∀ u, u ∈ Ξ i ∨ u ∈ hXiSpec i → u ∈ 𝒰 ∧ P.pd (.inr i) u ∈ 𝒰 := by
    intro i u hu
    rcases hStepBound i u (Finset.mem_union.2 hu) with hc | ⟨f, hf, rfl⟩ | ⟨l, hl, rfl⟩ | ⟨hi, rfl⟩
    · exact ⟨hRightSub _ (hQuotRule i u hc).1, hRightSub _ (hQuotRule i u hc).2.1⟩
    · refine ⟨hUSub6 _ (hAuxMemU i f (Finset.mem_union_left _ hf)), ?_⟩
      have hpd : P.pd (.inr i) (P.x (.inr i) f) = P.x (.inr i) (𝓑.D f) := by simp [P.pdOnVars]
      rw [hpd]
      exact hUSub6 _ (hAuxMemU i _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hf)))
    · refine ⟨hUSub6 _ (hDiffMemU i l (Ne.symm hl)), ?_⟩
      have hpd : P.pd (.inr i) (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t) = 1 := by
        simp [P.pdOnVars, Ne.symm hl, 𝓑.hTrans4]
      rw [hpd]
      exact hUSub6 _ hOneMemU
    · exact ⟨hUSub6 _ (hOffRangeMemU i hi).1, hUSub6 _ (hOffRangeMemU i hi).2⟩
  have hMain := QuotientSizeBounds.auxiliary_parameter_count_bound hbl hQuot3 hLift67 hIndexJ hrep P j o a₀ a₁ hLogHeightLe hIterAux hM ho ha hg2 hInitialHeightNonneg hH hLeIter
    hn₁ hΦ₁ hCurveMem hB₁ hn₂ hΦ₂ hSecondSpec hLambdaMem3 hScCard hScSpec hNPos42 hN hB₂ hCandCard hCandidatesMem hSZero hBoundG hCoverCard3 hDerivCompat4 hCoverProp hBAux9 hT hT' hdiff closureSet Ψ hAuxDef7 hΨ
    Φ hPhiFirst hPhiSecond hPhiNatAdd (fun f => by simp [hΦ]) U 𝒰 S B hU h𝒰 hS hB
  refine ⟨n₁ + n₂ + Ψ.card, Φ, 𝒰, S, Ξ, hXiSpec, B, hMain.1, hMain.2.1, hMain.2.2.1, hMain.2.2.2.1, hT, hT',
    hXiSub, hMain.2.2.2.2, ?_⟩
  intro x z E hE hx hxAux hz hsF hsB
  have hxB : ∀ i, x i ∉ B₁ ∧ x i ∉ B₂ ∧ x i ∉ B₃ ∧ ∀ f ∈ Λ, x i ∉ exceptSet f := fun i => by
    have h1 := (hx i).1
    rw [hB] at h1
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at h1
    exact ⟨h1.1.1.1, h1.1.1.2, h1.1.2, fun f hf => h1.2 f hf⟩
  have hPhiMem : ∀ i f, Φ f ∈ (x i).1 := fun i f => (hx i).2.2 f
  have hPsiMem : ∀ i, ∀ f ∈ Ψ, f ∈ (x i).1 := fun i f hf => by rw [← hPhiNatAdd f hf]; exact hPhiMem i _
  have hmem : ∀ i, ∀ f ∈ (x i).1, P.x (.inr i) f ∈ z.A ∧ z.val (P.x (.inr i) f) = residueValue (x i) f :=
    fun i f hf => hxAux.mem (.inr i) f hf
  have hMemOfValNe : ∀ u, z.val u ≠ 0 → u ∈ z.A := fun u hu => by
    by_contra hn; exact hu (ArithmeticCore.HankelDeterminantsAndCurves.heightBound29.NumberFieldPlaces.val_eq_zero_of_not_mem z hn)
  have hValNeU : ∀ u ∈ U, z.val u ≠ 0 := fun u hu => hz u (hUSub6 u hu)
  have hAuxSubPsi : ∀ f ∈ closureSet, f ∈ Ψ := fun f hf => Finset.mem_union_right _ hf
  have hBasisMemPsi : ∀ a, 𝓑.s a ∈ Ψ := fun a =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
  have hDSMem : ∀ a, 𝓑.D (𝓑.s a) ∈ Ψ := fun a =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨a, Finset.mem_univ a, rfl⟩))
  have hAuxSetClosed : ∀ u ∈ coverWithT, u ∈ closureSet ∧ 𝓑.D u ∈ closureSet := fun u hu =>
    ⟨Finset.mem_union_left _ (Finset.mem_union_right _ hu),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_union_right _ hu))⟩
  have hCandClosed : ∀ u ∈ candidates, u ∈ closureSet ∧ 𝓑.D u ∈ closureSet := fun u hu =>
    ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hu),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_union_left _ hu))⟩
  have ev : ∀ i, ∀ f ∈ Ψ, residueValue (x i) f = z.val (P.x (.inr i) f) := fun i f hf =>
    (hmem i f (hPsiMem i f hf)).2.symm
  obtain ⟨hLiftVal, hCurveSpec, hCurveVal⟩ := hGood x z
    (fun i => ⟨(hxB i).1, (hx i).2.1, fun f => by rw [← hPhiFirst]; exact hPhiMem i _⟩) hxAux
    (fun u hu => hz u (by rw [h𝒰]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hu)))
  obtain ⟨c, m, e, hChoice, hChoiceNe⟩ := hch x z
    (fun i => ⟨(hxB i).2.1, (hx i).2.1, fun f => by rw [← hPhiSecond]; exact hPhiMem i _⟩) hxAux
    (fun u hu => hz u (hRightSub u hu))
  set valSet : Finset F := (Finset.univ ×ˢ Λ).image (fun p : M × K => residueValue (x p.1) p.2) with hValSetDef
  set Hc : ℝ := G^[99] g * (1 + H) + G (G^[99] g) * (1 + G^[99] g * (1 + H) + 2 * H) with hHcBound3
  have hIter99One : (1 : ℝ) ≤ G^[99] g := by exact_mod_cast (show 1 ≤ G^[99] g by omega)
  have hGNonneg : (0 : ℝ) ≤ G (G^[99] g) := Nat.cast_nonneg _
  have hHcNonneg4 : 0 ≤ Hc := by rw [hHcBound3]; positivity
  have hHtLe6 : ∀ s ∈ Sc ∪ valSet, ht s ≤ Hc := by
    intro s hs
    rcases Finset.mem_union.1 hs with hs | hs
    · have h1 := (hScSpec s hs).2
      have h2 : 0 ≤ (G (G^[99] g) : ℝ) * (1 + G^[99] g * (1 + H) + 2 * H) := by positivity
      rw [hHcBound3]; linarith
    · obtain ⟨⟨i, f⟩, hp, rfl⟩ := Finset.mem_image.1 hs
      have hf : f ∈ Λ := (Finset.mem_product.1 hp).2
      have h1 := hExceptSpec f hf (x i) ((hxB i).2.2.2 f hf)
      have htVal := ((hx i).2.1.2.2 𝓑.t (Or.inl rfl)).2
      have hyVal := ((hx i).2.1.2.2 y (Or.inr (Or.inl rfl))).2
      have h3 : (G (G^[99] g) : ℝ) * (1 + G^[99] g * (1 + H) + ht (residueValue (x i) 𝓑.t) + ht (residueValue (x i) y)) ≤
          G (G^[99] g) * (1 + G^[99] g * (1 + H) + 2 * H) := by
        apply mul_le_mul_of_nonneg_left _ hGNonneg; linarith
      have h4 : 0 ≤ (G^[99] g : ℝ) * (1 + H) := by positivity
      rw [hHcBound3]; linarith
  have hcov' : ∀ i (w : FinitePlace F), (∀ s ∈ S, w s = 1) → ∃ u ∈ coverWithT, w (z.val (P.x (.inr i) u)) = 1 ∧
      ∀ a b, w (z.val (coordinateValue P (.inr i) a)) ≤ w (z.val (P.x (.inr i) (𝓑.D u))) ∧
        w (z.val (coordinateValue P (.inr i) a) * z.val (P.x (.inr i) (𝓑.D (𝓑.s b))) -
          z.val (P.x (.inr i) (𝓑.D (𝓑.s a))) * z.val (coordinateValue P (.inr i) b)) ≤
            w (z.val (P.x (.inr i) (𝓑.D u))) ^ 3 := by
    intro i w hw
    have hCoverValNe : ∀ u ∈ coverSet, residueValue (x i) u ≠ 0 := fun u hu => by
      have hu1 := (hAuxSetClosed u (Finset.mem_insert_of_mem hu)).1
      rw [ev i u (hAuxSubPsi u hu1)]; exact hValNeU _ (hAuxMemU i u hu1)
    have hNonarch : IsNonarchimedean (w.1 : AbsoluteValue F ℝ) := fun a b => FinitePlace.add_le w a b
    obtain ⟨u, hu, hu1, hab⟩ := ((hCoverBound (x i) H (hx i).2.1 hCoverValNe) w.1).2 hNonarch
      (fun c hc => (hw c (by rw [hS]; simp [hc])).le)
    have hu' := hAuxSetClosed u (Finset.mem_insert_of_mem hu)
    refine ⟨u, Finset.mem_insert_of_mem hu, ?_, fun a b => ⟨?_, ?_⟩⟩
    · rw [← ev i u (hAuxSubPsi u hu'.1)]; exact hu1
    · have h1 := (hab a b).1
      rw [ev i _ (hBasisMemPsi a), ev i _ (hAuxSubPsi _ hu'.2)] at h1
      exact h1
    · have h1 := (hab a b).2
      have m1 := (hmem i _ (hPsiMem i _ (hBasisMemPsi a))).1
      have hDsbMem := (hmem i _ (hPsiMem i _ (hDSMem b))).1
      have hsbMem := (hmem i _ (hPsiMem i _ (hBasisMemPsi b))).1
      have hDsaMem := (hmem i _ (hPsiMem i _ (hDSMem a))).1
      have hWronskMem : 𝓑.s a * 𝓑.D (𝓑.s b) - 𝓑.s b * 𝓑.D (𝓑.s a) ∈ (x i).1 :=
        sub_mem (mul_mem (hPsiMem i _ (hBasisMemPsi a)) (hPsiMem i _ (hDSMem b)))
          (mul_mem (hPsiMem i _ (hBasisMemPsi b)) (hPsiMem i _ (hDSMem a)))
      have hW : residueValue (x i) (𝓑.s a * 𝓑.D (𝓑.s b) - 𝓑.s b * 𝓑.D (𝓑.s a)) =
          z.val (coordinateValue P (.inr i) a) * z.val (P.x (.inr i) (𝓑.D (𝓑.s b))) -
            z.val (P.x (.inr i) (𝓑.D (𝓑.s a))) * z.val (coordinateValue P (.inr i) b) := by
        rw [← (hmem i _ hWronskMem).2, map_sub, map_mul, map_mul,
          ArithmeticCore.HankelDeterminantsAndCurves.heightBound29.NumberFieldPlaces.val_sub17 z (z.A.mul_mem m1 hDsbMem) (z.A.mul_mem hsbMem hDsaMem),
          ArithmeticCore.HankelDeterminantsAndCurves.heightBound29.NumberFieldPlaces.mem_and_val_mul z m1 hDsbMem,
          ArithmeticCore.HankelDeterminantsAndCurves.heightBound29.NumberFieldPlaces.mem_and_val_mul z hsbMem hDsaMem]
        unfold coordinateValue; ring
      rw [hW, ev i _ (hAuxSubPsi _ hu'.2)] at h1
      exact h1
  have hAMem10 : ∀ i a, coordinateValue P (.inr i) a ∈ z.A ∧ P.x (.inr i) (𝓑.D (𝓑.s a)) ∈ z.A := fun i a =>
    ⟨(hmem i _ (hPsiMem i _ (hBasisMemPsi a))).1, (hmem i _ (hPsiMem i _ (hDSMem a))).1⟩
  have hDtMemU : dt ∈ U := by
    rw [hU]; simp only [Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (by simp)))))
  have hDtMem : dt ∈ z.A := hMemOfValNe _ (hValNeU _ hDtMemU)
  have hDtInvMem : dt⁻¹ ∈ z.A := hxAux.inv _ hDtMem (hValNeU _ hDtMemU)
  have hadj : ∀ a b, (Matrix.of fun b c => coordinateValue P (.inr (j c)) b).adjugate a b ∈ z.A := by
    intro a b
    let A' : Matrix 𝓑.Index2 𝓑.Index2 z.A := fun b c => ⟨coordinateValue P (.inr (j c)) b, (hAMem10 (j c) b).1⟩
    have hA' : z.A.subtype.mapMatrix A' = Matrix.of fun b c => coordinateValue P (.inr (j c)) b := by ext; rfl
    rw [← hA', ← RingHom.map_adjugate]
    exact (A'.adjugate a b).2
  have hdc : ∀ a b, inverseEvaluationEntry P j a b ∈ z.A := fun a b => by
    unfold inverseEvaluationEntry
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    exact z.A.mul_mem hDtInvMem (hadj a b)
  have hRangeMemU : ∀ a, ∀ i ∉ Set.range j, normalizedEvaluation P j a i ∈ U := fun a i hi => by
    rw [hU]; simp only [Finset.mem_union]
    exact Or.inr (Finset.mem_image.2 ⟨(a, i), Finset.mem_product.2 ⟨Finset.mem_univ _,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩, rfl⟩)
  have hUS : ∀ i ∉ insert o (Set.range j), normalizedFactor2 P j o a₀ a₁ i ∈ U := fun i hi => by
    rw [hU]; simp only [Finset.mem_union]
    exact Or.inl (Or.inr (Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩, rfl⟩))
  have hS0 : ∀ s ∈ S, s ≠ 0 := by
    intro s hs; rw [hS] at hs
    simp only [Finset.mem_union, Finset.mem_singleton] at hs
    rcases hs with ((hs | hs) | hs) | rfl
    · exact (hScSpec s hs).1
    · exact (hCoverProp s hs).1
    · exact (hSZero s hs).1
    · exact Nat.cast_ne_zero.2 (by omega)
  obtain ⟨hValSetSpec, hValSetBound⟩ := residue_ratio_height_bound hpf hFactor3 hDivBound hFactorBound hSeparation5 hUltrametric hMaximal P j o a₀ a₁ k ho z S Sc valSet
    Ξ hXiSpec exceptionalSets coverWithT candidates c h m e r N E Hc hxAux.const
    (fun i u hu => Finset.mem_inter.1 (hsub i (Finset.mem_union_left _ hu)))
    (fun i f hf => Finset.mem_inter.1 (hsub i (Finset.mem_union_right _
      (Finset.mem_map_of_mem _ (Finset.mem_union_right _ hf)))))
    (fun i f hf => (Finset.mem_inter.1 (hsub i (Finset.mem_union_right _
      (Finset.mem_map_of_mem _ (Finset.mem_union_left _ hf))))).1)
    hdiff hStepProp
    (fun i u hu => ⟨hz _ (hXiSub i u (Finset.mem_union.1 hu)).1, hz _ (hXiSub i u (Finset.mem_union.1 hu)).2⟩)
    hAMem10 hdc (fun a i hi => hValNeU _ (hRangeMemU a i hi)) (fun i => hz _ (hRightSub _ (hh i)))
    (fun i hi => hValNeU _ (hUS i hi)) hChoice hr hNPos42 hxAux.inv (by rw [hS]; simp)
    ⟨𝓑.t, Finset.mem_insert_self _ _⟩ (fun s hs => by rw [hS]; simp [hs]) hHtLe6 hHcNonneg4 hcov'
    (fun w μ hw hμ => ⟨fun ν hν hS' hNuMem hNuBound => (hChoiceNe w μ hw hμ).1 ν hν hS'
      (fun i f hf => hNuMem _ (Finset.mem_image.2 ⟨(i, f), Finset.mem_product.2 ⟨Finset.mem_univ _, hf⟩, rfl⟩)) hNuBound,
      (hChoiceNe w μ hw hμ).2⟩) hE hsF hsB
  obtain ⟨hIterGe, hIterMono2, hIterSize, -, hIterBound, h2g, hUpperLarge, hLowerLarge⟩ := iterate_growth_bounds hbl hIndexJ g k
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hNPos42
  have hLogNonneg75 : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hℓ : Real.log N ≤ G^[110] (g + k) := by
    have h1 : Real.log N ≤ Real.log ((2 : ℝ) ^ G^[99] (g + k)) :=
      Real.log_le_log (by linarith) (by exact_mod_cast hN)
    rw [Real.log_pow] at h1
    have h2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    have h3 : (G^[99] (g + k) : ℝ) ≤ G^[110] (g + k) := by exact_mod_cast hIterGe 99 (by norm_num) _ le_rfl
    have h4 : (0 : ℝ) ≤ G^[99] (g + k) := Nat.cast_nonneg _
    have h5 : (G^[99] (g + k) : ℝ) * Real.log 2 ≤ G^[99] (g + k) := mul_le_of_le_one_right h4 h2.le
    linarith
  have hGLeIter3 : g ≤ G^[110] g := by simpa using hIterMono2 0 (by norm_num) g le_rfl
  have hOneLeIter : (1 : ℝ) ≤ G^[110] g := by exact_mod_cast (show 1 ≤ G^[110] g by omega)
  have hgLeIter : (g : ℝ) ≤ G^[110] g := by exact_mod_cast hGLeIter3
  have hIterLeSq : (G^[110] g : ℝ) ≤ (G^[110] g : ℝ) ^ 2 := by nlinarith
  have hIterSq : (G^[110] g : ℝ) * G^[110] g = (G^[110] g : ℝ) ^ 2 := by ring
  have hIterMonoLe : (G^[99] g : ℝ) ≤ G^[110] g := by exact_mod_cast hIterMono2 99 (by norm_num) g le_rfl
  have hNestedLe : (G (G^[99] g) : ℝ) ≤ G^[110] g := by
    have : G (G^[99] g) = G^[100] g := (Function.iterate_succ_apply' G 99 g).symm
    rw [this]; exact_mod_cast hIterMono2 100 (by norm_num) g le_rfl
  have hMg : (Fintype.card M : ℝ) ≤ g := by exact_mod_cast hM
  have hCardLe : (Fintype.card 𝓑.Index2 : ℝ) ≤ g := by exact_mod_cast hLogHeightLe.card_le
  have hC : ((Sc.card : ℝ) + valSet.card) ≤ 2 * (G^[110] g : ℝ) ^ 2 := by
    have h1 : valSet.card ≤ Fintype.card M * Λ.card := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, Finset.card_univ]
    have hValSetCard : (valSet.card : ℝ) ≤ Fintype.card M * Λ.card := by exact_mod_cast h1
    have h2 : (Λ.card : ℝ) ≤ G^[99] g := by exact_mod_cast hSecondSpec
    have h3 : (Sc.card : ℝ) ≤ G^[99] g := by exact_mod_cast hScCard
    have h4 : (Fintype.card M : ℝ) * Λ.card ≤ G^[110] g * G^[110] g :=
      mul_le_mul (hMg.trans hgLeIter) (h2.trans hIterMonoLe) (Nat.cast_nonneg _) (by linarith)
    linarith
  have hHcBound : Hc ≤ 4 * (G^[110] g : ℝ) ^ 2 * (1 + H) := by
    rw [hHcBound3]
    have h1 : (G^[99] g : ℝ) * (1 + H) ≤ G^[110] g * (1 + H) := mul_le_mul_of_nonneg_right hIterMonoLe (by linarith)
    have h2 : (G (G^[99] g) : ℝ) * (1 + G^[99] g * (1 + H) + 2 * H) ≤
        G^[110] g * (1 + G^[110] g * (1 + H) + 2 * H) :=
      mul_le_mul hNestedLe (by linarith) (by positivity) (by linarith)
    have e1 : (G^[110] g : ℝ) * (1 + H) ≤ (G^[110] g : ℝ) ^ 2 * (1 + H) :=
      mul_le_mul_of_nonneg_right hIterLeSq (by linarith)
    have e2 : (G^[110] g : ℝ) * (1 + G^[110] g * (1 + H) + 2 * H) =
        (G^[110] g : ℝ) ^ 2 * (1 + H) + G^[110] g * (1 + 2 * H) := by ring
    have hMainLe : (G^[110] g : ℝ) * (1 + 2 * H) ≤ 2 * ((G^[110] g : ℝ) ^ 2 * (1 + H)) := by
      have : (G^[110] g : ℝ) * (1 + 2 * H) ≤ 2 * ((G^[110] g : ℝ) * (1 + H)) := by nlinarith
      linarith
    linarith
  have hκ : heightConstant2 (Fintype.card M) (Fintype.card 𝓑.Index2) ≤ 8 * (G^[110] g : ℝ) ^ 4 := by
    refine (auxiliary_factor_le_explicit _ _).trans ?_
    have hExpLeIter : (10 : ℝ) ^ 6 * 2 ^ g ≤ G^[110] g := by exact_mod_cast h2g
    have hI2 : (2 : ℝ) ^ Fintype.card 𝓑.Index2 ≤ 2 ^ g := pow_le_pow_right₀ (by norm_num) hLogHeightLe.card_le
    have hA : (10 : ℝ) ^ 6 * (1 + Fintype.card 𝓑.Index2 * 2 ^ Fintype.card 𝓑.Index2) ≤ 2 * (G^[110] g) ^ 2 := by
      have h1 : (1 : ℝ) ≤ 2 ^ g := one_le_pow₀ (by norm_num)
      have h3 : (Fintype.card 𝓑.Index2 : ℝ) * 2 ^ Fintype.card 𝓑.Index2 ≤ g * 2 ^ g :=
        mul_le_mul hCardLe hI2 (by positivity) (Nat.cast_nonneg _)
      have h4 : (10 : ℝ) ^ 6 * (g * 2 ^ g) ≤ G^[110] g * G^[110] g := by
        have : (10 : ℝ) ^ 6 * (g * 2 ^ g) = g * (10 ^ 6 * 2 ^ g) := by ring
        rw [this]; exact mul_le_mul hgLeIter hExpLeIter (by positivity) (by linarith)
      have h5 : (10 : ℝ) ^ 6 ≤ 10 ^ 6 * 2 ^ g := le_mul_of_one_le_right (by norm_num) h1
      have hCardExpLe : (10 : ℝ) ^ 6 * (Fintype.card 𝓑.Index2 * 2 ^ Fintype.card 𝓑.Index2) ≤ 10 ^ 6 * (g * 2 ^ g) :=
        mul_le_mul_of_nonneg_left h3 (by norm_num)
      have h7 : (10 : ℝ) ^ 6 * (1 + Fintype.card 𝓑.Index2 * 2 ^ Fintype.card 𝓑.Index2) =
        10 ^ 6 + 10 ^ 6 * (Fintype.card 𝓑.Index2 * 2 ^ Fintype.card 𝓑.Index2) := by ring
      linarith
    have hB : ((Fintype.card M : ℝ) + 1) ^ 2 ≤ 4 * (G^[110] g) ^ 2 := by
      have h1 : (Fintype.card M : ℝ) + 1 ≤ 2 * G^[110] g := by linarith
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      have h3 : (2 * (G^[110] g : ℝ)) ^ 2 = 4 * (G^[110] g) ^ 2 := by ring
      linarith
    calc (10 : ℝ) ^ 6 * (1 + Fintype.card 𝓑.Index2 * 2 ^ Fintype.card 𝓑.Index2) * (Fintype.card M + 1) ^ 2
        ≤ (2 * (G^[110] g) ^ 2) * (4 * (G^[110] g) ^ 2) := mul_le_mul hA hB (by positivity) (by positivity)
      _ = 8 * (G^[110] g : ℝ) ^ 4 := by ring
  have hOneLeSucc : (1 : ℝ) ≤ k + 1 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hTenPowLe2 : 1000 * (G^[110] g : ℝ) ^ 10 ≤ G' g := by exact_mod_cast hLowerLarge
  have hTenPowLeShift : 1000 * (G^[110] (g + k) : ℝ) ^ 10 ≤ G' (g + k) := by exact_mod_cast hUpperLarge
  have hIterLeShiftReal : (G^[110] g : ℝ) ≤ G^[110] (g + k) := by exact_mod_cast hIterSize
  have hKappaBound := fun κ (hκ' : κ ≤ 8 * (G^[110] g : ℝ) ^ 4) => absorb_auxiliary_height_terms (T₀ := G^[110] g)
    (T := G^[110] (g + k)) (a := G^[99] g) (mCard := Fintype.card M) (C := Sc.card + valSet.card) (Hc := Hc)
    (ℓ := Real.log N) (κ := κ) (H₀ := H₀) (H := H) (E := E) (growthLow := G' g) (growthHigh := G' (g + k)) (kSucc := k + 1)
    hOneLeIter hIterLeShiftReal hIterMonoLe (Nat.cast_nonneg _) (hMg.trans hgLeIter)
    (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hC hHcNonneg4 hHcBound hLogNonneg75
    (by exact_mod_cast hℓ) hκ' hInitialHeightNonneg hH hE hOneLeSucc hTenPowLe2 hTenPowLeShift
  refine ⟨fun i => ?_, hLiftVal, hCurveSpec, fun i hi => ⟨(hCurveVal i hi).1, (hCurveVal i hi).2.1, fun a => ?_,
    fun i' hi' => ⟨(hCurveVal i hi).2.2 i' hi', ?_⟩⟩⟩
  · have hLowApp := hlo P.L (P.pd (.inr i)) (P.x (.inr i)) z (x i)
      (S.map ⟨algebraMap F P.L, (algebraMap F P.L).injective⟩) _ (hxB i).2.2.1 (hmem i) hxAux.const
      (fun f => ArithmeticCore.HankelDeterminantsAndCurves.heightBound29.EvaluationDerivatives.pd_coordinate_self P i f) hxAux.inv
      (fun u hu => ⟨hPsiMem i u (hAuxSubPsi u (hCandClosed u hu).1), hPsiMem i _ (hAuxSubPsi _ (hCandClosed u hu).2), by
        rw [ev i u (hAuxSubPsi u (hCandClosed u hu).1)]; exact hValNeU _ (hAuxMemU i u (hCandClosed u hu).1)⟩)
      (fun s hs => Finset.mem_map_of_mem _ (by rw [hS]; exact Finset.mem_union_left _ (Finset.mem_union_right _ hs)))
      (add_nonneg hE (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (div_nonneg (mul_nonneg
        (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hHcNonneg4) (by linarith)) (by linarith)))) (hValSetSpec i)
    have hy0 := ht_nonneg8 (residueValue (x i) y)
    have := (hKappaBound _ hκ).1
    linarith
  · have h1 := (hValSetBound i hi i hi).1 a
    have := (hKappaBound _ hκ).2
    linarith
  · have h1 := (hValSetBound i hi i' hi').2
    have := (hKappaBound _ hκ).2
    linarith

end ArithmeticResults.Curves2
