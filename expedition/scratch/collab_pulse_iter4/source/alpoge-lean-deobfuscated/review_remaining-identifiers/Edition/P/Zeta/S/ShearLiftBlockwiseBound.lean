/- Reading edition
Bounds the squared norm of a sheared saturated lift by blockwise squared norms of paired
and rest components plus small inverse-power and 1/σ′ error terms.
-/

module
public import P.Zeta.S.ShearBlockDecomposition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.ShearBlockAnalysis

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.IsAdmissibleZeta ZetaTheory.IsAdmissibleZeta.TransferPartitionGramBound

variable {w : ZeroEstimates.Setup2}

theorem shear_lift_norm_sq_le_blocks (hS : BandApproximantExists) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl Rest σ : Type} [Fintype Pl] [Fintype Rest] [Fintype σ] [DecidableEq σ] (e : PairDecomposition Pl Rest σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      LevelInductionData c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (J : ∀ α, w.VanishingWeights sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ) (hν : Function.Injective ν), 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ v, (|ν v| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' →
      ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ R : ℕ, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ s : ℤ, TransferCertificate.admissiblePoint ν (s, 1) → (|s| : ℝ) ≤ H →
    ∀ X : SampleDomain → Box Q, Uniform2 X →
      norm2 ((TransferCertificate.averagedStructuralData hν (s, 1) σ' R fun v => shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν v)).Y X) ≤
        √(∑ π, norm2 ((TransferCertificate.averagedStructuralData hν (s, 1) σ' R fun v =>
              shearedFamily singlePairEquiv (fun i => (J (pairCoord3 e π i)).toRationalApproximantFamily.toStructuralData) (ν v)).Y
              (fun o i => X o (pairCoord3 e π i))) ^ 2 +
          ∑ i, norm2 ((J (e (Sum.inr i))).Y (fun o => X o (e (Sum.inr i)))) ^ 2) +
          (sc.T ^ c₁)⁻¹ + 60 * Fintype.card σ / σ' := by
  refine ⟨c₁ + 4, ?_⟩
  intro c hc w sc g hSize hG Pl Rest σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hst hhi hLoLe J k ν hν hk hkLeT
    hNuAbsLe2 σ' hσ1 hSigmaLeLo hHiLe4 hΛ R hR1 hSqrtLe12 s hs hSLe5 X hX
  classical
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTLeG : sc.T ≤ sc.G := sc.threshold_le_half
  have he0 : 0 < sc.e := sc.tPowInvPos
  have hEntropyLeInvPow : sc.e ≤ (sc.T ^ c)⁻¹ := hSize.1.1
  have hOneLeSigmaReal : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have hSigmaRealPos : (0 : ℝ) < σ' := by linarith
  have hSigmaPos : (0 : ℝ≥0) < σ' := by exact_mod_cast hSigmaRealPos
  have hkPos : 0 < k := by omega
  have hCardLe : Fintype.card (Pl ⊕ Rest) ≤ Fintype.card σ := by
    rw [← Fintype.card_congr e, Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  have hTRootLeT : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T := by
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hCardLeT3 : (Fintype.card σ : ℝ) ≤ sc.T := hC.card_le.trans hTRootLeT
  set M := max 1 (Fintype.card (Pl ⊕ Rest)) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMLeG : (M : ℝ) ≤ sc.G := by
    have : (M : ℝ) ≤ max 1 (Fintype.card σ : ℝ) := by
      rw [hM, Nat.cast_max, Nat.cast_one]
      exact max_le_max le_rfl (by exact_mod_cast hCardLe)
    exact this.trans (max_le (by linarith) (by linarith))
  set R' := R / M with hR'
  have hCardMulQuotLeR : Fintype.card (Pl ⊕ Rest) * R' ≤ R :=
    (Nat.mul_le_mul_right _ (le_max_right _ _)).trans (by rw [mul_comm]; exact Nat.div_mul_le_self R M)
  have hQuotLeR : R' ≤ R := Nat.div_le_self R M
  have hTwoGLe : 2 * sc.G ≤ (R' : ℝ) / σ' := by
    rw [le_div_iff₀ hSigmaRealPos]
    have hHundredLeG : 100 ≤ sc.G := by linarith
    have hlt : (R : ℝ) < R' * M + M := by exact_mod_cast Nat.lt_div_mul_add (by omega : 0 < M)
    have h1 : (R' : ℝ) * M ≤ R' * sc.G := mul_le_mul_of_nonneg_left hMLeG (by positivity)
    have h2 : (σ' * sc.G ^ 4 - 1) * sc.G < (R' : ℝ) * sc.G := by nlinarith
    have h3 : (σ' : ℝ) * sc.G ^ 4 - 1 < R' := lt_of_mul_lt_mul_right h2 (by linarith)
    have hHundredGLeSq : 100 * sc.G ≤ sc.G ^ 2 := by nlinarith
    have hTwoGAddOneLeFourth : 2 * sc.G + 1 ≤ sc.G ^ 4 := by
      have : sc.G ^ 2 ≤ sc.G ^ 4 := by
        rw [show sc.G ^ 4 = sc.G ^ 2 * sc.G ^ 2 by ring]
        nlinarith
      linarith
    have h4 : (σ' : ℝ) * (2 * sc.G + 1) ≤ σ' * sc.G ^ 4 := mul_le_mul_of_nonneg_left hTwoGAddOneLeFourth hSigmaRealPos.le
    nlinarith
  set gradedFamilies : ∀ α, StructuralData w (ZMod (Q α)) := fun α => (J α).toRationalApproximantFamily.toStructuralData with hJSpec3
  set X' : SampleDomain → ∀ x, blockCoordType e Q x := fun o => splitPowerCoordinates e Q (X o) with hXPrimeDef2
  have hX' : Uniform2 X' := nondegenerate_splitCoords e hX
  have hUx : ∀ x, Uniform2 (fun o => X' o x) := fun x => (nondegenerate_family_iff.mp hX').1 x
  set z : Fin k → ∀ x, StructuralData w (blockCoordType e Q x) := fun v => blockFamily e gradedFamilies (ν v) with hz
  set o : ℝ := 2 * sc.e with ho
  have hShifted : ∀ v x, TransferCertificate.HasUniformBoundedApproximation (z v x) ((R' : ℝ) / σ') o := by
    intro v x
    rcases x with π | j
    · exact shearFamily_filtered (fun i => J (pairCoord3 e π i)) (ν v) hTwoGLe
    · exact vanishing_weights_bound_of_ge (J (e (.inr j))) (by linarith [hTwoGLe, hTLeG, hT])
  have hA : (TransferCertificate.averagedStructuralData hν (s, 1) σ' R fun v => shearedFamily e gradedFamilies (ν v)).Y X =
      (TransferCertificate.averagedStructuralData hν (s, 1) σ' R fun v => StructuralData.stack (z v)).Y X' := saturatedLift_shear_Y_eq_stack e gradedFamilies hν (s, 1) σ' R X hX
  have hB := TransferCertificate.averaged_stack_close hν hs hkPos hSigmaPos hCardMulQuotLeR z hShifted X' hX'
  let F' : ∀ x, StructuralData w (blockCoordType e Q x) := fun x => match x with
    | .inl π => TransferCertificate.averagedStructuralData hν (s, 1) σ' R fun v => z v (.inl π)
    | .inr j => gradedFamilies (e (.inr j))
  have hDistLift : ∀ x, dist ((TransferCertificate.averagedStructuralData hν (s, 1) σ' R' fun v => z v x).Y (fun o => X' o x))
      ((F' x).Y (fun o => X' o x)) ≤ 4 * o + 22 / σ' := by
    intro x
    have h4 : 4 / (σ' : ℝ) ≤ 22 / σ' := div_le_div_of_nonneg_right (by norm_num) hSigmaRealPos.le
    have hoNonneg : 0 ≤ o := by positivity
    rcases x with π | j
    · have := TransferCertificate.averaged_close_of_radius_le hν hs hkPos hSigmaPos hQuotLeR (fun v => z v (.inl π))
        (fun v => hShifted v (.inl π)) _ (hUx (.inl π))
      exact this.trans (by linarith)
    · have := TransferCertificate.averaged_const_close hν hs hkPos hSigmaPos (y := gradedFamilies (e (.inr j))) (hShifted ⟨0, hkPos⟩ (.inr j)) _
        (hUx (.inr j))
      exact this.trans (by linarith)
  have hBC : dist ((StructuralData.stack fun x => TransferCertificate.averagedStructuralData hν (s, 1) σ' R' fun v => z v x).Y X') ((StructuralData.stack F').Y X') ≤
      Fintype.card (Pl ⊕ Rest) * (4 * o + 22 / σ') := by
    refine (dist_finset_box_sum_le_sum_dist _ _ _).trans ?_
    calc ∑ x ∈ Finset.univ, dist ((TransferCertificate.averagedStructuralData hν (s, 1) σ' R' fun v => z v x).Y (fun o => X' o x))
          ((F' x).Y (fun o => X' o x)) ≤ ∑ _x ∈ (Finset.univ : Finset (Pl ⊕ Rest)), (4 * o + 22 / σ') :=
          Finset.sum_le_sum fun x _ => hDistLift x
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hStackNormSq : norm2 ((StructuralData.stack F').Y X') ^ 2 = ∑ x, norm2 ((F' x).Y (fun o => X' o x)) ^ 2 := by
    rw [show (StructuralData.stack F').Y X' = listBoxSum3 (Finset.univ : Finset (Pl ⊕ Rest)).toList
      (fun x => (F' x).Y (fun o => X' o x)) from rfl,
      normFromZero_sq_placeLogSum_indep hX' _ (fun x => (F' x).mean _ (hUx x)) (fun x => (F' x).fix _ (hUx x)) _
        (Finset.nodup_toList _), Finset.sum_map_toList]
  have hsum : ∑ x, norm2 ((F' x).Y (fun o => X' o x)) ^ 2 =
      ∑ π, norm2 ((TransferCertificate.averagedStructuralData hν (s, 1) σ' R fun v =>
              shearedFamily singlePairEquiv (fun i => (J (pairCoord3 e π i)).toRationalApproximantFamily.toStructuralData) (ν v)).Y
              (fun o i => X o (pairCoord3 e π i))) ^ 2 +
          ∑ i, norm2 ((J (e (Sum.inr i))).Y (fun o => X o (e (Sum.inr i)))) ^ 2 :=
    Fintype.sum_sum_type _
  have hStackNormEq : norm2 ((StructuralData.stack F').Y X') = √(∑ π, norm2 ((TransferCertificate.averagedStructuralData hν (s, 1) σ' R fun v =>
                 shearedFamily singlePairEquiv (fun i => (J (pairCoord3 e π i)).toRationalApproximantFamily.toStructuralData) (ν v)).Y
                 (fun o i => X o (pairCoord3 e π i))) ^ 2 +
          ∑ i, norm2 ((J (e (Sum.inr i))).Y (fun o => X o (e (Sum.inr i)))) ^ 2) := by
    rw [← hsum, ← hStackNormSq]
    exact (Real.sqrt_sq dist_nonneg).symm
  have hAB := hB
  have hLiftNormLe : norm2 ((TransferCertificate.averagedStructuralData hν (s, 1) σ' R fun v => shearedFamily e gradedFamilies (ν v)).Y X) ≤
      norm2 ((StructuralData.stack F').Y X') + dist ((TransferCertificate.averagedStructuralData hν (s, 1) σ' R fun v => StructuralData.stack (z v)).Y X')
        ((StructuralData.stack fun x => TransferCertificate.averagedStructuralData hν (s, 1) σ' R' fun v => z v x).Y X') +
      dist ((StructuralData.stack fun x => TransferCertificate.averagedStructuralData hν (s, 1) σ' R' fun v => z v x).Y X') ((StructuralData.stack F').Y X') := by
    rw [hA]
    show dist _ 0 ≤ dist _ 0 + _ + _
    linarith [dist_triangle ((TransferCertificate.averagedStructuralData hν (s, 1) σ' R fun v => StructuralData.stack (z v)).Y X')
      ((StructuralData.stack fun x => TransferCertificate.averagedStructuralData hν (s, 1) σ' R' fun v => z v x).Y X') 0,
      dist_triangle ((StructuralData.stack fun x => TransferCertificate.averagedStructuralData hν (s, 1) σ' R' fun v => z v x).Y X') ((StructuralData.stack F').Y X') 0]
  have hTPos : 0 < sc.T := by linarith
  have hfin : 12 * sc.T * (sc.T ^ c)⁻¹ ≤ (sc.T ^ c₁)⁻¹ := twelve_mul_inv_pow_le sc.T hT hc
  have hIndexCardRealLe : (Fintype.card (Pl ⊕ Rest) : ℝ) ≤ Fintype.card σ := by exact_mod_cast hCardLe
  have hCardNonneg2 : (0 : ℝ) ≤ Fintype.card (Pl ⊕ Rest) := by positivity
  have hWeightedCardSumLe : ((2 * o + 22 / σ') * Fintype.card (Pl ⊕ Rest)) + Fintype.card (Pl ⊕ Rest) * (4 * o + 22 / σ') ≤
      (sc.T ^ c₁)⁻¹ + 60 * Fintype.card σ / σ' := by
    have e1 : (Fintype.card (Pl ⊕ Rest) : ℝ) * sc.e ≤ sc.T * (sc.T ^ c)⁻¹ :=
      mul_le_mul (hIndexCardRealLe.trans hCardLeT3) hEntropyLeInvPow he0.le hTPos.le
    have e2 : 44 * (Fintype.card (Pl ⊕ Rest) : ℝ) / σ' ≤ 60 * Fintype.card σ / σ' :=
      div_le_div_of_nonneg_right (by linarith) hSigmaRealPos.le
    have hWeightedCardSumEq : ((2 * o + 22 / σ') * Fintype.card (Pl ⊕ Rest)) + Fintype.card (Pl ⊕ Rest) * (4 * o + 22 / σ') =
        12 * (Fintype.card (Pl ⊕ Rest) * sc.e) + 44 * Fintype.card (Pl ⊕ Rest) / σ' := by
      rw [ho]
      field_simp
      ring
    rw [hWeightedCardSumEq]
    linarith
  calc norm2 ((TransferCertificate.averagedStructuralData hν (s, 1) σ' R fun v => shearedFamily e gradedFamilies (ν v)).Y X)
      ≤ norm2 ((StructuralData.stack F').Y X') + ((2 * o + 22 / σ') * Fintype.card (Pl ⊕ Rest)) +
          Fintype.card (Pl ⊕ Rest) * (4 * o + 22 / σ') := by linarith [hLiftNormLe, hAB, hBC]
    _ ≤ _ := by rw [hStackNormEq]; linarith [hWeightedCardSumLe]

end ZetaTheory.ShearBlockAnalysis
