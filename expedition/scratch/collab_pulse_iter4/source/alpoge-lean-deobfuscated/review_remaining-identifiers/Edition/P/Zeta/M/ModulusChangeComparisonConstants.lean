/- Reading edition
Combines a numeric square-root estimate, entropy bounds for block vectors, and comparison
lemmas between two modulus families to produce constants certifying controlled
approximation after changing moduli.
-/

module

public import P.Zeta.F.FilterModuliAndGradedFamilies
public import P.Zeta.P.ProjectedPartitionSumApproximation
public import P.Zeta.W.WindowFilterRefinement
public import P.Zeta.C.CommonSupportRefinement
public import P.ZeroEstimates.I.IndependentDigitFamiliesAndEntropy

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter.WindowIndicatorFamilies

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

theorem inv_cube_add_sqrt_le {T h : ℝ} (hT : 1 ≤ T) (hh : Real.sqrt h ≤ T) :
    (T ^ 3)⁻¹ + Real.sqrt (2 * (T ^ 3)⁻¹ + 2 * (T ^ 3)⁻¹ * Real.sqrt h) ≤ 3 / T := by
  have hTPos4 : 0 < T := by linarith
  set t : ℝ := (T ^ 3)⁻¹ with ht
  have htNonneg : 0 ≤ t := by positivity
  have htT : t * T = (T ^ 2)⁻¹ := by
    rw [ht, show T ^ 3 = T ^ 2 * T by ring, mul_inv, mul_assoc, inv_mul_cancel₀ hTPos4.ne', mul_one]
  have h1 : t * Real.sqrt h ≤ t * T := mul_le_mul_of_nonneg_left hh htNonneg
  have h2 : t * 1 ≤ t * T := mul_le_mul_of_nonneg_left hT htNonneg
  have h4 : (2 / T) ^ 2 = 4 * (t * T) := by rw [htT]; ring
  have hsq : 2 * t + 2 * t * Real.sqrt h ≤ (2 / T) ^ 2 := by rw [h4]; nlinarith
  have hs : Real.sqrt (2 * t + 2 * t * Real.sqrt h) ≤ 2 / T :=
    calc Real.sqrt (2 * t + 2 * t * Real.sqrt h) ≤ Real.sqrt ((2 / T) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = 2 / T := Real.sqrt_sq (by positivity)
  have htLe : t ≤ 1 / T := by
    rw [ht, one_div]
    have h3 : T ≤ T ^ 3 :=
      calc T = T * 1 := (mul_one T).symm
        _ ≤ T * T ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hT) hTPos4.le
        _ = T ^ 3 := by ring
    exact inv_anti₀ hTPos4 h3
  calc t + Real.sqrt (2 * t + 2 * t * Real.sqrt h) ≤ 1 / T + 2 / T := add_le_add htLe hs
    _ = 3 / T := by ring

theorem six_div_T_le_low_digit_sum_four (sc : InfiniteDepthScaling) (hT : (100 : ℝ) ≤ sc.T) : 6 / sc.T ≤ PrimePowerApproximation.lowDigitSum sc 4 := by
  have hTPos4 : 0 < sc.T := by linarith
  have hOneLeT5 : 1 ≤ sc.T := by linarith
  show 6 / sc.T ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 4))
  rw [show ((1 / 3 : ℝ) ^ 4) = 1 / 81 by norm_num]
  have hSqrt100 : (100 : ℝ) ^ (1 / 2 : ℝ) = 10 := by
    rw [← Real.sqrt_eq_rpow, show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hTenLeSqrt : (10 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) := by
    rw [← hSqrt100]
    exact Real.rpow_le_rpow (by norm_num) hT (by norm_num)
  have h80 : sc.T ^ (1 / 2 : ℝ) ≤ sc.T ^ (80 / 81 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
  have hsplit : sc.T ^ (80 / 81 : ℝ) = sc.T * sc.T ^ (-(1 / 81 : ℝ)) := by
    rw [show (80 / 81 : ℝ) = 1 + -(1 / 81) by norm_num, Real.rpow_add hTPos4, Real.rpow_one]
  rw [div_le_iff₀ hTPos4, mul_comm, ← hsplit]
  linarith

theorem entropy_block_vector_le {κ m : ℕ} (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)] {T : ℝ}
    (hQ : ∀ i, Real.log (Q i) ≤ T) {B : SampleDomain → ResidueBox (κ := κ) Q} (hB : Loc B) :
    H B ≤ (κ * (m + 1) : ℝ) * T := by
  classical
  refine (ZeroEstimates.entropy_le_log_card hB).trans ?_
  rw [Fintype.card_pi]
  simp only [ZMod.card]
  rw [Nat.cast_prod, Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α.2)))]
  calc ∑ α : CoordIndex2 κ m, Real.log (Q α.2) ≤ ∑ _α : CoordIndex2 κ m, T := Finset.sum_le_sum fun α _ => hQ α.2
    _ = (κ * (m + 1) : ℝ) * T := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast
      ring

theorem level_family_decomp {w : ZeroEstimates.Setup2} {κ m N : ℕ} [NeZero N] (𝓔 : Finset (CoordIndex2 κ m → ℤ)) {Q : Fin (m + 1) → ℕ}
    [∀ i, NeZero (Q i)] (J : ∀ α : CoordIndex2 κ m, StructuralData w (ZMod (Q α.2))) (B : SampleDomain → ResidueBox (κ := κ) Q)
    (X : SampleDomain → weightedSimplex 𝓔 N) (h : Uniform2 (pair2 B X)) :
    (pushForward (N := N) 𝓔 J).Y X =
      stabilizerProj X ((StructuralData.stack J).Y (fun o => shiftModVector 1 (B o) (X o)) ⊞₂ partitionValue w.A.toEquivariantModel B) := by
  refine (StructuralData.proj_Y_eq (TransferCertificate.reweight (1 : ℝ≥0) Prod.fst (TransferCertificate.comap2 (fun p : ResidueBox (κ := κ) Q × weightedSimplex 𝓔 N =>
    shiftModVector 1 p.1 p.2) shiftModVector_balanced (StructuralData.stack J))) B X h).trans ?_
  show stabilizerProj X ((TransferCertificate.comap2 (fun p : ResidueBox (κ := κ) Q × weightedSimplex 𝓔 N => shiftModVector 1 p.1 p.2) shiftModVector_balanced
    (StructuralData.stack J)).Y (pair2 B X) ⊞₂ (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel (fun o => (pair2 B X o).1)) = _
  rw [one_smul]
  rfl

theorem moduli_change_compare {w : ZeroEstimates.Setup2} {κ m N : ℕ} [NeZero N] {𝓔 : Finset (CoordIndex2 κ m → ℤ)}
    {Q Q₂ : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)] [∀ i, NeZero (Q₂ i)]
    (P : StructuralData w (ResidueBox (κ := κ) Q)) (P₂ : StructuralData w (ResidueBox (κ := κ) Q₂)) {B : SampleDomain → ResidueBox (κ := κ) Q} {X : SampleDomain → weightedSimplex 𝓔 N}
    {V : SampleDomain → ResidueBox (κ := κ) Q₂} (hBX : Uniform2 (pair2 B X)) (hNondegV : Uniform2 V) (hV : Indep V (pair2 B X)) {t : ℝ}
    (hd : ∀ D : SampleDomain → ResidueBox (κ := κ) Q₂, Uniform2 (fun o => (B o, X o, D o)) →
      dist (P.Y (fun o => shiftModVector 1 (B o) (X o)) ⊞₂ partitionValue w.A.toEquivariantModel D)
        (P₂.Y (fun o => shiftModVector 1 (fun α => D o α + (((B o α).val : ℕ) : ZMod (Q₂ α.2))) (X o)) ⊞₂
          partitionValue w.A.toEquivariantModel D) ≤ t)
    (hip : pairing2 (P.Y (fun o => shiftModVector 1 (B o) (X o))) (partitionValue w.A.toEquivariantModel B) ≤ t) :
    dist (stabilizerProj X (P.Y (fun o => shiftModVector 1 (B o) (X o)) ⊞₂ partitionValue w.A.toEquivariantModel B))
      (stabilizerProj X (P₂.Y (fun o => shiftModVector 1 (V o) (X o)) ⊞₂ partitionValue w.A.toEquivariantModel V)) ≤
      t + Real.sqrt (2 * t + 2 * t * Real.sqrt (H B)) := by
  classical
  have hX : Uniform2 X := Locality.nondegenerate_snd_of_pair hBX
  have hVXIndep : Indep V X := hV.mono (Locality.factors_through_self V) (Locality.snd_factors_through_pair B X)
  have hVXNondeg : Uniform2 (pair2 V X) := nondegenerate_pair_iff.2 ⟨hNondegV, hX, hVXIndep⟩
  obtain ⟨ι, hι⟩ : ∃ ι : ResidueBox (κ := κ) Q → ResidueBox (κ := κ) Q₂,
      ι = fun (b : ResidueBox (κ := κ) Q) (α : CoordIndex2 κ m) => (((b α).val : ℕ) : ZMod (Q₂ α.2)) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : SampleDomain → ResidueBox (κ := κ) Q₂, D = fun o => V o - ι (B o) := ⟨_, rfl⟩
  have hVEq : (fun o => D o + ι (B o)) = V := by
    funext o
    rw [hD]
    exact sub_add_cancel _ _
  have hU : Uniform2 fun o => (B o, X o, D o) := by
    let e : ResidueBox (κ := κ) Q₂ × (ResidueBox (κ := κ) Q × weightedSimplex 𝓔 N) ≃ ResidueBox (κ := κ) Q × weightedSimplex 𝓔 N × ResidueBox (κ := κ) Q₂ :=
      { toFun := fun p => (p.2.1, p.2.2, p.1 - ι p.2.1)
        invFun := fun p => (p.2.2 + ι p.1, (p.1, p.2.1))
        left_inv := fun p => by simp
        right_inv := fun p => by simp }
    have h := Uniform2.comp (nondegenerate_pair_iff.2 ⟨hNondegV, hBX, hV⟩) (PrimeCoordinates.uniform_fibers_equiv e)
    rw [hD]
    exact h
  have hres : (fun o => shiftModVector (𝓔 := 𝓔) (N := N) 1
      (fun α : CoordIndex2 κ m => D o α + (((B o α).val : ℕ) : ZMod (Q₂ α.2))) (X o)) = fun o => shiftModVector 1 (V o) (X o) := by
    funext o
    congr 1
    funext α
    rw [hD, hι]
    simp
  have hd' := hd D hU
  rw [hres] at hd'
  have hs := SelectedCoordinatePairs.dist_projected_partition_sum_le w.A hU ι
    (a := (TransferCertificate.comap2 (fun p : ResidueBox (κ := κ) Q × weightedSimplex 𝓔 N => shiftModVector 1 p.1 p.2) shiftModVector_balanced P).Y (pair2 B X))
    (a₂ := (TransferCertificate.comap2 (fun p : ResidueBox (κ := κ) Q₂ × weightedSimplex 𝓔 N => shiftModVector 1 p.1 p.2) shiftModVector_balanced P₂).Y (pair2 V X))
    ((TransferCertificate.comap2 _ shiftModVector_balanced P).mean _ hBX) ((TransferCertificate.comap2 _ shiftModVector_balanced P).fix _ hBX)
    ((TransferCertificate.comap2 _ shiftModVector_balanced P₂).mean _ hVXNondeg)
    (by rw [hVEq]; exact (TransferCertificate.comap2 _ shiftModVector_balanced P₂).fix _ hVXNondeg) hd' hip
  rw [hVEq] at hs
  exact hs.2.1

theorem exists_constants_modulus_change (hH : BandApproximantExists) : ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
    ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleBounds7 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl logTwoSteps : ℕ),
      FilterParameterBounds C c sc g ε Θ r κ m N ϖ i₀ kl logTwoSteps →
    ∀ 𝓔 : Finset (CoordIndex2 κ m → ℤ), Function.Injective (gridLiftInt 𝓔 N) →
    ∀ radius9 : ℝ, (∀ x α, |(gridLiftInt 𝓔 N x α : ℝ)| ≤ radius9) → Real.log radius9 ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, radius9 * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : CoordIndex2 κ m, w.VanishingWeights sc (Q α.2) (windowIndicatorSum g i₀ kl logTwoSteps α),
    ∀ (Q' : Fin (m + 1) → ℕ) [∀ i, NeZero (Q' i)], (∀ i, radius9 * sc.T ^ c ≤ Q' i) →
      (∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J' : ∀ α : CoordIndex2 κ m, w.VanishingWeights sc (Q' α.2) (windowIndicatorSum g i₀ kl logTwoSteps α),
      TransferCertificate.ControlledApprox (pushForward (N := N) 𝓔 fun α => (J α).toRationalApproximantFamily.toStructuralData)
        (pushForward (N := N) 𝓔 fun α => (J' α).toRationalApproximantFamily.toStructuralData) (PrimePowerApproximation.lowDigitSum sc 4) := by
  classical
  obtain ⟨C₁, c₁, hC1Spec⟩ := CommonSupportRefinement.exists_window_filter_refinement hH 3
  obtain ⟨C₂, c₂, hC2Spec⟩ := CommonSupportRefinement.exists_common_support hH 3
  refine ⟨max C₁ C₂, max (max c₁ c₂) 3, ?_⟩
  intro C c hC hc w sc g hScaleBound ε Θ r κ m N _ ϖ i₀ kl logTwoSteps hS 𝓔 hinj radius9 hAbsBound hLogBound Q _ hQ hLogQ J Q' _ hQ' hLogQLe J' X
    hX
  have hC₁ : C₁ ≤ C := le_trans (le_max_left _ _) hC
  have hC₂ : C₂ ≤ C := le_trans (le_max_right _ _) hC
  have hc₁ : c₁ ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have hc₂ : c₂ ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have hc3 : 3 ≤ c := le_trans (le_max_right _ _) hc
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hHalfLeT : sc.T ^ (1 / 1000 : ℝ) / 2 ≤ sc.T := by
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      simpa using Real.rpow_le_rpow_of_exponent_le hOneLeT5 (show (1 / 1000 : ℝ) ≤ 1 by norm_num)
    have h0 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg (by linarith) _
    linarith
  have hΘ : (100 : ℝ) ≤ Θ := hS.theta_ge_hundred
  have hThetaCubeLeT : Θ ^ 3 ≤ sc.T := (pow_le_pow_right₀ (by linarith) hc3).trans hS.baseLe2
  have hKappaLeT : (κ : ℝ) * (m + 1) ≤ sc.T := by
    have hm : (m : ℝ) ≤ Θ := (Nat.cast_le.2 hS.mLeR).trans hS.r_le
    have hk : (κ : ℝ) ≤ Θ := hS.kappaLe
    have h1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) :=
      mul_le_mul hk (by linarith) (by positivity) (by linarith)
    nlinarith
  have hQ0Claim : ∀ {Q₀ : Fin (m + 1) → ℕ} [∀ i, NeZero (Q₀ i)],
      (∀ i, Real.log (Q₀ i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) → ∀ B₀ : SampleDomain → ResidueBox (κ := κ) Q₀, Loc B₀ →
      Real.sqrt (H B₀) ≤ sc.T := by
    intro Q₀ _ hQ0Le B₀ hB₀
    have h := entropy_block_vector_le Q₀ (fun i => (hQ0Le i).trans hHalfLeT) hB₀
    have h2 : H B₀ ≤ sc.T ^ 2 := h.trans (by nlinarith)
    calc Real.sqrt (H B₀) ≤ Real.sqrt (sc.T ^ 2) := Real.sqrt_le_sqrt h2
      _ = sc.T := Real.sqrt_sq (by linarith)
  obtain ⟨Q₂, hQ₂, K, hK⟩ := hC2Spec C c hC₂ hc₂ w sc g hScaleBound ε Θ r κ m N ϖ i₀ kl logTwoSteps hS 𝓔 hinj radius9 hAbsBound hLogBound
    (fun i => max (Q i) (Q' i)) (fun i => by
      show Real.log ((max (Q i) (Q' i) : ℕ) : ℝ) ≤ _
      rcases le_total (Q i) (Q' i) with h | h
      · rw [max_eq_right h]; exact hLogQLe i
      · rw [max_eq_left h]; exact hLogQ i)
  obtain ⟨B, hBNondeg, hBX⟩ := exists_nondegenerate_indep (ResidueBox (κ := κ) Q) hX.1
  have hBXNondeg : Uniform2 (pair2 B X) := nondegenerate_pair_iff.2 ⟨hBNondeg, hX, hBX⟩
  obtain ⟨B', hBPrimeNondeg, hBPrimeIndep⟩ := exists_nondegenerate_indep (ResidueBox (κ := κ) Q') hBXNondeg.1
  have hBPrimeBXNondeg : Uniform2 (pair2 B' (pair2 B X)) := nondegenerate_pair_iff.2 ⟨hBPrimeNondeg, hBXNondeg, hBPrimeIndep⟩
  obtain ⟨V, hNondegV, hVIndep⟩ := exists_nondegenerate_indep (ResidueBox (κ := κ) Q₂) hBPrimeBXNondeg.1
  have hB'X : Indep B' X := hBPrimeIndep.mono (Locality.factors_through_self B') (Locality.snd_factors_through_pair B X)
  have hBPrimeXNondeg : Uniform2 (pair2 B' X) := nondegenerate_pair_iff.2 ⟨hBPrimeNondeg, hX, hB'X⟩
  have hVIndepBX : Indep V (pair2 B X) :=
    hVIndep.mono (Locality.factors_through_self V) (Locality.snd_factors_through_pair B' (pair2 B X))
  have hVIndepBPrimeX : Indep V (pair2 B' X) := hVIndep.mono (Locality.factors_through_self V) (fun ω ω' h => by
    simp only [pair2, Prod.mk.injEq] at h ⊢
    exact ⟨h.1, h.2.2⟩)
  have hs₁ := moduli_change_compare (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData) (StructuralData.stack K) hBXNondeg hNondegV hVIndepBX
    (hK Q hQ (fun i => le_max_left _ _) J B X)
    (hC1Spec C c hC₁ hc₁ w sc g hScaleBound ε Θ r κ m N ϖ i₀ kl logTwoSteps hS 𝓔 hinj radius9 hAbsBound hLogBound Q hQ hLogQ J B X hBXNondeg)
  have hs₂ := moduli_change_compare (StructuralData.stack fun α => (J' α).toRationalApproximantFamily.toStructuralData) (StructuralData.stack K) hBPrimeXNondeg hNondegV hVIndepBPrimeX
    (hK Q' hQ' (fun i => le_max_right _ _) J' B' X)
    (hC1Spec C c hC₁ hc₁ w sc g hScaleBound ε Θ r κ m N ϖ i₀ kl logTwoSteps hS 𝓔 hinj radius9 hAbsBound hLogBound Q' hQ' hLogQLe J' B' X hBPrimeXNondeg)
  rw [level_family_decomp 𝓔 _ B X hBXNondeg, level_family_decomp 𝓔 _ B' X hBPrimeXNondeg]
  refine (dist_triangle_right _ _ (stabilizerProj X ((StructuralData.stack K).Y (fun o => shiftModVector 1 (V o) (X o)) ⊞₂
    partitionValue w.A.toEquivariantModel V))).trans ?_
  calc _ ≤ 3 / sc.T + 3 / sc.T :=
        add_le_add (hs₁.trans (inv_cube_add_sqrt_le hOneLeT5 (hQ0Claim hLogQ B hBNondeg.1))) (hs₂.trans (inv_cube_add_sqrt_le hOneLeT5 (hQ0Claim hLogQLe B' hBPrimeNondeg.1)))
    _ = 6 / sc.T := by ring
    _ ≤ PrimePowerApproximation.lowDigitSum sc 4 := six_div_T_le_low_digit_sum_four sc sc.hundred_le_T

end ZetaTheory.Filter.WindowIndicatorFamilies
