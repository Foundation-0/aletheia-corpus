/- Reading edition
Assuming a band approximant hypothesis, proves the existence of constants giving an
estimate for window-indicator families indexed by an injective integer grid lift with
bounded coordinates.
-/

module

public import P.Zeta.F.FilterModuliAndGradedFamilies
public import P.Zeta.S.StackedFamilyShiftAndGramBounds
public import P.Zeta.W.WindowIndicatorProductCompatibility
public import P.Zeta.P.ProductCompatibilityRescaling
public import P.Zeta.C.CoarsenedScalePushforward
public import P.Zeta.S.ShiftedCellGramSmallness
public import P.Zeta.P.ProjectedPartitionSumApproximation
public import P.Zeta.A.AffineRelatedCellsPartitionDistance
public import P.ZeroEstimates.W.WeightPairingNormEstimates
public import P.ZeroEstimates.I.IndependentBoxSumIdentities
public import P.ZeroEstimates.S.SupportedDegreeZeroSplitting
public import P.PrimeCoordinates.S.ScaleBudgetsAndStabilizerApproximation
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.PrimeCoordinates.B.BoxSumAndControlledApproxCalculus
public import P.ZeroEstimates.S.ScaleAndBinaryEntropyBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section



namespace ZetaTheory.Filter

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells

theorem exists_grid_lift_window_estimate (hH : BandApproximantExists) : ∃ C c : ℕ, ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleBounds7 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl logTwoSteps : ℕ),
      FilterParameterBounds C c sc g ε Θ r κ m N ϖ i₀ kl logTwoSteps →
    ∀ 𝓔 : Finset (CoordIndex2 κ m → ℤ), Function.Injective (gridLiftInt 𝓔 N) →
    ∀ radius9 : ℝ, (∀ x α, |(gridLiftInt 𝓔 N x α : ℝ)| ≤ radius9) → Real.log radius9 ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, radius9 * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : CoordIndex2 κ m, w.VanishingWeights sc (Q α.2) (windowIndicatorSum g i₀ kl logTwoSteps α),
    ∀ (B' : SampleDomain → ResidueBox (κ := κ) Q) (X : SampleDomain → weightedSimplex 𝓔 N), Uniform2 (pair2 B' X) →
      dist ((pushForward (N := N) 𝓔 fun α => (J α).toRationalApproximantFamily.toStructuralData).Y X ⊞₂ partitionValue w.A.toEquivariantModel B')
        ((StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData).Y (fun o => shiftModVector 1 (B' o) (X o)) ⊞₂ partitionValue w.A.toEquivariantModel B') ≤
        PrimePowerApproximation.lowDigitSum sc 5 := by
  classical
  obtain ⟨cZeros, hZeros⟩ := ZetaTheory.ProductCompatibleRescaling.CoarsenedPushforwardFamily.exists_pushforward_combination_family hH 100
  obtain ⟨cF, hCF⟩ := ZetaTheory.SelectedCoordinatePairs.gram_shifted_cell_partition_small hH 100
  refine ⟨10, cZeros + cF + 100, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl logTwoSteps hS 𝓔 hinj radius9 hYSpec hYAux Q _ hQ hQBound J B' X hU
  have hε := hS.ε_pos
  obtain ⟨q₀, hQ0Prime, hQ0Lower, hQ0Upper⟩ : ∃ q₀ : ℕ, q₀.Prime ∧ 4 / ε ≤ q₀ ∧ (q₀ : ℝ) ≤ 10 / ε := by
    have hn : ⌈4 / ε⌉₊ ≠ 0 := by
      have : 0 < 4 / ε := by positivity
      exact (Nat.ceil_pos.2 this).ne'
    obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul _ hn
    refine ⟨p, hp, ?_, ?_⟩
    · have h1 : 4 / ε ≤ (⌈4 / ε⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈4 / ε⌉₊ : ℝ) < p := by exact_mod_cast hlt
      linarith
    · have h1 : (⌈4 / ε⌉₊ : ℝ) < 4 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : (p : ℝ) ≤ 2 * ⌈4 / ε⌉₊ := by exact_mod_cast hle
      have h3 : 2 ≤ 2 / ε := by
        rw [le_div_iff₀ hε]; nlinarith [hS.epsBound]
      have h4 : (10 : ℝ) / ε = 2 * (4 / ε) + 2 / ε := by ring
      linarith
  have hShiftedFamily : ∀ α : CoordIndex2 κ m, ZetaTheory.ProductCompatibleRescaling.ProductCompatibility cZeros sc g q₀ (i₀ - kl) (kl + logTwoSteps) m (windowIndicatorSum g i₀ kl logTwoSteps α) N :=
    fun α => ZetaTheory.MultiLevelApprox.productCompatibility_windowIndicator hE hS (by norm_num) (by omega) hQ0Prime hQ0Lower hQ0Upper α
  have hZetaAux : ∀ α : CoordIndex2 κ m, ZetaTheory.ProductCompatibleRescaling.ProductCompatibility cF sc g q₀ (i₀ - kl) (kl + logTwoSteps) m (windowIndicatorSum g i₀ kl logTwoSteps α) N :=
    fun α => ZetaTheory.MultiLevelApprox.productCompatibility_windowIndicator hE hS (by norm_num) (by omega) hQ0Prime hQ0Lower hQ0Upper α
  have hTBig : (10 : ℝ) ^ 12 ≤ sc.T :=
    le_trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 12 ≤ 5000)) hE.prime_power_scale_of_bounds.1
  have hTGeOne : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hTBig
  have hTPos : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos hTGeOne
  have hTPowMono : sc.T ^ 100 ≤ sc.T ^ (cZeros + cF + 100) := pow_le_pow_right₀ hTGeOne (by omega)
  have hTwoPowLe : 2 * sc.T ^ 10 ≤ sc.T ^ 100 := by
    have h1 : sc.T ^ 100 = sc.T ^ 90 * sc.T ^ 10 := by rw [← pow_add]
    have h2 : (2 : ℝ) ≤ sc.T ^ 90 := le_trans (by norm_num) (le_trans hTBig (le_self_pow₀ hTGeOne (by norm_num)))
    rw [h1]; nlinarith [pow_pos hTPos 10]
  have hN2 : (2 : ℝ) ≤ N := by
    have h1 : (1 : ℝ) ≤ ((10 : ℕ) : ℝ) / ε := by
      rw [le_div_iff₀ hε]
      push_cast
      linarith [hS.epsBound]
    have h2 : (1 : ℝ) ≤ (((10 : ℕ) : ℝ) / ε) ^ r := one_le_pow₀ h1
    have h3 : sc.T ≤ sc.T ^ (cZeros + cF + 100) := le_self_pow₀ hTGeOne (by omega)
    have h4 := hS.alphaSizeBound
    have h5 : (2 : ℝ) ≤ sc.T := le_trans (by norm_num) hTBig
    have h6 : sc.T ^ (cZeros + cF + 100) ≤ (((10 : ℕ) : ℝ) / ε) ^ r * sc.T ^ (cZeros + cF + 100) :=
      le_mul_of_one_le_left (by positivity) h2
    linarith
  have hNHalfLe : (N : ℝ) / 2 ≤ radius9 := by
    obtain ⟨basePoint⟩ : Nonempty SampleDomain := inferInstance
    have hκ' : 0 < κ := by
      rw [hS.hKeyEq]
      exact Nat.ceil_pos.2 (by positivity)
    let α₁ : CoordIndex2 κ m := (⟨0, hκ'⟩, 0)
    let e := (X basePoint).1
    have hN1 : 1 ≤ N := by
      have : (1 : ℝ) ≤ N := by linarith
      exact_mod_cast this
    have hValEq : (((N - 1 : ℕ) : ZMod N)).val = N - 1 := ZMod.val_natCast_of_lt (by omega)
    have h1 := hYSpec (e, fun _ => 0) α₁
    have h2 := hYSpec (e, fun _ => ((N - 1 : ℕ) : ZMod N)) α₁
    simp only [gridLiftInt, ZMod.val_zero, hValEq] at h1 h2
    push_cast [Nat.cast_sub hN1] at h1 h2
    set z : ℤ := (e : CoordIndex2 κ m → ℤ) α₁
    rcases le_or_gt 0 z with hz | hz
    · have hz' : (0 : ℝ) ≤ z := by exact_mod_cast hz
      have h3 := le_abs_self ((N : ℝ) * z + ((N : ℝ) - 1))
      have h4 : (0 : ℝ) ≤ N * z := by positivity
      linarith
    · have hz' : (z : ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
      rw [add_zero] at h1
      have h3 := neg_le_abs ((N : ℝ) * z)
      have h4 : (N : ℝ) * z ≤ -N := by nlinarith
      linarith
  have hQLower : ∀ i, (N : ℝ) * sc.T ^ 10 ≤ Q i := by
    intro i
    refine le_trans ?_ (hQ i)
    have hNNonneg : (0 : ℝ) ≤ N := by linarith
    calc (N : ℝ) * sc.T ^ 10 = (N / 2) * (2 * sc.T ^ 10) := by ring
      _ ≤ radius9 * sc.T ^ (cZeros + cF + 100) := by
        apply mul_le_mul hNHalfLe (hTwoPowLe.trans hTPowMono) (by positivity) (by linarith)
  have hLogQLe : ∀ i, Real.log (Q i) ≤ sc.T / 2 := by
    intro i
    refine (hQBound i).trans ?_
    have : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hTGeOne (by norm_num)
        _ = sc.T := Real.rpow_one _
    linarith
  have hκ : 0 < κ := by
    rw [hS.hKeyEq]
    exact Nat.ceil_pos.2 (by positivity)
  let α₀ : CoordIndex2 κ m := (⟨0, hκ⟩, 0)
  choose hG he hJ' Q₂ hQTwoNeZero hQ₂ hLogQTwoLe2 hJExists using fun α : CoordIndex2 κ m =>
    hZeros w sc g q₀ (i₀ - kl) (kl + logTwoSteps) m (windowIndicatorSum g i₀ kl logTwoSteps α) N (hShiftedFamily α) (Q α.2) (hQLower α.2) (hLogQLe α.2) (J α)
  have : ∀ α, NeZero (Q₂ α) := hQTwoNeZero
  let sc' := ZetaTheory.ProductCompatibleRescaling.CoarsenedPushforwardFamily.quadrupleScale sc 100 (hG α₀) (he α₀)
  let J' : ∀ α : CoordIndex2 κ m, w.VanishingWeights sc' (Q α.2) (windowIndicatorSum g i₀ kl logTwoSteps α) := fun α => (hJ' α).choose
  have hYUnchanged : ∀ α, (J' α).Y = (J α).Y := fun α => (hJ' α).choose_spec
  let J₂ : ∀ α : CoordIndex2 κ m, w.VanishingWeights sc' (Q₂ α) (windowIndicatorSum g i₀ kl logTwoSteps α) := fun α => (hJExists α).some
  obtain ⟨I, hI⟩ : Loc (pair2 B' X) := hU.1
  obtain ⟨D, JD, hdisj, hDMeas, hDisjointFamilyAux⟩ := exists_disjoint_uniform_copy (∀ α : CoordIndex2 κ m, ZMod (Q₂ α)) I
  have hIndepD : Indep (pair2 B' X) D :=
    indep_of_disjoint_supports hI (Locality.dependsOn_of_copySupport_is hDisjointFamilyAux) hdisj
  have hB' : Uniform2 B' := ((nondegenerate_pair_iff).1 hU).1
  have hX : Uniform2 X := ((nondegenerate_pair_iff).1 hU).2.1
  have hB'X : Indep B' X := ((nondegenerate_pair_iff).1 hU).2.2
  have hNondegTriple : Uniform2 (pair2 (pair2 B' X) D) := (nondegenerate_pair_iff).2 ⟨hU, hDMeas, hIndepD⟩
  have hNondegAssoc : Uniform2 fun ω => (B' ω, X ω, D ω) :=
    TransferCertificate.nondegenerate_comp_balanced (is_balanced_map_of_bijective (Equiv.prodAssoc _ _ _).bijective) _ hNondegTriple
  let ι : ResidueBox (κ := κ) Q → ∀ α : CoordIndex2 κ m, ZMod (Q₂ α) := fun b α => (((b α).val : ℤ) : ZMod (Q₂ α))
  let B'' : SampleDomain → ∀ α : CoordIndex2 κ m, ZMod (Q₂ α) := fun ω => D ω + ι (B' ω)
  let F : ∀ α : CoordIndex2 κ m, StructuralData w (ZMod (Q α.2)) := fun α => (J α).toRationalApproximantFamily.toStructuralData
  let F₂ : ∀ α : CoordIndex2 κ m, StructuralData w (ZMod (Q₂ α)) := fun α => (J₂ α).toRationalApproximantFamily.toStructuralData
  let V : SampleDomain → ResidueBox (κ := κ) Q := fun o => shiftModVector 1 (B' o) (X o)
  let V₂ : SampleDomain → ∀ α : CoordIndex2 κ m, ZMod (Q₂ α) := fun ω α => D ω α + ((((B' ω α).val : ℤ) + gridLiftInt 𝓔 N (X ω) α : ℤ) : ZMod (Q₂ α))
  have hNondegV : Uniform2 V := TransferCertificate.nondegenerate_comp_balanced shiftModVector_balanced (pair2 B' X) hU
  have hNondegVTwo : Uniform2 V₂ := by
    have h1 : Uniform2 (pair2 D (pair2 B' X)) := (nondegenerate_pair_iff).2 ⟨hDMeas, hU, hIndepD.symm⟩
    have h2 := Uniform2.pair_add_function_of_snd h1 (fun p : ResidueBox (κ := κ) Q × weightedSimplex 𝓔 N => fun α : CoordIndex2 κ m =>
      ((((p.1 α).val : ℤ) + gridLiftInt 𝓔 N p.2 α : ℤ) : ZMod (Q₂ α)))
    exact ((nondegenerate_pair_iff).1 h2).1
  set a := (StructuralData.stack F).Y V with hAEq6
  set a₂ := (StructuralData.stack F₂).Y V₂ with hATwoDef
  have ha : a.mean2 = 0 := (StructuralData.stack F).mean V hNondegV
  have hFixedA : Invariant2 (pair2 B' X) a := Invariant2.mono ((StructuralData.stack F).fix V hNondegV) (fun ω ω' h => by
    simp only [Prod.mk.injEq] at h
    simp only [V, h.1, h.2])
  have ha₂ : a₂.mean2 = 0 := (StructuralData.stack F₂).mean V₂ hNondegVTwo
  have hFixedATwo : Invariant2 (pair2 (fun ω => D ω + ι (B' ω)) X) a₂ := Invariant2.mono ((StructuralData.stack F₂).fix V₂ hNondegVTwo) (fun ω ω' h => by
    simp only [Prod.mk.injEq] at h
    funext α
    have h1 := congrFun h.1 α
    simp only [V₂, ι, Pi.add_apply] at h1 ⊢
    push_cast at h1 ⊢
    rw [← add_assoc, ← add_assoc, h1, h.2])
  have hcard : ∀ α, (Q₂ α : ℝ) ≤ Real.exp sc'.T := by
    intro α
    have hpos : (0 : ℝ) < Q₂ α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q₂ α))
    rw [← Real.exp_log hpos]
    apply Real.exp_le_exp.2
    show Real.log (Q₂ α) ≤ 4 * sc.T
    linarith [hLogQTwoLe2 α]
  have hRatioLe : ∀ α : CoordIndex2 κ m, radius9 / (Q α.2 : ℝ) ≤ 1 / 8 := by
    intro α
    have hpos : (0 : ℝ) < Q α.2 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α.2))
    rw [div_le_iff₀ hpos]
    have hEightLe : (8 : ℝ) ≤ sc.T ^ (cZeros + cF + 100) := le_trans (le_trans (by norm_num) hTBig) (le_self_pow₀ hTGeOne (by omega))
    have := hQ α.2
    nlinarith
  have hEstimate := ZetaTheory.MultiLevelApprox.stacked_shift_dist_le_entropy_sum w J' J₂ (fun α => hQ₂ α) hcard hNondegAssoc (fun x α => gridLiftInt 𝓔 N x α)
    (fun x α => hYSpec x α) hRatioLe
  have hA : (StructuralData.stack fun α => (J' α).toRationalApproximantFamily.toStructuralData).Y
      (fun ω α => B' ω α + ((gridLiftInt 𝓔 N (X ω) α : ℤ) : ZMod (Q α.2))) = a := by
    show StructuralData.lowerProfile _ _ = StructuralData.lowerProfile _ _
    unfold StructuralData.lowerProfile
    congr 1
    funext α
    show (J' α).Y _ = (J α).Y _
    rw [hYUnchanged α]
    congr 1
    funext ω
    simp [V, shiftModVector]
  rw [hA] at hEstimate
  have hNondegImp : ∀ α (B₀ : SampleDomain → ZMod (Q α.2)) (X₀ : SampleDomain → ZMod N), Uniform2 (pair2 B₀ X₀) →
      pairing2 ((F α).Y (shift2 B₀ (lift2 X₀))) (partitionValue w.A.toEquivariantModel B₀) ≤ (sc.T ^ 100)⁻¹ := by
    intro α B₀ X₀ hu
    obtain ⟨hR, hGAux, hp, hFourth, hlLeL, hExp, hmn, hst, hLeOne, hon, hsupp, hqAux, -⟩ := hZetaAux α
    exact hCF w sc g hR hGAux q₀ hp hFourth (i₀ - kl) (kl + logTwoSteps) hlLeL hExp (windowIndicatorSum g i₀ kl logTwoSteps α) m hmn hst hLeOne hon
      hsupp N hqAux (Q α.2) (hQLower α.2) (hLogQLe α.2) (J α) B₀ X₀ hu
  have hEstimateF := ZetaTheory.MultiLevelApprox.gram_stacked_shifted_le_card_mul w F (N := N) (B := B') (E := fun ω => (X ω).1)
    (Ξ := fun ω => (X ω).2) hU (fun e α => (N : ℤ) * e.1 α) hNondegImp
  have hV : (fun ω α => B' ω α + (((N : ℤ) * ((X ω).1 : CoordIndex2 κ m → ℤ) α + (((X ω).2 α).val : ℤ) : ℤ) :
      ZMod (Q α.2))) = V := by
    funext ω α
    simp [V, shiftModVector, gridLiftInt]
  rw [hV] at hEstimateF
  have hConeEst := ZetaTheory.SelectedCoordinatePairs.dist_projected_partition_sum_le w.A hNondegAssoc ι ha hFixedA ha₂ hFixedATwo hEstimate hEstimateF
  have hYEq : (pushForward (N := N) 𝓔 fun α => (J α).toRationalApproximantFamily.toStructuralData).Y X = stabilizerProj X (a ⊞₂ partitionValue w.A.toEquivariantModel B') := by
    unfold pushForward
    rw [ZetaTheory.StructuralData.proj_Y_eq _ B' X hU]
    simp only [TransferCertificate.reweight, TransferCertificate.comap2, StructuralData.comap2, one_smul]
    rfl
  rw [hYEq, dist_comm]
  refine hConeEst.2.2.trans ?_
  have hΘ := hS.theta_ge_hundred
  have hCardLe : (Fintype.card (CoordIndex2 κ m) : ℝ) ≤ sc.T := by
    have hcard : (Fintype.card (CoordIndex2 κ m) : ℝ) = κ * (m + 1) := by
      simp [CoordIndex2, Fintype.card_prod, Fintype.card_fin]
    rw [hcard]
    have h1 : (κ : ℝ) ≤ Θ := hS.kappaLe
    have h2 : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.mLeR) hS.r_le
    have h3 : Θ ^ 3 ≤ Θ ^ (cZeros + cF + 100) := pow_le_pow_right₀ (by linarith) (by omega)
    have h4 := hS.baseLe2
    have h5 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) :=
      mul_le_mul h1 (by linarith) (by positivity) (by linarith)
    have h6 : Θ * (Θ + 1) ≤ Θ ^ 3 := by nlinarith
    linarith
  have hHLe : H B' ≤ sc.T ^ 2 := by
    rw [Uniform2.H hB']
    have hc : (Fintype.card (ResidueBox (κ := κ) Q) : ℝ) = ∏ α : CoordIndex2 κ m, (Q α.2 : ℝ) := by
      simp [ResidueBox, Fintype.card_pi, ZMod.card]
    rw [hc, Real.log_prod (fun α _ => by exact_mod_cast NeZero.ne (Q α.2))]
    calc ∑ α : CoordIndex2 κ m, Real.log (Q α.2) ≤ ∑ _α : CoordIndex2 κ m, sc.T / 2 :=
          Finset.sum_le_sum fun α _ => hLogQLe α.2
      _ = (Fintype.card (CoordIndex2 κ m) : ℝ) * (sc.T / 2) := by simp
      _ ≤ sc.T ^ 2 := by nlinarith
  have hELe : sc'.e ≤ (sc.T ^ 21)⁻¹ := by
    show ((4 * sc.T) ^ (100 + 1))⁻¹ ≤ (sc.T ^ 21)⁻¹
    apply inv_anti₀ (by positivity)
    calc sc.T ^ 21 ≤ sc.T ^ (100 + 1) := pow_le_pow_right₀ hTGeOne (by norm_num)
      _ ≤ (4 * sc.T) ^ (100 + 1) := pow_le_pow_left₀ hTPos.le (by linarith) _
  have hTauLe : sc'.τ ≤ (sc.T ^ 84)⁻¹ := by
    show sc.τ ≤ (sc.T ^ 84)⁻¹
    have hELe2 : sc.e ≤ (sc.T ^ 20)⁻¹ := by
      have h0 := hE.prime_power_scale_of_bounds.2.2
      have hRpowNat : sc.T ^ (20 : ℝ) = sc.T ^ (20 : ℕ) := by
        rw [← Real.rpow_natCast]
        norm_num
      rwa [Real.rpow_neg hTPos.le, hRpowNat] at h0
    have hq : sc.e / sc.T ≤ (sc.T ^ 21)⁻¹ := by
      rw [div_le_iff₀ hTPos]
      calc sc.e ≤ (sc.T ^ 20)⁻¹ := hELe2
        _ = (sc.T ^ 21)⁻¹ * sc.T := by
          rw [show sc.T ^ 21 = sc.T ^ 20 * sc.T from pow_succ _ _, mul_inv, mul_assoc, inv_mul_cancel₀ hTPos.ne',
            mul_one]
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.tauBound2
      _ ≤ ((sc.T ^ 21)⁻¹) ^ 4 := pow_le_pow_left₀ (div_nonneg sc.tPowInvPos.le hTPos.le) hq 4
      _ = (sc.T ^ 84)⁻¹ := by rw [inv_pow, ← pow_mul]
  have hYPos : 0 < radius9 := by linarith
  have hy0 : ∀ α : CoordIndex2 κ m, 0 ≤ radius9 / (Q α.2 : ℝ) := fun α => div_nonneg hYPos.le (Nat.cast_nonneg _)
  have hy : ∀ α : CoordIndex2 κ m, radius9 / (Q α.2 : ℝ) ≤ (sc.T ^ 100)⁻¹ := by
    intro α
    have hpos : (0 : ℝ) < Q α.2 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α.2))
    rw [div_le_iff₀ hpos, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    have := hQ α.2
    nlinarith
  have hfin := ZetaTheory.MultiLevelApprox.combined_entropy_error_le_rpow (fun α : CoordIndex2 κ m => radius9 / (Q α.2 : ℝ)) hTBig sc'.tPowInvPos.le hELe sc'.tauPos.le hTauLe hy0 hy
    hCardLe hHLe
  exact hfin

end ZetaTheory.Filter
