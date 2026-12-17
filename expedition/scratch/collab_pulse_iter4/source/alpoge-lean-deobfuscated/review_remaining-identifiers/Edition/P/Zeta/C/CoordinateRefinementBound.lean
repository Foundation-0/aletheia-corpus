/- Reading edition
Assuming band approximants exist, proves an estimate for refined coordinates with an
auxiliary modulus N1 satisfying N1T¹⁰ ≤ N and lower bounds in terms of C/ε.
-/

module

public import P.Zeta.F.FilterModuliAndGradedFamilies
public import P.Zeta.S.StackedFamilyShiftAndGramBounds
public import P.Zeta.W.WindowIndicatorProductCompatibility
public import P.Zeta.P.ProductCompatibilityRescaling
public import P.Zeta.S.ShiftedCellGramSmallness
public import P.Zeta.G.GradedFamilyChartAveraging
public import P.Zeta.I.IndependentFixedBoxAssociativity
public import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart3
public import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
public import P.PrimeCoordinates.R.RationalFiniteDegreeElements
public import P.PrimeCoordinates.N.NondegeneratePairsAndEquivariantFamilies

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter.CoordinateRefinementBound

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

theorem exists_refined_coordinate_bound (hH : BandApproximantExists) : ∃ C c : ℕ, ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleBounds7 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl logTwoSteps : ℕ),
      FilterParameterBounds C c sc g ε Θ r κ m N ϖ i₀ kl logTwoSteps →
    ∀ 𝓔 : Finset (CoordIndex2 κ m → ℤ), Function.Injective (gridLiftInt 𝓔 N) →
    ∀ radius9 : ℝ, (∀ x α, |(gridLiftInt 𝓔 N x α : ℝ)| ≤ radius9) → Real.log radius9 ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, radius9 * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : CoordIndex2 κ m, w.VanishingWeights sc (Q α.2) (windowIndicatorSum g i₀ kl logTwoSteps α),
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N → ((C : ℝ) / ε) ^ r * sc.T ^ c ≤ N₁ →
    ∀ (X₀ : SampleDomain → weightedSimplex 𝓔 N) (D : SampleDomain → (CoordIndex2 κ m → ZMod N₁)) (B' : SampleDomain → ResidueBox (κ := κ) Q),
      Uniform2 (fun o => (X₀ o, D o, B' o)) →
      pairing2 ((StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData).Y
            (fun o => liftAdd (Q := fun α : CoordIndex2 κ m => Q α.2) (q := fun _ => N₁) (shiftModVector 1 (B' o) (X₀ o)) (D o)))
               (partitionValue w.A.toEquivariantModel (fun o => shiftModVector 1 (B' o) (X₀ o))) ≤ PrimePowerApproximation.lowDigitSum sc 1 ∧
      pairing2 ((StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData).Y
            (fun o => liftAdd (Q := fun α : CoordIndex2 κ m => Q α.2) (q := fun _ => N₁) (shiftModVector 1 (B' o) (X₀ o)) (D o)))
               (partitionValue w.A.toEquivariantModel X₀) = 0 ∧
      pairing2 ((StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData).Y
            (fun o => liftAdd (Q := fun α : CoordIndex2 κ m => Q α.2) (q := fun _ => N₁) (shiftModVector 1 (B' o) (X₀ o)) (D o)))
               (partitionValue w.A.toEquivariantModel (pair2 (fun o => shiftModVector 1 (B' o) (X₀ o)) X₀)) =
        pairing2 ((StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData).Y
                 (fun o => liftAdd (Q := fun α : CoordIndex2 κ m => Q α.2) (q := fun _ => N₁) (shiftModVector 1 (B' o) (X₀ o)) (D o)))
          (partitionValue w.A.toEquivariantModel (fun o => shiftModVector 1 (B' o) (X₀ o))) := by
  classical
  obtain ⟨cF, hcF⟩ := ZetaTheory.SelectedCoordinatePairs.gram_shifted_cell_partition_small hH 100
  refine ⟨10, cF + 100, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl logTwoSteps hS 𝓔 hinj radius9 hAbsBound hLogBound Q _ hQ hLogQ J N₁ _ hNOneDvd hN₁ X₀ D B' hU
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
  have hZetaAux : ∀ α : CoordIndex2 κ m, ZetaTheory.ProductCompatibleRescaling.ProductCompatibility cF sc g q₀ (i₀ - kl) (kl + logTwoSteps) m (windowIndicatorSum g i₀ kl logTwoSteps α) N :=
    fun α => ZetaTheory.MultiLevelApprox.productCompatibility_windowIndicator hE hS (by norm_num) (by omega) hQ0Prime hQ0Lower hQ0Upper α
  have hTBig : (10 : ℝ) ^ 12 ≤ sc.T :=
    le_trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 12 ≤ 5000)) hE.prime_power_scale_of_bounds.1
  have hTGeOne : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hTBig
  have hTPos : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos hTGeOne
  have hN2 : (2 : ℝ) ≤ N := by
    have h1 : (1 : ℝ) ≤ ((10 : ℕ) : ℝ) / ε := by
      rw [le_div_iff₀ hε]
      push_cast
      linarith [hS.epsBound]
    have h2 : (1 : ℝ) ≤ (((10 : ℕ) : ℝ) / ε) ^ r := one_le_pow₀ h1
    have h3 : sc.T ≤ sc.T ^ (cF + 100) := le_self_pow₀ hTGeOne (by omega)
    have h4 := hS.alphaSizeBound
    have h5 : (2 : ℝ) ≤ sc.T := le_trans (by norm_num) hTBig
    have h6 : sc.T ^ (cF + 100) ≤ (((10 : ℕ) : ℝ) / ε) ^ r * sc.T ^ (cF + 100) :=
      le_mul_of_one_le_left (by positivity) h2
    linarith
  have hNHalfLe : (N : ℝ) / 2 ≤ radius9 := by
    obtain ⟨basePoint⟩ : Nonempty SampleDomain := inferInstance
    have hκ' : 0 < κ := by
      rw [hS.hKeyEq]
      exact Nat.ceil_pos.2 (by positivity)
    let α₁ : CoordIndex2 κ m := (⟨0, hκ'⟩, 0)
    let e := (X₀ basePoint).1
    have hN1 : 1 ≤ N := by
      have : (1 : ℝ) ≤ N := by linarith
      exact_mod_cast this
    have hValEq : (((N - 1 : ℕ) : ZMod N)).val = N - 1 := ZMod.val_natCast_of_lt (by omega)
    have h1 := hAbsBound (e, fun _ => 0) α₁
    have h2 := hAbsBound (e, fun _ => ((N - 1 : ℕ) : ZMod N)) α₁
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
  have hQBound : ∀ i, (N₁ : ℝ) * sc.T ^ 10 ≤ Q i := by
    intro i
    refine le_trans hNOneDvd (le_trans ?_ (hQ i))
    have h2 : (2 : ℝ) ≤ sc.T ^ (cF + 100) :=
      le_trans (le_trans (by norm_num) hTBig) (le_self_pow₀ hTGeOne (by omega))
    have hNNonneg : (0 : ℝ) ≤ N := by linarith
    calc (N : ℝ) = (N / 2) * 2 := by ring
      _ ≤ radius9 * sc.T ^ (cF + 100) := mul_le_mul hNHalfLe h2 (by norm_num) (by linarith)
  have hLogQLe : ∀ i, Real.log (Q i) ≤ sc.T / 2 := by
    intro i
    refine (hLogQ i).trans ?_
    have : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hTGeOne (by norm_num)
        _ = sc.T := Real.rpow_one _
    linarith
  have hQ0PowLe : (q₀ : ℝ) ^ m * sc.T ^ cF ≤ N₁ := by
    have hOneLeTenDivEps : (1 : ℝ) ≤ ((10 : ℕ) : ℝ) / ε := by
      rw [le_div_iff₀ hε]
      push_cast
      linarith [hS.epsBound]
    have hQ0LeTen : (q₀ : ℝ) ≤ ((10 : ℕ) : ℝ) / ε := by push_cast; exact hQ0Upper
    have h1 : (q₀ : ℝ) ^ m ≤ (((10 : ℕ) : ℝ) / ε) ^ r :=
      le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hQ0LeTen m) (pow_le_pow_right₀ hOneLeTenDivEps hS.mLeR)
    have h2 : sc.T ^ cF ≤ sc.T ^ (cF + 100) := pow_le_pow_right₀ hTGeOne (by omega)
    refine le_trans ?_ hN₁
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have hCardLe : (Fintype.card (CoordIndex2 κ m) : ℝ) ≤ sc.T := by
    have hΘ := hS.theta_ge_hundred
    have hcard : (Fintype.card (CoordIndex2 κ m) : ℝ) = κ * (m + 1) := by
      simp [CoordIndex2, Fintype.card_prod, Fintype.card_fin]
    rw [hcard]
    have h1 : (κ : ℝ) ≤ Θ := hS.kappaLe
    have h2 : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.mLeR) hS.r_le
    have h3 : Θ ^ 3 ≤ Θ ^ (cF + 100) := pow_le_pow_right₀ (by linarith) (by omega)
    have h4 := hS.baseLe2
    have h5 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) :=
      mul_le_mul h1 (by linarith) (by positivity) (by linarith)
    have h6 : Θ * (Θ + 1) ≤ Θ ^ 3 := by nlinarith
    linarith
  let B'' : SampleDomain → ResidueBox (κ := κ) Q := fun o => shiftModVector 1 (B' o) (X₀ o)
  have hU' : Uniform2 (pair2 B' (pair2 X₀ D)) := by
    let e : weightedSimplex 𝓔 N × ((CoordIndex2 κ m → ZMod N₁) × ResidueBox (κ := κ) Q) ≃ ResidueBox (κ := κ) Q × (weightedSimplex 𝓔 N × (CoordIndex2 κ m → ZMod N₁)) :=
      { toFun := fun p => (p.2.2, p.1, p.2.1), invFun := fun p => (p.2.1, p.2.2, p.1),
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    exact TransferCertificate.nondegenerate_comp_balanced (is_balanced_map_of_bijective e.bijective) _ hU
  have hV : Uniform2 (pair2 B'' (pair2 X₀ D)) := by
    have h := Uniform2.pair_add_function_of_snd hU' (fun p : weightedSimplex 𝓔 N × (CoordIndex2 κ m → ZMod N₁) =>
      (fun α => (((1 : ℤ) * gridLiftInt 𝓔 N p.1 α : ℤ) : ZMod (Q α.2)) : ResidueBox (κ := κ) Q))
    exact h
  obtain ⟨hNondegV, hXD, hIndepBD2⟩ := (nondegenerate_pair_iff).1 hV
  obtain ⟨hNondegX, hNondegD, hXDIndep⟩ := (nondegenerate_pair_iff).1 hXD
  have hIndepBD : Indep B'' D := hIndepBD2.mono (fun _ _ h => h) (fun ω ω' h => by
    simp only [pair2, Prod.mk.injEq] at h; exact h.2)
  have hIndepBX : Indep B'' X₀ := hIndepBD2.mono (fun _ _ h => h) (fun ω ω' h => by
    simp only [pair2, Prod.mk.injEq] at h; exact h.1)
  have hIndepPair13 : Indep X₀ (pair2 B'' D) := (Indep.box_assoc2 hIndepBD2 hXDIndep).2
  have hPairBDNondeg : Uniform2 (pair2 B'' D) := (nondegenerate_pair_iff).2 ⟨hNondegV, hNondegD, hIndepBD⟩
  let F : ∀ α : CoordIndex2 κ m, StructuralData w (ZMod (Q α.2)) := fun α => (J α).toRationalApproximantFamily.toStructuralData
  let combinedMap : SampleDomain → ResidueBox (κ := κ) Q := fun o => liftAdd (Q := fun α : CoordIndex2 κ m => Q α.2) (q := fun _ => N₁) (B'' o) (D o)
  have hCombinedMapNondeg : Uniform2 combinedMap := by
    have h := Uniform2.pair_add_function_of_snd hPairBDNondeg (fun d : CoordIndex2 κ m → ZMod N₁ =>
      (fun α => (((d α).val : ℕ) : ZMod (Q α.2)) : ResidueBox (κ := κ) Q))
    exact ((nondegenerate_pair_iff).1 h).1
  set f := (StructuralData.stack F).Y combinedMap with hfDef
  have hfN : InFixedPolar f := polar_of_firstMoment_eq_zero ((StructuralData.stack F).mean combinedMap hCombinedMapNondeg)
  have hFixed18 : Invariant2 (pair2 B'' D) f := Invariant2.mono ((StructuralData.stack F).fix combinedMap hCombinedMapNondeg) (fun ω ω' h => by
    simp only [pair2, Prod.mk.injEq] at h
    simp only [combinedMap, h.1, h.2])
  have hLocX : Loc X₀ := hNondegX.1
  have hLocB : Loc B'' := hNondegV.1
  have hGramZero : pairing2 f (partitionValue w.A.toEquivariantModel X₀) = 0 :=
    ZetaTheory.PrimePowerApproximation.ProductInterpolation.gram_eq_zero_of_indep_of_in_fixed_polar hIndepPair13.symm hfN hFixed18 (partitionElement_fixedByStabilizer (W := w.A.toEquivariantModel) hLocX)
  have hFixedPair : Invariant2 (pair2 B'' D) (partitionValue w.A.toEquivariantModel B'') := Invariant2.mono (partitionElement_fixedByStabilizer (W := w.A.toEquivariantModel) hLocB)
    (fun ω ω' h => by simp only [pair2, Prod.mk.injEq] at h; exact h.1)
  have hGramEq : pairing2 f (partitionValue w.A.toEquivariantModel (pair2 B'' X₀)) = pairing2 f (partitionValue w.A.toEquivariantModel B'') := by
    rw [(partitionElement_pair_of_indep (W := w.A.toEquivariantModel) hIndepBX).1, box_comm, inner_comm,
      DigitPartitionGeometry.gram_box_of_indep hIndepPair13 (polar_partitionElement (W := w.A.toEquivariantModel) hLocX) (partitionElement_fixedByStabilizer (W := w.A.toEquivariantModel) hLocX)
        hFixedPair hFixed18, inner_comm]
  have hNondegTransfer : ∀ α (B₀ : SampleDomain → ZMod (Q α.2)) (Y₀ : SampleDomain → ZMod N₁), Uniform2 (pair2 B₀ Y₀) →
      pairing2 ((F α).Y (shift2 B₀ (lift2 Y₀))) (partitionValue w.A.toEquivariantModel B₀) ≤ (sc.T ^ 100)⁻¹ := by
    intro α B₀ Y₀ hu
    obtain ⟨hR, hGAux, hp, hQ0LeT, hlLeL, hExp, hmn, hst, hLeOne, hon, hsupp, -, -⟩ := hZetaAux α
    exact hcF w sc g hR hGAux q₀ hp hQ0LeT (i₀ - kl) (kl + logTwoSteps) hlLeL hExp (windowIndicatorSum g i₀ kl logTwoSteps α) m hmn hst hLeOne hon
      hsupp N₁ hQ0PowLe (Q α.2) (hQBound α.2) (hLogQLe α.2) (J α) B₀ Y₀ hu
  have hCount := ZetaTheory.MultiLevelApprox.gram_stacked_shifted_le_card_mul w F (N := N₁) (B := B'') (E := X₀) (Ξ := D) hV
    (fun _ _ => (0 : ℤ)) hNondegTransfer
  have hFunEq : (fun ω α => B'' ω α + ((((0 : ℤ) + (((D ω α).val : ℤ) : ℤ)) : ℤ) : ZMod (Q α.2))) = combinedMap := by
    funext ω α
    simp [combinedMap, liftAdd]
  rw [hFunEq] at hCount
  have hGramLe : pairing2 f (partitionValue w.A.toEquivariantModel B'') ≤ PrimePowerApproximation.lowDigitSum sc 1 := by
    refine hCount.trans ?_
    have h1 : (Fintype.card (CoordIndex2 κ m) : ℝ) * (sc.T ^ 100)⁻¹ ≤ sc.T⁻¹ := by
      rw [mul_inv_le_iff₀ (by positivity)]
      rw [show sc.T ^ 100 = sc.T * sc.T ^ 99 by ring, ← mul_assoc, inv_mul_cancel₀ hTPos.ne', one_mul]
      exact hCardLe.trans (le_self_pow₀ hTGeOne (by norm_num))
    refine h1.trans ?_
    unfold PrimePowerApproximation.lowDigitSum
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hTGeOne (by norm_num)
  exact ⟨hGramLe, hGramZero, hGramEq⟩

end ZetaTheory.Filter.CoordinateRefinementBound
