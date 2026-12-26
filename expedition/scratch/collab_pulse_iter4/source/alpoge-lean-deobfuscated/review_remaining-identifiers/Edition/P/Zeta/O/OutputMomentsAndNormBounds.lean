/- Reading edition
For large parameters and nondegenerate inputs, shows the projected shift, modular, binary
and shifted pair outputs have vanishing first moments, and bounds squared norms of key
outputs by I x⁴.
-/

module

public import P.Zeta.R.RefinedSetupPiecesAndOutputs
public import P.Zeta.B.BandConstantProfilesAndShiftChains
public import P.Zeta.R.RealizationModulusAndHeightBounds
public import P.Zeta.R.RingHomAndPlaceCounting
public import P.Zeta.J.JointCoordinateLocalityAndMoments
public import P.Zeta.J.JointCoordinateNormAndSizeBounds
public import P.Zeta.G.GatheredAndProjectedShiftNorms

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem RefinedSetup.outputs_firstMoment_zero_and_norm_bounds :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ bound5 : ℕ, c₀ ≤ bound5 → ∀ (windowProfileFamily2 upperExponent c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (Support2 : ZeroDensityData L β₀ A a c B) (R : RefinedSetup Support2 K₀ Q cH windowProfileFamily2 bound5 upperExponent), x₀ ≤ Support2.x →
    ∀ (X : R.ComponentIndex2 → SampleDomain → ResidueVector Support2.w.D Support2.q) (blockPoints : Fin Support2.I → SampleDomain → ResidueVector Support2.w.D R.q'), R.inputsNondegenerate X blockPoints →
      (R.gatheredBoxSum X).mean2 = 0 ∧ (R.coordinatePartition X blockPoints).mean2 = 0 ∧ (R.jointCoordinatePartition X blockPoints).mean2 = 0 ∧
      (∀ v : R.supp → Fin Support2.I → ZeroDensityData2.WeightProfile L, (∀ p b, (R.L' p).admissibleWeight Support2.exponentBound (Support2.scaledWeightPerPrime p.1) (v p b)) →
        ∀ p : R.supp, (R.boxWithWeightedPartition p.1 p.2 (v p) X blockPoints).mean2 = 0) ∧
      norm2 (R.gatheredBoxSum X ⊞₂ R.coordinatePartition X blockPoints) ^ 2 ≤ Support2.I * Support2.x ^ 4 ∧ norm2 (R.jointCoordinatePartition X blockPoints) ^ 2 ≤ Support2.I * Support2.x ^ 4 := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, hc₁⟩ := RegimeChecks.pairModel_property (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₂, hc₂⟩ := RegimeChecks.eventually_admissible_moduli (L := L) β₀ A a K₀ Q cH
  refine ⟨max c₁ c₂, fun bound5 hBound windowProfileFamily2 upperExponent c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := hc₁ bound5 (le_of_max_le_left hBound) windowProfileFamily2 upperExponent c B
  obtain ⟨x₂, hx₂⟩ := hc₂ bound5 (le_of_max_le_right hBound) windowProfileFamily2 upperExponent c B
  obtain ⟨x₃, hx₃⟩ := Filter.eventually_atTop.1
    ((Real.isLittleO_pow_log_id_atTop (n := 3)).bound (c := 1 / (3 * |B| + 1)) (by positivity))
  obtain ⟨x₄, hLogCubeEventually⟩ := Filter.eventually_atTop.1
    ((Real.isLittleO_pow_log_id_atTop (n := 3)).bound (c := 1 / (32 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * windowProfileFamily2 *
      |40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31))| *
      |6 + 2 * ((a + 12) * cH + 10 * (a + 8))| + 1)) (by positivity))
  refine ⟨max (max x₄ (16 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * |6 + 2 * ((a + 12) * cH + 10 * (a + 8))|))
    (max (max x₁ x₂) (max (max 3 x₃) (2 * Fintype.card (L ≃ₐ[ℚ] L) * (6 + 2 * ((a + 12) * cH + 10 * (a + 8)))))),
    fun Support2 R hx X blockPoints hXAux => ?_⟩
  have hXFamily := le_of_max_le_left hx
  replace hx := le_of_max_le_right hx
  have hxd : 2 * Fintype.card (L ≃ₐ[ℚ] L) * (6 + 2 * ((a + 12) * cH + 10 * (a + 8))) ≤ Support2.x :=
    le_trans (le_max_right _ _) (le_of_max_le_right hx)
  replace hx : max (max x₁ x₂) (max 3 x₃) ≤ Support2.x :=
    max_le (le_of_max_le_left hx) (le_trans (le_max_left _ _) (le_of_max_le_right hx))
  have hx3 : (3 : ℝ) ≤ Support2.x := le_trans (le_max_left _ _) (le_of_max_le_right hx)
  have hX3Le : x₃ ≤ Support2.x := le_trans (le_max_right _ _) (le_of_max_le_right hx)
  have hT := hx₁ Support2 R (le_trans (le_max_left _ _) (le_of_max_le_left hx))
  have hS := hx₂ Support2 R (le_trans (le_max_right _ _) (le_of_max_le_left hx))
  have hx1 : (1 : ℝ) ≤ Support2.x := by linarith
  have hLogXNonneg : 0 ≤ Real.log Support2.x := Real.log_nonneg hx1
  have hLogXLeX : Real.log Support2.x ≤ Support2.x := le_trans (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)
  have hPrimePowDivQLe : Support2.x * Real.log Support2.x ^ 2 ≤ Support2.x ^ 3 := by
    have : Real.log Support2.x ^ 2 ≤ Support2.x ^ 2 := pow_le_pow_left₀ hLogXNonneg hLogXLeX 2
    nlinarith
  have h1 : 1 ≤ Support2.exponentBound := by
    show 1 ≤ ⌈Support2.x * Real.log Support2.x ^ 2⌉₊
    have hl : 0 < Real.log Support2.x := Real.log_pos (by linarith)
    exact Nat.one_le_iff_ne_zero.2 (by
      rw [Ne, Nat.ceil_eq_zero, not_le]; positivity)
  have h2 : Support2.exponentBound ≤ R.sc'.n := by
    rw [R.n'_eq]
    apply Nat.ceil_mono
    have hQNonneg2 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
      one_le_pow₀ (by exact_mod_cast R.hqZeroPrime.one_lt.le)
    have hxp : Support2.x ^ (3 : ℝ) ≤ Support2.x ^ (4 * (a + 30)) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [R.ha0_2])
    have h3 : Support2.x ^ (3 : ℝ) = Support2.x ^ 3 := by exact_mod_cast Real.rpow_natCast Support2.x 3
    have hpos : 0 ≤ Support2.x ^ (4 * (a + 30)) := Real.rpow_nonneg (by linarith) _
    calc Support2.x * Real.log Support2.x ^ 2 ≤ Support2.x ^ 3 := hPrimePowDivQLe
      _ = Support2.x ^ (3 : ℝ) := h3.symm
      _ ≤ Support2.x ^ (4 * (a + 30)) := hxp
      _ ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) * Support2.x ^ (4 * (a + 30)) := le_mul_of_one_le_left hpos hQNonneg2
      _ ≤ R.Z := R.hZLower
  have hlo : (1 : ℝ) ≤ Support2.sc.lo := by
    have hOneLeZ : (1 : ℝ) ≤ R.Z := le_trans (by norm_num) R.hundred_le
    have hh : (1 : ℝ) ≤ Support2.h := le_trans (one_le_pow₀ hOneLeZ) R.hZPowLeH
    have hOneLeT : (1 : ℝ) ≤ Support2.sc.T := le_trans (by norm_num) Support2.sc.hundred_le_T
    exact le_trans (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hh hOneLeT)) Support2.hSieve2.lamLower
  have hQPrimeLeQ : (R.q' : ℝ) ≤ Support2.q := by
    have hc : (R.q' : ℝ) = (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ Support2.sc.n := by simp [RefinedSetup.q']
    have hQPrimeNonneg : (0 : ℝ) ≤ R.q' := Nat.cast_nonneg _
    have hLoCube : (1 : ℝ) ≤ Support2.sc.lo ^ 3 := one_le_pow₀ hlo
    calc (R.q' : ℝ) ≤ R.q' * Support2.sc.lo ^ 3 := le_mul_of_one_le_right hQPrimeNonneg hLoCube
      _ = (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ Support2.sc.n * Support2.sc.lo ^ 3 := by rw [hc]
      _ ≤ Support2.q := R.hqLower2
  have hOneLeZ : (1 : ℝ) ≤ R.Z := le_trans (by norm_num) R.hundred_le
  have hZT : R.Z ≤ R.sc'.T := by
    rw [R.hTPrimeEq]
    rcases Nat.eq_zero_or_pos windowProfileFamily2 with h0 | h0
    · subst h0
      have := R.sc'.hundred_le_T
      rw [R.hTPrimeEq, pow_zero] at this
      norm_num at this
    · exact le_self_pow₀ hOneLeZ h0.ne'
  have hCardTwiceXSqLeZ : (Fintype.card Support2.w.D : ℝ) * (2 * Support2.x ^ 2) ≤ R.Z := by
    have hd : Fintype.card Support2.w.D = Fintype.card (L ≃ₐ[ℚ] L) := PrimeScaleAux.card_basisIndex_eq_card_galois Support2.w.toLocalExpansionData
    rw [hd]
    set d := Fintype.card (L ≃ₐ[ℚ] L)
    have hDLeQZeroPow : (d : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * d) := by
      have h2 : (d : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast (Nat.lt_two_pow_self).le
      have hTwoLeQZero : (2 : ℝ) ≤ R.q₀ := by exact_mod_cast R.hqZeroPrime.two_le
      calc (d : ℝ) ≤ (2 : ℝ) ^ d := h2
        _ ≤ (2 : ℝ) ^ (10 * d) := pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ (R.q₀ : ℝ) ^ (10 * d) := pow_le_pow_left₀ (by norm_num) hTwoLeQZero _
    have hx2 : 2 * Support2.x ^ 2 ≤ Support2.x ^ (4 * (a + 30)) := by
      have hxp : Support2.x ^ (3 : ℝ) ≤ Support2.x ^ (4 * (a + 30)) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [R.ha0_2])
      have h3 : Support2.x ^ (3 : ℝ) = Support2.x ^ 3 := by exact_mod_cast Real.rpow_natCast Support2.x 3
      have h23 : 2 * Support2.x ^ 2 ≤ Support2.x ^ 3 := by nlinarith
      calc 2 * Support2.x ^ 2 ≤ Support2.x ^ 3 := h23
        _ = Support2.x ^ (3 : ℝ) := h3.symm
        _ ≤ Support2.x ^ (4 * (a + 30)) := hxp
    calc (d : ℝ) * (2 * Support2.x ^ 2) ≤ (R.q₀ : ℝ) ^ (10 * d) * Support2.x ^ (4 * (a + 30)) :=
          mul_le_mul hDLeQZeroPow hx2 (by positivity) (by positivity)
      _ ≤ R.Z := R.hZLower
  have hlq : Real.log Support2.q ≤ 2 * Support2.x ^ 2 := Support2.log_two_mul_cube_le
  have hA2 : (Fintype.card Support2.w.D : ℝ) * Real.log Support2.q ≤ R.sc'.T := by
    have : (Fintype.card Support2.w.D : ℝ) * Real.log Support2.q ≤ (Fintype.card Support2.w.D : ℝ) * (2 * Support2.x ^ 2) :=
      mul_le_mul_of_nonneg_left hlq (Nat.cast_nonneg _)
    linarith
  have hA' : ∀ p : R.supp, IsAdmissibleExtension Support2.w R.sc' Support2.exponentBound R.q' := by
    intro p
    refine ⟨?_, ?_⟩
    · have hSd := (hS.1 p).2.1.1
      have hOneLeUpsilon : (1 : ℝ) ≤ ((R.L' p).Υ : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
      have hLoSqLeUpsilon : R.sc'.lo ^ 2 ≤ ((R.L' p).Υ : ℝ) := by
        have := (R.pl p.1 p.2).hLoLower
        simpa [ZeroDensityData2.Υ, RefinedSetup.L', RefinedSetup.localZeroDensityData, PrimeLocalData.toLocalSequenceCover2] using this
      have hOneLeLoPrime : (1 : ℝ) ≤ R.sc'.lo := by rw [R.hLoPrimeEq]; exact hlo
      have hLoLeUpsilonSq : R.sc'.lo ≤ ((R.L' p).Υ : ℝ) ^ 2 := by nlinarith
      rcases le_or_gt 0 (R.sc'.Y ^ Support2.exponentBound) with hY | hY
      · exact le_trans (mul_le_mul_of_nonneg_left hLoLeUpsilonSq hY) hSd
      · have : R.sc'.Y ^ Support2.exponentBound * R.sc'.lo ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hY.le (by linarith)
        exact le_trans this (Nat.cast_nonneg _)
    · have hpos : (0 : ℝ) < R.q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      have : Real.log R.q' ≤ Real.log Support2.q := Real.log_le_log hpos hQPrimeLeQ
      have : (Fintype.card Support2.w.D : ℝ) * Real.log R.q' ≤ (Fintype.card Support2.w.D : ℝ) * Real.log Support2.q :=
        mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
      linarith
  have hA : IsAdmissibleExtension Support2.w R.sc' Support2.exponentBound Support2.q := by
    refine ⟨?_, hA2⟩
    rw [R.Y'_eq, R.hLoPrimeEq]
    set m := Support2.exponentBound
    set Y := Support2.sc.Y
    set lo := Support2.sc.lo
    have hQNonneg2 : (0 : ℝ) ≤ Support2.q := Nat.cast_nonneg _
    have hLoCubeLeQ : lo ^ 3 ≤ Support2.q := by
      have hDistConeLe : (1 : ℝ) ≤ (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ Support2.sc.n :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast R.hQPrime.one_lt.le))
          (one_le_pow₀ (by exact_mod_cast R.hqZeroPrime.one_lt.le))
      have hLoCubeNonneg : 0 ≤ lo ^ 3 := by positivity
      calc lo ^ 3 ≤ (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ Support2.sc.n * lo ^ 3 := le_mul_of_one_le_left hLoCubeNonneg hDistConeLe
        _ ≤ Support2.q := R.hqLower2
    have hThreeBLogCubeLeX : 3 * B * Real.log Support2.x ^ 3 ≤ Support2.x := by
      have h := hx₃ Support2.x hX3Le
      simp only [Real.norm_eq_abs, id] at h
      rw [abs_of_nonneg (show 0 ≤ Real.log Support2.x ^ 3 by positivity),
        abs_of_nonneg (show (0 : ℝ) ≤ Support2.x by linarith)] at h
      have hB : 3 * B ≤ 3 * |B| := by linarith [le_abs_self B]
      have hLoCube : 0 ≤ Real.log Support2.x ^ 3 := by positivity
      have hc : 3 * |B| * (1 / (3 * |B| + 1)) ≤ 1 := by
        rw [mul_one_div, div_le_one (by positivity)]; linarith
      calc 3 * B * Real.log Support2.x ^ 3 ≤ 3 * |B| * Real.log Support2.x ^ 3 := mul_le_mul_of_nonneg_right hB hLoCube
        _ ≤ 3 * |B| * (1 / (3 * |B| + 1) * Support2.x) := mul_le_mul_of_nonneg_left h (by positivity)
        _ = (3 * |B| * (1 / (3 * |B| + 1))) * Support2.x := by ring
        _ ≤ 1 * Support2.x := mul_le_mul_of_nonneg_right hc (by linarith)
        _ = Support2.x := one_mul _
    have hOneLe23 : 1 ≤ Real.log Support2.x := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_d9]
    have hm : (m : ℝ) ≤ 2 * Support2.x * Real.log Support2.x ^ 2 := by
      have hc := Nat.ceil_lt_add_one (show 0 ≤ Support2.x * Real.log Support2.x ^ 2 by positivity)
      have : 1 ≤ Support2.x * Real.log Support2.x ^ 2 := by nlinarith
      show ((⌈Support2.x * Real.log Support2.x ^ 2⌉₊ : ℕ) : ℝ) ≤ _
      linarith
    have hXSqLeLogQ : Support2.x ^ 2 ≤ Real.log Support2.q := Support2.xsq_le_log
    have hLogYLeLogQ : 3 * (m : ℝ) * Real.log |Y| ≤ 2 * Real.log Support2.q := by
      rw [Real.log_abs]
      have hY := Support2.hSieve2.hLogBound18
      rcases le_or_gt B 0 with hB | hB
      · have : Real.log Y ≤ 0 := le_trans hY (mul_nonpos_of_nonpos_of_nonneg hB hLogXNonneg)
        have : 3 * (m : ℝ) * Real.log Y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) this
        nlinarith
      · calc 3 * (m : ℝ) * Real.log Y ≤ 3 * (m : ℝ) * (B * Real.log Support2.x) :=
              mul_le_mul_of_nonneg_left hY (by positivity)
          _ ≤ 3 * (2 * Support2.x * Real.log Support2.x ^ 2) * (B * Real.log Support2.x) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = 2 * Support2.x * (3 * B * Real.log Support2.x ^ 3) := by ring
          _ ≤ 2 * Support2.x * Support2.x := mul_le_mul_of_nonneg_left hThreeBLogCubeLeX (by positivity)
          _ ≤ 2 * Real.log Support2.q := by nlinarith
    rcases le_or_gt (Y ^ m * lo) 0 with hneg | hpos
    · exact le_trans hneg hQNonneg2
    · have hYNeZero : Y ≠ 0 := by
        rintro h0
        rw [h0, zero_pow (by omega), zero_mul] at hpos
        exact lt_irrefl _ hpos
      have hAbsYPowLeQSq : |Y| ^ (3 * m) ≤ (Support2.q : ℝ) ^ 2 := by
        have hQPos : (0 : ℝ) < Support2.q := by
          have : (1 : ℝ) ≤ Support2.q := by
            have := Real.add_one_le_exp (Real.log Support2.q)
            have hLogQPos : (0 : ℝ) < Real.log Support2.q := by nlinarith
            exact_mod_cast Nat.one_le_iff_ne_zero.2 (fun h => by simp [h] at hLogQPos)
          linarith
        rw [← Real.exp_log (pow_pos (abs_pos.2 hYNeZero) _), ← Real.exp_log (pow_pos hQPos 2)]
        apply Real.exp_le_exp.2
        rw [Real.log_pow, Real.log_pow]
        push_cast
        linarith
      have hProductCubeLeQCube : (Y ^ m * lo) ^ 3 ≤ (Support2.q : ℝ) ^ 3 := by
        have hDistConeLe : (Y ^ m) ^ 3 ≤ |Y| ^ (3 * m) := by
          rw [← pow_mul, mul_comm m 3]
          exact le_trans (le_abs_self _) (by rw [abs_pow])
        have hLoNonneg : 0 ≤ lo := by linarith
        calc (Y ^ m * lo) ^ 3 = (Y ^ m) ^ 3 * lo ^ 3 := by ring
          _ ≤ |Y| ^ (3 * m) * lo ^ 3 := mul_le_mul_of_nonneg_right hDistConeLe (by positivity)
          _ ≤ (Support2.q : ℝ) ^ 2 * Support2.q := mul_le_mul hAbsYPowLeQSq hLoCubeLeQ (by positivity) (by positivity)
          _ = (Support2.q : ℝ) ^ 3 := by ring
      exact le_of_pow_le_pow_left₀ (by norm_num) hQNonneg2 hProductCubeLeQCube
  have hRelationNormSqLe : norm2 (R.jointCoordinatePartition X blockPoints) ^ 2 ≤ Support2.I * Support2.x ^ 4 := by
    have hQq : (Q : ℝ) ^ R.r' ≤ Support2.q := by
      have hDistConeLe : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ Support2.sc.n * Support2.sc.lo ^ 3 :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast R.hqZeroPrime.one_lt.le)) (one_le_pow₀ hlo)
      have hQPowNonneg : (0 : ℝ) ≤ (Q : ℝ) ^ R.r' := by positivity
      calc (Q : ℝ) ^ R.r' ≤ (Q : ℝ) ^ R.r' * ((R.q₀ : ℝ) ^ Support2.sc.n * Support2.sc.lo ^ 3) := le_mul_of_one_le_right hQPowNonneg hDistConeLe
        _ = (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ Support2.sc.n * Support2.sc.lo ^ 3 := by ring
        _ ≤ Support2.q := R.hqLower2
    set k := (a + 12) * cH + 10 * (a + 8) with hk
    have hCardNe2 : 0 ≤ k := by have := R.ha0_2; positivity
    have hpc := R.component_interval_le hCardNe2 hx1 R.hLogQBound5
    have hN : (Support2.N : ℝ) ≤ Support2.I * Support2.x := RefinedSetup.index_count_le_block_count_mul_size
    have hP : (Fintype.card R.ComponentIndex2 : ℝ) = Support2.N + Support2.I * R.componentInterval := by
      rw [show Fintype.card R.ComponentIndex2 = Support2.N + Support2.I * R.componentInterval by simp [RefinedSetup.ComponentIndex2]]; push_cast; ring
    have hd : (Fintype.card Support2.w.D : ℝ) = Fintype.card (L ≃ₐ[ℚ] L) := by
      exact_mod_cast PrimeScaleAux.card_basisIndex_eq_card_galois Support2.w.toLocalExpansionData
    have hI : (1 : ℝ) ≤ Support2.I := by exact_mod_cast R.I_pos
    set d : ℝ := (Fintype.card (L ≃ₐ[ℚ] L) : ℝ)
    have hPowDvdPow : 0 ≤ d := Nat.cast_nonneg _
    have hsum : (Support2.I : ℝ) + Fintype.card R.ComponentIndex2 ≤ Support2.I * ((6 + 2 * k) * Support2.x) := by
      rw [hP]
      have : (Support2.I : ℝ) * R.componentInterval ≤ Support2.I * (2 * k * Support2.x + 4) := mul_le_mul_of_nonneg_left hpc (by linarith)
      linarith [mul_le_mul_of_nonneg_left hx1 (show (0 : ℝ) ≤ Support2.I by linarith)]
    have hLogQNonneg : 0 ≤ Real.log Support2.q := le_trans (by positivity) Support2.xsq_le_log
    calc norm2 (R.jointCoordinatePartition X blockPoints) ^ 2 ≤ ((Support2.I : ℝ) + Fintype.card R.ComponentIndex2) * Fintype.card Support2.w.D * Real.log Support2.q :=
          R.joint_partition_norm_sq_le hXAux hQq
      _ ≤ (Support2.I * ((6 + 2 * k) * Support2.x)) * d * (2 * Support2.x ^ 2) := by
          rw [hd]
          apply mul_le_mul (mul_le_mul_of_nonneg_right hsum hPowDvdPow) hlq hLogQNonneg (by positivity)
      _ = Support2.I * Support2.x ^ 3 * (2 * d * (6 + 2 * k)) := by ring
      _ ≤ Support2.I * Support2.x ^ 3 * Support2.x := mul_le_mul_of_nonneg_left hxd (by positivity)
      _ = Support2.I * Support2.x ^ 4 := by ring
  refine ⟨R.projected_shift_first_moment_zero hXAux hT hA, R.coordinate_partition_first_moment_zero hXAux, R.joint_partition_first_moment_zero hXAux,
    fun v hVSpec p => R.shifted_pair_first_moment_zero hXAux h1 h2 (hA' p) p (v p) (hVSpec p), ?_, ?_⟩
  · have hThresholdLeX : x₄ ≤ Support2.x := le_trans (le_max_left _ _) hXFamily
    have hScaledCardAbsLeX : 16 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * |6 + 2 * ((a + 12) * cH + 10 * (a + 8))| ≤ Support2.x :=
      le_trans (le_max_right _ _) hXFamily
    have hx0 : (0 : ℝ) < Support2.x := by linarith
    have hI : (0 : ℝ) ≤ Support2.I := Nat.cast_nonneg _
    have hZPos : (0 : ℝ) < R.Z := by linarith [R.hundred_le]
    have hLogZLe : Real.log R.Z ≤
        40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31)) * Real.log Support2.x := by
      have := Real.log_le_log hZPos R.hZLe9
      rwa [Real.log_rpow hx0] at this
    have hY := R.projected_shift_norm_sq_le hXAux hT hA
    have hRAux := R.coordinate_partition_norm_sq_le hXAux
    have hCardDEqAut : (Fintype.card Support2.w.D : ℝ) = Fintype.card (L ≃ₐ[ℚ] L) := by
      exact_mod_cast PrimeScaleAux.card_basisIndex_eq_card_galois Support2.w.toLocalExpansionData
    rw [hCardDEqAut] at hRAux
    have ha0 := R.ha0_2
    set k := (a + 12) * cH + 10 * (a + 8) with hk
    have hCardNe2 : 0 ≤ k := by positivity
    have hpc := R.component_interval_le hCardNe2 hx1 R.hLogQBound5
    have hN : (Support2.N : ℝ) ≤ Support2.I * Support2.x := RefinedSetup.index_count_le_block_count_mul_size
    have hP : (Fintype.card R.ComponentIndex2 : ℝ) = Support2.N + Support2.I * R.componentInterval := by
      rw [show Fintype.card R.ComponentIndex2 = Support2.N + Support2.I * R.componentInterval by simp [RefinedSetup.ComponentIndex2]]; push_cast; ring
    have hCardLeScaledX : (Fintype.card R.ComponentIndex2 : ℝ) ≤ Support2.I * ((6 + 2 * k) * Support2.x) := by
      rw [hP]
      have : (Support2.I : ℝ) * R.componentInterval ≤ Support2.I * (2 * k * Support2.x + 4) := mul_le_mul_of_nonneg_left hpc hI
      linarith [mul_le_mul_of_nonneg_left hx1 hI]
    set d : ℝ := (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) with hdDef2
    have hOneLeD : (1 : ℝ) ≤ d := by rw [hdDef2]; exact_mod_cast Fintype.card_pos
    set M := 40 * d * ((a + 12) * cH + 11 * (a + 31)) with hM
    have hPowDvdPow : (0 : ℝ) ≤ d := by linarith
    have hMNonneg : 0 ≤ M := by rw [hM]; positivity
    set cardFactor := 6 + 2 * k with hNumericBound2
    have hCardFactorNonneg : 0 ≤ cardFactor := by linarith
    rw [abs_of_nonneg hCardFactorNonneg] at hScaledCardAbsLeX
    have hOneLe23 : 1 ≤ Real.log Support2.x := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_d9]
    have hPrimePowDivQLe : (Support2.exponentBound : ℝ) ≤ 2 * Support2.x * Real.log Support2.x ^ 2 := by
      have hc := Nat.ceil_lt_add_one (show 0 ≤ Support2.x * Real.log Support2.x ^ 2 by positivity)
      have : 1 ≤ Support2.x * Real.log Support2.x ^ 2 := one_le_mul_of_one_le_of_one_le hx1 (one_le_pow₀ hOneLe23)
      show ((⌈Support2.x * Real.log Support2.x ^ 2⌉₊ : ℕ) : ℝ) ≤ _
      linarith
    have hLogTPrimeLe : Real.log R.sc'.T ≤ windowProfileFamily2 * M * Real.log Support2.x := by
      rw [R.hTPrimeEq, Real.log_pow]
      calc (windowProfileFamily2 : ℝ) * Real.log R.Z ≤ windowProfileFamily2 * (M * Real.log Support2.x) := mul_le_mul_of_nonneg_left hLogZLe (Nat.cast_nonneg _)
        _ = _ := by ring
    have hLogCoeffPos : 0 < 32 * d * windowProfileFamily2 * M * cardFactor + 1 := by
      have : 0 ≤ 32 * d * windowProfileFamily2 * M * cardFactor :=
        mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) hMNonneg) hCardFactorNonneg
      linarith
    have hScaledLogCubeLeX : (32 * d * windowProfileFamily2 * M * cardFactor + 1) * Real.log Support2.x ^ 3 ≤ Support2.x := by
      have h := hLogCubeEventually Support2.x hThresholdLeX
      simp only [Real.norm_eq_abs, id] at h
      rw [abs_of_nonneg (show 0 ≤ Real.log Support2.x ^ 3 by positivity), abs_of_nonneg hx0.le, abs_of_nonneg hMNonneg,
        abs_of_nonneg hCardFactorNonneg] at h
      have h' : Real.log Support2.x ^ 3 ≤ 1 / (32 * d * windowProfileFamily2 * M * cardFactor + 1) * Support2.x := h
      calc (32 * d * windowProfileFamily2 * M * cardFactor + 1) * Real.log Support2.x ^ 3
          ≤ (32 * d * windowProfileFamily2 * M * cardFactor + 1) * (1 / (32 * d * windowProfileFamily2 * M * cardFactor + 1) * Support2.x) :=
            mul_le_mul_of_nonneg_left h' hLogCoeffPos.le
        _ = Support2.x := by rw [← mul_assoc, mul_one_div_cancel hLogCoeffPos.ne', one_mul]
    have hLogTPrimeNonneg : 0 ≤ Real.log R.sc'.T := Real.log_nonneg R.one_le_rescaled_T
    have hu : 16 * cardFactor * (d * Support2.exponentBound * Real.log R.sc'.T) ≤ Support2.x ^ 2 := by
      have e1 : d * Support2.exponentBound * Real.log R.sc'.T ≤ d * (2 * Support2.x * Real.log Support2.x ^ 2) * (windowProfileFamily2 * M * Real.log Support2.x) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hPrimePowDivQLe (by linarith)) hLogTPrimeLe hLogTPrimeNonneg
          (mul_nonneg (by linarith) (mul_nonneg (mul_nonneg (by norm_num) hx0.le) (sq_nonneg _)))
      have hScaledXNonneg : 0 ≤ 2 * d * windowProfileFamily2 * M * Support2.x :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (Nat.cast_nonneg _)) hMNonneg) hx0.le
      have hScaledLogTLe : (32 * d * windowProfileFamily2 * M * cardFactor + 1) * (d * Support2.exponentBound * Real.log R.sc'.T) ≤ 2 * d * windowProfileFamily2 * M * Support2.x ^ 2 := by
        calc (32 * d * windowProfileFamily2 * M * cardFactor + 1) * (d * Support2.exponentBound * Real.log R.sc'.T)
            ≤ (32 * d * windowProfileFamily2 * M * cardFactor + 1) * (2 * d * windowProfileFamily2 * M * Support2.x * Real.log Support2.x ^ 3) :=
              mul_le_mul_of_nonneg_left (e1.trans_eq (by ring)) hLogCoeffPos.le
          _ = 2 * d * windowProfileFamily2 * M * Support2.x * ((32 * d * windowProfileFamily2 * M * cardFactor + 1) * Real.log Support2.x ^ 3) := by ring
          _ ≤ 2 * d * windowProfileFamily2 * M * Support2.x * Support2.x := mul_le_mul_of_nonneg_left hScaledLogCubeLeX hScaledXNonneg
          _ = _ := by ring
      have hFactorScaledLogTLe : (32 * d * windowProfileFamily2 * M * cardFactor + 1) * (16 * cardFactor * (d * Support2.exponentBound * Real.log R.sc'.T)) ≤
          (32 * d * windowProfileFamily2 * M * cardFactor + 1) * Support2.x ^ 2 := by
        have := mul_le_mul_of_nonneg_left hScaledLogTLe (show 0 ≤ 16 * cardFactor by linarith)
        linarith [sq_nonneg Support2.x]
      exact le_of_mul_le_mul_left hFactorScaledLogTLe hLogCoeffPos
    have hSixteenFactorLeX : 16 * cardFactor ≤ Support2.x := by linarith [mul_nonneg (sub_nonneg.2 hOneLeD) hCardFactorNonneg]
    have hSqLeFourth : Support2.x ^ 2 ≤ Support2.x ^ 4 := pow_le_pow_right₀ hx1 (by norm_num)
    have hXCubeLeFourth : Support2.x ^ 3 ≤ Support2.x ^ 4 := pow_le_pow_right₀ hx1 (by norm_num)
    have hMulLeFourth : cardFactor * Support2.x ≤ Support2.x ^ 4 / 16 := by linarith [mul_le_mul_of_nonneg_right hSixteenFactorLeX hx0.le]
    have hXNormSqLeEighth : norm2 (R.gatheredBoxSum X) ^ 2 ≤ Support2.I * Support2.x ^ 4 / 8 := by
      calc norm2 (R.gatheredBoxSum X) ^ 2 ≤ Fintype.card R.ComponentIndex2 * (d * Support2.exponentBound * Real.log R.sc'.T + 1) := hY
        _ ≤ (Support2.I * (cardFactor * Support2.x)) * (d * Support2.exponentBound * Real.log R.sc'.T + 1) :=
            mul_le_mul_of_nonneg_right hCardLeScaledX
              (add_nonneg (mul_nonneg (mul_nonneg hPowDvdPow (Nat.cast_nonneg _)) hLogTPrimeNonneg) zero_le_one)
        _ = Support2.I * Support2.x * (cardFactor * (d * Support2.exponentBound * Real.log R.sc'.T)) + Support2.I * (cardFactor * Support2.x) := by ring
        _ ≤ Support2.I * Support2.x * (Support2.x ^ 2 / 16) + Support2.I * (Support2.x ^ 4 / 16) := by
            apply add_le_add
            · exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hI hx0.le)
            · exact mul_le_mul_of_nonneg_left hMulLeFourth hI
        _ ≤ Support2.I * Support2.x ^ 4 / 8 := by linarith [mul_le_mul_of_nonneg_left hXCubeLeFourth hI]
    have hLogQNonneg : 0 ≤ Real.log Support2.q := le_trans (by positivity) Support2.xsq_le_log
    have hRelationNormSqLeEighth : norm2 (R.coordinatePartition X blockPoints) ^ 2 ≤ Support2.I * Support2.x ^ 4 / 8 := by
      calc norm2 (R.coordinatePartition X blockPoints) ^ 2 ≤ Fintype.card R.ComponentIndex2 * d * Real.log Support2.q := hRAux
        _ ≤ (Support2.I * (cardFactor * Support2.x)) * d * (2 * Support2.x ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hCardLeScaledX (by linarith)) hlq hLogQNonneg
            (mul_nonneg (mul_nonneg hI (mul_nonneg hCardFactorNonneg hx0.le)) (by linarith))
        _ = Support2.I * Support2.x ^ 3 * (2 * d * cardFactor) := by ring
        _ ≤ Support2.I * Support2.x ^ 3 * (Support2.x / 8) :=
          mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hI (pow_nonneg hx0.le 3))
        _ = Support2.I * Support2.x ^ 4 / 8 := by ring
    calc norm2 (R.gatheredBoxSum X ⊞₂ R.coordinatePartition X blockPoints) ^ 2 ≤ (norm2 (R.gatheredBoxSum X) + norm2 (R.coordinatePartition X blockPoints)) ^ 2 :=
          pow_le_pow_left₀ (normOf_nonneg _) (ZetaTheory.WeightedNormEstimates2.norm_box_le_add _ _) 2
      _ ≤ 2 * (norm2 (R.gatheredBoxSum X) ^ 2 + norm2 (R.coordinatePartition X blockPoints) ^ 2) := by
          linarith [sq_nonneg (norm2 (R.gatheredBoxSum X) - norm2 (R.coordinatePartition X blockPoints))]
      _ ≤ Support2.I * Support2.x ^ 4 := by linarith [hXNormSqLeEighth, hRelationNormSqLeEighth, mul_nonneg hI (pow_nonneg hx0.le 4)]
  · exact hRelationNormSqLe

end ZetaTheory
