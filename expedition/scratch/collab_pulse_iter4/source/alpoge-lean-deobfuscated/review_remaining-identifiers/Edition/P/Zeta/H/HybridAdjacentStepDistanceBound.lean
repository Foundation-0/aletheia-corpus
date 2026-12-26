/- Reading edition
Assuming band approximant existence and sufficiently large scale parameters, bounds the
distance between consecutive scaled hybrid gather images by the grid scale divided by the
threshold parameter.
-/

module

public import P.Zeta.H.HybridGatherDefinitionAndEndpoint
public import P.Zeta.A.AdjacentStepSpectatorNondegeneracy
public import P.Zeta.H.HybridGatherIndexReindexing
public import P.Zeta.A.AdjacentStepCarryExceptionBound
public import P.Zeta.S.SpectatorTupleCardinalityBound
public import P.Zeta.U.UniformProfilePerturbationBound
public import P.ZeroEstimates.G.GaloisConjugateResidueFamilies
public import P.ZeroEstimates.S.ScalingAndApproximationCongruence

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.Auxiliary28
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open AdjacentStep in
theorem dist_nu_mixRows_succ_le (hH : Quantitative2.BandApproximantExists L) : ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c → ∀ (F : E.DescentStepData) (k : ℕ),
    k < F.r → dist (E.S.nu2 (E.A • mixRows F (k + 1))) (E.S.nu2 (E.A • mixRows F k)) ≤ E.g.β / E.sc.T := by
  classical
  obtain ⟨c₀, hc₀⟩ := ZetaTheory.SmallDigitFold.exists_profile_perturbation_bound hH
  refine ⟨c₀ + 10, ?_⟩
  intro E hE F k hk
  obtain ⟨hcR, hZc, -⟩ := hE
  have hr := F.r_eq
  have hKLtR : k < F.S.r := by omega
  have hm1 : 1 ≤ F.m' := F.hOneLeM6.trans F.mLeN
  have hn : (ZetaTheory.InfiniteDepthScaling.depth E.sc F.m').n = F.m' := ZetaTheory.InfiniteDepthScaling.depth_n_of_bounds hm1 F.hMPrimeLeN
  have hHundredLeZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hOneLeZ : (1 : ℝ) ≤ E.Z := by linarith
  have hHundredLeT : (100 : ℝ) ≤ E.sc.T := E.sc.hundred_le_T
  have hZPowTenLeT : E.Z ^ 10 ≤ E.sc.T := (pow_le_pow_right₀ hOneLeZ (by omega : 10 ≤ c₀ + 10)).trans hZc
  have hZT : E.Z ≤ E.sc.T := (le_self_pow₀ hOneLeZ (by norm_num : (10 : ℕ) ≠ 0)).trans hZPowTenLeT
  have hWidthParams := E.width_params_exist.2.1
  have hTPowLeBeta : E.sc.T ^ E.depth6 ≤ E.g.β := hWidthParams.2.2.1
  have hlo : (E.g.β * E.sc.T) ^ E.depth6 ≤ E.sc.lo := hWidthParams.2.2.2.1
  have hOneLeBeta : (1 : ℝ) ≤ E.g.β := (one_le_pow₀ (by linarith)).trans hTPowLeBeta
  have hOneLeBetaT : (1 : ℝ) ≤ E.g.β * E.sc.T := one_le_mul_of_one_le_of_one_le hOneLeBeta (by linarith)
  have hInvBetaLeTau : E.g.β⁻¹ ≤ E.sc.τ := E.width_params_exist.1.1.2
  have hBetaTPowTenLeLo : (E.g.β * E.sc.T) ^ 10 ≤ E.sc.lo := (pow_le_pow_right₀ hOneLeBetaT (by omega)).trans hlo
  have hBetaTPowCLeLo : (E.g.β * E.sc.T) ^ c₀ ≤ E.sc.lo := (pow_le_pow_right₀ hOneLeBetaT (by omega)).trans hlo
  have hBetaTSqLeLo : (E.g.β * E.sc.T) ^ 2 ≤ E.sc.lo := (pow_le_pow_right₀ hOneLeBetaT (by omega)).trans hlo
  have hOneLeLo : (1 : ℝ) ≤ E.sc.lo := (one_le_pow₀ hOneLeBetaT).trans hBetaTPowTenLeLo
  have hLoSqLeUpsilon : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    simp only [ZeroDensityData2.Υ, Nat.cast_pow]; exact E.hLoLower
  have hLoLeUpsilon : E.sc.lo ≤ (E.Υ : ℝ) := (le_self_pow₀ hOneLeLo (by norm_num)).trans hLoSqLeUpsilon
  have hTPowCLeUpsilon : E.sc.T ^ c₀ ≤ (E.Υ : ℝ) :=
    ((pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_left (by linarith) hOneLeBeta) c₀).trans hBetaTPowCLeLo).trans hLoLeUpsilon
  have hYNonneg : 0 ≤ E.sc.Y := by
    obtain ⟨P, hP⟩ : E.sc.ω.S.Nonempty := by
      by_contra h0
      rw [Finset.not_nonempty_iff_eq_empty] at h0
      have h1 := E.sc.ω.weightSum3
      rw [h0, Finset.sum_empty] at h1
      exact zero_ne_one h1
    have h2 := (E.sc.bounded2 P hP).2
    have h3 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hd : (Fintype.card E.w.D : ℝ) ≤ E.Z := card_d_le_z E
  have hFiveLeP : (5 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by exact_mod_cast E.primeBound
  have hPLeZ : ((E.p.1.P : ℕ) : ℝ) ≤ E.Z := by
    have hm : (E.m₁ : ℝ) ≤ E.index7 := by exact_mod_cast E.hFiberRange
    have h1 : Real.log ((E.p.1.P : ℕ) : ℝ) ≤ E.g.K * E.g.η := by
      rw [← E.clippedFloor, E.primeField]; push_cast
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)) E.g.etaPos.le
    calc ((E.p.1.P : ℕ) : ℝ) = Real.exp (Real.log ((E.p.1.P : ℕ) : ℝ)) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (E.g.K * E.g.η) := Real.exp_le_exp.2 h1
      _ ≤ E.Z := E.scaled_bound_le
  have hPrimeLeT : ((E.p.1.P : ℕ) : ℝ) ≤ E.sc.T := hPLeZ.trans hZT
  have hSP : F.S.P = E.P := F.hPEq8
  have hNRecurrence : (F.S.N k : ℝ) = (E.P : ℝ) * E.Υ * F.S.N (k + 1) := by
    rw [F.S.matrix_agree k hKLtR, hSP, F.hUpsilonEq]; push_cast [ZeroDensityData2.Υ]; ring
  have hRLeZ : (F.S.r : ℝ) ≤ E.Z := by rw [hr]; exact (Nat.cast_le.2 F.r_le).trans F.hMPrimeLeZ
  have hOptionCardLeTwiceZ : (Fintype.card (Option (Spec k F.S.r ⊕ Unit)) : ℝ) ≤ 2 * E.Z := by
    have h1 : Fintype.card (Option (Spec k F.S.r ⊕ Unit)) = F.S.r + 1 := by
      simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]; omega
    rw [h1]; push_cast; linarith
  have hZCubeLeTenth : E.Z ^ 3 ≤ E.Z ^ 10 := pow_le_pow_right₀ hOneLeZ (by norm_num)
  have hTwiceZSqLeCube : 2 * E.Z ^ 2 ≤ E.Z ^ 3 := by
    have e : E.Z ^ 3 = E.Z * E.Z ^ 2 := by ring
    rw [e]; exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hZLeSq : E.Z ≤ E.Z ^ 2 := le_self_pow₀ hOneLeZ (by norm_num)
  have hOptionCardLeT : (Fintype.card (Option (Spec k F.S.r ⊕ Unit)) : ℝ) ≤ E.sc.T := by
    linarith [hOptionCardLeTwiceZ, hTwiceZSqLeCube, hZCubeLeTenth, hZPowTenLeT, hZLeSq]
  have hcard : (Fintype.card E.w.D : ℝ) * Fintype.card (Option (Spec k F.S.r ⊕ Unit)) ≤ E.sc.T := by
    calc _ ≤ E.Z * (2 * E.Z) := mul_le_mul hd hOptionCardLeTwiceZ (Nat.cast_nonneg _) (by linarith)
      _ = 2 * E.Z ^ 2 := by ring
      _ ≤ E.sc.T := (hTwiceZSqLeCube.trans hZCubeLeTenth).trans hZPowTenLeT
  have hA : ((E.A : ℝ≥0) : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (mul_pos E.g.betaPos (by linarith)).le
  have hCardExp : ∀ (q : ℕ) [NeZero q],
      (Fintype.card (ResidueVector E.w.D q) : ℝ) = Real.exp ((Fintype.card E.w.D : ℝ) * Real.log q) := by
    intro q _
    have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    rw [← Real.log_pow, Real.exp_log (pow_pos hq _)]
    simp [ResidueVector, Fintype.card_pi, ZMod.card]
  have hCardPow : ∀ (q : ℕ) [NeZero q], (Fintype.card (ResidueVector E.w.D q) : ℝ) = (q : ℝ) ^ Fintype.card E.w.D := by
    intro q _
    have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    rw [hCardExp, ← Real.log_pow, Real.exp_log (pow_pos hq _)]
  have hCopySumCardLeExpT : (Fintype.card (ResidueVector E.w.D (F.S.N (k + 1))) : ℝ) ≤ Real.exp E.sc.T := by
    rw [hCardExp]; exact Real.exp_le_exp.2 (F.adm (k + 1) (by omega)).2
  have hIndexCardLeExpT : (Fintype.card (SpecTuple F k) : ℝ) ≤ Real.exp E.sc.T := card_specTuple_le_exp_T F hk hZPowTenLeT
  have hDepthScaleBound : ∀ γ : Spec k F.S.r ⊕ Unit, E.sc.Y ^ (ZetaTheory.InfiniteDepthScaling.depth E.sc F.m').n * (E.g.β * E.sc.T) ^ c₀ ≤
      (AlgNumbers F k γ : ℝ) ∧ (Fintype.card E.w.D : ℝ) * Real.log (AlgNumbers F k γ) ≤ E.sc.T := by
    intro γ
    have ha := F.adm _ (reindex_le_depth F hk (some γ))
    rw [hn]
    exact ⟨(mul_le_mul_of_nonneg_left hBetaTPowCLeLo (pow_nonneg hYNonneg _)).trans ha.1, ha.2⟩
  have hUnitSizeBounds : (AlgNumbers F k (.inr ()) : ℝ) * E.sc.T ^ c₀ ≤ F.S.N k ∧
      (Fintype.card E.w.D : ℝ) * Real.log (F.S.N k) ≤ E.sc.T := by
    refine ⟨?_, (F.adm k hk.le).2⟩
    show (F.S.N (k + 1) : ℝ) * E.sc.T ^ c₀ ≤ F.S.N k
    rw [hNRecurrence]
    have hNextNNonneg : (0 : ℝ) ≤ F.S.N (k + 1) := Nat.cast_nonneg _
    have hTPowCLePUpsilon : E.sc.T ^ c₀ ≤ (E.P : ℝ) * E.Υ := hTPowCLeUpsilon.trans (le_mul_of_one_le_left (by positivity) (by linarith))
    calc (F.S.N (k + 1) : ℝ) * E.sc.T ^ c₀ ≤ F.S.N (k + 1) * ((E.P : ℝ) * E.Υ) := mul_le_mul_of_nonneg_left hTPowCLePUpsilon hNextNNonneg
      _ = (E.P : ℝ) * E.Υ * F.S.N (k + 1) := by ring
  have hOneLeBase : 1 ≤ E.w.supportedSet := by linarith [E.w.growthBound4.hundred]
  have hBaseCubeLeZ : E.w.supportedSet ^ 3 ≤ E.Z := (pow_le_pow_right₀ hOneLeBase (by norm_num)).trans E.scale_le_S
  have h4 : 4 * (Fintype.card E.w.D : ℝ) * E.w.supportedSet ^ 3 * (F.S.P : ℝ) * F.S.N (k + 1) ≤ E.sc.τ * F.S.N k := by
    have hCardBaseCubeLeTauUpsilon : 4 * (Fintype.card E.w.D : ℝ) * E.w.supportedSet ^ 3 ≤ E.sc.τ * E.Υ := by
      have h1 : (Fintype.card E.w.D : ℝ) * E.w.supportedSet ^ 3 ≤ E.Z * E.Z :=
        mul_le_mul hd hBaseCubeLeZ (by positivity) (by linarith)
      have h2 : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 10 ≤ E.sc.τ * E.Υ :=
        mul_le_mul hInvBetaLeTau (hBetaTPowTenLeLo.trans hLoLeUpsilon) (by positivity) (by linarith [E.sc.tauPos])
      have h3 : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 10 = E.g.β ^ 9 * E.sc.T ^ 10 := by
        have : E.g.β ≠ 0 := by linarith
        field_simp
      have h5 : E.sc.T ^ 10 ≤ E.g.β ^ 9 * E.sc.T ^ 10 := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hOneLeBeta)
      have hFourZSqLeTPowTen : 4 * (E.Z * E.Z) ≤ E.sc.T ^ 10 := by
        have e0 : E.Z * E.Z ≤ E.sc.T * E.sc.T := mul_le_mul hZT hZT (by linarith) (by linarith)
        have e1 : 4 * (E.Z * E.Z) ≤ E.sc.T * E.sc.T * E.sc.T := by
          calc 4 * (E.Z * E.Z) ≤ 4 * (E.sc.T * E.sc.T) := by linarith
            _ ≤ E.sc.T * (E.sc.T * E.sc.T) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            _ = E.sc.T * E.sc.T * E.sc.T := by ring
        have e2 : E.sc.T * E.sc.T * E.sc.T = E.sc.T ^ 3 := by ring
        rw [e2] at e1
        exact e1.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
      rw [h3] at h2
      linarith [h1, hFourZSqLeTPowTen, h5, h2]
    rw [hNRecurrence, show (F.S.P : ℝ) = (E.P : ℝ) by rw [hSP]]
    have hPN : (0 : ℝ) ≤ (E.P : ℝ) * F.S.N (k + 1) := by positivity
    calc 4 * (Fintype.card E.w.D : ℝ) * E.w.supportedSet ^ 3 * (E.P : ℝ) * F.S.N (k + 1) =
          (4 * (Fintype.card E.w.D : ℝ) * E.w.supportedSet ^ 3) * ((E.P : ℝ) * F.S.N (k + 1)) := by ring
      _ ≤ (E.sc.τ * E.Υ) * ((E.P : ℝ) * F.S.N (k + 1)) := mul_le_mul_of_nonneg_right hCardBaseCubeLeTauUpsilon hPN
      _ = E.sc.τ * ((E.P : ℝ) * E.Υ * F.S.N (k + 1)) := by ring
  have hXSpec := nondegenerate_step_triple F hk
  have hXNondegenerate : Uniform2 (F.X.X k) := Locality.nondegenerate_fst_of_pair hXSpec
  have hSuccKLeR : k + 1 ≤ F.S.r := by omega
  have hXPrimeNondegenerate : Uniform2 (F.X.X' k) :=
    (nondegenerate_family_iff.1 (Locality.nondegenerate_fst_of_pair (F.X.nondegenerate_prefix_suffix (k + 1) hSuccKLeR))).1 ⟨k, by omega⟩
  have hNames := nondegenerate_remaining_family F hk
  have hFamilyNondegenerate : ∀ γ, Uniform2 (remainingFamily F k γ) := fun γ => (nondegenerate_family_iff.1 hNames).1 γ
  have hIndexedNondegenerate : ∀ α, Uniform2 (hybridCoordinate F k (gatherIndex k F.S.r α)) := by
    rintro (_ | γ)
    · show Uniform2 (hybridCoordinate F k k); rw [hybrid_coordinate_self]; exact hXNondegenerate
    · exact hFamilyNondegenerate γ
  have hConicNondegenerate : ∀ α, Uniform2 (hybridCoordinate F (k + 1) (gatherIndex k F.S.r α)) := by
    rintro (_ | γ)
    · show Uniform2 (hybridCoordinate F (k + 1) k); rw [hybridVar_succ_self]; exact hXPrimeNondegenerate
    · rw [hybridVar_succ_some]; exact hFamilyNondegenerate γ
  have hESpec : ∀ j, ZetaTheory.ShiftChainCondition E.w E.sc E.depth6 E.B F.m' (F.e j) :=
    fun j => ⟨hm1, F.hMPrimeLeN, E.g, E.width_params_exist, E.hAdmit, profile_on_grid F j⟩
  have hLevelStep : ∀ height4, (height4 = k ∨ height4 = k + 1) → (∀ α, Uniform2 (hybridCoordinate F height4 (gatherIndex k F.S.r α))) →
      E.w.IsGoodCombinedPoint (ZetaTheory.InfiniteDepthScaling.depth E.sc F.m') (intStep F k) (fun α => E.w.galoisIntegerLift 1 (hybridCoordinate F height4 (gatherIndex k F.S.r α))) (mixRows F height4) := by
    intro height4 hLevelCases hU
    have h := E.ℛ.hApproximation8 F.m' (fun α : Option (Spec k F.S.r ⊕ Unit) => F.e (gatherIndex k F.S.r α))
      (fun α => F.S.N (gatherIndex k F.S.r α)) (fun α => hybridCoordinate F height4 (gatherIndex k F.S.r α)) (fun _ => 1) hOptionCardLeT
      (fun α => hESpec _) (fun α => F.adm _ (reindex_le_depth F hk α)) hU (fun _ => le_rfl)
    simp only [one_smul] at h
    rw [hybrid_sum_eq_reindexed_box_sum F hk hLevelCases]
    exact h
  have hx1 := hLevelStep (k + 1) (Or.inr rfl) hConicNondegenerate
  have hx0 := hLevelStep k (Or.inl rfl) hIndexedNondegenerate
  have hV1 : (fun α : Option (Spec k F.S.r ⊕ Unit) => E.w.galoisIntegerLift 1 (hybridCoordinate F (k + 1) (gatherIndex k F.S.r α))) =
      fun α => α.elim (E.w.galoisIntegerLift 1 (F.X.X' k)) fun γ => E.w.galoisIntegerLift 1 (remainingFamily F k γ) := by
    funext α
    rcases α with _ | γ
    · show E.w.galoisIntegerLift 1 (hybridCoordinate F (k + 1) k) = E.w.galoisIntegerLift 1 (F.X.X' k)
      rw [hybridVar_succ_self]
    · show E.w.galoisIntegerLift 1 (hybridCoordinate F (k + 1) (gatherIndex k F.S.r (some γ))) = E.w.galoisIntegerLift 1 (remainingFamily F k γ)
      rw [hybridVar_succ_some]; rfl
  have hV0 : (fun α : Option (Spec k F.S.r ⊕ Unit) => E.w.galoisIntegerLift 1 (hybridCoordinate F k (gatherIndex k F.S.r α))) =
      fun α => α.elim (E.w.galoisIntegerLift 1 (F.X.X k)) fun γ => E.w.galoisIntegerLift 1 (remainingFamily F k γ) := by
    funext α
    rcases α with _ | γ
    · show E.w.galoisIntegerLift 1 (hybridCoordinate F k k) = E.w.galoisIntegerLift 1 (F.X.X k)
      rw [hybrid_coordinate_self]
    · rfl
  rw [hV1] at hx1
  rw [hV0] at hx0
  have hExistsMapForPrime : ∀ P ∈ (ZetaTheory.InfiniteDepthScaling.depth E.sc F.m').ω.S, ∃ coordMap7 : (Spec k F.S.r ⊕ Unit) × (L ≃ₐ[ℚ] L) → SampleDomain →
      ZMod ((P : ℕ) ^ (ZetaTheory.InfiniteDepthScaling.depth E.sc F.m').n),
      E.w.conjugatesNearResidues P (ZetaTheory.InfiniteDepthScaling.depth E.sc F.m').n ((ZetaTheory.InfiniteDepthScaling.depth E.sc F.m').τ / 4) coordMap7 (fun γ => E.w.galoisIntegerLift 1 (remainingFamily F k γ)) := by
    intro P hP
    have hPs : P ∈ E.w.SubFamily := E.width_params_exist.2.2.1.2.1 (Finset.mem_coe.mpr hP)
    set betaT : ℝ := E.g.β * E.sc.T with hSumEq17
    have hB : 100 ≤ betaT := by
      rw [hSumEq17]
      exact le_trans (by linarith : (100 : ℝ) ≤ 1 * E.sc.T) (mul_le_mul_of_nonneg_right hOneLeBeta (by linarith))
    have hBetaTSqLower : (10000 : ℝ) ≤ betaT ^ 2 := by
      calc (10000 : ℝ) = 100 * 100 := by norm_num
        _ ≤ betaT * betaT := mul_le_mul hB hB (by norm_num) (by linarith)
        _ = betaT ^ 2 := by ring
    set M : ℕ := ⌊betaT ^ 2⌋₊ with hMDef
    have hM1 : betaT ^ 2 - 1 < (M : ℝ) := Nat.sub_one_lt_floor _
    have hM2 : (M : ℝ) ≤ betaT ^ 2 := Nat.floor_le (sq_nonneg _)
    have hMCastPos : (0 : ℝ) < M := by linarith
    have hMPos2 : 0 < M := by exact_mod_cast hMCastPos
    have hPrimeLeY : ((P : ℕ) : ℝ) ≤ E.sc.Y := (E.sc.bounded2 P hP).2
    have hPrimePowDepthPos : (0 : ℝ) < ((P : ℕ) : ℝ) ^ (ZetaTheory.InfiniteDepthScaling.depth E.sc F.m').n := pow_pos (by exact_mod_cast P.2.pos) _
    obtain ⟨coordMap7, hMapSpec⟩ := E.w.exists_conjugates_near_residues hPs (ZetaTheory.InfiniteDepthScaling.depth E.sc F.m').n (q := AlgNumbers F k)
      ((P : ℕ) ^ (ZetaTheory.InfiniteDepthScaling.depth E.sc F.m').n * M) (Nat.le_mul_of_pos_right _ hMPos2)
      (fun γ => by
        have h₁ := (F.adm _ (reindex_le_depth F hk (some γ))).1
        have h₂ : ((P : ℕ) : ℝ) ^ (ZetaTheory.InfiniteDepthScaling.depth E.sc F.m').n * M ≤ E.sc.Y ^ F.m' * E.sc.lo := by
          rw [hn]
          exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hPrimeLeY _) (hM2.trans hBetaTSqLeLo) hMCastPos.le
            (pow_nonneg hYNonneg _)
        have h₃ : ((((P : ℕ) ^ (ZetaTheory.InfiniteDepthScaling.depth E.sc F.m').n * M : ℕ)) : ℝ) ≤ (AlgNumbers F k γ : ℝ) := by
          push_cast; exact h₂.trans h₁
        exact_mod_cast h₃)
      (remainingFamily F k) hNames
    refine ⟨coordMap7, hMapSpec.1, fun α τ' => (hMapSpec.2 α τ').trans ?_⟩
    push_cast
    rw [mul_comm (Fintype.card E.w.D : ℝ), mul_div_mul_left _ _ hPrimePowDepthPos.ne',
      div_le_div_iff₀ hMCastPos (by norm_num)]
    have hBetaPos : 0 < E.g.β := by linarith
    have hCardMulFourLeHalfScale : (Fintype.card E.w.D : ℝ) * 4 ≤ E.g.β⁻¹ * (betaT ^ 2 / 2) := by
      have : E.g.β⁻¹ * (betaT ^ 2 / 2) = E.g.β * E.sc.T ^ 2 / 2 := by
        rw [hSumEq17]; field_simp
      rw [this]
      have hCardMulFourLeFourT : (Fintype.card E.w.D : ℝ) * 4 ≤ 4 * E.sc.T := by linarith [hd, hZT]
      have hEightTLeTSq : 8 * E.sc.T ≤ E.sc.T * E.sc.T := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have hTSqLeBetaTSq : E.sc.T * E.sc.T ≤ E.g.β * E.sc.T ^ 2 := by
        rw [← sq]; exact le_mul_of_one_le_left (sq_nonneg _) hOneLeBeta
      linarith
    calc (Fintype.card E.w.D : ℝ) * 4 ≤ E.g.β⁻¹ * (betaT ^ 2 / 2) := hCardMulFourLeHalfScale
      _ ≤ E.sc.τ * M := mul_le_mul hInvBetaLeTau (by linarith) (by positivity) (by linarith [inv_pos.mpr hBetaPos])
  let fieldData2 : ZeroEstimates.Field.Quantitative2.ProfilePerturbationData E.w (ZetaTheory.InfiniteDepthScaling.depth E.sc F.m') E.g c₀ (Spec k F.S.r) Unit (SpecTuple F k)
      (ResidueVector E.w.D (F.S.N (k + 1))) (F.S.N k) (AlgNumbers F k) :=
    { j := ()
      τ := F.τ
      card := hcard
      a := intStep F k
      toBoundedStep := fun t => by rw [hn]; exact (profile_on_grid F _ t.2).1
      nonneg6 := fun t => (profile_on_grid F _ t.2).2.1
      le_one := fun t => (profile_on_grid F _ t.2).2.2
      betaScale2 := E.g.β * E.Z
      betaLower := le_mul_of_one_le_right (by linarith) hOneLeZ
      betaUpper := mul_le_mul_of_nonneg_left (hZT.trans (le_self_pow₀ (by linarith) (by norm_num))) (by linarith)
      int := fun m μ => profile_step_interlacing F k m μ
      scaledGapBounds := fun m μ h => by
        have := profile_diff_bounds_of_ne_zero F k m μ (by linarith) h
        rw [hA] at this
        exact ⟨this.1, this.2.1⟩
      eq := fun τ' h => profile_eq_succ_of_ne_tau F k h
      X := F.X.X k
      T₀ := T₀ F k
      T₁ := F.X.X (k + 1)
      firstBound := hIndexCardLeExpT
      firstLower := hCopySumCardLeExpT
      exists_uniform_multiplier_of_lifts := hXSpec
      U := remainingFamily F k
      uniformBound2 := hFamilyNondegenerate
      baseCondition2 := fun a => by
        rcases a with i | i
        · rw [otherVar_inl_inl]
          intro ω ω' h
          exact congrFun (congrArg Prod.fst h) i
        · rw [otherVar_inl_inr]
          intro ω ω' h
          exact congrFun (congrArg Prod.snd h) i
      factorsThrough := fun b => by
        obtain ⟨⟩ := b
        rw [otherVar_inr]
        exact Locality.factors_through_self _
      qBounds := hDepthScaleBound
      errorBound5 := hExistsMapForPrime
      cardBounds := hUnitSizeBounds }
  have hw := parameter_bounds F hZT
  have hModelCompat : fieldData2.UnitIntervalModel (E.bandScale F.i) (bandUpper E F.i) := fun m μ h => by
    have := profile_diff_bounds_of_ne_zero F k m μ (by linarith) h
    exact ⟨this.2.2.1, this.2.2.2⟩
  have hu : E.p.1.ι (F.τ • ((F.S.P : ℕ) : 𝓞 L)) = 0 := by
    have h1 : F.τ • ((F.S.P : ℕ) : 𝓞 L) = ((F.S.P : ℕ) : 𝓞 L) := by
      first
        | simp
        | exact map_natCast (MulSemiringAction.toRingHom _ _ F.τ) _
    rw [h1, hSP]
    exact ZeroEstimates.Field.natCast_mem_ker _
  have hu0 : E.p.1.ι (F.τ • (0 : 𝓞 L)) = 0 := by rw [_root_.smul_zero, map_zero]
  have hl : Real.log (1 + NumberField.house ((((F.S.P : ℕ) : 𝓞 L)) : L)) ≤ E.sc.T := by
    have h1 : NumberField.house ((((F.S.P : ℕ) : 𝓞 L)) : L) = (F.S.P : ℝ) := by
      have := NumberField.house_intCast (K := L) (F.S.P : ℤ)
      simpa using this
    rw [h1]
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + F.S.P by positivity)
    have h3 : (F.S.P : ℝ) ≤ E.sc.T := by rw [hSP]; exact hPrimeLeT
    linarith
  have hLogHouseZeroLeT : Real.log (1 + NumberField.house (((0 : 𝓞 L)) : L)) ≤ E.sc.T := by
    have h1 : NumberField.house (((0 : 𝓞 L)) : L) = 0 := by simp [NumberField.house]
    rw [h1]; simp; linarith
  have hXPrimeLoc : Loc (E.w.galoisIntegerLift 1 (F.X.X' k)) := Loc.comp hXPrimeNondegenerate.1 (fun z : ResidueVector E.w.D (F.S.N k) => lift2 (E.w.galoisConjugateBasis 1) z)
  have hXLoc : Loc (E.w.galoisIntegerLift 1 (F.X.X k)) := Loc.comp hXNondegenerate.1 (fun z : ResidueVector E.w.D (F.S.N k) => lift2 (E.w.galoisConjugateBasis 1) z)
  have hp1 : prob (fun o => E.w.galoisIntegerLift 1 (F.X.X' k) o ≠
      E.w.galoisIntegerLift 1 (F.X.X k) o + ((F.S.P : ℕ) : 𝓞 L) * E.w.galoisIntegerLift 1 (remainingFamily F k (.inr ())) o) ≤ E.sc.τ / 4 := by
    rw [otherVar_inr]; exact foldToWindow F hk h4
  have hp0 : prob (fun o => E.w.galoisIntegerLift 1 (F.X.X k) o ≠
      E.w.galoisIntegerLift 1 (F.X.X k) o + (0 : 𝓞 L) * E.w.galoisIntegerLift 1 (remainingFamily F k (.inr ())) o) ≤ E.sc.τ / 4 := by
    have : prob (fun o => E.w.galoisIntegerLift 1 (F.X.X k) o ≠
        E.w.galoisIntegerLift 1 (F.X.X k) o + (0 : 𝓞 L) * E.w.galoisIntegerLift 1 (remainingFamily F k (.inr ())) o) = 0 := by simp [prob]
    rw [this]; linarith [E.sc.tauPos]
  have hS := hc₀ E.w E.cp E.p E.S
  exact hS (ZetaTheory.InfiniteDepthScaling.depth E.sc F.m') E.g (ZeroEstimates.Field.Quantitative2.Setup2.HasBalancedWitness.mono E.w (by omega) E.width_params_exist) hPrimeLeT
    (Spec k F.S.r) Unit (SpecTuple F k) (ResidueVector E.w.D (F.S.N (k + 1))) (F.S.N k) (AlgNumbers F k) fieldData2
    (E.bandScale F.i) (bandUpper E F.i) hw.1 hw.2.1 hw.2.2.1 hw.2.2.2 hModelCompat
    ((F.S.P : ℕ) : 𝓞 L) 0 hu hu0 hl hLogHouseZeroLeT (E.w.galoisIntegerLift 1 (F.X.X' k)) (E.w.galoisIntegerLift 1 (F.X.X k)) hXPrimeLoc hXLoc hp1 hp0
    (mixRows F (k + 1)) (mixRows F k) hx1 hx0

end ZetaTheory.ZeroDensityData2.Auxiliary28

end
