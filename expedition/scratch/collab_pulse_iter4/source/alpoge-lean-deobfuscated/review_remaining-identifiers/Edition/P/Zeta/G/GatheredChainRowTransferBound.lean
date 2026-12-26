/- Reading edition
Shows that replacing a renamed chain-head consistency row with a closely matching
top-modulus row decreases the Gram pairing with the reflected gathered chain sum by at
most one-third of an inverse power error.
-/

module
public import P.Zeta.G.GluedChainSetupStructure
public import P.ZeroEstimates.A.ApproximationExistenceAndDepthStep
public import P.ZeroEstimates.D.DigitTowerNondegeneracyAndRecurrences
public import P.Zeta.G.GatheredPointLiftStability
public import P.Zeta.G.GatheredProfileGeometry
public import P.Zeta.R.ReductionAndDisjointSupportEstimates
public import P.Zeta.G.GramMetricPerturbationBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.GluedChainBounds.Construction21
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field ZetaTheory.SmallDigitFold

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem norm_finsetBoxSum_le {E : ZeroDensityData2 L} {κ : Type} (s : Finset κ) (u : κ → E.w.W.M.F) :
    norm2 (coneSum s u) ≤ ∑ i ∈ s, norm2 (u i) := by
  unfold coneSum
  rw [← Finset.sum_map_toList]
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (ZetaTheory.ImportedHeightTransferSite.ReductionIndependence.normFromZero_boxAdd_le _ _).trans (add_le_add le_rfl ih)

theorem le_two_mul_of_sq_le_four_mul_sq {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (h : x ^ 2 ≤ 4 * t ^ 2) : x ≤ 2 * t := by
  nlinarith [sq_nonneg (x - 2 * t), sq_nonneg (x + 2 * t)]

theorem gram_gatheredChain_row_transfer (hH : Quantitative2.BandApproximantExists L) : ∀ k : ℕ, ∃ c cF : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ (m r : ℕ) (F : ℕ → ZeroDensityData2.DepthProfile L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → 1 ≤ r → (r : ℝ) ≤ E.Z ^ 3 →
      E.IsBoundedIncrementSequence m r F → ∀ hExtension6 : ℕ, cF ≤ hExtension6 → ∀ (K : GluedChainSetup E m r F hExtension6) (j : Fin 2),
      ∀ (A : SampleDomain → ResidueVector E.w.D E.top), Uniform2 A →
      prob (fun ω => E.w.galoisIntegerLift 1 A ω ≠
        E.w.galoisIntegerLift 1 (rename2 (K.g j) fun ω => coordReduce (E.w.galoisConjugateBasis 1) (K.G.M 0) (K.G.largeRecursionAtLevel 0 ω)) ω) ≤ E.sc.τ / 4 →
      pairing2 (E.S.reduce2 (gatheredChainSum E.ℛ K.G K.C.weight3)) (K.g j • (E.restrictedGather (E.weightLevelSet (F r)) (K.G.M 0) (fun ω => coordReduce (E.w.galoisConjugateBasis 1) (K.G.M 0) (K.G.largeRecursionAtLevel 0 ω)))) - (E.Z ^ k)⁻¹ / 3 ≤
        pairing2 (E.S.reduce2 (gatheredChainSum E.ℛ K.G K.C.weight3)) (E.restrictedGather (E.weightLevelSet (F r)) E.top A) := by
  intro k
  refine ⟨k + 8, 0, ?_⟩
  intro E hE m r F hm hMoment hmn hr hFParam hF hExtension6 _ K j A hA hpr
  have hOneLeT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_T
  have hTPos : (0 : ℝ) < E.sc.T := by linarith
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have hcR : k + 8 ≤ E.depth6 := hE.1
  have hc1 : 1 ≤ E.depth6 := by omega
  have hTwoLeParam : 2 ≤ E.depth6 := by omega
  have hZT : E.Z ^ (k + 8) ≤ E.sc.T := hE.2.1
  have hZLeT : E.Z ≤ E.sc.T :=
    le_trans (le_self_pow₀ hOneLeZ (by omega)) hZT
  have he : E.sc.e ≤ (E.sc.T ^ (k + 8))⁻¹ :=
    E.width_params_exist.1.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT hE.1))
  have hn : K.G.n = r := K.n_eq
  have hLengthPos : 0 < K.G.n := by omega
  have hrn : r ≤ K.G.n := hn.ge
  have hLevelSetParams : ShiftChainCondition E.w E.sc E.depth6 E.B m (E.weightLevelSet (F r)) := by
    rw [← K.weightEq r hrn]; exact K.pairModel_property r hrn
  have hInitialModulusAdm : IsAdmissibleExtension E.w E.sc m (K.G.M 0) := (K.adm 0 hLengthPos).2
  have hTop : IsAdmissibleExtension E.w E.sc m E.top := K.M_eq ▸ hInitialModulusAdm
  have hInitialNondeg : Uniform2 (fun ω => coordReduce (E.w.galoisConjugateBasis 1) (K.G.M 0) (K.G.largeRecursionAtLevel 0 ω)) :=
    ZeroEstimates.Field.ChainGluingData.reduce_level_nondegenerate K.G (Nat.zero_le _)
  have hRename := hInitialNondeg.rename2 (K.g j)
  have hSmulEq : K.g j • E.restrictedGather (E.weightLevelSet (F r)) (K.G.M 0) (fun ω => coordReduce (E.w.galoisConjugateBasis 1) (K.G.M 0) (K.G.largeRecursionAtLevel 0 ω)) =
      E.restrictedGather (E.weightLevelSet (F r)) (K.G.M 0) (rename2 (K.g j) fun ω => coordReduce (E.w.galoisConjugateBasis 1) (K.G.M 0) (K.G.largeRecursionAtLevel 0 ω)) := by
    simp only [ZeroDensityData2.restrictedGather]
    rw [← ZetaTheory.ImportedHeightTransferSite.reduction_smul_renaming E.S, E.ℛ.eqv hLevelSetParams hInitialModulusAdm (K.g j) _ hInitialNondeg]
  rw [hSmulEq]
  have hDisagreeLe : prob (fun o => E.w.galoisIntegerLift 1 A o ≠
      E.w.galoisIntegerLift 1 (rename2 (K.g j) fun ω => coordReduce (E.w.galoisConjugateBasis 1) (K.G.M 0) (K.G.largeRecursionAtLevel 0 ω)) o) ≤ E.sc.τ / 2 := by
    linarith [E.sc.tauPos]
  have hd := ZetaTheory.RealizationSystem.dist_gather_le_of_lifts_close E.ℛ hc1 hLevelSetParams hTop hInitialModulusAdm hA hRename hDisagreeLe
  have hδ : dist (E.restrictedGather (E.weightLevelSet (F r)) (K.G.M 0) (rename2 (K.g j) fun ω => coordReduce (E.w.galoisConjugateBasis 1) (K.G.M 0) (K.G.largeRecursionAtLevel 0 ω)))
      (E.restrictedGather (E.weightLevelSet (F r)) E.top A) ≤ E.sc.e * E.sc.T ^ 2 := by
    rw [dist_comm]; exact (ZetaTheory.ImportedHeightTransferSite.ReductionIndependence.dist_reduce_le E.S _ _).trans hd
  have key := gram_sub_le_of_dist_right (x := E.S.reduce2 (gatheredChainSum E.ℛ K.G K.C.weight3)) hδ
  have hCardLeT : (Fintype.card E.w.D : ℝ) ≤ E.sc.T := by
    have h1 : Fintype.card E.w.D ≤ E.P ^ Fintype.card E.w.D :=
      (Nat.lt_pow_self (lt_of_lt_of_le (by norm_num) E.primeBound)).le
    have h2 : ((E.P ^ Fintype.card E.w.D : ℕ) : ℝ) ≤ E.Z := by push_cast; exact E.pow_le
    exact le_trans (by exact_mod_cast h1) (h2.trans hZLeT)
  have hsq : ∀ x : ℝ, 0 ≤ x → x ^ 2 ≤ 2 * Fintype.card E.w.D * E.sc.T → x ≤ 2 * E.sc.T := by
    intro x hx h
    apply le_two_mul_of_sq_le_four_mul_sq hx hTPos.le
    nlinarith [mul_le_mul_of_nonneg_right hCardLeT hTPos.le]
  have hny : norm2 (E.restrictedGather (E.weightLevelSet (F r)) (K.G.M 0) (rename2 (K.g j) fun ω => coordReduce (E.w.galoisConjugateBasis 1) (K.G.M 0) (K.G.largeRecursionAtLevel 0 ω)))
      ≤ 2 * E.sc.T := by
    simp only [ZeroDensityData2.restrictedGather]
    rw [ZetaTheory.ImportedHeightTransferSite.ReductionIndependence.norm_from_zero_restrict]
    exact hsq _ dist_nonneg (ZetaTheory.RealizationSystem.norm_gather_sq_le2 E.ℛ hc1 hTwoLeParam hLevelSetParams hInitialModulusAdm hRename)
  have hNormLe : norm2 (E.S.reduce2 (gatheredChainSum E.ℛ K.G K.C.weight3)) ≤ r * (2 * E.sc.T) := by
    rw [ZetaTheory.ImportedHeightTransferSite.ReductionIndependence.norm_from_zero_restrict]
    unfold gatheredChainSum
    refine (norm_finsetBoxSum_le (E := E) _ _).trans ?_
    have : ∀ i ∈ Finset.range K.G.n, norm2 (E.ℛ.evalOrZero (K.C.weight3 (K.G.n - i)) (K.G.stepModulus i) (K.G.X i)) ≤ 2 * E.sc.T := by
      intro i hi
      have hi' : i < K.G.n := Finset.mem_range.1 hi
      exact hsq _ dist_nonneg (ZetaTheory.RealizationSystem.norm_gather_sq_le2 E.ℛ hc1 hTwoLeParam (K.pairModel_property _ (Nat.sub_le _ _)) (K.adm i hi').1
        (ZeroEstimates.Field.ChainGluingData.RecurrenceIndependence.nondegenerate_coord6 K.G hi'))
    refine (Finset.sum_le_sum this).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hn]
  have hHundredLeT : (100 : ℝ) ≤ E.sc.T := E.sc.hundred_le_T
  set t := E.sc.T with ht
  set u : ℝ := t ^ (k + 2) with hu
  have hu0 : 0 < u := by positivity
  have hRLeTCube : (r : ℝ) ≤ t ^ 3 := hFParam.trans (pow_le_pow_left₀ (by linarith) hZLeT 3)
  have hOneLeTPow : (1 : ℝ) ≤ t ^ 4 := one_le_pow₀ hOneLeT
  have hδ1 : E.sc.e * t ^ 2 ≤ 1 / (u * t ^ 4) := by
    have : (t ^ (k + 8))⁻¹ * t ^ 2 = 1 / (u * t ^ 4) := by
      rw [hu, show k + 8 = (k + 2) + 4 + 2 by ring, pow_add, pow_add]
      first | (field_simp; ring) | field_simp
    rw [← this]; exact mul_le_mul_of_nonneg_right he (by positivity)
  have hNonneg : 0 ≤ E.sc.e * t ^ 2 := by have := E.sc.tPowInvPos; positivity
  have hEtSqLe : E.sc.e * t ^ 2 ≤ t ^ 4 := by
    refine hδ1.trans ?_
    rw [div_le_iff₀ (by positivity)]
    have : 1 ≤ u := one_le_pow₀ hOneLeT
    nlinarith [mul_le_mul hOneLeTPow (mul_le_mul this hOneLeTPow zero_le_one (by positivity)) (by norm_num) (by positivity)]
  have hsum : norm2 (E.S.reduce2 (gatheredChainSum E.ℛ K.G K.C.weight3)) +
      2 * norm2 (E.restrictedGather (E.weightLevelSet (F r)) (K.G.M 0) (rename2 (K.g j) fun ω => coordReduce (E.w.galoisConjugateBasis 1) (K.G.M 0) (K.G.largeRecursionAtLevel 0 ω))) +
      E.sc.e * t ^ 2 ≤ 7 * t ^ 4 := by
    have h1 : (r : ℝ) * (2 * t) ≤ 2 * t ^ 4 := by
      nlinarith [mul_le_mul_of_nonneg_right hRLeTCube (by positivity : (0 : ℝ) ≤ 2 * t)]
    have h2 : t ≤ t ^ 4 := le_self_pow₀ hOneLeT (by norm_num)
    linarith
  have hS0 : 0 ≤ norm2 (E.S.reduce2 (gatheredChainSum E.ℛ K.G K.C.weight3)) +
      2 * norm2 (E.restrictedGather (E.weightLevelSet (F r)) (K.G.M 0) (rename2 (K.g j) fun ω => coordReduce (E.w.galoisConjugateBasis 1) (K.G.M 0) (K.G.largeRecursionAtLevel 0 ω))) +
      E.sc.e * t ^ 2 := add_nonneg (add_nonneg dist_nonneg (mul_nonneg (by norm_num) dist_nonneg)) hNonneg
  have hmul := mul_le_mul hδ1 hsum hS0 (by positivity)
  have h7 : 1 / (u * t ^ 4) * (7 * t ^ 4) = 7 / u := by
    first | (field_simp; ring) | field_simp
  have hMulLe := hmul.trans h7.le
  have hZPowLe : 21 * E.Z ^ k ≤ u := by
    have h1 : E.Z ^ k ≤ t ^ k := pow_le_pow_left₀ (by linarith) hZLeT k
    have h2 : (21 : ℝ) ≤ t ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hHundredLeT 2
      linarith
    rw [hu, pow_add, mul_comm (21 : ℝ)]
    exact mul_le_mul h1 h2 (by norm_num) (by positivity)
  have hfin : 7 / u ≤ (E.Z ^ k)⁻¹ / 3 := by
    have hz : 0 < E.Z ^ k := by positivity
    rw [div_le_iff₀ hu0]
    calc (7 : ℝ) = (E.Z ^ k)⁻¹ / 3 * (21 * E.Z ^ k) := by first | (field_simp; ring) | field_simp
      _ ≤ (E.Z ^ k)⁻¹ / 3 * u := mul_le_mul_of_nonneg_left hZPowLe (by positivity)
  linarith

end ZetaTheory.GluedChainBounds.Construction21

end
