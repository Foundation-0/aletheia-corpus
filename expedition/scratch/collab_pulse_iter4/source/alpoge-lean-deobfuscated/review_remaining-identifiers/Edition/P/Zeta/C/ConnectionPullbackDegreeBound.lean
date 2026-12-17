/- Reading edition
Reindexes coordinates by a reversed product equivalence, computes triangular connection
matrix actions, and bounds the degree of the generic fiber by minus the pulled-back stack
degree plus a k·R·log error.
-/

module

public import P.Zeta.N.NodePolynomialJetCoordinateMaps
public import P.Zeta.U.UniformRadiusIntegralNodeData
public import P.Zeta.B.BinomialShiftJetFiltration
public import P.Zeta.C.ConnectionPullbackOfJetSpace
public import P.Zeta.C.ConnectionMatrixTriangularity
public import P.ZeroEstimates.D.DegreeDropEstimatesAlongTheFiltration
public import P.Auxiliary.S.SupportReductionDefectBounds
public import P.ZeroEstimates.I.IntegralFibreStepsAndDegreeFormula
public import P.ZeroEstimates.C.CoordinateSplitCellDegrees
public import P.Auxiliary.G.GeneratedSubobjectsAndReduction
public import P.Auxiliary.R.RationalVolumeOfMatrices

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels Matrix Polynomial MetricCone

namespace NodeDegreeBounds

open ZetaTheory.Probabilistic.NodeDegreeBounds.ConnectionBasis

variable {k : ℕ}

def reversedIndexEquiv (R : ℕ) : Fin (2 * R) × Fin k ≃ Fin (2 * R * k) := (pairIndexEquiv R).trans Fin.revPerm

theorem reversed_index_equiv_val {R : ℕ} (p : Fin (2 * R) × Fin k) :
    ((reversedIndexEquiv R p : Fin (2 * R * k)) : ℕ) = 2 * R * k - 1 - (pairIndexEquiv R p : ℕ) := by
  simp [reversedIndexEquiv, Fin.val_rev]
  omega

theorem equiv_matrix_action_apply {W : Type*} [AddCommGroup W] [Module ℚ W] {ι κ : Type} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (x : ι → W) (j : κ) : act2 W (equivMatrix ℚ e) x j = x (e.symm j) := by
  rw [AuxiliaryTheory.arithmeticAction_apply, Finset.sum_eq_single (e.symm j)]
  · simp [equivMatrix]
  · intro i _ hi
    have : e i ≠ j := fun h => hi (by rw [← h, Equiv.symm_apply_apply])
    simp [equivMatrix, this]
  · simp

theorem eval_row_one_zero_apply {W : Type*} [AddCommGroup W] [Module ℚ W] (d : ℕ) (y : Fin (d + 1) → W) (u : Unit) :
    act2 W (evalRow ((1 : ℚ), 0) (d + 1)) y u = y (Fin.last d) := by
  rw [AuxiliaryTheory.arithmeticAction_apply, Finset.sum_eq_single (Fin.last d)]
  · simp [evalRow]
  · intro i _ hi
    have hi' : (i : ℕ) < d := Fin.val_lt_last hi
    simp [evalRow]
    left
    omega
  · simp

theorem connection_action_eq_zero_above {W : Type*} [AddCommGroup W] [Module ℚ W] (node : Fin k → ℤ) {R d : ℕ}
    (x : Fin (2 * R) × Fin k → W) (hx : ∀ p, d < (pairIndexEquiv R p : ℕ) → x p = 0) (m : Fin (2 * R * k))
    (hm : d < (m : ℕ)) : act2 W (intMatrixCast ℚ (nodePowerBasisMatrix node R)) x m = 0 := by
  rw [AuxiliaryTheory.arithmeticAction_apply]
  refine Finset.sum_eq_zero fun p _ => ?_
  rcases lt_or_ge (pairIndexEquiv R p : ℕ) m with h | h
  · simp [intMatrixCast, connectionMatrix_eq_zero_of_lt node h]
  · simp [hx p (by omega)]

theorem connection_action_at_index {W : Type*} [AddCommGroup W] [Module ℚ W] (node : Fin k → ℤ) {R d : ℕ}
    (x : Fin (2 * R) × Fin k → W) (hx : ∀ p, d < (pairIndexEquiv R p : ℕ) → x p = 0) (hd : d < 2 * R * k) :
    act2 W (intMatrixCast ℚ (nodePowerBasisMatrix node R)) x ⟨d, hd⟩ = x ((pairIndexEquiv R).symm ⟨d, hd⟩) := by
  rw [AuxiliaryTheory.arithmeticAction_apply, Finset.sum_eq_single ((pairIndexEquiv R).symm ⟨d, hd⟩)]
  · have h1 := connectionMatrix_diag_eq_one node ((pairIndexEquiv R).symm ⟨d, hd⟩)
    rw [Equiv.apply_symm_apply] at h1
    simp [intMatrixCast, h1]
  · intro p _ hp
    have hValNeD : (pairIndexEquiv R p : ℕ) ≠ d := fun h => hp (by rw [Equiv.eq_symm_apply]; exact Fin.ext h)
    rcases lt_or_gt_of_ne hValNeD with h | h
    · simp [intMatrixCast, connectionMatrix_eq_zero_of_lt node (n := ⟨d, hd⟩) h]
    · simp [hx p h]
  · simp

theorem cell_closure_pull_eq_map {A : ArithmeticModel} (E : IntegralSupportData A k) (node : Fin k → ℤ) (hg : ∀ v, E.mappedLift v = shear6 (node v))
    {R : ℕ} (hR : ∀ v, E.R v = R) {n : ℕ} (hn : n < 2 * R * k) :
    ZeroEstimates.cellClosure n (ArithmeticModel.perm_matrix (reversedIndexEquiv R) (pull node R (stackedShiftedSteps E.z R))) =
      (E.sectionSubmodule (2 * R * k - 1 - n + 1)).map (evalRow ((1 : ℚ), 0) (2 * R * k - 1 - n + 1)) := by
  obtain ⟨d, hd⟩ : ∃ d, 2 * R * k - 1 - n = d := ⟨_, rfl⟩
  rw [hd]
  have hDLtTwoRK : d < 2 * R * k := by omega
  have hP := pull_jetSpace_eq_comap E node hg hR
  have hsymm : (reversedIndexEquiv R).symm ⟨n, hn⟩ = (pairIndexEquiv R).symm ⟨d, hDLtTwoRK⟩ := by
    rw [Equiv.symm_apply_eq]
    ext
    rw [reversed_index_equiv_val, Equiv.apply_symm_apply]
    simp only
    omega
  ext c
  rw [ZeroEstimates.mem_cell_closure_iff hn, SubmoduleModel.Sub.mem_map2]
  constructor
  · rintro ⟨g, hGMem, h0, hc⟩
    obtain ⟨x, hx, rfl⟩ := SubmoduleModel.Sub.mem_map2.1 hGMem
    have hxv : ∀ p, d < (pairIndexEquiv R p : ℕ) → x p = 0 := fun p hp => by
      have h := h0 (reversedIndexEquiv R p) (by rw [reversed_index_equiv_val]; omega)
      rwa [equiv_matrix_action_apply, Equiv.symm_apply_apply] at h
    rw [hP, SubmoduleModel.Sub.mem_comap2] at hx
    refine ⟨fun m => act2 A.M.W (intMatrixCast ℚ (nodePowerBasisMatrix node R)) x (Fin.castLE hDLtTwoRK m),
      (mem_jetFiltration_iff_truncated E node hg hR hDLtTwoRK _ (connection_action_eq_zero_above node x hxv)).1 hx, ?_⟩
    funext u
    rw [eval_row_one_zero_apply, ← hc, equiv_matrix_action_apply, hsymm, ← connection_action_at_index node x hxv hDLtTwoRK]
    rfl
  · rintro ⟨y', hy', hc⟩
    let y : Fin (2 * R * k) → A.M.W := fun m => if h : (m : ℕ) ≤ d then y' ⟨m, by omega⟩ else 0
    have hyv : ∀ m : Fin (2 * R * k), d < (m : ℕ) → y m = 0 := fun m hm => by
      simp [y, not_le.2 hm]
    have hRestrictEq : (fun m : Fin (d + 1) => y (Fin.castLE hDLtTwoRK m)) = y' := by
      funext m
      have hm : (m : ℕ) ≤ d := Nat.lt_succ_iff.1 m.isLt
      simp [y, hm]
    have hy : y ∈ (E.sectionSubmodule (2 * R * k)).1 := (mem_jetFiltration_iff_truncated E node hg hR hDLtTwoRK y hyv).2 (hRestrictEq ▸ hy')
    obtain ⟨x, hxB, hxv⟩ := exists_preimage_connection node y d hyv
    refine ⟨act2 A.M.W (equivMatrix ℚ (reversedIndexEquiv R)) x,
      SubmoduleModel.Sub.mem_map2.2 ⟨x, by rw [hP, SubmoduleModel.Sub.mem_comap2, hxB]; exact hy, rfl⟩, fun j hj => ?_, ?_⟩
    · rw [equiv_matrix_action_apply]
      refine hxv _ ?_
      have h := reversed_index_equiv_val (R := R) ((reversedIndexEquiv R).symm j)
      rw [Equiv.apply_symm_apply] at h
      omega
    · rw [equiv_matrix_action_apply, hsymm, ← connection_action_at_index node x hxv hDLtTwoRK, hxB, ← hc, eval_row_one_zero_apply]
      simp [y]
      rfl

theorem degree_fiber_le_neg_pull_deg : ∃ C : ℝ, ∀ (A : ArithmeticModel) (d : DegreeTheory A) (k : ℕ) (E : IntegralSupportData A k) (node : Fin k → ℤ)
    (R : ℕ), 1 ≤ k → Function.Injective node → (∀ v, E.mappedLift v = shear6 (node v)) → (∀ v, E.R v = R) → 1 ≤ R →
      d.D (E.eval2 (1, 0)) ≤ -d.deg (pull node R (stackedShiftedSteps E.z R)) + C * k * R * Real.log (2 * k * R) := by
  refine ⟨4, fun A d k E node R hk _ hg hR hR1 => ?_⟩
  have hN2 : 2 ≤ 2 * R * k := by
    calc 2 = 2 * 1 * 1 := rfl
      _ ≤ 2 * R * k := by gcongr
  have hPullGenerated : A.Generated (pull node R (stackedShiftedSteps E.z R)) :=
    ArithmeticModel.generated_comap _ (ArithmeticModel.generated_stack fun v => ArithmeticModel.generated_sigma_tensor2 fun m => (E.fin v).2 _)
  have hPermGenerated : A.Generated (ArithmeticModel.perm_matrix (reversedIndexEquiv R) (pull node R (stackedShiftedSteps E.z R))) := ArithmeticModel.generated_map _ hPullGenerated
  have hFieldResult := ZeroEstimates.deg_le_sum_cell_deg_add_err d hPermGenerated
  rw [d.reindex _ _ hPullGenerated] at hFieldResult
  have hEAtOneZero : E.IsAdapted ((1 : ℚ), 0) := by
    refine ⟨by simp, fun v => ?_⟩
    simp [LocalModels.Data2.ratio_scalar_descends, E.cast v, hg v, shear6, intMatrixCast]
  have hDegSumEq : ∑ n ∈ Finset.range (2 * R * k),
      d.deg (ZeroEstimates.cellClosure n (ArithmeticModel.perm_matrix (reversedIndexEquiv R) (pull node R (stackedShiftedSteps E.z R)))) =
        ∑ j ∈ Finset.range (2 * R * k), d.deg ((E.eval2 ((1 : ℚ), 0)).step ((E.degree2 : ℝ) - (j : ℕ))) := by
    rw [← Finset.sum_range_reflect (fun j : ℕ => d.deg ((E.eval2 ((1 : ℚ), 0)).step ((E.degree2 : ℝ) - (j : ℕ))))]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_range] at hn
    rw [cell_closure_pull_eq_map E node hg hR hn, SupportReduction.eval_step_eq_map_evalRow E.toData2 hEAtOneZero]
  have hTwoTotalRadiusEq : 2 * E.degree2 = 2 * R * k := by
    simp [LocalModels.Data2.degree2, hR, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ring
  have hq : intPairToRat ((1 : ℤ), (0 : ℤ)) = ((1 : ℚ), (0 : ℚ)) := by simp [intPairToRat]
  have hD := ZeroEstimates.ConeExtension2.fiber_D_eq_sum_neg_step_degree2 d E (p := ((1 : ℤ), (0 : ℤ))) isCoprime_one_left (hq ▸ hEAtOneZero)
  rw [hq, Finset.sum_neg_distrib, hTwoTotalRadiusEq] at hD
  have hc1 : 1 ≤ Nat.clog 2 (2 * R * k) := Nat.clog_pos (by norm_num) hN2
  have hTwoPowClogPredLt : 2 ^ (Nat.clog 2 (2 * R * k) - 1) < 2 * R * k := by
    have := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) hN2
    simpa [Nat.pred_eq_sub_one] using this
  have hClogPredMulLogLt : ((Nat.clog 2 (2 * R * k) : ℝ) - 1) * Real.log 2 < Real.log ((2 * R * k : ℕ) : ℝ) := by
    have h := Real.log_lt_log (by positivity)
      (show ((2 : ℝ) ^ (Nat.clog 2 (2 * R * k) - 1)) < ((2 * R * k : ℕ) : ℝ) by exact_mod_cast hTwoPowClogPredLt)
    rw [Real.log_pow, Nat.cast_sub hc1, Nat.cast_one] at h
    exact h
  have hLogTwoLeLog : Real.log 2 ≤ Real.log ((2 * R * k : ℕ) : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hN2)
  have hTwoRKCast : ((2 * R * k : ℕ) : ℝ) = 2 * k * R := by push_cast; ring
  have hconst : ((2 * R * k : ℕ) : ℝ) * (Nat.clog 2 (2 * R * k) : ℝ) * Real.log 2 ≤
      4 * k * R * Real.log (2 * k * R) := by
    calc ((2 * R * k : ℕ) : ℝ) * (Nat.clog 2 (2 * R * k) : ℝ) * Real.log 2
        = ((2 * R * k : ℕ) : ℝ) * ((Nat.clog 2 (2 * R * k) : ℝ) * Real.log 2) := by ring
      _ ≤ ((2 * R * k : ℕ) : ℝ) * (2 * Real.log ((2 * R * k : ℕ) : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [sub_mul, one_mul] at hClogPredMulLogLt
        linarith
      _ = 4 * k * R * Real.log (2 * k * R) := by rw [hTwoRKCast]; ring
  linarith

theorem sum_fin_reindex_Ioc (f : ℝ → ℝ) (R : ℕ) :
    ∑ m : Fin (2 * R), f ((R : ℝ) - (m : ℕ)) = ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f (i : ℝ) := by
  rw [Fin.sum_univ_eq_sum_range (fun m => f ((R : ℝ) - (m : ℕ)))]
  refine Finset.sum_nbij' (fun m : ℕ => (R : ℤ) - m) (fun i : ℤ => ((R : ℤ) - i).toNat) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_coe, Finset.mem_range, Finset.mem_Ioc] at hm ⊢
    omega
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_range, Finset.mem_Ioc] at hi ⊢
    omega
  · intro m _
    simp
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_Ioc] at hi
    omega
  · intro m _
    push_cast
    rfl

theorem deg_step_stack_eq_neg_sum {A : ArithmeticModel} (d : DegreeTheory A) {k : ℕ} (E : IntegralSupportData A k) {R : ℕ} (hR : ∀ v, E.R v = R) :
    d.deg (stackedShiftedSteps E.z R) = -∑ v, d.D (E.z v) := by
  have hw : ∀ v (m : Fin (2 * R)), A.Generated ((E.z v).step ((R : ℝ) - (m : ℕ))) := fun v m => (E.fin v).2 _
  rw [stackedShiftedSteps, d.deg_stack (fun v => ArithmeticModel.generated_sigma_tensor2 (hw v)), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hint : LocalModels.IsIntegerStep (E.z v) R := hR v ▸ E.int v
  rw [d.deg_sigmaTensor (hw v), ZeroEstimates.degree_eq_neg_sum_step_degrees2 d (E.fin v) hint, neg_neg]
  exact sum_fin_reindex_Ioc (fun a => d.deg ((E.z v).step a)) R

end NodeDegreeBounds

end ZetaTheory.Probabilistic
