/- Reading edition
Shows lower-triangular rational matrices preserve the jet space, that lower-triangular
matrices with nonzero diagonal have lower-triangular left inverses, and identifies the
projected image of the main subspace.
-/

module

public import P.Zeta.U.UniformRadiusIntegralNodeData
public import P.Zeta.T.TorsionVanishingForNodeProducts
public import P.Zeta.B.BinomialShiftInverses
public import P.Zeta.N.NodeCofactorTriangularity

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic.TriangularJets

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels Matrix Polynomial

variable {A : ArithmeticModel} {k : ℕ}

theorem action_lowerTriangular_mem_jetSpace (z : A.M.F) (R : ℕ) (U : Matrix (Fin (2 * R)) (Fin (2 * R)) ℚ)
    (hU : ∀ i j, i < j → U i j = 0) (x : Fin (2 * R) → A.M.W) (hx : x ∈ (jetStepSpace z R).1) :
    act2 A.M.W U x ∈ (jetStepSpace z R).1 := by
  unfold jetStepSpace at hx ⊢
  rw [LocalModels.mem_sigmaTensor_iff] at hx ⊢
  intro i
  have e : (fun _ : Unit => act2 A.M.W U x i) = ∑ j, U i j • (fun _ : Unit => x j) := by
    funext _
    simp [arithmeticAction_apply, Finset.sum_apply]
  rw [e]
  refine Submodule.sum_mem _ fun j _ => ?_
  by_cases hij : i < j
  · rw [hU i j hij, zero_smul]
    exact Submodule.zero_mem _
  · have hle : ((R : ℝ) - (i : ℕ)) ≤ (R : ℝ) - (j : ℕ) := by
      have : (j : ℕ) ≤ (i : ℕ) := not_lt.mp hij
      have : ((j : ℕ) : ℝ) ≤ ((i : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    exact Submodule.smul_mem _ _ (SubmoduleModel.Sub.le_iff_mem.mp (z.anti hle) _ (hx j))

theorem exists_lowerTriangular_left_inv {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (hM : ∀ i j, i < j → M i j = 0)
    (hd : ∀ i, M i i ≠ 0) : ∃ U : Matrix (Fin n) (Fin n) ℚ, (∀ i j, i < j → U i j = 0) ∧ U * M = 1 := by
  have hB : M.BlockTriangular OrderDual.toDual := fun i j h => hM i j (OrderDual.toDual_lt_toDual.mp h)
  have hDetIsUnit : IsUnit M.det := by
    rw [Matrix.det_of_lowerTriangular M hB]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => hd i)
  letI := M.invertibleOfIsUnitDet hDetIsUnit
  refine ⟨M⁻¹, fun i j hij => ?_, Matrix.nonsing_inv_mul M hDetIsUnit⟩
  exact Matrix.blockTriangular_inv_of_blockTriangular hB (OrderDual.toDual_lt_toDual.mpr hij)

theorem map_projector_S_eq (F : UniformNodeData A k) :
    (F.S.map (intMatrixCast ℚ F.nodeInterpolationMatrix) : A.M.Sub (Fin (k * (2 * F.radius8)))) = F.E.sectionSubmodule (k * (2 * F.radius8)) := by
  have castMatrix_mul : ∀ {m n o : Type} [Fintype n] (P : Matrix m n ℤ) (Q : Matrix n o ℤ),
      intMatrixCast ℚ (P * Q) = intMatrixCast ℚ P * intMatrixCast ℚ Q := fun P Q => by
    ext i j
    simp [intMatrixCast, Matrix.mul_apply]
  have castMatrix_selectionMatrix : ∀ v : Fin k,
      intMatrixCast ℚ (selectionMatrix ℤ fun j : Fin (2 * F.radius8) => (j, v)) = selectionMatrix ℚ fun j : Fin (2 * F.radius8) => (j, v) := by
    intro v
    ext i j
    simp only [intMatrixCast, Matrix.map_apply, selectionMatrix]
    split_ifs <;> simp
  have hs : ∀ c : ℤ, intMatrixCast ℚ (ZetaTheory.Probabilistic.shear6 c) = !![1, -(c : ℚ); 0, 1] := by
    intro c
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ZetaTheory.Probabilistic.shear6, intMatrixCast]
  have hG : F.E.sectionSubmodule (k * (2 * F.radius8)) = ⨅ v, (jetStepSpace (F.E.z v) F.radius8).comap2
      (intMatrixCast ℚ (ZetaTheory.Probabilistic.StackedRelative.binomShiftMatrix (F.node v) (2 * F.radius8) (k * (2 * F.radius8)))) := by
    rw [LocalModels.Data2.sections_eq_iInf_jet_comap]
    refine iInf_congr fun v => ?_
    rw [F.radius_eq v, F.E.cast v, F.mappedLift_eq v, hs, ZetaTheory.Probabilistic.StackedRelative.cast_binomShift_eq_truncInv]
  obtain ⟨L, hL⟩ := ZetaTheory.Probabilistic.TorsionVanishing.exists_left_inverse_adjointProjector F
  have hR : intMatrixCast ℚ F.nodeInterpolationMatrix * L = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv
      ((finCongr (Nat.mul_comm k (2 * F.radius8))).trans finProdFinEquiv.symm).symm).mp hL
  choose T hRightAux hLimitDegreeBound hLimitMem2 using fun v => ZetaTheory.Probabilistic.NodeTriangular.exists_lowerTriangular_factorization F v
  have hNodeMatrixProduct : ∀ v, intMatrixCast ℚ (ZetaTheory.Probabilistic.StackedRelative.binomShiftMatrix (F.node v) (2 * F.radius8) (k * (2 * F.radius8))) *
      intMatrixCast ℚ F.nodeInterpolationMatrix = intMatrixCast ℚ (T v) * selectionMatrix ℚ (fun j : Fin (2 * F.radius8) => (j, v)) := by
    intro v
    rw [← castMatrix_mul, hLimitMem2 v, castMatrix_mul, castMatrix_selectionMatrix]
  have hTLowerTriangular : ∀ v (i j : Fin (2 * F.radius8)), i < j → intMatrixCast ℚ (T v) i j = 0 := by
    intro v i j hij
    simp [intMatrixCast, hRightAux v i j hij]
  rw [hG]
  apply le_antisymm
  · refine le_iInf fun v => ?_
    rw [SubmoduleModel.Sub.le_iff_mem]
    intro y hy
    obtain ⟨x, hx, rfl⟩ := SubmoduleModel.Sub.mem_map2.mp hy
    rw [SubmoduleModel.Sub.mem_comap2, ← arithmeticAction_mul_apply, hNodeMatrixProduct v, arithmeticAction_mul_apply, arithmeticAction_selection_apply]
    rw [UniformNodeData.S, SubmoduleModel.Sub.mem_pi2] at hx
    exact action_lowerTriangular_mem_jetSpace _ _ _ (hTLowerTriangular v) _ (hx v)
  · rw [SubmoduleModel.Sub.le_iff_mem]
    intro y hy
    refine SubmoduleModel.Sub.mem_map2.mpr ⟨act2 A.M.W L y, ?_, by rw [← arithmeticAction_mul_apply, hR, arithmeticAction_one_apply]⟩
    rw [UniformNodeData.S, SubmoduleModel.Sub.mem_pi2]
    intro v
    have hyv := SubmoduleModel.Sub.mem_comap2.mp (SubmoduleModel.Sub.le_iff_mem.mp (iInf_le _ v) y hy)
    have hy' : y = act2 A.M.W (intMatrixCast ℚ F.nodeInterpolationMatrix) (act2 A.M.W L y) := by rw [← arithmeticAction_mul_apply, hR, arithmeticAction_one_apply]
    rw [hy', ← arithmeticAction_mul_apply, hNodeMatrixProduct v, arithmeticAction_mul_apply, arithmeticAction_selection_apply] at hyv
    obtain ⟨U, hUSpec, hUAux⟩ := exists_lowerTriangular_left_inv (intMatrixCast ℚ (T v)) (hTLowerTriangular v) fun i => by
      simp only [intMatrixCast, Matrix.map_apply, hLimitDegreeBound v i]
      exact_mod_cast pow_ne_zero _ (ZetaTheory.Probabilistic.TorsionVanishing.eval_ne_zero2 F v)
    have h := action_lowerTriangular_mem_jetSpace _ _ U hUSpec _ hyv
    rwa [← arithmeticAction_mul_apply, hUAux, arithmeticAction_one_apply] at h

end ZetaTheory.Probabilistic.TriangularJets
