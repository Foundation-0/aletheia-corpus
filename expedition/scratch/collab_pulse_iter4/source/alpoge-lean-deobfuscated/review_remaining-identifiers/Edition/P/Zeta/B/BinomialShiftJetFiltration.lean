/- Reading edition
Identifies symmetric powers of a unipotent shear with binomial matrices, shows binomial
actions respect truncation, and proves jet filtration membership depends only on an
initial segment of coordinates.
-/

module

public import P.Zeta.C.ConnectionMatrixDefinitions
public import P.Zeta.U.UniformRadiusIntegralNodeData
public import P.Auxiliary.L.LatticeOperationsOnSubmoduleSystems
public import P.Auxiliary.S.SymmetricPowerMatricesAndBranchSpaces
public import P.Auxiliary.F.FilteredWindowShiftRelations
public import P.Auxiliary.B.BlockProductsAndDimension
public import P.Auxiliary.C.CoordinateFiltrationsAndIntegerSteps

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic.NodeDegreeBounds.ConnectionBasis

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels Matrix Polynomial MetricCone ZetaTheory.Probabilistic ZetaTheory.Probabilistic.NodeDegreeBounds

variable {A : ArithmeticModel} {k : ℕ}

theorem inv_cast_shift_split_coordinate (c : ℤ) : (intMatrixCast ℚ (shear6 c))⁻¹ = !![1, (c : ℚ); 0, 1] := by
  apply Matrix.inv_eq_left_inv
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shear6, intMatrixCast, Matrix.mul_apply, Fin.sum_univ_two]

theorem symPowMatrix_shear_eq_binomial (c : ℤ) (e : ℕ) : symPowMatrix !![1, (c : ℚ); 0, 1] e = intMatrixCast ℚ (taylorMatrix c e) := by
  ext m n
  rw [FourPointHeights.symPowMatrix_triangular_apply]
  simp [taylorMatrix, intMatrixCast]

theorem binomial_action_castLE {W : Type*} [AddCommGroup W] [Module ℚ W] (c : ℤ) {N d : ℕ} (hd : d < N) (y : Fin N → W)
    (hy : ∀ n : Fin N, d < n → y n = 0) (m : Fin (d + 1)) :
    act2 W (intMatrixCast ℚ (taylorMatrix c N)) y (Fin.castLE hd m) =
      act2 W (intMatrixCast ℚ (taylorMatrix c (d + 1))) (fun n => y (Fin.castLE hd n)) m := by
  rw [AuxiliaryTheory.arithmeticAction_apply, AuxiliaryTheory.arithmeticAction_apply,
    ← Finset.sum_subset (Finset.subset_univ (Finset.univ.map (Fin.castLEEmb hd))), Finset.sum_map]
  · simp [taylorMatrix, intMatrixCast]
  · intro n _ hn
    have hdn : d < (n : ℕ) := by
      by_contra h
      exact hn (Finset.mem_map.2 ⟨⟨n, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [hy n hdn]

theorem binomial_action_eq_zero_above {W : Type*} [AddCommGroup W] [Module ℚ W] (c : ℤ) {N d : ℕ} (y : Fin N → W)
    (hy : ∀ n : Fin N, d < n → y n = 0) (m : Fin N) (hm : d < (m : ℕ)) :
    act2 W (intMatrixCast ℚ (taylorMatrix c N)) y m = 0 := by
  rw [AuxiliaryTheory.arithmeticAction_apply]
  refine Finset.sum_eq_zero fun n _ => ?_
  by_cases h : d < (n : ℕ)
  · simp [hy n h]
  · simp [taylorMatrix, intMatrixCast, Nat.choose_eq_zero_of_lt (show (n : ℕ) < m by omega)]

theorem mem_sections_iff_forall (E : IntegralSupportData A k) (node : Fin k → ℤ) (hg : ∀ v, E.mappedLift v = shear6 (node v)) {R : ℕ}
    (hR : ∀ v, E.R v = R) (e : ℕ) (y : Fin e → A.M.W) :
    y ∈ (E.sectionSubmodule e).1 ↔ ∀ v (m : Fin e),
      (fun _ : Unit => act2 A.M.W (intMatrixCast ℚ (taylorMatrix (node v) e)) y m) ∈ ((E.z v).step ((R : ℝ) - (m : ℕ))).1 := by
  rw [FourPointHeights.sections_eq_iInf_branchSpace, LocalModels.Truncation.mem_iInf_iff]
  refine forall_congr' fun v => ?_
  rw [FourPointHeights.branchSpace, LocalModels.BoundedSubmoduleSystem.map_symPow_eq_comap_inv (E.det v), SubmoduleModel.Sub.mem_comap2, FourPointHeights.stepProductSub,
    LocalModels.mem_sigmaTensor_iff, hR v, E.cast v, hg v, inv_cast_shift_split_coordinate, symPowMatrix_shear_eq_binomial]

theorem mem_jetFiltration_iff_truncated (E : IntegralSupportData A k) (node : Fin k → ℤ) (hg : ∀ v, E.mappedLift v = shear6 (node v)) {R : ℕ}
    (hR : ∀ v, E.R v = R) {N d : ℕ} (hd : d < N) (y : Fin N → A.M.W) (hy : ∀ n : Fin N, d < n → y n = 0) :
    y ∈ (E.sectionSubmodule N).1 ↔ (fun m : Fin (d + 1) => y (Fin.castLE hd m)) ∈ (E.sectionSubmodule (d + 1)).1 := by
  rw [mem_sections_iff_forall E node hg hR, mem_sections_iff_forall E node hg hR]
  refine forall_congr' fun v => ⟨fun h m => ?_, fun h m => ?_⟩
  · have hm := h (Fin.castLE hd m)
    rwa [binomial_action_castLE _ hd y hy] at hm
  · by_cases hmLe8 : (m : ℕ) ≤ d
    · have hm := h ⟨m, by omega⟩
      rw [← binomial_action_castLE _ hd y hy] at hm
      exact hm
    · rw [binomial_action_eq_zero_above _ y hy m (by omega)]
      exact zero_mem _


end ZetaTheory.Probabilistic.NodeDegreeBounds.ConnectionBasis
