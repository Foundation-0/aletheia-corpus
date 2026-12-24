/- Reading edition
Factors truncated row kernels through products of linear polynomials, identifies each row
image with a jet map at a discriminant point, and telescopes torsion contributions to
express their total sum explicitly.
-/

module

public import P.Zeta.R.RowVanishingPolynomialFactorization
public import P.Zeta.T.TorsionVanishingForNodeProducts
public import P.Zeta.T.TriangularJetSpaceInvariance
public import P.Zeta.D.DiagonalRationalVolume
public import P.Auxiliary.S.SymmetricPowerGenericFiber
public import P.Auxiliary.S.SectionDegreeAndReductionEstimates
public import P.Auxiliary.B.BlockDiagonalAndJointVolumeBounds

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels Matrix Polynomial MetricCone

namespace UniformNodeData

variable {A : ArithmeticModel} {k : ℕ} (F : UniformNodeData A k)

def pivotScale (a : ℕ) (c : Fin k) (n : ℕ) : ℝ :=
  (a : ℝ) ^ (2 * n + 1 - n / k) *
    (∏ m ∈ (Finset.range n).filter (fun m => F.cyclicNodeIndex c m ≠ F.cyclicNodeIndex c n),
      |((F.node (F.cyclicNodeIndex c n) - F.node (F.cyclicNodeIndex c m) : ℤ) : ℝ)|) *
    ∏ v, |((F.u a (F.cyclicNodeIndex c n) v : ℤ) : ℝ)| ^ (-((2 * F.radius8 : ℕ) : ℤ))

theorem exists_pivot_scale_row_eq {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k)
    (n : Fin (k * (2 * F.radius8))) {coeffMatrix7 : Matrix (Fin (2 * F.radius8) × Fin k) (Fin (k * (2 * F.radius8))) ℚ}
    (hPQ : (intMatrixCast ℚ F.nodeInterpolationMatrix * F.extendedDegree a) * coeffMatrix7 = 1) : ∃ lam : ℚ,
      |lam| = (a : ℚ) ^ (2 * (n : ℕ) + 1 - ((n : ℕ) / k)) *
          (∏ m ∈ (Finset.range n).filter (fun m => F.cyclicNodeIndex c m ≠ F.cyclicNodeIndex c n),
            |((F.node (F.cyclicNodeIndex c n) - F.node (F.cyclicNodeIndex c m) : ℤ) : ℚ)|) *
          ∏ v, |((F.u a (F.cyclicNodeIndex c n) v : ℤ) : ℚ)| ^ (-((2 * F.radius8 : ℕ) : ℤ)) ∧ lam ≠ 0 ∧
      F.binomialSingleRow a c n * coeffMatrix7 *
          multMatrix (∏ m ∈ Finset.range n, F.shiftedNodeLinearPoly a c m) (k * (2 * F.radius8) - n) (k * (2 * F.radius8)) =
        lam • evalRow (F.rationalShiftedPoint a (F.cyclicNodeIndex c n)) (k * (2 * F.radius8) - n) ∧
      F.binomialPrefixMatrix a c n * coeffMatrix7 *
          multMatrix (∏ m ∈ Finset.range n, F.shiftedNodeLinearPoly a c m) (k * (2 * F.radius8) - n) (k * (2 * F.radius8)) = 0 := by
  obtain ⟨lam, hLamLowerBound, hRowEq2⟩ := F.exists_pivot_row_value ha hu c n
  have hLamNeZero : lam ≠ 0 := by
    rw [← abs_pos, hLamLowerBound]
    refine mul_pos (mul_pos (pow_pos (by exact_mod_cast (show 0 < a by omega)) _)
      (Finset.prod_pos fun m hm => ?_))
      (Finset.prod_pos fun v _ => zpow_pos (abs_pos.mpr (Int.cast_ne_zero.mpr (hu _ v))) _)
    rw [abs_pos, Int.cast_ne_zero, sub_ne_zero]
    exact fun h => (Finset.mem_filter.mp hm).2 (F.inj h).symm
  refine ⟨lam, hLamLowerBound, hLamNeZero, Matrix.ext_iff_mulVec.mpr fun f => ?_, Matrix.ext_iff_mulVec.mpr fun f => ?_⟩
  · have key := hRowEq2 f (coeffMatrix7 *ᵥ (multMatrix (∏ m ∈ Finset.range n, F.shiftedNodeLinearPoly a c m) (k * (2 * F.radius8) - n)
      (k * (2 * F.radius8)) *ᵥ f)) (by rw [Matrix.mulVec_mulVec, hPQ, Matrix.one_mulVec])
    funext u
    cases u
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Pi.smul_apply,
      smul_eq_mul, ← key.2]
    rfl
  · have key := hRowEq2 f (coeffMatrix7 *ᵥ (multMatrix (∏ m ∈ Finset.range n, F.shiftedNodeLinearPoly a c m) (k * (2 * F.radius8) - n)
      (k * (2 * F.radius8)) *ᵥ f)) (by rw [Matrix.mulVec_mulVec, hPQ, Matrix.one_mulVec])
    funext m
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.zero_mulVec, Pi.zero_apply]
    by_cases hm : (m : ℕ) < n
    · rw [← key.1 m hm]
      simp only [Matrix.mulVec, dotProduct, UniformNodeData.binomialPrefixMatrix, Matrix.of_apply, if_pos hm]
    · simp only [Matrix.mulVec, dotProduct, UniformNodeData.binomialPrefixMatrix, Matrix.of_apply, if_neg hm, zero_mul,
        Finset.sum_const_zero]

theorem exists_complement_factorization {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k) {n : ℕ}
    (hn : n ≤ k * (2 * F.radius8)) :
    ∃ (G : Matrix (Fin (k * (2 * F.radius8) - n)) (Fin (k * (2 * F.radius8))) ℚ)
      (H : Matrix (Fin (k * (2 * F.radius8))) (Fin (k * (2 * F.radius8))) ℚ),
      G * multMatrix (∏ m ∈ Finset.range n, F.shiftedNodeLinearPoly a c m) (k * (2 * F.radius8) - n) (k * (2 * F.radius8)) = 1 ∧
      (1 - multMatrix (∏ m ∈ Finset.range n, F.shiftedNodeLinearPoly a c m) (k * (2 * F.radius8) - n) (k * (2 * F.radius8)) * G) *
        (intMatrixCast ℚ F.nodeInterpolationMatrix * F.extendedDegree a) = H * F.binomialPrefixMatrix a c n := by
  obtain ⟨s, hs⟩ := TorsionVanishing.exists_left_inverse_multMatrix_prod F (a := a) c n (k * (2 * F.radius8) - n)
    (k * (2 * F.radius8)) (by omega)
  have hG : intMatrixCast ℚ s *
      multMatrix (∏ m ∈ Finset.range n, F.shiftedNodeLinearPoly a c m) (k * (2 * F.radius8) - n) (k * (2 * F.radius8)) = 1 := by
    rw [← TorsionVanishing.cast_multMatrix_prod_linearFactor, ← MatrixAndDegreeTheory.intMatrixCast_mul, hs, MatrixAndDegreeTheory.intMatrixCast_one]
  obtain ⟨H, hH⟩ := TorsionVanishing.exists_factor_of_ker_le (F.binomialPrefixMatrix a c n)
    ((1 - multMatrix (∏ m ∈ Finset.range n, F.shiftedNodeLinearPoly a c m) (k * (2 * F.radius8) - n) (k * (2 * F.radius8)) *
      intMatrixCast ℚ s) * (intMatrixCast ℚ F.nodeInterpolationMatrix * F.extendedDegree a)) fun x hx => by
    obtain ⟨f, hf⟩ := F.exists_factor_of_prefix_vanish ha hu c hn x fun m hm => by
      have := congrFun hx m
      simpa [UniformNodeData.binomialPrefixMatrix, Matrix.mulVec, dotProduct, hm] using this
    rw [← Matrix.mulVec_mulVec, hf, Matrix.mulVec_mulVec, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_assoc, hG, Matrix.mul_one, sub_self, Matrix.zero_mulVec]
  exact ⟨intMatrixCast ℚ s, H, hG, hH⟩

theorem kernel_le_map_poly_product {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k) {n : ℕ}
    (hn : n ≤ k * (2 * F.radius8)) {coeffMatrix7 : Matrix (Fin (2 * F.radius8) × Fin k) (Fin (k * (2 * F.radius8))) ℚ}
    (hQP : coeffMatrix7 * (intMatrixCast ℚ F.nodeInterpolationMatrix * F.extendedDegree a) = 1) :
    (SubmoduleModel.Sub.comap2 (F.binomialPrefixMatrix a c n) ⊥ : A.M.Sub (Fin (2 * F.radius8) × Fin k)) ≤
      SubmoduleModel.Sub.map (coeffMatrix7 * multMatrix (∏ m ∈ Finset.range n, F.shiftedNodeLinearPoly a c m) (k * (2 * F.radius8) - n)
        (k * (2 * F.radius8))) ⊤ := by
  obtain ⟨G, H, -, hH⟩ := exists_complement_factorization F ha hu c hn
  rw [SubmoduleModel.Sub.le_iff_mem]
  intro x hx
  rw [SubmoduleModel.Sub.mem_comap2, SubmoduleModel.Sub.mem_bot2] at hx
  have h1 : act2 A.M.W (intMatrixCast ℚ F.nodeInterpolationMatrix * F.extendedDegree a) x =
      act2 A.M.W (multMatrix (∏ m ∈ Finset.range n, F.shiftedNodeLinearPoly a c m) (k * (2 * F.radius8) - n) (k * (2 * F.radius8)) * G)
        (act2 A.M.W (intMatrixCast ℚ F.nodeInterpolationMatrix * F.extendedDegree a) x) := by
    have h2 := congrArg (act2 A.M.W H) hx
    rw [map_zero, ← arithmeticAction_mul_apply, ← hH, arithmeticAction_mul_apply, arithmeticAction_sub_apply, arithmeticAction_one_apply] at h2
    exact sub_eq_zero.mp h2
  refine SubmoduleModel.Sub.mem_map2.mpr ⟨act2 A.M.W (G * (intMatrixCast ℚ F.nodeInterpolationMatrix * F.extendedDegree a)) x, SubmoduleModel.Sub.mem_top2 _, ?_⟩
  rw [arithmeticAction_mul_apply coeffMatrix7, arithmeticAction_mul_apply G, ← arithmeticAction_mul_apply _ G, ← h1, ← arithmeticAction_mul_apply coeffMatrix7, hQP, arithmeticAction_one_apply]

theorem kernel_filtration_eq_inf_map {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k) (n : Fin (k * (2 * F.radius8)))
    {coeffMatrix7 : Matrix (Fin (2 * F.radius8) × Fin k) (Fin (k * (2 * F.radius8))) ℚ}
    (hQP : coeffMatrix7 * (intMatrixCast ℚ F.nodeInterpolationMatrix * F.extendedDegree a) = 1) (hPQ : (intMatrixCast ℚ F.nodeInterpolationMatrix * F.extendedDegree a) * coeffMatrix7 = 1) :
    F.restrictedKernel a c n = F.S ⊓ SubmoduleModel.Sub.map (coeffMatrix7 * multMatrix (∏ m ∈ Finset.range n, F.shiftedNodeLinearPoly a c m)
      (k * (2 * F.radius8) - n) (k * (2 * F.radius8))) ⊤ := by
  obtain ⟨lam, -, -, -, hb⟩ := exists_pivot_scale_row_eq F ha hu c n hPQ
  unfold UniformNodeData.restrictedKernel
  congr 1
  refine le_antisymm (kernel_le_map_poly_product F ha hu c n.2.le hQP) ?_
  rw [SubmoduleModel.Sub.map_le_iff_le_comap2, SubmoduleModel.Sub.comap_comap2, ← Matrix.mul_assoc, hb, SubmoduleModel.Sub.comap_zero2]

theorem kernel_filtration_map_eq {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k) (n : Fin (k * (2 * F.radius8)))
    {coeffMatrix7 : Matrix (Fin (2 * F.radius8) × Fin k) (Fin (k * (2 * F.radius8))) ℚ}
    (hQP : coeffMatrix7 * (intMatrixCast ℚ F.nodeInterpolationMatrix * F.extendedDegree a) = 1) (hPQ : (intMatrixCast ℚ F.nodeInterpolationMatrix * F.extendedDegree a) * coeffMatrix7 = 1) :
    (F.restrictedKernel a c n).map (intMatrixCast ℚ F.nodeInterpolationMatrix * F.extendedDegree a) = (F.E.sectionSubmodule (k * (2 * F.radius8) - n)).map
      (multMatrix (∏ m ∈ Finset.range n, F.shiftedNodeLinearPoly a c m) (k * (2 * F.radius8) - n) (k * (2 * F.radius8))) := by
  have hn := n.2
  have e1 : (F.S.map (intMatrixCast ℚ F.nodeInterpolationMatrix * F.extendedDegree a) : A.M.Sub (Fin (k * (2 * F.radius8)))) =
      F.E.sectionSubmodule (k * (2 * F.radius8)) := by
    rw [← SubmoduleModel.Sub.map_map2, TorsionVanishing.map_extendedDegree_eq F ha, TriangularJets.map_projector_S_eq]
  have e2 : (SubmoduleModel.Sub.map (coeffMatrix7 * multMatrix (∏ m ∈ Finset.range n, F.shiftedNodeLinearPoly a c m) (k * (2 * F.radius8) - n)
      (k * (2 * F.radius8))) ⊤).map (intMatrixCast ℚ F.nodeInterpolationMatrix * F.extendedDegree a) = SubmoduleModel.Sub.map (multMatrix (∏ m ∈ Finset.range n,
        F.shiftedNodeLinearPoly a c m) (k * (2 * F.radius8) - n) (k * (2 * F.radius8))) (⊤ : A.M.Sub (Fin (k * (2 * F.radius8) - n))) := by
    rw [SubmoduleModel.Sub.map_map2, ← Matrix.mul_assoc, hPQ, Matrix.one_mul]
  have hAbsLamEq := TorsionVanishing.comap_product_sections_eq F ha hu c n (k * (2 * F.radius8) - n) (k * (2 * F.radius8)) (by omega)
  rw [kernel_filtration_eq_inf_map F ha hu c n hQP hPQ, SubmoduleModel.Sub.map_eq_comap_of_inverse hPQ hQP, SubmoduleModel.Sub.comap_inf2,
    ← SubmoduleModel.Sub.map_eq_comap_of_inverse hPQ hQP, ← SubmoduleModel.Sub.map_eq_comap_of_inverse hPQ hQP, e1, e2, ← hAbsLamEq, SubmoduleModel.Sub.map_comap_eq2,
    inf_comm]

theorem kernel_filtration_succ_eq (a : ℕ) (c : Fin k) (n : Fin (k * (2 * F.radius8))) :
    F.restrictedKernel a c ((n : ℕ) + 1) = F.restrictedKernel a c n ⊓ SubmoduleModel.Sub.comap2 (F.binomialSingleRow a c n) ⊥ := by
  have key : ∀ (j : ℕ) (x : Fin (2 * F.radius8) × Fin k → A.M.W), act2 A.M.W (F.binomialPrefixMatrix a c j) x = 0 ↔
      ∀ m : Fin (k * (2 * F.radius8)), (m : ℕ) < j → act2 A.M.W (F.binomialRowFactor a c) x m = 0 := by
    intro j x
    rw [funext_iff]
    refine forall_congr' fun m => ?_
    by_cases hm : (m : ℕ) < j
    · simp only [arithmeticAction_apply, UniformNodeData.binomialPrefixMatrix, Matrix.of_apply, if_pos hm, Pi.zero_apply]
      exact ⟨fun h _ => h, fun h => h hm⟩
    · simp only [arithmeticAction_apply, UniformNodeData.binomialPrefixMatrix, Matrix.of_apply, if_neg hm, zero_smul,
        Finset.sum_const_zero, Pi.zero_apply]
      exact ⟨fun _ h => absurd h hm, fun _ => trivial⟩
  have hBlockEntry : ∀ x : Fin (2 * F.radius8) × Fin k → A.M.W,
      act2 A.M.W (F.binomialSingleRow a c n) x = 0 ↔ act2 A.M.W (F.binomialRowFactor a c) x n = 0 := by
    intro x
    simp only [funext_iff, Unique.forall_iff, Pi.zero_apply, arithmeticAction_apply, UniformNodeData.binomialSingleRow, Matrix.of_apply]
  unfold UniformNodeData.restrictedKernel
  rw [inf_assoc]
  congr 1
  ext x
  simp only [SubmoduleModel.Sub.mem_inf2, SubmoduleModel.Sub.mem_comap2, SubmoduleModel.Sub.mem_bot2, key, hBlockEntry]
  constructor
  · intro h
    exact ⟨fun m hm => h m (by omega), h n (by omega)⟩
  · rintro ⟨h1, h2⟩ m hm
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | hm
    · exact h1 m hm
    · rw [show m = n from Fin.ext hm]
      exact h2

theorem discriminant_point_adapted {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (w : Fin k) :
    F.E.IsAdapted (intPairToRat (F.point2 a w)) := by
  have h := TorsionVanishing.isAdapted_scaled_node F ha hu w (s := 1) one_ne_zero
  simpa [intPairToRat, UniformNodeData.point2] using h

theorem row_image_eq_jet_map {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k)
    (n : Fin (k * (2 * F.radius8))) :
    ((F.restrictedKernel a c n).map (F.binomialSingleRow a c n) : A.M.Sub Unit) =
      (F.E.sectionSubmodule (k * (2 * F.radius8) - n)).map (evalRow (intPairToRat (F.point2 a (F.cyclicNodeIndex c n))) (k * (2 * F.radius8) - n)) := by
  obtain ⟨coeffMatrix7, hQP, hPQ⟩ := TorsionVanishing.exists_two_sided_inverse F ha
  obtain ⟨lam, -, hLamNeZero, hRowEq2, -⟩ := exists_pivot_scale_row_eq F ha hu c n hPQ
  calc ((F.restrictedKernel a c n).map (F.binomialSingleRow a c n) : A.M.Sub Unit)
      = (F.E.sectionSubmodule (k * (2 * F.radius8) - n)).map (evalRow (F.rationalShiftedPoint a (F.cyclicNodeIndex c n)) (k * (2 * F.radius8) - n)) := by
        rw [show F.binomialSingleRow a c n = F.binomialSingleRow a c n * coeffMatrix7 * (intMatrixCast ℚ F.nodeInterpolationMatrix * F.extendedDegree a) by
            rw [Matrix.mul_assoc, hQP, Matrix.mul_one], ← SubmoduleModel.Sub.map_map2,
          kernel_filtration_map_eq F ha hu c n hQP hPQ, SubmoduleModel.Sub.map_map2, hRowEq2,
          SubmoduleModel.Sub.map_smul_of_isUnit (IsUnit.mk0 lam hLamNeZero)]
    _ = _ := rfl

theorem row_image_eq_step_and_dim {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k) (n : Fin (k * (2 * F.radius8))) :
    ((F.restrictedKernel a c n).map (F.binomialSingleRow a c n) : A.M.Sub Unit) =
        (F.E.eval2 (intPairToRat (F.point2 a (F.cyclicNodeIndex c n)))).step ((F.E.degree2 : ℝ) - (((k * (2 * F.radius8)) - n - 1 : ℕ) : ℝ)) ∧
      FiniteRankModel.size2 ((F.restrictedKernel a c n).map (F.binomialSingleRow a c n) : A.M.Sub Unit) = F.E.rho2 ((k * (2 * F.radius8)) - n) := by
  have hp := discriminant_point_adapted F ha hu (F.cyclicNodeIndex c n)
  have hidx : F.E.stepIndex ((F.E.degree2 : ℝ) - (((k * (2 * F.radius8)) - n - 1 : ℕ) : ℝ)) = k * (2 * F.radius8) - n := by
    have hn := n.2
    unfold LocalModels.Data2.stepIndex
    rw [show ((F.E.degree2 : ℝ) - (((k * (2 * F.radius8)) - n - 1 : ℕ) : ℝ)) =
        (((F.E.degree2 : ℤ) - ((k * (2 * F.radius8) - n - 1 : ℕ) : ℤ) : ℤ) : ℝ) by push_cast; ring,
      Int.ceil_intCast]
    omega
  refine ⟨?_, ?_⟩
  · rw [row_image_eq_jet_map F ha hu c n, F.E.eval_step_eq_map hp, hidx]
  · rw [row_image_eq_jet_map F ha hu c n, F.E.dim_eval_eq_dimensionIncrement hp]

theorem torsion_row_telescope (d : DegreeTheory A) {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k)
    {coeffMatrix7 : Matrix (Fin (2 * F.radius8) × Fin k) (Fin (k * (2 * F.radius8))) ℚ}
    (hQP : coeffMatrix7 * (intMatrixCast ℚ F.nodeInterpolationMatrix * F.extendedDegree a) = 1) (hPQ : (intMatrixCast ℚ F.nodeInterpolationMatrix * F.extendedDegree a) * coeffMatrix7 = 1)
    (n : Fin (k * (2 * F.radius8))) :
    tor d (F.restrictedKernel a c n) (F.binomialSingleRow a c n) =
      tor d (F.restrictedKernel a c n) (intMatrixCast ℚ F.nodeInterpolationMatrix * F.extendedDegree a) - tor d (F.restrictedKernel a c ((n : ℕ) + 1)) (intMatrixCast ℚ F.nodeInterpolationMatrix * F.extendedDegree a) +
        (F.E.rho2 ((k * (2 * F.radius8)) - n) * Real.log (F.pivotScale a c n) +
          A.tau2 (evalRow (F.point2 a (F.cyclicNodeIndex c n)) ((k * (2 * F.radius8)) - n)) (F.E.sectionSubmodule ((k * (2 * F.radius8)) - n))) := by
  have hn := n.2
  obtain ⟨lam, hLamLowerBound, hLamNeZero, hRowEq2, -⟩ := exists_pivot_scale_row_eq F ha hu c n hPQ
  have hp : F.E.IsAdapted (F.rationalShiftedPoint a (F.cyclicNodeIndex c n)) := discriminant_point_adapted F ha hu (F.cyclicNodeIndex c n)
  have hW : A.Generated (F.restrictedKernel a c n) := generated_inf (TorsionVanishing.generated_node_submodule F) (generated_comap _ generated_bot)
  have hG : A.Generated (F.E.sectionSubmodule (k * (2 * F.radius8) - n)) := generated_sections_of_finite_basic F.E.toData2 F.E.fin _
  have t1 := tor_mul d hW (intMatrixCast ℚ F.nodeInterpolationMatrix * F.extendedDegree a) (F.binomialSingleRow a c n * coeffMatrix7)
  rw [show F.binomialSingleRow a c n * coeffMatrix7 * (intMatrixCast ℚ F.nodeInterpolationMatrix * F.extendedDegree a) = F.binomialSingleRow a c n by
      rw [Matrix.mul_assoc, hQP, Matrix.mul_one], ← kernel_filtration_succ_eq F a c n,
    kernel_filtration_map_eq F ha hu c n hQP hPQ] at t1
  have t2 := tor_mul d hG (multMatrix (∏ m ∈ Finset.range n, F.shiftedNodeLinearPoly a c m) (k * (2 * F.radius8) - n)
    (k * (2 * F.radius8))) (F.binomialSingleRow a c n * coeffMatrix7)
  have hRankBound := TorsionVanishing.tor_multMatrix_prod_eq_zero F d (a := a) c n (k * (2 * F.radius8) - n) (k * (2 * F.radius8)) (by omega) hG
  have hRankBoundAux := TorsionVanishing.tor_multMatrix_prod_eq_zero F d (a := a) c n (k * (2 * F.radius8) - n) (k * (2 * F.radius8)) (by omega)
    (generated_inf hG (generated_comap (F.binomialSingleRow a c n * coeffMatrix7 * multMatrix (∏ m ∈ Finset.range n, F.shiftedNodeLinearPoly a c m)
      (k * (2 * F.radius8) - n) (k * (2 * F.radius8))) generated_bot))
  have e1 : tor d (F.E.sectionSubmodule (k * (2 * F.radius8) - n)) (F.binomialSingleRow a c n * coeffMatrix7 *
      multMatrix (∏ m ∈ Finset.range n, F.shiftedNodeLinearPoly a c m) (k * (2 * F.radius8) - n) (k * (2 * F.radius8))) =
        tor d (F.E.sectionSubmodule (k * (2 * F.radius8) - n)) (evalRow (F.rationalShiftedPoint a (F.cyclicNodeIndex c n)) (k * (2 * F.radius8) - n)) +
          F.E.rho2 (k * (2 * F.radius8) - n) * Real.log |(lam : ℝ)| := by
    rw [hRowEq2, TorsionVanishing.tor_smul_of_ne_zero d hG _ hLamNeZero, F.E.dim_eval_eq_dimensionIncrement hp]
  have e2 : tor d (F.E.sectionSubmodule (k * (2 * F.radius8) - n)) (evalRow (F.rationalShiftedPoint a (F.cyclicNodeIndex c n)) (k * (2 * F.radius8) - n)) =
      A.tau2 (evalRow (F.point2 a (F.cyclicNodeIndex c n)) (k * (2 * F.radius8) - n)) (F.E.sectionSubmodule (k * (2 * F.radius8) - n)) := by
    have h := tor_intMatrixCast_eq_tau d hG (evalRow (F.point2 a (F.cyclicNodeIndex c n)) (k * (2 * F.radius8) - n))
    rwa [IntegralEvaluation.cast_evalRow_rat] at h
  have hAbsLamEq : |(lam : ℝ)| = F.pivotScale a c n := by
    rw [← Rat.cast_abs, hLamLowerBound, UniformNodeData.pivotScale]
    push_cast
    ring
  rw [hAbsLamEq] at e1
  linarith

theorem torsion_diagonal_scale (d : DegreeTheory A) {a : ℕ} (ha : 1 ≤ a) :
    tor d F.S (F.extendedDegree a) = -(Real.log a * ∑ v, ∑ j : Fin (2 * F.radius8),
      ((2 * F.radius8 - j : ℕ) : ℝ) * FiniteRankModel.size2 ((F.E.z v).step ((F.radius8 : ℝ) - j))) := by
  have ha0 : (a : ℚ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  have hKernelEq : F.S ⊓ SubmoduleModel.Sub.comap2 (F.extendedDegree a) ⊥ = ⊥ := by
    refine le_antisymm (le_trans inf_le_right ?_) bot_le
    calc SubmoduleModel.Sub.comap2 (F.extendedDegree a) ⊥ ≤ SubmoduleModel.Sub.comap2 (F.extendedDegree a) (SubmoduleModel.Sub.comap2 (TorsionVanishing.degreeScaling F a) ⊥) :=
          SubmoduleModel.Sub.comap_mono2 _ bot_le
      _ = ⊥ := by rw [SubmoduleModel.Sub.comap_comap2, TorsionVanishing.scaling_mul_extendedDegree F ha, SubmoduleModel.Sub.comap_one]
  have hExtDegDiag : F.extendedDegree a = blockDiagonal fun _ : Fin k =>
      diagonal fun j : Fin (2 * F.radius8) => (a : ℚ) ^ (-((2 * F.radius8 - j : ℕ) : ℤ)) := by
    ext ⟨j, v⟩ ⟨j', v'⟩
    simp only [UniformNodeData.extendedDegree, diagonal_apply, blockDiagonal_apply, Prod.mk.injEq]
    by_cases hWitness : v = v' <;> by_cases hj : j = j' <;> simp [hWitness, hj]
  have hWitness : ∀ v, d.rationalVolume (jetStepSpace (F.E.z v) F.radius8)
      (diagonal fun j : Fin (2 * F.radius8) => (a : ℚ) ^ (-((2 * F.radius8 - j : ℕ) : ℤ))) =
      -(Real.log a * ∑ j : Fin (2 * F.radius8),
        ((2 * F.radius8 - j : ℕ) : ℝ) * FiniteRankModel.size2 ((F.E.z v).step ((F.radius8 : ℝ) - j))) := by
    intro v
    unfold jetStepSpace
    rw [DiagonalVolume.rationalVolume_diagonal_eq_sum d (fun i => (F.E.fin v).2 _) _ (fun j => zpow_ne_zero _ ha0),
      Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have haPos : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
    push_cast
    rw [abs_of_pos (zpow_pos haPos _), Real.log_zpow]
    push_cast
    ring
  have hvol : d.rationalVolume F.S (F.extendedDegree a) = -(Real.log a * ∑ v, ∑ j : Fin (2 * F.radius8),
      ((2 * F.radius8 - j : ℕ) : ℝ) * FiniteRankModel.size2 ((F.E.z v).step ((F.radius8 : ℝ) - j))) := by
    rw [hExtDegDiag]
    unfold UniformNodeData.S
    rw [FourPointHeights.rationalVolume_stack_blockDiagonal d (fun v => by unfold jetStepSpace; exact generated_sigma_tensor2 fun i => (F.E.fin v).2 _),
      Finset.sum_congr rfl fun v _ => hWitness v, Finset.sum_neg_distrib, Finset.mul_sum]
  unfold tor
  rw [hKernelEq, TorsionVanishing.map_extendedDegree_eq F ha, d.deg_bot, hvol]
  ring

theorem torsion_row_sum_eq (d : DegreeTheory A) {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k) :
    ∑ n : Fin (k * (2 * F.radius8)), tor d (F.restrictedKernel a c n) (F.binomialSingleRow a c n) =
      A.tau2 F.nodeInterpolationMatrix F.S - Real.log a * ∑ v, ∑ j : Fin (2 * F.radius8),
          ((2 * F.radius8 - j : ℕ) : ℝ) * FiniteRankModel.size2 ((F.E.z v).step ((F.radius8 : ℝ) - j)) +
        ∑ n : Fin (k * (2 * F.radius8)), (F.E.rho2 ((k * (2 * F.radius8)) - n) * Real.log (F.pivotScale a c n) +
          A.tau2 (evalRow (F.point2 a (F.cyclicNodeIndex c n)) ((k * (2 * F.radius8)) - n)) (F.E.sectionSubmodule ((k * (2 * F.radius8)) - n))) := by
  obtain ⟨coeffMatrix7, hQP, hPQ⟩ := TorsionVanishing.exists_two_sided_inverse F ha
  have hTorAux := TorsionVanishing.generated_node_submodule F
  have hTorTelescope : ∑ n : Fin (k * (2 * F.radius8)), (tor d (F.restrictedKernel a c n) (intMatrixCast ℚ F.nodeInterpolationMatrix * F.extendedDegree a) -
      tor d (F.restrictedKernel a c ((n : ℕ) + 1)) (intMatrixCast ℚ F.nodeInterpolationMatrix * F.extendedDegree a)) =
      tor d (F.restrictedKernel a c 0) (intMatrixCast ℚ F.nodeInterpolationMatrix * F.extendedDegree a) -
        tor d (F.restrictedKernel a c (k * (2 * F.radius8))) (intMatrixCast ℚ F.nodeInterpolationMatrix * F.extendedDegree a) :=
    (Fin.sum_univ_eq_sum_range (fun j => tor d (F.restrictedKernel a c j) (intMatrixCast ℚ F.nodeInterpolationMatrix * F.extendedDegree a) -
      tor d (F.restrictedKernel a c (j + 1)) (intMatrixCast ℚ F.nodeInterpolationMatrix * F.extendedDegree a)) _).trans (Finset.sum_range_sub' _ _)
  have hS0 : F.restrictedKernel a c 0 = F.S := by
    unfold UniformNodeData.restrictedKernel
    rw [show F.binomialPrefixMatrix a c 0 = 0 by ext m rowIndex; simp [UniformNodeData.binomialPrefixMatrix], SubmoduleModel.Sub.comap_zero2,
      inf_top_eq]
  have hCoordsBot : F.restrictedKernel a c (k * (2 * F.radius8)) = ⊥ := by
    refine le_antisymm ?_ bot_le
    haveI : IsEmpty (Fin (k * (2 * F.radius8) - k * (2 * F.radius8))) := by rw [Nat.sub_self]; infer_instance
    calc F.restrictedKernel a c (k * (2 * F.radius8)) ≤ SubmoduleModel.Sub.comap2 (F.binomialPrefixMatrix a c (k * (2 * F.radius8))) ⊥ := inf_le_right
      _ ≤ SubmoduleModel.Sub.map (coeffMatrix7 * multMatrix (∏ m ∈ Finset.range (k * (2 * F.radius8)), F.shiftedNodeLinearPoly a c m)
            (k * (2 * F.radius8) - k * (2 * F.radius8)) (k * (2 * F.radius8))) ⊤ :=
          kernel_le_map_poly_product F ha hu c le_rfl hQP
      _ = ⊥ := by
          rw [SubmoduleModel.Sub.eq_of_isEmpty (⊤ : A.M.Sub (Fin (k * (2 * F.radius8) - k * (2 * F.radius8)))) ⊥,
            SubmoduleModel.Sub.map_bot2]
  have hTorMul : tor d F.S (intMatrixCast ℚ F.nodeInterpolationMatrix * F.extendedDegree a) = A.tau2 F.nodeInterpolationMatrix F.S + tor d F.S (F.extendedDegree a) := by
    have t0 := tor_mul d hTorAux (F.extendedDegree a) (intMatrixCast ℚ F.nodeInterpolationMatrix)
    have hKernelEq : F.S ⊓ SubmoduleModel.Sub.comap2 (intMatrixCast ℚ F.nodeInterpolationMatrix * F.extendedDegree a) ⊥ = ⊥ := by
      refine le_antisymm (le_trans inf_le_right ?_) bot_le
      calc SubmoduleModel.Sub.comap2 (intMatrixCast ℚ F.nodeInterpolationMatrix * F.extendedDegree a) ⊥ ≤
            SubmoduleModel.Sub.comap2 (intMatrixCast ℚ F.nodeInterpolationMatrix * F.extendedDegree a) (SubmoduleModel.Sub.comap2 coeffMatrix7 ⊥) := SubmoduleModel.Sub.comap_mono2 _ bot_le
        _ = ⊥ := by rw [SubmoduleModel.Sub.comap_comap2, hQP, SubmoduleModel.Sub.comap_one]
    rw [hKernelEq, TorsionVanishing.tor_bot, TorsionVanishing.map_extendedDegree_eq F ha, tor_intMatrixCast_eq_tau d hTorAux] at t0
    linarith
  rw [Finset.sum_congr rfl fun n _ => torsion_row_telescope F d ha hu c hQP hPQ n, Finset.sum_add_distrib,
    hTorTelescope, hS0, hCoordsBot, TorsionVanishing.tor_bot, hTorMul, torsion_diagonal_scale F d ha]
  ring

end UniformNodeData

end ZetaTheory.Probabilistic
