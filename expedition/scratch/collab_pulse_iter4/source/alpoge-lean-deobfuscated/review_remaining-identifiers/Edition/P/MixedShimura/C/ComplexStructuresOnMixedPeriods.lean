/- Reading edition
Introduces row stacking of matrices for mixed period points, computes actions of
parabolic, Levi and unipotent elements, and constructs an adapted complex structure,
proving uniqueness and equivariance.
-/

import P.MixedShimura.S.SiegelBlockElementDecompositions

set_option autoImplicit false

noncomputable section
namespace MixedShimura2.LocalUniformization
open Matrix Complex Siegel2 Module MixedShimura2.scaleFactor5
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {R n : Type} [Field R]
def stackRows (p : Matrix (SymplecticIndex g) n R) (q t : Matrix (Fin r) n R) : Matrix (SymplecticIndex (g + r)) n R :=
  (fromRows p (fromRows q t)).submatrix (e3 g r).symm id

omit [Field R] in
theorem stackRows_apply (p : Matrix (SymplecticIndex g) n R) (q t : Matrix (Fin r) n R) (x y) :
    stackRows p q t (e3 g r x) y = fromRows p (fromRows q t) x y := by simp [stackRows]

omit [Field R] in
theorem ext_reindexed {A B : Matrix (SymplecticIndex (g + r)) n R} (h : ∀ x y, A (e3 g r x) y = B (e3 g r x) y) : A = B := by
  ext i j
  obtain ⟨i, rfl⟩ := (e3 g r).surjective i
  exact h i j

omit [Field R] in
theorem stackRows_injective {p p' : Matrix (SymplecticIndex g) n R} {q t q' t' : Matrix (Fin r) n R} (h : stackRows p q t = stackRows p' q' t') :
    p = p' ∧ q = q' ∧ t = t' := by
  have k := fun x y => (stackRows_apply p q t x y).symm.trans
    ((congrFun (congrFun h (e3 g r x)) y).trans (stackRows_apply p' q' t' x y))
  exact ⟨Matrix.ext fun x y => k (.inl x) y, Matrix.ext fun x y => k (.inr (.inl x)) y,
    Matrix.ext fun x y => k (.inr (.inr x)) y⟩

theorem smul_stackRows (s : R) (p : Matrix (SymplecticIndex g) n R) (q t : Matrix (Fin r) n R) :
    s • stackRows p q t = stackRows (s • p) (s • q) (s • t) := ext_reindexed fun x y => by
  rw [Matrix.smul_apply, stackRows_apply, stackRows_apply]
  rcases x with x | x | x <;> rfl

theorem stackRows_add (p p' : Matrix (SymplecticIndex g) n R) (q t q' t' : Matrix (Fin r) n R) :
    stackRows p q t + stackRows p' q' t' = stackRows (p + p') (q + q') (t + t') := ext_reindexed fun x y => by
  rw [Matrix.add_apply, stackRows_apply, stackRows_apply, stackRows_apply]
  rcases x with x | x | x <;> rfl

theorem parabolic_mul_stackRows (a : MatrixFamily g R) (v : IsPowerProductForm g r R) (v' : Matrix (Fin r) (SymplecticIndex g) R) (S c d : MixedShimura2.ReducedFourVertexData r R)
    (p : Matrix (SymplecticIndex g) n R) (q t : Matrix (Fin r) n R) :
    matrixBlock a v v' S c d * stackRows p q t = stackRows (a * p + v * t) (v' * p + (c * q + S * t)) (d * t) := by
  rw [matrixBlock, stackRows, reindex_apply, submatrix_mul_equiv, fromBlocks_mul_fromRows, fromBlocks_mul_fromRows,
    fromCols_mul_fromRows, fromRows_mul, stackRows]
  congr 1
  ext (x | x | x) y <;> simp

theorem levi_mul_stackRows (c : R) (a : MatrixFamily g R) (v : IsPowerProductForm g r R) (S : MixedShimura2.ReducedFourVertexData r R) (p : Matrix (SymplecticIndex g) n R) (q t : Matrix (Fin r) n R) :
    toSubmodule2 c a v S * stackRows p q t = stackRows (a * p + v * t) (-(vᵀ * J (Fin g) R * p) - c • q + S * t) (c • t) := by
  rw [toSubmodule2, parabolic_mul_stackRows]
  simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.neg_mul, neg_smul, sub_eq_add_neg, add_assoc]

theorem heisenberg_mul_stackRows (γ : MatrixFamily g R) (b : IsPowerProductForm g r R) (c : MixedShimura2.ReducedFourVertexData r R) (p : Matrix (SymplecticIndex g) n R) (q t : Matrix (Fin r) n R) :
    jacobiBlockMatrix γ b c * stackRows p q t = stackRows (γ * p + b * t)
      (-(bᵀ * J (Fin g) R * γ * p) + (q + (c - (2 : R)⁻¹ • (bᵀ * J (Fin g) R * b)) * t)) t := by
  rw [jacobiBlockMatrix, parabolic_mul_stackRows]
  simp only [Matrix.one_mul, Matrix.neg_mul]

theorem pairing_zero_right2 (p : IsPowerProductForm g r R) : scaledBoxBudget p 0 = 0 := map_zero (altBilinear g r R p)
theorem scaledBoxBudget_zero_left (p : IsPowerProductForm g r R) : scaledBoxBudget 0 p = 0 := by simp [scaledBoxBudget]

theorem heisenberg_map {S : Type} [Field S] (f : R →+* S) (γ : MatrixFamily g R) (b : IsPowerProductForm g r R) (c : MixedShimura2.ReducedFourVertexData r R) :
    (jacobiBlockMatrix γ b c).map f = jacobiBlockMatrix (γ.map f) (b.map f) (c.map f) := by
  refine ext_via_reindex fun x y => ?_
  simp only [jacobiBlockMatrix, matrixBlock, Matrix.map_apply, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  rw [← J_map2 f, ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul]
  generalize bᵀ * J (Fin g) R * γ = w
  generalize bᵀ * J (Fin g) R * b = w'
  rcases x with x | x | x <;> rcases y with y | y | y <;> simp [one_apply, apply_ite f, map_ofNat]

theorem symplectic_map {S : Type} [Field S] (f : R →+* S) {γ : MatrixFamily g R} (h : γ ∈ symplecticGroup (Fin g) R) :
    γ.map f ∈ symplecticGroup (Fin g) S := by
  rw [SymplecticGroup.mem_iff] at h ⊢
  rw [← J_map2 f, ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, h]
end

theorem castAdd_ne_natAdd3 (i : Fin g) (j : Fin r) : Fin.castAdd r i ≠ Fin.natAdd g j := fun h => by
  have := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at this
  omega

theorem periodInclusion_left_cols {T : CoordinateFamily (g + r)} (h : T.IsSymm) :
    (periodGraphInclusion T).submatrix id (Fin.castAdd r) = stackRows (periodGraphInclusion (tau2 T)) (traceOrthogonalCenter T)ᵀ 0 := ext_reindexed fun x y => by
  rw [stackRows_apply]
  rcases x with (x | x) | x | x <;> simp [periodGraphInclusion, e3, tau2, traceOrthogonalCenter, one_apply, h.apply, (castAdd_ne_natAdd3 _ _).symm]

theorem periodInclusion_right_cols (T : CoordinateFamily (g + r)) : (periodGraphInclusion T).submatrix id (Fin.natAdd g) =
    stackRows (fromRows (traceOrthogonalCenter T) 0) (T.submatrix (Fin.natAdd g) (Fin.natAdd g)) 1 := ext_reindexed fun x y => by
  rw [stackRows_apply]
  rcases x with (x | x) | x | x <;> simp [periodGraphInclusion, e3, traceOrthogonalCenter, one_apply, castAdd_ne_natAdd3]

theorem low_matrix_eq_stack (R : Type) [Field R] : (Matrix.of fun a j => low R g j a) = stackRows (0 : IsPowerProductForm g r R) 1 0 :=
  ext_reindexed fun x y => by
    rw [stackRows_apply]
    rcases x with (x | x) | x | x <;> simp [low, e3, Pi.single_apply, one_apply, castAdd_ne_natAdd3]

theorem map_stackRows {n : Type} (p : Matrix (SymplecticIndex g) n ℂ) (q t : Matrix (Fin r) n ℂ) :
    conjMatrix (stackRows p q t) = stackRows (conjMatrix p) (conjMatrix q) (conjMatrix t) := ext_reindexed fun x y => by
  rw [conjMatrix, Matrix.map_apply, stackRows_apply, stackRows_apply]
  rcases x with x | x | x <;> rfl

theorem map_realCast_fixed {m n : Type} (A : Matrix m n ℝ) : conjMatrix (local_rules A) = local_rules A := by ext; simp [conjMatrix, local_rules]

theorem traceOrthogonalCenter_eq {T : CoordinateFamily (g + r)} (h : T ∈ siegelBlockMatrices g r) : traceOrthogonalCenter T = local_rules (lowerUnit T).toRows₁ - tau2 T * local_rules (lowerUnit T).toRows₂ := by
  have k := mul_nonsing_inv_cancel_left ((tau2 T).map im) ((traceOrthogonalCenter T).map im)
    ((isUnit_iff_isUnit_det _).1 (show ((tau2 T).map im).PosDef from h.2.2).isUnit)
  rw [lowerUnit, toRows₁_fromRows, toRows₂_fromRows]
  generalize ((tau2 T).map im)⁻¹ * (traceOrthogonalCenter T).map im = V at k
  ext a b
  have := congrFun (congrFun k a) b
  apply Complex.ext
  · simp [local_rules, Matrix.mul_apply]
  · simpa [local_rules, Matrix.mul_apply] using this.symm

theorem realCast_split_rows (v : IsPowerProductForm g r ℝ) : local_rules v = fromRows (local_rules v.toRows₁) (local_rules v.toRows₂) := by
  ext (i | i) j <;> rfl

theorem htLeJ {n k : Type} (p q : Matrix (Fin g) n ℂ) (x y : Matrix (Fin g) k ℂ) :
    (fromRows p q)ᵀ * J (Fin g) ℂ * fromRows x y = qᵀ * x - pᵀ * y := by
  simp only [transpose_fromRows, J, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  simp [sub_eq_add_neg]

theorem periodRelation {T : CoordinateFamily (g + r)} (h : T ∈ siegelBlockMatrices g r) : (local_rules (lowerUnit T))ᵀ * J (Fin g) ℂ * periodGraphInclusion (tau2 T) = -(traceOrthogonalCenter T)ᵀ := by
  rw [traceOrthogonalCenter_eq h, realCast_split_rows (lowerUnit T), periodGraphInclusion, htLeJ, transpose_sub, transpose_mul, (show (tau2 T).IsSymm from h.2.1).eq,
    Matrix.mul_one, neg_sub]

def U (T : CoordinateFamily (g + r)) : MatrixFamily (g + r) ℂ := jacobiBlockMatrix 1 (local_rules (lowerUnit T)) (hSignSq T)
def periodMatrix2 (T : CoordinateFamily (g + r)) : MatrixFamily (g + r) ℂ := toSubmodule2 I (local_rules (hcLe2 (tau2 T))) (I • local_rules (lowerUnit T) - local_rules (hcLe2 (tau2 T) * lowerUnit T))
  ((2 * I) • hSignSq T - (2 : ℂ)⁻¹ • local_rules (scaledBoxBudget (lowerUnit T) (hcLe2 (tau2 T) * lowerUnit T)))

def baseComplexStructureLift (T : CoordinateFamily (g + r)) : MatrixFamily (g + r) ℂ := toSubmodule2 I (local_rules (hcLe2 (tau2 T))) 0 0

theorem diagonal_mul_stackRows {n : Type} (T : CoordinateFamily (g + r)) (p : Matrix (SymplecticIndex g) n ℂ) (q t : Matrix (Fin r) n ℂ) :
    baseComplexStructureLift T * stackRows p q t = stackRows (local_rules (hcLe2 (tau2 T)) * p) (-I • q) (I • t) := by
  rw [baseComplexStructureLift, levi_mul_stackRows]
  simp

theorem unipotent_mul_stackRows {n : Type} (T : CoordinateFamily (g + r)) (p : Matrix (SymplecticIndex g) n ℂ) (q : Matrix (Fin r) n ℂ) :
    U T * stackRows p q 0 = stackRows p (q - (local_rules (lowerUnit T))ᵀ * J (Fin g) ℂ * p) 0 := by
  rw [U, heisenberg_mul_stackRows]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, add_zero, neg_add_eq_sub]

theorem unipotent_mul_column {T : CoordinateFamily (g + r)} (h : T ∈ siegelBlockMatrices g r) :
    U T * stackRows (-(periodGraphInclusion (tau2 T) * local_rules (lowerUnit T).toRows₂) : IsPowerProductForm g r ℂ) 0 (1 : MixedShimura2.ReducedFourVertexData r ℂ) =
      (periodGraphInclusion T).submatrix id (Fin.natAdd g) := by
  rw [periodInclusion_right_cols]
  refine (heisenberg_mul_stackRows 1 (local_rules (lowerUnit T)) (hSignSq T) _ 0 1).trans ?_
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_neg, neg_neg, zero_add, ← Matrix.mul_assoc, periodRelation h]
  congr 1
  · rw [traceOrthogonalCenter_eq h, realCast_split_rows (lowerUnit T), periodGraphInclusion, fromRows_mul]
    ext (i | i) j <;> simp [neg_add_eq_sub]
  · rw [hSignSq, traceOrthogonalCenter_eq h, realCast_split_rows (lowerUnit T), htLeJ]
    simp only [transpose_sub, transpose_mul, (show (tau2 T).IsSymm from h.2.1).eq, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.neg_mul, Matrix.mul_assoc]
    module

theorem unipotent_conjugates_structure (l1 : coefficientNorm2) (rho_inv_mul_rho : JacobiGroupLiftStatement) {T : CoordinateFamily (g + r)} (h : T ∈ siegelBlockMatrices g r) :
    U T * baseComplexStructureLift T = periodMatrix2 T * U T := by
  refine (((rho_inv_mul_rho g r).1 ℂ).2.2 1 (one_mem _) _ _).2.2 I (local_rules (hcLe2 (tau2 T))) 0 0
    (map_preserves ofRealHom ((l1 g).1 (tau2 T) h.2).2.1) |>.trans ?_
  refine congrArg (· * U T) (blockElement_congr (by simp) ?_ ?_)
  · simp only [local_rules_mul, Matrix.one_mul, inv_one, Matrix.mul_one]
    abel
  · simp only [local_rules_mul, map_alt_real_complex, Matrix.one_mul, inv_one, Matrix.mul_one, pairing_zero_right2]
    abel

theorem complexStructure_adapted (l1 : coefficientNorm2) (rho_inv_mul_rho : JacobiGroupLiftStatement) {T : CoordinateFamily (g + r)} (h : T ∈ siegelBlockMatrices g r) : IsAdaptedComplexStructure T (periodMatrix2 T) := by
  have hEigenI : local_rules (hcLe2 (tau2 T)) * periodGraphInclusion (tau2 T) = I • periodGraphInclusion (tau2 T) := (((l1 g).1 (tau2 T) h.2).2.2.2.2 _).2 rfl
  have hEigenTransfer : ∀ {n : Type} (μ : ℂ) (X : Matrix (SymplecticIndex (g + r)) n ℂ), baseComplexStructureLift T * X = μ • X →
      periodMatrix2 T * (U T * X) = μ • (U T * X) := fun μ X e => by
    rw [← Matrix.mul_assoc, ← unipotent_conjugates_structure l1 rho_inv_mul_rho h, Matrix.mul_assoc, e, Matrix.mul_smul]
  have e1 := hEigenTransfer I (stackRows (periodGraphInclusion (tau2 T)) 0 0) (by rw [diagonal_mul_stackRows, smul_stackRows]; simp [hEigenI])
  have e2 := hEigenTransfer I (stackRows (-(periodGraphInclusion (tau2 T) * local_rules (lowerUnit T).toRows₂) : IsPowerProductForm g r ℂ) 0 (1 : MixedShimura2.ReducedFourVertexData r ℂ)) (by
    rw [diagonal_mul_stackRows, smul_stackRows]
    simp [← Matrix.mul_assoc, hEigenI])
  have e3 := hEigenTransfer (-I) (stackRows (conjMatrix (periodGraphInclusion (tau2 T))) 0 0) (by
    have := congrArg conjMatrix hEigenI
    rw [conjMatrix_mul, map_realCast_fixed, conj_smul2, conj_I] at this
    rw [diagonal_mul_stackRows, smul_stackRows]
    simp [this])
  have hEigenNegI := hEigenTransfer (-I) (stackRows (0 : IsPowerProductForm g r ℂ) 1 0) (by rw [diagonal_mul_stackRows, smul_stackRows]; simp)
  have k := congrArg conjMatrix (periodRelation h)
  rw [conjMatrix_mul, conjMatrix_mul, show conjMatrix (local_rules (lowerUnit T))ᵀ = (local_rules (lowerUnit T))ᵀ from map_realCast_fixed (lowerUnit T)ᵀ,
    show conjMatrix (J (Fin g) ℂ) = J (Fin g) ℂ from J_map2 _] at k
  rw [unipotent_mul_stackRows, periodRelation h, zero_sub, neg_neg, ← periodInclusion_left_cols h.1] at e1
  rw [unipotent_mul_column h] at e2
  rw [unipotent_mul_stackRows, k, show 0 - conjMatrix (-(traceOrthogonalCenter T)ᵀ) = conjMatrix (traceOrthogonalCenter T)ᵀ by ext; simp [conjMatrix], ← conjMatrix_zero, ← map_stackRows, ← periodInclusion_left_cols h.1] at e3
  rw [unipotent_mul_stackRows, Matrix.mul_zero, sub_zero, ← low_matrix_eq_stack] at hEigenNegI
  refine ⟨?_, fun i => funext fun a => congrFun (congrFun e3 a) i, fun j => funext fun a => congrFun (congrFun hEigenNegI a) j⟩
  ext a b
  induction b using Fin.addCases with
  | left b => exact congrFun (congrFun e1 a) b
  | right b => exact congrFun (congrFun e2 a) b

def IsPlaneNorm (T : CoordinateFamily (g + r)) : Matrix (SymplecticIndex (g + r)) (Fin (g + r)) ℂ := Matrix.of fun a =>
  Fin.addCases (fun i => star (periodGraphInclusion T a (Fin.castAdd r i))) fun j => low ℂ g j a

theorem frame_eq_from_cols (T : CoordinateFamily (g + r)) : periodBasisMatrix T = fromCols (periodGraphInclusion T) (IsPlaneNorm T) := rfl

theorem adapted_iff_eigen (T : CoordinateFamily (g + r)) (A : MatrixFamily (g + r) ℂ) :
    IsAdaptedComplexStructure T A ↔ A * periodGraphInclusion T = I • periodGraphInclusion T ∧ A * IsPlaneNorm T = -I • IsPlaneNorm T := by
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ⟨fun i => funext fun a => ?_, fun j => funext fun a => ?_⟩⟩
  · ext a b
    induction b using Fin.addCases with
    | left b =>
      simp only [IsPlaneNorm, Matrix.mul_apply, Matrix.smul_apply, of_apply, Fin.addCases_left]
      exact congrFun (h.1 b) a
    | right b =>
      simp only [IsPlaneNorm, Matrix.mul_apply, Matrix.smul_apply, of_apply, Fin.addCases_right]
      exact congrFun (h.2 b) a
  · have := congrFun (congrFun h a) (Fin.castAdd r i)
    simp only [IsPlaneNorm, Matrix.mul_apply, Matrix.smul_apply, of_apply, Fin.addCases_left] at this
    exact this
  · have := congrFun (congrFun h a) (Fin.natAdd g j)
    simp only [IsPlaneNorm, Matrix.mul_apply, Matrix.smul_apply, of_apply, Fin.addCases_right] at this
    exact this

theorem det_ne_zero_of_adapted {T : CoordinateFamily (g + r)} {A : MatrixFamily (g + r) ℂ} (h : IsAdaptedComplexStructure T A) : (periodBasisMatrix T).det ≠ 0 := by
  obtain ⟨h1, h2⟩ := (adapted_iff_eigen T A).1 h
  intro h0
  obtain ⟨x, x0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  rw [frame_eq_from_cols, fromCols_mulVec] at hx
  have k := congrArg (A *ᵥ ·) hx
  simp only [mulVec_add, mulVec_mulVec, h1, h2, Matrix.smul_mulVec, mulVec_zero] at k
  have k1_2 : periodGraphInclusion T *ᵥ (x ∘ Sum.inl) = 0 :=
    eq_zero_of_smul_eq_zero (t := 2 * I) (by simp) (by linear_combination (norm := module) k + I • hx)
  rw [k1_2, zero_add] at hx
  have k2 : ∀ i, x (.inr (Fin.castAdd r i)) = 0 := fun i => by
    simpa [IsPlaneNorm, mulVec, dotProduct, Fin.sum_univ_add, periodGraphInclusion, low, one_apply, apply_ite (starRingEnd ℂ)] using
      congrFun hx (.inr (Fin.castAdd r i))
  apply x0
  funext a
  rcases a with a | a
  · simpa [periodGraphInclusion, fromRows_mulVec] using congrFun k1_2 (.inr a)
  · induction a using Fin.addCases with
    | left i => exact k2 i
    | right j =>
      simpa [IsPlaneNorm, mulVec, dotProduct, Fin.sum_univ_add, k2, low, Pi.single_apply] using
        congrFun hx (.inl (Fin.natAdd g j))

theorem graph_condition_iff_eq {T : CoordinateFamily (g + r)} (d : (periodBasisMatrix T).det ≠ 0) (A : MatrixFamily (g + r) ℂ) : IsAdaptedComplexStructure T A ↔ A = inducedMap T := by
  have e : A * periodBasisMatrix T = periodBasisMatrix T * (fromBlocks (I • 1) 0 0 (-I • 1) : MatrixFamily (g + r) ℂ) ↔ IsAdaptedComplexStructure T A := by
    rw [adapted_iff_eigen, frame_eq_from_cols, mul_fromCols, fromCols_mul_fromBlocks, fromCols_ext_iff]
    simp
  rw [← e, inducedMap]
  exact ⟨fun h => by rw [← h, mul_nonsing_inv_cancel_right _ _ d.isUnit],
    fun h => by rw [h, nonsing_inv_mul_cancel_right _ _ d.isUnit]⟩

theorem period_projection_eigen {T : CoordinateFamily (g + r)} (d : (periodBasisMatrix T).det ≠ 0) : periodGraphQuotient T * inducedMap T = -I • periodGraphQuotient T := by
  have : periodGraphQuotient T * periodBasisMatrix T * (fromBlocks (I • 1) 0 0 (-I • 1) : MatrixFamily (g + r) ℂ) = -I • (periodGraphQuotient T * periodBasisMatrix T) := by
    rw [frame_eq_from_cols, mul_fromCols, quotient_mul_inclusion_eq_zero2, fromCols_mul_fromBlocks]
    ext i (j | j) <;> simp
  rw [inducedMap, ← Matrix.mul_assoc, ← Matrix.mul_assoc, this, Matrix.smul_mul, mul_nonsing_inv_cancel_right _ _ d.isUnit]

theorem graph_row_mul_graph_col {G : ℕ} (T T' : CoordinateFamily G) : periodGraphQuotient T' * periodGraphInclusion T = T - T' := by
  simp [periodGraphQuotient, periodGraphInclusion, fromCols_mul_fromRows, sub_eq_add_neg]

theorem eq_of_graph_eq {T T' : CoordinateFamily (g + r)} (d : (periodBasisMatrix T).det ≠ 0) (d' : (periodBasisMatrix T').det ≠ 0) (e : inducedMap T = inducedMap T') : T = T' := by
  have h := Matrix.mul_assoc (periodGraphQuotient T') (inducedMap T') (periodGraphInclusion T)
  rw [period_projection_eigen d', ← e, ((adapted_iff_eigen T _).1 ((graph_condition_iff_eq d _).2 rfl)).1, Matrix.smul_mul, Matrix.mul_smul, graph_row_mul_graph_col] at h
  exact sub_eq_zero.1 (eq_zero_of_smul_eq_zero (t := 2 * I) (by simp) (by linear_combination (norm := module) -h))

theorem lowFixing_mul {α β : MatrixFamily (g + r) ℚ} (h : IsLowFixingSymplectic α) (k : IsLowFixingSymplectic β) : IsLowFixingSymplectic (α * β) :=
  ⟨mul_mem h.1 k.1, fun j => by rw [← mulVec_mulVec, k.2, h.2]⟩

theorem complex_structure_equivariance2 (l1 : coefficientNorm2) (routing_lower_bound : GramDeterminantBounds) (rho_inv_mul_rho : JacobiGroupLiftStatement) (base_ad_cube_mul_vec : MixedCoordinateStatement) : ComplexStructureEquivariance := by
  intro g r
  have A : ∀ T ∈ siegelBlockMatrices g r, (periodBasisMatrix T).det ≠ 0 ∧ inducedMap T = periodMatrix2 T := fun T h =>
    ⟨det_ne_zero_of_adapted (complexStructure_adapted l1 rho_inv_mul_rho h), ((graph_condition_iff_eq (det_ne_zero_of_adapted (complexStructure_adapted l1 rho_inv_mul_rho h)) _).1 (complexStructure_adapted l1 rho_inv_mul_rho h)).symm⟩
  have B : ∀ T ∈ siegelBlockMatrices g r, ∀ α, IsLowFixingSymplectic α → rationalSymplecticAction α T ∈ siegelBlockMatrices g r ∧ inducedMap (rationalSymplecticAction α T) = MixedShimura2.toC α * inducedMap T * (MixedShimura2.toC α)⁻¹ := by
    intro T h α hα
    obtain ⟨γ, hγ, b, c, hc, rfl⟩ := (((rho_inv_mul_rho g r).1 ℚ).1 α).1 hα
    obtain ⟨t1, t2, -⟩ := (base_ad_cube_mul_vec g r).1 T h
    have hLiftActionEq := ((base_ad_cube_mul_vec g r).2.1 (tau2 T) h.2 (lowerUnit T) (hSignSq T) t2).2.2.2.2 γ hγ b c hc
    rw [t1] at hLiftActionEq
    obtain ⟨s1, s2, -⟩ := ((routing_lower_bound g).2.2.2 γ hγ).2 (tau2 T) h.2
    have bs : (scaledBoxBudget (realMatrix b) (toR γ * lowerUnit T)).IsSymm := by
      simp only [scaledBoxBudget, Matrix.IsSymm, transpose_sub, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul,
        Matrix.mul_neg, Matrix.mul_assoc]
      abel
    obtain ⟨u1, hTauTransform, hTransformAux, u4, -⟩ := (base_ad_cube_mul_vec g r).2.1 _ s1 (toR γ * lowerUnit T + realMatrix b) _
      (t2.add (((hc.map (Rat.cast : ℚ → ℝ)).add (bs.smul (2 : ℝ)⁻¹)).map ofReal))
    have hLiftActionMem : rationalSymplecticAction (jacobiBlockMatrix γ b c) T ∈ siegelBlockMatrices g r := hLiftActionEq ▸ u1
    have hTauLiftAction : tau2 (rationalSymplecticAction (jacobiBlockMatrix γ b c) T) = rationalSymplecticAction γ (tau2 T) := hLiftActionEq ▸ hTauTransform
    have hLowerEq : lowerUnit (rationalSymplecticAction (jacobiBlockMatrix γ b c) T) = toR γ * lowerUnit T + realMatrix b := hLiftActionEq ▸ hTransformAux
    have hBudgetEq : hSignSq (rationalSymplecticAction (jacobiBlockMatrix γ b c) T) = hSignSq T + local_rules (realMatrix c + (2 : ℝ)⁻¹ • scaledBoxBudget (realMatrix b) (toR γ * lowerUnit T)) := hLiftActionEq ▸ u4
    have hd := SymplecticGroup.symplectic_det (symplectic_map (Rat.castHom ℂ) hα.1)
    have hγ' : local_rules (toR γ) ∈ symplecticGroup (Fin g) ℂ := symplectic_map (Rat.castHom ℂ) hγ
    have eα : MixedShimura2.toC (jacobiBlockMatrix γ b c) = jacobiBlockMatrix (local_rules (toR γ)) (local_rules (realMatrix b)) (local_rules (realMatrix c)) := heisenberg_map (Rat.castHom ℂ) γ b c
    generalize rationalSymplecticAction (jacobiBlockMatrix γ b c) T = T' at *
    obtain ⟨hSymplecticIff, -, hLiftSpec⟩ := (rho_inv_mul_rho g r).1 ℂ
    have k1_2 : MixedShimura2.toC (jacobiBlockMatrix γ b c) * U T = U T' * jacobiBlockMatrix (local_rules (toR γ)) (0 : IsPowerProductForm g r ℂ) 0 := by
      rw [eα, U, U, (hLiftSpec _ hγ' _ _).2.1, (hLiftSpec 1 (one_mem _) _ _).2.1, hLowerEq, hBudgetEq, ← local_rules_mul, ← map_alt_real_complex]
      simp only [Matrix.mul_one, Matrix.one_mul, pairing_zero_right2, smul_zero, add_zero]
      generalize scaledBoxBudget (realMatrix b) (toR γ * lowerUnit T) = β
      generalize toR γ * lowerUnit T = w
      congr 1 <;> ext <;> simp [local_rules] <;> ring
    have k2 : jacobiBlockMatrix (local_rules (toR γ)) (0 : IsPowerProductForm g r ℂ) 0 * baseComplexStructureLift T = baseComplexStructureLift T' * jacobiBlockMatrix (local_rules (toR γ)) (0 : IsPowerProductForm g r ℂ) 0 := by
      rw [baseComplexStructureLift, baseComplexStructureLift, (hLiftSpec _ hγ' _ _).2.2 I (local_rules (hcLe2 (tau2 T))) 0 0 (map_preserves ofRealHom ((l1 g).1 (tau2 T) h.2).2.1), hTauLiftAction, s2, local_rules_mul,
        local_rules_mul, inv_eq_right_inv (B := local_rules (toR γ)⁻¹) (by
          rw [← local_rules_mul, mul_nonsing_inv _ (show IsUnit (toR γ).det from
            SymplecticGroup.symplectic_det (symplectic_map (Rat.castHom ℝ) hγ))]
          exact Matrix.map_one _ ofReal_zero ofReal_one)]
      simp [pairing_zero_right2]
    have hDetUUnit : IsUnit (U T).det := SymplecticGroup.symplectic_det ((hSymplecticIff _).2 ⟨1, one_mem _, _, _, t2, rfl⟩).1
    have hIntertwineMulU : periodMatrix2 T' * MixedShimura2.toC (jacobiBlockMatrix γ b c) * U T = MixedShimura2.toC (jacobiBlockMatrix γ b c) * periodMatrix2 T * U T := by
      rw [mul_assoc, k1_2, ← mul_assoc, ← unipotent_conjugates_structure l1 rho_inv_mul_rho hLiftActionMem, mul_assoc, ← k2, ← mul_assoc, ← k1_2, mul_assoc, unipotent_conjugates_structure l1 rho_inv_mul_rho h,
        mul_assoc]
    have hIntertwine := congrArg (· * (U T)⁻¹) hIntertwineMulU
    simp only [mul_nonsing_inv_cancel_right _ _ hDetUUnit] at hIntertwine
    refine ⟨hLiftActionMem, ?_⟩
    rw [(A T h).2, (A T' hLiftActionMem).2, ← hIntertwine]
    exact (mul_nonsing_inv_cancel_right _ _ hd).symm
  refine fun T h => ⟨(A T h).1, graph_condition_iff_eq (A T h).1, (A T h).2, fun α hα =>
    ⟨(B T h α hα).1, (B T h α hα).2, fun β hβ => ?_⟩⟩
  refine eq_of_graph_eq (A _ (B T h _ (lowFixing_mul hβ hα)).1).1 (A _ (B _ (B T h α hα).1 β hβ).1).1 ?_
  rw [(B T h _ (lowFixing_mul hβ hα)).2, (B _ (B T h α hα).1 β hβ).2, (B T h α hα).2, toC_mul3, Matrix.mul_inv_rev]
  simp only [mul_assoc]

end MixedShimura2.LocalUniformization
