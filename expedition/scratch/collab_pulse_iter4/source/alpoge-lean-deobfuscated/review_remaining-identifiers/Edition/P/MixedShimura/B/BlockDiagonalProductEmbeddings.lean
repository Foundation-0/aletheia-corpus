/- Reading edition
Defines the block-diagonal doubling of matrices and proves its algebraic rules, then
relates index embeddings, coordinate restriction maps and product actions, giving
analyticity, symmetry and conjugation-size consequences.
-/

import P.MixedShimura.C.CornerShiftSiegelBounds
import P.MixedShimura.M.MonodromyInvariantPeriodDifferences
import P.MixedShimura.A.AlgebraicMonodromyLieStatement
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2
open Matrix Complex Filter Topology Metric Siegel2 Siegel2.uniformHeightOrSubspace
open Siegel2.AnalyticUniformization (hNLeMul3 Point3 sym upperTriangularCoords heightSubmodule act5 imagPartMatrix repMatrix conjAction3 StepFiber ParameterFiberPair actFiber IsEquivariantSheetCover upperHalf)
open MvPolynomial (eval)
open Siegel2.IsKeyConsistent
open Siegel2.AnalyticUniformization (PeriodicAnalyticData)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def blockDiagonalPair {R : Type} [Zero R] {m n : ℕ} (A B : Matrix (Fin m) (Fin n) R) : Matrix (Fin (m + m)) (Fin (n + n)) R :=
  (fromBlocks A 0 0 B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
section
variable {R R' : Type} [CommRing R] [CommRing R'] {m n k : ℕ}
theorem blockDiag_mul4 (A B : Matrix (Fin m) (Fin n) R) (C D : Matrix (Fin n) (Fin k) R) : blockDiagonalPair A B * blockDiagonalPair C D = blockDiagonalPair (A * C) (B * D) := by
  simp [blockDiagonalPair, fromBlocks_multiply]
theorem blockDiag_one : blockDiagonalPair (1 : Matrix (Fin m) (Fin m) R) 1 = 1 := by simp [blockDiagonalPair]
theorem map_block_diagonal_pair (A B : Matrix (Fin m) (Fin n) R) (f : R → R') (h : f 0 = 0) : (blockDiagonalPair A B).map f = blockDiagonalPair (A.map f) (B.map f) := by
  rw [blockDiagonalPair, blockDiagonalPair, ← submatrix_map, fromBlocks_map, Matrix.map_zero _ h]
theorem blockDiag_transpose3 (A B : Matrix (Fin m) (Fin n) R) : (blockDiagonalPair A B)ᵀ = blockDiagonalPair Aᵀ Bᵀ := by simp [blockDiagonalPair, fromBlocks_transpose]
theorem blockDiag_add (A B C D : Matrix (Fin m) (Fin n) R) : blockDiagonalPair A B + blockDiagonalPair C D = blockDiagonalPair (A + C) (B + D) := by
  ext a b
  simp only [blockDiagonalPair, Matrix.add_apply, submatrix_apply]
  rcases finSumFinEquiv.symm a with a | a <;> rcases finSumFinEquiv.symm b with b | b <;> simp
theorem blockDiag_smul (c : R) (A B : Matrix (Fin m) (Fin n) R) : c • blockDiagonalPair A B = blockDiagonalPair (c • A) (c • B) := by
  ext a b
  simp only [blockDiagonalPair, Matrix.smul_apply, submatrix_apply]
  rcases finSumFinEquiv.symm a with a | a <;> rcases finSumFinEquiv.symm b with b | b <;> simp
theorem blockDiag_neg2 (A B : Matrix (Fin m) (Fin n) R) : -blockDiagonalPair A B = blockDiagonalPair (-A) (-B) := by
  simpa using blockDiag_smul (-1) A B
theorem blockDiag_inv_of_posDef {A B : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef) (hB : B.PosDef) : (blockDiagonalPair A B)⁻¹ = blockDiagonalPair A⁻¹ B⁻¹ :=
  inv_eq_right_inv (by rw [blockDiag_mul4, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hA.isUnit),
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hB.isUnit), blockDiag_one])
end
theorem finiteIndex_castAdd (j : Bool) (i : Fin g) : finiteIndex j (Fin.castAdd r i) = Fin.castAdd (r + r) (copyIndex j i) := by
  cases j <;> simp [finiteIndex, blockIndexEquiv, copyIndex]
theorem finiteIndex_natAdd (j : Bool) (i : Fin r) : finiteIndex j (Fin.natAdd g i) = Fin.natAdd (g + g) (copyIndex j i) := by
  cases j <;> simp [finiteIndex, blockIndexEquiv, copyIndex]
theorem finite_index_injective2 (j : Bool) : Function.Injective (finiteIndex (g := g) (r := r) j) := fun a b h => by
  cases j <;> simpa [finiteIndex] using h
theorem pairSum_apply_finiteIndex (A B : CoordinateFamily (g + r)) (i j : Bool) (a b : Fin (g + r)) :
    reindexedBlockDiagonal A B (finiteIndex i a) (finiteIndex j b) = if i = j then cond j B A a b else 0 := by
  cases i <;> cases j <;> simp [reindexedBlockDiagonal, finiteIndex]
theorem eq_blockDiag_of_apply {R : Type} [Zero R] {m n : ℕ} {M : Matrix (Fin (m + m)) (Fin (n + n)) R} {A B : Matrix (Fin m) (Fin n) R}
    (h : ∀ i j a b, M (copyIndex i a) (copyIndex j b) = if i = j then cond j B A a b else 0) : M = blockDiagonalPair A B := by
  ext a b
  obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective a
  obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective b
  simp only [blockDiagonalPair, submatrix_apply, Equiv.symm_apply_apply]
  rcases a with a | a <;> rcases b with b | b
  exacts [h false false a b, h false true a b, h true false a b, h true true a b]
theorem tau_product2 (A B : CoordinateFamily (g + r)) : tau2 (reindexedBlockDiagonal A B) = blockDiagonalPair (tau2 A) (tau2 B) := eq_blockDiag_of_apply fun i j a b => by
  rw [tau2, submatrix_apply, ← finiteIndex_castAdd, ← finiteIndex_castAdd, pairSum_apply_finiteIndex]; cases j <;> rfl
theorem schur_complement_product {A B : CoordinateFamily (g + r)} (hA : A ∈ siegelBlockMatrices g r) (hB : B ∈ siegelBlockMatrices g r) : hSignSq (reindexedBlockDiagonal A B) = blockDiagonalPair (hSignSq A) (hSignSq B) := by
  have e1 : traceOrthogonalCenter (reindexedBlockDiagonal A B) = blockDiagonalPair (traceOrthogonalCenter A) (traceOrthogonalCenter B) := eq_blockDiag_of_apply fun i j a b => by
    rw [traceOrthogonalCenter, submatrix_apply, ← finiteIndex_castAdd, ← finiteIndex_natAdd, pairSum_apply_finiteIndex]; cases j <;> rfl
  have e2 : (reindexedBlockDiagonal A B).submatrix (Fin.natAdd (g + g)) (Fin.natAdd (g + g)) =
      blockDiagonalPair (A.submatrix (Fin.natAdd g) (Fin.natAdd g)) (B.submatrix (Fin.natAdd g) (Fin.natAdd g)) := eq_blockDiag_of_apply fun i j a b => by
    rw [submatrix_apply, ← finiteIndex_natAdd, ← finiteIndex_natAdd, pairSum_apply_finiteIndex]; cases j <;> rfl
  have hRowsMul : local_rules (lowerUnit (reindexedBlockDiagonal A B)).toRows₂ = blockDiagonalPair (local_rules (lowerUnit A).toRows₂) (local_rules (lowerUnit B).toRows₂) := by
    simp only [lowerUnit, toRows₂_fromRows]
    rw [tau_product2, e1, map_block_diagonal_pair _ _ im rfl, map_block_diagonal_pair _ _ im rfl, blockDiag_inv_of_posDef (A := (tau2 A).map im) (B := (tau2 B).map im) hA.2.2 hB.2.2,
      blockDiag_mul4, blockDiag_neg2, local_rules, map_block_diagonal_pair _ _ ofReal rfl]
    rfl
  rw [hSignSq, e1, e2, hRowsMul, blockDiag_transpose3, blockDiag_transpose3, blockDiag_mul4, blockDiag_mul4, blockDiag_add, blockDiag_smul, blockDiag_add]
  rfl
theorem up_submatrix_finiteIndex (lam : ℝ) (T : CoordinateFamily ((g + g) + (r + r))) (j : Bool) :
    (up lam T).submatrix (finiteIndex j) (finiteIndex j) = up lam (T.submatrix (finiteIndex j) (finiteIndex j)) :=
  matrix_ext_of_blocks2 (fun i b => by simp [up, finiteIndex_castAdd]) (fun i b => by simp [up, finiteIndex_castAdd]) fun a b => by
    simp [up, finiteIndex_natAdd, Matrix.one_apply, copyIndex_inj]
theorem pairMatrix_apply_map_finiteIndex {R : Type} [Zero R] (A B : MatrixFamily (g + r) R) (i j : Bool) (p q : SymplecticIndex (g + r)) :
    left_auxiliary_condition_proof A B (Sum.map (finiteIndex i) (finiteIndex i) p) (Sum.map (finiteIndex j) (finiteIndex j) q) = if i = j then cond j B A p q else 0 := by
  cases i <;> cases j <;> rcases p with p | p <;> rcases q with q | q <;> simp [left_auxiliary_condition_proof, finiteIndex]
theorem projection_block_diagonal (A : Bool → MatrixFamily (g + r) ℤ) : castBlock (left_auxiliary_condition_proof (A false) (A true)) = blockDiagPair fun j => castBlock (A j) :=
  ext_splice fun i j p q => by
    have e : ∀ (j : Bool) (p : hNLeMul3 g), Sum.map (Fin.castAdd (r + r)) (Fin.castAdd (r + r)) (copyIndexMap j p) =
        Sum.map (finiteIndex j) (finiteIndex j) (Sum.map (Fin.castAdd r) (Fin.castAdd r) p) := by
      rintro j (p | p) <;> simp [finiteIndex_castAdd]
    rw [blockDiag_apply_splice, castBlock, submatrix_apply, e, e, pairMatrix_apply_map_finiteIndex]; cases j <;> rfl
theorem isLinearApproach_pairMatrix {B : ℝ} (h0 : 0 ≤ B) {A A' : MatrixFamily (g + r) ℂ} (h : Control B A) (h' : Control B A') : Control B (left_auxiliary_condition_proof A A') := by
  have : Control B (fromBlocks A 0 0 A') := by
    rintro (p | p) (q | q)
    exacts [h p q, norm_zero.trans_le h0, norm_zero.trans_le h0, h' p q]
  exact fun _ _ => this _ _
theorem isNearInteger_submatrix {G G' N : ℕ} {ι : Fin G' → Fin G} (hι : Function.Injective ι) {A : MatrixFamily G ℤ} (h : CongruentMod N A 1) :
    CongruentMod N (A.submatrix (Sum.map ι ι) (Sum.map ι ι)) 1 := fun p q => by
  simpa [Matrix.one_apply, (Sum.map_injective.2 ⟨hι, hι⟩).eq_iff] using h (Sum.map ι ι p) (Sum.map ι ι q)

def restrictSymmetricCoordinates {G G' : ℕ} (ι : Fin G' → Fin G) (w : Point3 G) : Point3 G' := upperTriangularCoords ((sym w).submatrix ι ι)
theorem sym_is_symm2 {G : ℕ} (w : Point3 G) : (sym w).IsSymm := by
  ext i j
  simp only [sym, transpose_apply, of_apply]
  split_ifs with h1 h2 h2
  · obtain rfl := le_antisymm h1 h2; rfl
  · rfl
  · rfl
  · exact absurd (le_of_not_ge h1) h2
theorem sym_restrictCoords {G G' : ℕ} (ι : Fin G' → Fin G) (w : Point3 G) : sym (restrictSymmetricCoordinates ι w) = (sym w).submatrix ι ι :=
  sym_of_isSymm ((sym_is_symm2 w).submatrix ι)
theorem analyticAt_restrictCoords {G G' : ℕ} (ι : Fin G' → Fin G) (w : Point3 G) : AnalyticAt ℂ (restrictSymmetricCoordinates ι) w := by
  refine AnalyticAt.pi fun a => ?_
  simp only [restrictSymmetricCoordinates, upperTriangularCoords, sym, submatrix_apply, of_apply]
  split_ifs
  all_goals exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : AnalyticUniformization.archimedeanSum G => ℂ) _).analyticAt w
theorem mapsTo_restrictCoords_upper {G G' : ℕ} {ι : Fin G' → Fin G} (hι : Function.Injective ι) : Set.MapsTo (restrictSymmetricCoordinates ι) (heightSubmodule G) (heightSubmodule G') :=
  fun w hw => by show sym _ ∈ siegelProof G'; rw [sym_restrictCoords]; exact submatrix_mem_siegel hι hw
theorem continuous_sym2 {G : ℕ} : Continuous (sym : Point3 G → CoordinateFamily G) := (symmetrizeMap G).continuous_of_finiteDimensional
def shiftImaginaryCorner (lam : ℝ) (w : Point3 (g + r)) : Point3 (g + r) := w + upperTriangularCoords (idempotent_combination_mul g (((lam : ℂ) * I) • (1 : CoordinateFamily r)))
theorem sym_embedVector (lam : ℝ) (w : Point3 (g + r)) : sym (shiftImaginaryCorner lam w) = up lam (sym w) :=
  ((symmetrizeMap _).map_add _ _).trans (congrArg (sym w + ·) (sym_of_isSymm (corner_isSymm (isSymm_smul_one _))))

section
variable {G : ℕ} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (ParameterFiberPair G d e)} {Γ : Subgroup (SubFamily G)}
theorem monodromy_compat_of_connected_family (hSum8 : AnalyticUniformization.hLambdaBounds) (hStep53 : AnalyticUniformization.hJCube) (hUniform12 : AnalyticUniformization.AdjointRepresentationExists) (ht : TensorSquareRepresentation) (hPowEq19 : AnalyticUniformization.LatticeSpanProperty) (mon : AnalyticUniformization.CanonicalHeightBoundForInducedHom) (hRigidity : AnalyticUniformization.RationalLieSubalgebraExists) (overflow_le_bucket_capacity : SpecialLieStructure)
    (hc : IsEquivariantSheetCover h S Γ) (cn : IsConnected S) (X : PeriodicAnalyticData S Γ g) (hNearIntegerPi : ∀ γ : Γ, CongruentMod 4 (X.π γ).1 1) :
    StructuralData (fun _ => X.π) ((fun p _ => sym (X.pr p.2.1)) '' S) := by
  refine ⟨?_, ?_, cn.2.image _ (continuousOn_pi.2 fun _ => continuous_sym2.comp_continuousOn fun p a =>
    (ContinuousAt.comp (f := fun p : ParameterFiberPair G d e => p.2.1) (X.hAnalytic2 p a).1.continuousAt (by fun_prop)).continuousWithinAt),
    fun _ => hNearIntegerPi, fun _ _ Λ hΛ => ?_, fun _ => ?_⟩
  · rintro _ ⟨p, a, rfl⟩ _; exact (X.hAnalytic2 p a).2
  · rintro γ _ ⟨p, a, rfl⟩
    exact ⟨_, hc.exists_stabilize_of_monotone γ γ.2 p a, funext fun _ => (congrArg sym (X.stab γ p a)).trans (action_sym_eq_sym_action hSum8 _ (X.hAnalytic2 p a).2).symm⟩
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    exact stab_diff_tensor_of_invariant_lattice hUniform12 ht hPowEq19 hc cn X Λ hΛ p hp q hq
  · obtain ⟨Z, hTraceBounds, topGram⟩ := exists_invariant_center_matrix hStep53 mon hRigidity overflow_le_bucket_capacity hc cn X
    refine ⟨Z, hTraceBounds, ?_⟩
    rintro U hU _ ⟨p, hp, rfl⟩ x hx
    obtain ⟨s, c, u, v⟩ := topGram p hp
    refine (v x).symm.subst (motive := (· ∈ U)) (sum_mem fun γ a => Submodule.smul_mem _ _ ?_)
    obtain ⟨δ, rfl⟩ := u γ a
    exact hU δ x hx
end

theorem exists_conjugation_span_of_degreeBlock {Γ : Subgroup (SubFamily (g + r))} {𝔩 : Lie (g + r)} (h : ∀ A ∈ 𝔩, ∃ (n : ℕ) (c : Fin n → ℚ)
    (γ : Fin n → SubFamily (g + r)), (∀ i, γ i ∈ Γ) ∧ ∀ Y, IsParabolicInfinitesimal Y → A * Y - Y * A = ∑ i, c i • (intToRat (γ i).1 * Y * intToRat (γ i)⁻¹.1 - Y))
    {D : MatrixFamily (g + r) ℂ} (hD : D ∈ MixedShimura2.degreeBlock 𝔩) : ∃ (n : ℕ) (c : Fin n → ℂ) (γ : Fin n → Γ), ∀ Y, IsParabolicInfinitesimal Y →
      D * MixedShimura2.toC Y - MixedShimura2.toC Y * D = ∑ i, c i • MixedShimura2.toC (intToRat (γ i).1.1 * Y * intToRat (γ i)⁻¹.1.1 - Y) := by
  let Ψ : MatrixFamily (g + r) ℂ →ₗ[ℂ] {Y : MatrixFamily (g + r) ℚ // IsParabolicInfinitesimal Y} → MatrixFamily (g + r) ℂ :=
    .pi fun Y => LinearMap.mulRight ℂ (MixedShimura2.toC Y.1) - LinearMap.mulLeft ℂ (MixedShimura2.toC Y.1)
  let φ : Γ → {Y : MatrixFamily (g + r) ℚ // IsParabolicInfinitesimal Y} → MatrixFamily (g + r) ℂ := fun γ Y => MixedShimura2.toC (intToRat γ.1.1 * Y.1 * intToRat γ⁻¹.1.1 - Y.1)
  obtain ⟨n, c, y, e⟩ := Submodule.mem_span_set'.1 (map_mem_of_mem_span4 (p := .span ℂ (Set.range φ)) Ψ hD (by
    rintro _ ⟨A, hA, rfl⟩
    obtain ⟨n, c, γ, u, v⟩ := h A hA
    have : Ψ (MixedShimura2.toC A) = ∑ i, (c i : ℂ) • φ ⟨γ i, u i⟩ := funext fun Y => by
      have := congrArg (Rat.castHom ℂ).mapMatrix (v Y.1 Y.2)
      rw [map_sub, map_mul, map_mul, map_sum] at this
      refine this.trans ?_
      rw [Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      ext a b
      exact Rat.cast_mul _ _
    rw [this]
    exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)))
  choose γ hγ using fun i => (y i).2
  refine ⟨n, c, γ, fun Y hY => (congrFun e ⟨Y, hY⟩).symm.trans ?_⟩
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [← hγ i]; rfl

theorem exists_conj_size_bound_of_equivalent (routing_lower_bound : GramDeterminantBounds) (gram_bound_holds : heightComparison3) (G : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ τ ∈ siegelProof G, ∀ τ' ∈ siegelProof G, ∀ (α α' κ : SubFamily G) (B K : ℝ),
    1 ≤ K → Control B (hcLe2 (act2 α.1 τ)) → Control B (hcLe2 (act2 α'.1 τ')) → Eqv K τ' (act2 κ.1 τ) → Control (C * B * K) (α' * κ * α⁻¹).1 := by
  obtain ⟨C, hC, E⟩ := gram_bound_holds G
  have am : ∀ (γ : SubFamily G), ∀ τ ∈ siegelProof G, act2 γ.1 τ ∈ siegelProof G := fun γ τ h => by
    rw [(routing_lower_bound G).1]; exact (((routing_lower_bound G).2.2.2 _ ((routing_lower_bound G).2.1 γ).1).2 τ h).1
  refine ⟨C, hC, fun τ h τ' h' α α' κ B K hK hScaledLe hTagCapacity e p q => ?_⟩
  have := ((E _ (am α τ h)).2.2.2 _ (am α' τ' h')).1 B K (repMatrix ℝ (α' * κ * α⁻¹)) (by linarith) hScaledLe hTagCapacity (fun x => ?_) p q
  · rw [Int.norm_eq_abs]; exact this
  have a1 := (E τ h).1 α (repMatrix ℝ α⁻¹ *ᵥ x)
  rw [mulVec_mulVec, ← repMatrix_mul2, mul_inv_cancel, repMatrix_one, one_mulVec] at a1
  rw [repMatrix_mul2, repMatrix_mul2, ← mulVec_mulVec, ← mulVec_mulVec, (E τ' h').1, a1]
  have a2 : quadraticForm3 τ' _ ≤ K * quadraticForm3 (act2 κ.1 τ) _ := (e (repMatrix ℝ κ *ᵥ repMatrix ℝ α⁻¹ *ᵥ x)).2
  rw [(E τ h).1] at a2
  exact a2.trans (mul_le_mul_of_nonneg_right (by nlinarith) (quadratic_form_nonneg τ h _))

end MixedShimura2.Special2
