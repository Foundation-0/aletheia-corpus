/- Reading edition
Studies how block Lie algebras, period points, compatibility and orbits transform when the
auxiliary coordinates are pulled back along a matrix D, including how unipotent
conjugation commutes with this pullback.
-/

import P.MixedShimura.S.SymplecticOrthogonalComplementEstimates
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace MixedShimura2.ParabolicLieAlgebraBounds
open Matrix Complex Siegel2 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r r' : ℕ}

section
variable {k m n K : Type} [Field K] [CharZero K]
theorem rat_linear_map_mul (l : K →ₗ[ℚ] ℚ) (q : ℚ) (x : K) : l (q * x) = q * l x := by rw [← Rat.smul_def, map_smul, smul_eq_mul]
theorem mem_scalar_extension_iff_forall_map [Fintype m] [Fintype n] {U : Submodule ℚ (Matrix m n ℚ)} {Y : Matrix m n K} :
    Y ∈ baseChangeSubmodule K U ↔ ∀ l : K →ₗ[ℚ] ℚ, Y.map l ∈ U := by
  classical
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      exact fun l => Set.mem_of_eq_of_mem (Matrix.ext fun i j => (congrArg l (mul_one _).symm).trans
        ((rat_linear_map_mul l (A i j) 1).trans (mul_comm _ _))) (U.smul_mem (l 1) hA)
    | zero => exact fun l => Matrix.map_zero l (map_zero l) ▸ U.zero_mem
    | add x y _ _ hx hy => exact fun l => Matrix.map_add l (map_add l) x y ▸ U.add_mem (hx l) (hy l)
    | smul c x _ hx => exact fun l => hx (l ∘ₗ LinearMap.mulLeft ℚ c)
  · let b := Module.Basis.ofVectorSpace ℚ K
    refine Set.mem_of_eq_of_mem (Matrix.ext fun i j => ?_) ((baseChangeSubmodule K U).sum_mem
      (t := Finset.univ.biUnion fun p : m × n => (b.repr (Y p.1 p.2)).support)
      fun k _ => Submodule.smul_mem _ (b k) (Submodule.subset_span ⟨_, h (b.coord k), rfl⟩))
    conv_lhs => rw [← b.linearCombination_repr (Y i j), Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset (b.repr (Y i j)) (Finset.subset_biUnion_of_mem
        (fun p : m × n => (b.repr (Y p.1 p.2)).support) (Finset.mem_univ (i, j))) (fun k a => a • b k)
        fun _ _ => zero_smul _ _]
    simp only [Matrix.sum_apply, Matrix.smul_apply, map_apply, Module.Basis.coord_apply, Rat.smul_def, smul_eq_mul,
      mul_comm]
theorem map_linear_transpose_rat_cast_mul [Fintype m] (l : K →ₗ[ℚ] ℚ) (A : Matrix m k ℚ) (y : Matrix m n K) :
    ((A.map (Rat.cast : ℚ → K))ᵀ * y).map l = Aᵀ * y.map l := by
  ext i j
  simp only [map_apply, Matrix.mul_apply, map_sum, transpose_apply, rat_linear_map_mul]
theorem map_linear_mul_rat_cast [Fintype m] (l : K →ₗ[ℚ] ℚ) (y : Matrix k m K) (A : Matrix m n ℚ) :
    (y * A.map (Rat.cast : ℚ → K)).map l = y.map l * A := by
  ext i j
  simp only [map_apply, Matrix.mul_apply, map_sum, mul_comm (y _ _), rat_linear_map_mul, mul_comm (l _)]
theorem of_real_matrix_rat_cast (D : Matrix m n ℚ) : local_rules (realMatrix D) = D.map (Rat.cast : ℚ → ℂ) := Matrix.ext fun _ _ => ofReal_ratCast _
theorem of_real_matrix_mul3 [Fintype m] (A : Matrix k m ℝ) (B : Matrix m n ℝ) : local_rules (A * B) = local_rules A * local_rules B :=
  Matrix.map_mul (f := ofRealHom)
theorem rat_to_real_matrix_mul [Fintype m] (A : Matrix k m ℚ) (B : Matrix m n ℚ) : realMatrix (A * B) = realMatrix A * realMatrix B :=
  Matrix.map_mul (f := Rat.castHom ℝ)
end
theorem map_lie_block3 (l : ℂ →ₗ[ℚ] ℚ) (c : ℂ) (a : MatrixFamily g ℂ) (v : IsPowerProductForm g r ℂ) (S : ReducedFourVertexData r ℂ) :
    (toSubmodule2 c a v S).map l = toSubmodule2 (l c) (a.map l) (v.map l) (S.map l) := by
  have h1 : (vᵀ * J (Fin g) ℂ).map l = (v.map l)ᵀ * J (Fin g) ℚ := by
    rw [← int_cast_symplecticJ ℂ, ← ratCast_intCast_matrix2, map_linear_mul_rat_cast, int_cast_symplecticJ]
    rfl
  ext i j
  obtain ⟨x, rfl⟩ := (e3 g r).surjective i
  obtain ⟨y, rfl⟩ := (e3 g r).surjective j
  rw [map_apply, toSubmodule2, toSubmodule2, blocks_reindex_apply, blocks_reindex_apply, ← h1]
  rcases x with x | x | x <;> rcases y with y | y | y <;> simp [one_apply, apply_ite l]
section
variable {R : Type} [Field R] (D : Matrix (Fin r) (Fin r') R)
def congruenceLinearMap : ReducedFourVertexData r R →ₗ[R] ReducedFourVertexData r' R := mulRightLinearMap _ R D ∘ₗ mulLeftLinearMap _ R Dᵀ
theorem transpose_mul_mul_is_symm {S : ReducedFourVertexData r R} (h : S.IsSymm) : (Dᵀ * S * D).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, h.eq, Matrix.mul_assoc]
theorem pairing_mul_right (x y : IsPowerProductForm g r R) : scaledBoxBudget (x * D) (y * D) = Dᵀ * scaledBoxBudget x y * D := by
  simp only [scaledBoxBudget, transpose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
def pullLieBlockLinearMap (m1 : LieBlockAlgebraStatement) : (R × MatrixFamily g R × IsPowerProductForm g r R × ReducedFourVertexData r R) →ₗ[R] MatrixFamily (g + r') R :=
  lieBlockLinearMap2 R m1 ∘ₗ LinearMap.id.prodMap (LinearMap.id.prodMap ((mulRightLinearMap _ R D).prodMap (congruenceLinearMap D)))
theorem exists_common_bracket_preimage (m1 : LieBlockAlgebraStatement) (x y : R × MatrixFamily g R × IsPowerProductForm g r R × ReducedFourVertexData r R) (h : IsInfinitesimallySymplectic x.2.1) (h' : IsInfinitesimallySymplectic y.2.1) :
    ∃ z, lieBlockLinearMap2 R m1 z = ⁅lieBlockLinearMap2 R m1 x, lieBlockLinearMap2 R m1 y⁆ ∧ pullLieBlockLinearMap D m1 z = ⁅pullLieBlockLinearMap D m1 x, pullLieBlockLinearMap D m1 y⁆ := by
  obtain ⟨c, a, v, S⟩ := x
  obtain ⟨c', a', v', S'⟩ := y
  have e : ∀ (c : R) (a : MatrixFamily g R) v S, pullLieBlockLinearMap D m1 (c, a, v, S) = toSubmodule2 c a (v * D) (Dᵀ * S * D) := fun _ _ _ _ => rfl
  refine ⟨(_, _, _, _), (lie_bracket_lie_block c c' v v' S S' m1 h h').symm, ?_⟩
  rw [e, e, e, lie_bracket_lie_block _ _ _ _ _ _ m1 h h']
  simp only [pairing_mul_right, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_assoc]
end
theorem point_model_offdiag_block (τ : CoordinateFamily g) (v : IsPowerProductForm g r ℝ) (s : CoordinateFamily r) : traceOrthogonalCenter (point2 τ v s) = periodGraphQuotient τ * local_rules v := by
  ext i j
  simp only [traceOrthogonalCenter, point2, reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₁₂]
theorem point_to_model_lower_right_block (τ : CoordinateFamily g) (v : IsPowerProductForm g r ℝ) (s : CoordinateFamily r) : (point2 τ v s).submatrix (Fin.natAdd g) (Fin.natAdd g) =
    s - (2 : ℂ)⁻¹ • ((local_rules v.toRows₂)ᵀ * (periodGraphQuotient τ * local_rules v) + (periodGraphQuotient τ * local_rules v)ᵀ * local_rules v.toRows₂) := by
  ext i j
  simp only [point2, reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₂₂]

variable (D : Matrix (Fin r) (Fin r') ℚ) (m1 : LieBlockAlgebraStatement) {𝔩 𝔪 : Lie (g + r)} {T : CoordinateFamily (g + r)}
theorem blocks_mem_pullLie {c a v S} (h : toSubmodule2 c a v S ∈ 𝔩) : toSubmodule2 c a (v * D) (Dᵀ * S * D) ∈ bracket2 D 𝔩 :=
  LieSubalgebra.subset_lieSpan ⟨c, a, v, S, h, rfl⟩
theorem map_blocks_pull (l : ℂ →ₗ[ℚ] ℚ) (c : ℂ) (a : MatrixFamily g ℂ) (v : IsPowerProductForm g r ℂ) (S : ReducedFourVertexData r ℂ) :
    (toSubmodule2 c a (v * local_rules (realMatrix D)) ((local_rules (realMatrix D))ᵀ * S * local_rules (realMatrix D))).map l = toSubmodule2 (l c) (a.map l) (v.map l * D) (Dᵀ * S.map l * D) := by
  rw [map_lie_block3, of_real_matrix_rat_cast, map_linear_mul_rat_cast, map_linear_mul_rat_cast, map_linear_transpose_rat_cast_mul]
theorem pull_mem_and_coordinates (base_ad_cube_mul_vec : MixedCoordinateStatement) (hT : T ∈ siegelBlockMatrices g r) : pull D T ∈ siegelBlockMatrices g r' ∧ tau2 (pull D T) = tau2 T ∧
    lowerUnit (pull D T) = lowerUnit T * realMatrix D ∧ hSignSq (pull D T) = (local_rules (realMatrix D))ᵀ * hSignSq T * local_rules (realMatrix D) :=
  have h := (base_ad_cube_mul_vec g r').2.1 (tau2 T) hT.2 (lowerUnit T * realMatrix D) _ (transpose_mul_mul_is_symm (local_rules (realMatrix D)) ((base_ad_cube_mul_vec g r).1 T hT).2.1)
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
theorem graph_subgroup_pull (base_ad_cube_mul_vec : MixedCoordinateStatement) (hPullData : ComplexStructureEquivariance) (hT : T ∈ siegelBlockMatrices g r) : ∃ v S, inducedMap T = toSubmodule2 I (local_rules (hcLe2 (tau2 T))) v S ∧
    inducedMap (pull D T) = toSubmodule2 I (local_rules (hcLe2 (tau2 T))) (v * local_rules (realMatrix D)) ((local_rules (realMatrix D))ᵀ * S * local_rules (realMatrix D)) := by
  obtain ⟨a0, a1, a2, a3⟩ := pull_mem_and_coordinates D base_ad_cube_mul_vec hT
  refine ⟨_, _, (hPullData g r T hT).2.2.1, ?_⟩
  rw [(hPullData g r' _ a0).2.2.1, a1, a2, a3, ← Matrix.mul_assoc (hcLe2 _), pairing_mul_right]
  simp only [of_real_matrix_mul3, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  rfl
include m1
theorem mem_pull_lie_iff (hp : ∀ A ∈ 𝔩, IsParabolicInfinitesimal A) {A} : A ∈ bracket2 D 𝔩 ↔ ∃ c a v S, toSubmodule2 c a v S ∈ 𝔩 ∧ A = toSubmodule2 c a (v * D) (Dᵀ * S * D) := by
  refine ⟨fun h => ?_, fun h => LieSubalgebra.subset_lieSpan h⟩
  obtain ⟨x, hx, rfl⟩ := (LieSubalgebra.lieSpan_le (s := {A | ∃ c a v S, toSubmodule2 c a v S ∈ 𝔩 ∧ A = toSubmodule2 c a (v * D) (Dᵀ * S * D)})
    (K := ⟨(𝔩.toSubmodule.comap (lieBlockLinearMap2 ℚ m1)).map (pullLieBlockLinearMap D m1), by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    obtain ⟨z, h1, h2⟩ := exists_common_bracket_preimage D m1 x y (symplectic_lie_and_symm_of_block_condition m1 (hp _ hx)).1 (symplectic_lie_and_symm_of_block_condition m1 (hp _ hy)).1
    exact ⟨z, Set.mem_of_eq_of_mem (s := (𝔩 : Set _)) h1 (𝔩.lie_mem hx hy), h2⟩⟩)).2
    (fun _ ⟨c, a, v, S, h, e⟩ => ⟨(c, a, v, S), h, e.symm⟩) h
  exact ⟨_, _, _, _, hx, rfl⟩
theorem pullLie_parabolic (hp : ∀ A ∈ 𝔩, IsParabolicInfinitesimal A) : ∀ A ∈ bracket2 D 𝔩, IsParabolicInfinitesimal A := fun _ h =>
  let ⟨c, a, _, _, h, e⟩ := (mem_pull_lie_iff D m1 hp).1 h
  (block_condition_iff_decomposition m1).2 ⟨c, a, _, _, (symplectic_lie_and_symm_of_block_condition m1 (hp _ h)).1, transpose_mul_mul_is_symm D (symplectic_lie_and_symm_of_block_condition m1 (hp _ h)).2, e⟩
theorem pull_le_normalizer_of_le_normalizer (hp : ∀ A ∈ 𝔩, IsParabolicInfinitesimal A) (hp' : ∀ A ∈ 𝔪, IsParabolicInfinitesimal A) (h : 𝔪 ≤ 𝔩.normalizer) : bracket2 D 𝔪 ≤ (bracket2 D 𝔩).normalizer :=
  fun A hA => (LieSubalgebra.mem_normalizer_iff _ _).2 fun B hB => by
    obtain ⟨c, a, v, S, h1, rfl⟩ := (mem_pull_lie_iff D m1 hp').1 hA
    obtain ⟨c', a', v', S', h2, rfl⟩ := (mem_pull_lie_iff D m1 hp).1 hB
    obtain ⟨z, e1, e2⟩ := exists_common_bracket_preimage D m1 (c, a, v, S) (c', a', v', S') (symplectic_lie_and_symm_of_block_condition m1 (hp' _ h1)).1 (symplectic_lie_and_symm_of_block_condition m1 (hp _ h2)).1
    exact Set.mem_of_eq_of_mem e2.symm (blocks_mem_pullLie D (Set.mem_of_eq_of_mem e1 ((𝔩.mem_normalizer_iff _).1 (h h1) _ h2)))
theorem generic_algebra_pull (base_ad_cube_mul_vec : MixedCoordinateStatement) (hPullData : ComplexStructureEquivariance) (hPullCompat : MumfordTateAlgebraStatement) (hT : T ∈ siegelBlockMatrices g r) : partner (pull D T) = bracket2 D (partner T) := by
  obtain ⟨v, S, e1, e2⟩ := graph_subgroup_pull D base_ad_cube_mul_vec hPullData hT
  obtain ⟨a1, a2, -⟩ := (hPullCompat g r).2.2 T hT
  obtain ⟨b1, b2, -⟩ := (hPullCompat g r').2.2 _ (pull_mem_and_coordinates D base_ad_cube_mul_vec hT).1
  have h1 := (mem_scalar_extension_iff_forall_map (U := (partner (pull D T)).toSubmodule)).1 b1.2.2
  simp only [e2, map_blocks_pull] at h1
  refine le_antisymm (b2 _ ((mem_scalar_extension_iff_forall_map (U := (bracket2 D (partner T)).toSubmodule)).2 fun l => ?_)) fun A hA => ?_
  · have := (mem_scalar_extension_iff_forall_map (U := (partner T).toSubmodule)).1 a1.2.2 l
    rw [e1, map_lie_block3] at this
    rw [e2, map_blocks_pull]
    exact blocks_mem_pullLie D this
  obtain ⟨c, a, v', S', h2, rfl⟩ := (mem_pull_lie_iff D m1 a1.2.1).1 hA
  obtain ⟨⟨c', a', v'', S''⟩, h3, e⟩ := a2 ⟨((partner (pull D T)).toSubmodule.comap (pullLieBlockLinearMap D m1)).map (lieBlockLinearMap2 ℚ m1), by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    obtain ⟨z, h1, h2⟩ := exists_common_bracket_preimage D m1 x y (symplectic_lie_and_symm_of_block_condition m1 (b1.2.1 _ hx)).1 (symplectic_lie_and_symm_of_block_condition m1 (b1.2.1 _ hy)).1
    exact ⟨z, Set.mem_of_eq_of_mem (s := (partner (pull D T) : Set _)) h2 ((partner _).lie_mem hx hy), h1⟩⟩
    ((mem_scalar_extension_iff_forall_map (U := ((partner (pull D T)).toSubmodule.comap (pullLieBlockLinearMap D m1)).map (lieBlockLinearMap2 ℚ m1))).2 fun l =>
      ⟨(_, _, _, _), h1 l, by rw [e1, map_lie_block3]; rfl⟩) h2
  obtain ⟨h4 | rfl, rfl, rfl, rfl⟩ := (lie_block_eq_iff c' c a' a v'' v' S'' S' m1).1 e
  swap
  · exact h3
  subst h4
  obtain ⟨l, hl⟩ : ∃ l : ℝ →ₗ[ℚ] ℚ, l 1 = 1 := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero (α := ℝ))
  have h5 := (partner _).add_mem h3 ((partner _).smul_mem (c - c') (h1 (l ∘ₗ imLm.restrictScalars ℚ)))
  refine Set.mem_of_eq_of_mem ?_ h5
  refine Eq.trans ?_ ((m1 g r').1 ℚ _ _ _ _ _ _ _ _ _).1.symm
  congr 1
  · simp [hl]
  · ext i j
    simp [local_rules]
  · ext i j
    simp [Matrix.mul_apply]
  · ext i j
    simp [congruenceLinearMap, Matrix.mul_apply]
theorem compatible_pull (base_ad_cube_mul_vec : MixedCoordinateStatement) (hPullData : ComplexStructureEquivariance) (hPullCompat : MumfordTateAlgebraStatement) (h : TorsionMatrixCompatibility 𝔩 T) : TorsionMatrixCompatibility (bracket2 D 𝔩) (pull D T) := by
  obtain ⟨a1, -, -, a2, -⟩ := (hPullCompat g r).2.2 T h.1
  rw [((hPullCompat g r').2.2 _ (pull_mem_and_coordinates D base_ad_cube_mul_vec h.1).1).2.2.2.1 _ (pullLie_parabolic D m1 h.2.1), generic_algebra_pull D m1 base_ad_cube_mul_vec hPullData hPullCompat h.1]
  exact pull_le_normalizer_of_le_normalizer D m1 h.2.1 a1.2.1 ((a2 _ h.2.1).1 h)
theorem pull_image_subset_orbit (base_ad_cube_mul_vec : MixedCoordinateStatement) (hPullData : ComplexStructureEquivariance) (hT : T ∈ siegelBlockMatrices g r) : pull D '' lieLocus 𝔩 T ⊆ lieLocus (bracket2 D 𝔩) (pull D T) := by
  rintro _ ⟨T', h, rfl⟩
  obtain ⟨v, S, e1, e2⟩ := graph_subgroup_pull D base_ad_cube_mul_vec hPullData hT
  obtain ⟨v', S', hvSpec, hSSpec⟩ := graph_subgroup_pull D base_ad_cube_mul_vec hPullData h.1
  refine ⟨(pull_mem_and_coordinates D base_ad_cube_mul_vec h.1).1, (mem_scalar_extension_iff_forall_map (U := (bracket2 D 𝔩).toSubmodule)).2 fun l => ?_⟩
  have := (mem_scalar_extension_iff_forall_map (U := 𝔩.toSubmodule)).1 h.2 l
  rw [e1, hvSpec, to_submodule_sub_to_submodule _ _ _ _ _ _ _ _ m1, map_lie_block3] at this
  rw [e2, hSSpec, to_submodule_sub_to_submodule _ _ _ _ _ _ _ _ m1, ← Matrix.sub_mul, ← Matrix.sub_mul, ← Matrix.mul_sub, map_blocks_pull]
  exact blocks_mem_pullLie D this

theorem pull_orbit_subset_and_dim_drop (l1 : coefficientNorm2) (exists_singleton_norm_lower_bound : Siegel2.hCoordBounds) (hLocalUnif2 : LocalUniformization) (minLie : MinimalLieDomainProperties) (base_ad_cube_mul_vec : MixedCoordinateStatement) (hPullData : ComplexStructureEquivariance) (hPullCompat : MumfordTateAlgebraStatement) (hAdmissible42 : UnipotentDecompositionStatement) (h : TorsionMatrixCompatibility 𝔩 T)
    (hw : lowerRightBlock2 g r ∈ partner T) : lieLocus (bracket2 D 𝔩) (pull D T) ⊆ pull D '' lieLocus 𝔩 T ∧ ∀ 𝔢 : Sub r, modular_uniform_below_budget g 𝔢 ≤ 𝔩 →
      (∀ S ∈ 𝔢, Dᵀ * S * D = 0) → hFinMod (bracket2 D 𝔩) (pull D T) + Module.finrank ℚ 𝔢 ≤ hFinMod 𝔩 T := by
  have hp := h.2.1
  have h' := compatible_pull D m1 base_ad_cube_mul_vec hPullData hPullCompat h
  obtain ⟨a1, -, -, a2, -⟩ := (hPullCompat g r).2.2 T h.1
  have hn := (a2 _ hp).1 h
  have hw' : lowerRightBlock2 g r' ∈ (bracket2 D 𝔩).normalizer := pull_le_normalizer_of_le_normalizer D m1 hp a1.2.1 hn (by
    simpa only [lowerRightBlock2, Matrix.zero_mul, Matrix.mul_zero] using blocks_mem_pullLie D hw)
  obtain ⟨c0, c1, c2, hCoeffBounds4⟩ := pull_mem_and_coordinates D base_ad_cube_mul_vec h.1
  obtain ⟨-, b2, hExistsRelation, hDecomp⟩ := hAdmissible42 g r T h.1
  obtain ⟨t, -, -, hExistsN⟩ := hExistsRelation 𝔩 hp (hn hw)
  obtain ⟨n1, hNSpecFirst, d1⟩ := hExistsN h
  obtain ⟨-, hRLower, hSecondAux, -⟩ := hAdmissible42 g r' _ c0
  obtain ⟨t', -, -, hImageBound⟩ := hSecondAux _ h'.2.1 hw'
  obtain ⟨secondIndex, hWSpec, hFormula⟩ := hImageBound h'
  have hFirstComp := ((b2 _ _ _ t).2.1 n1).1
  have hSecondComp := ((hRLower _ _ _ t').2.1 secondIndex).1
  rw [c1] at hSecondComp hFormula
  rw [c1, c2, hCoeffBounds4] at hWSpec
  have dec : ∀ {c a v S}, toSubmodule2 c a v S ∈ bracket2 D 𝔩 → (∃ c', toSubmodule2 c' a 0 0 ∈ 𝔩) ∧
      v ∈ (weight_polynomial_matrix_bound 𝔩).map (mulRightLinearMap _ ℚ D) ∧ S ∈ (two_pow_mono 𝔩).map (congruenceLinearMap D) := fun h => by
    obtain ⟨c', a', v', S', h1, e⟩ := (mem_pull_lie_iff D m1 hp).1 h
    obtain ⟨-, rfl, rfl, rfl⟩ := (lie_block_eq_iff _ _ _ _ _ _ _ _ m1).1 e
    obtain ⟨hDimLe11, k1_2, k2⟩ := components_mem_of_grading_normalizes m1 hp (hn hw) h1
    exact ⟨⟨_, hDimLe11⟩, ⟨_, k1_2, rfl⟩, _, k2, rfl⟩
  have f1 : weight_polynomial_matrix_bound (bracket2 D 𝔩) ≤ _ := fun _ h => (dec ((mem_vectorPart_iff m1).1 h)).2.1
  have f2 : two_pow_mono (bracket2 D 𝔩) ≤ _ := fun _ h => (dec ((mem_symPart_iff m1).1 h)).2.2
  let ad := LinearMap.mulLeft ℝ (hcLe2 (tau2 T)) - LinearMap.mulRight ℝ (hcLe2 (tau2 T))
  have hInfLe : project2 (baseBlockLieSubalgebra (bracket2 D 𝔩)) ⊓ anticommutingSubmodule (tau2 T) ≤ project2 (baseBlockLieSubalgebra 𝔩) := fun Y hY => by
    have k1_2 : ad Y ∈ project2 (baseBlockLieSubalgebra 𝔩) := map_mem_of_mem_scalar_extension (U := (baseBlockLieSubalgebra (bracket2 D 𝔩)).toSubmodule) _ ad (fun a ha => by
      obtain ⟨c, hc⟩ := (dec ((mem_levi_iff m1 h'.2.1).1 ha)).1
      refine map_mem_of_mem_scalar_extension (U := (Siegel2.partner (tau2 T)).toSubmodule) _ (LinearMap.mulRight ℝ (realMatrix a) - LinearMap.mulLeft ℝ (realMatrix a))
        (fun x hx => ?_) _ ((hLocalUnif2 g).2.2.2.2 _ h.1.2).1.2.2
      have k2 := (mem_levi_iff m1 a1.2.1).1 ((hDecomp hw).ge hx)
      have hLower8 := (𝔩.mem_normalizer_iff _).1 (hn k2) _ hc
      rw [lie_bracket_lie_block _ _ _ _ _ _ m1 (symplectic_lie_and_symm_of_block_condition m1 (a1.2.1 _ k2)).1 (symplectic_lie_and_symm_of_block_condition m1 (hp _ hc)).1] at hLower8
      have hSquareNeg := to_real_mem_scalar_extension (K := (baseBlockLieSubalgebra 𝔩).toSubmodule) ((mem_levi_iff m1 hp).2 (components_mem_of_grading_normalizes m1 hp (hn hw) hLower8).1)
      rw [realMatrix_eq_linear, map_sub, ← realMatrix_eq_linear, ← realMatrix_eq_linear, rat_to_real_matrix_mul, rat_to_real_matrix_mul] at hSquareNeg
      exact hSquareNeg) Y hY.1
    have k2 : ad (ad Y) ∈ project2 (baseBlockLieSubalgebra 𝔩) := map_mem_of_mem_scalar_extension (U := (baseBlockLieSubalgebra 𝔩).toSubmodule) _ ad hFirstComp.2.2 _ k1_2
    have hLower8 : Y * hcLe2 (tau2 T) = -(hcLe2 (tau2 T) * Y) := eq_neg_of_add_eq_zero_right hY.2
    have hSquareNeg : ∀ Z, hcLe2 (tau2 T) * (hcLe2 (tau2 T) * Z) = -Z := fun Z => by
      rw [← Matrix.mul_assoc, ((l1 g).1 _ hFirstComp.1).1, neg_one_mul]
    refine Set.mem_of_eq_of_mem ?_ ((project2 (baseBlockLieSubalgebra 𝔩)).smul_mem (-4⁻¹) k2)
    simp only [ad, LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, mul_sub, sub_mul, mul_assoc,
      hLower8, hSquareNeg, mul_neg, neg_mul]
    module
  have _ := exists_singleton_norm_lower_bound
  refine ⟨fun X hX => ?_, fun 𝔢 e1 e2 => ?_⟩
  · rw [hWSpec] at hX
    obtain ⟨x0, x1, hx0Mem, hx1Mem⟩ := hX
    obtain ⟨hAmbient, k1_2, k2, hLower8, -⟩ := (minLie g _ _).1 hSecondComp
    rw [← hLower8] at x1
    obtain ⟨x, hx, ex⟩ := map_mem_of_mem_scalar_extension ((baseChangeSubmodule ℝ (weight_polynomial_matrix_bound 𝔩)).map (mulRightLinearMap _ ℝ (realMatrix D))) LinearMap.id (fun y hy => by
      obtain ⟨z, hz, rfl⟩ := f1 hy
      exact ⟨_, to_real_mem_scalar_extension hz, (rat_to_real_matrix_mul z D).symm⟩) _ hx0Mem
    obtain ⟨y, hy, hyEq⟩ := map_mem_of_mem_scalar_extension ((baseChangeSubmodule ℂ (two_pow_mono 𝔩)).map (congruenceLinearMap (local_rules (realMatrix D)))) LinearMap.id (fun y hy => by
      obtain ⟨z, hz, rfl⟩ := f2 hy
      refine ⟨_, Submodule.subset_span ⟨z, hz, rfl⟩, ?_⟩
      rw [of_real_matrix_rat_cast]
      exact ((Matrix.map_mul (f := Rat.castHom ℂ)).trans
        (congrArg (· * D.map (Rat.castHom ℂ)) (Matrix.map_mul (f := Rat.castHom ℂ) (L := Dᵀ) (M := z)))).symm)
      _ hx1Mem
    obtain ⟨firstWitness, hFirstWitness, y2, hSecondWitness, -⟩ := (base_ad_cube_mul_vec g r).2.1 _ x1.1 (lowerUnit T + x) _ (((base_ad_cube_mul_vec g r).1 T h.1).2.1.add (isSymm_of_mem_span2 ℂ t.2.1 y hy))
    refine ⟨_, hNSpecFirst.ge ⟨firstWitness, ?_, by rwa [y2, add_sub_cancel_left], by rwa [hSecondWitness, add_sub_cancel_left]⟩, ?_⟩
    · rw [hFirstWitness]
      exact ⟨x1.1, rationalSpan_mono ℝ (A := hAmbient.toSubmodule) (k2.2 _ ((inf_le_inf_right _
        (rationalSpan_mono ℝ (A := hAmbient.toSubmodule) k1_2)).trans hInfLe)) x1.2⟩
    · rw [pull, hFirstWitness, y2, hSecondWitness, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul, show x * realMatrix D = lowerUnit X - _ from ex,
        show (local_rules (realMatrix D))ᵀ * y * local_rules (realMatrix D) = hSignSq X - _ from hyEq, add_sub_cancel, add_sub_cancel]
      exact ((base_ad_cube_mul_vec g r').1 X x0).1
  · have hDimLe11 : Siegel2.hFinMod (baseBlockLieSubalgebra (bracket2 D 𝔩)) (tau2 T) ≤ Siegel2.hFinMod (baseBlockLieSubalgebra 𝔩) (tau2 T) :=
      Nat.div_le_div_right (Submodule.finrank_mono (le_inf hInfLe inf_le_right))
    have k1_2 := (Submodule.finrank_mono f1).trans (Submodule.finrank_map_le _ _)
    have k2 := Submodule.finrank_mono f2
    have hLower8 := LinearMap.finrank_range_add_finrank_ker ((congruenceLinearMap D).domRestrict (two_pow_mono 𝔩))
    have hSquareNeg := Submodule.finrank_mono (s := 𝔢.comap (two_pow_mono 𝔩).subtype) (t := LinearMap.ker ((congruenceLinearMap D).domRestrict (two_pow_mono 𝔩)))
      fun S hS => e2 S.1 hS
    rw [(Submodule.comapSubtypeEquivOfLe fun S hS =>
      (mem_symPart_iff m1).2 (e1 (((m1 g r).2.2.1 𝔢 _).2 ⟨S, hS, rfl⟩))).finrank_eq] at hSquareNeg
    rw [LinearMap.range_domRestrict] at hLower8
    linarith [(add_le_add k2 hSquareNeg).trans_eq hLower8]

theorem pullLie_conj_unipotent (rho_inv_mul_rho : JacobiGroupLiftStatement) (b : IsPowerProductForm g r ℚ) {s : ReducedFourVertexData r ℚ} (hs : s.IsSymm) (hp : ∀ A ∈ 𝔩, IsParabolicInfinitesimal A) (c : HasBoundedDuplicationModel (jacobiBlockMatrix 1 b s) 𝔩 𝔪) :
    ∀ A ∈ bracket2 D 𝔩, jacobiBlockMatrix 1 (b * D) (Dᵀ * s * D) * A * (jacobiBlockMatrix 1 (b * D) (Dᵀ * s * D))⁻¹ ∈ bracket2 D 𝔪 := fun A hA => by
  obtain ⟨t, a, v, S, h, rfl⟩ := (mem_pull_lie_iff D m1 hp).1 hA
  have ha := (symplectic_lie_and_symm_of_block_condition m1 (hp _ h)).1
  rw [c, unipotent_conj_blocks rho_inv_mul_rho (one_mem _) b hs t ha] at h
  rw [unipotent_conj_blocks rho_inv_mul_rho (one_mem _) _ (transpose_mul_mul_is_symm D hs) t ha]
  refine Set.mem_of_eq_of_mem ?_ (blocks_mem_pullLie D h)
  simp only [inv_one, Matrix.one_mul, Matrix.mul_one, ← Matrix.mul_assoc a, pairing_mul_right, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
theorem pull_action_unipotent (routing_lower_bound : GramDeterminantBounds) (rho_inv_mul_rho : JacobiGroupLiftStatement) (base_ad_cube_mul_vec : MixedCoordinateStatement) (hPullData : ComplexStructureEquivariance) (b : IsPowerProductForm g r ℚ) {s : ReducedFourVertexData r ℚ} (hs : s.IsSymm)
    (hT : T ∈ siegelBlockMatrices g r) : pull D (rationalSymplecticAction (jacobiBlockMatrix 1 b s) T) = rationalSymplecticAction (jacobiBlockMatrix 1 (b * D) (Dᵀ * s * D)) (pull D T) := by
  obtain ⟨c0, c1, c2, hCoeffBounds4⟩ := pull_mem_and_coordinates D base_ad_cube_mul_vec hT
  obtain ⟨a1, a2, a3⟩ := translation_action_coordinates routing_lower_bound m1 base_ad_cube_mul_vec hT b hs
  obtain ⟨b1, b2, hExistsRelation⟩ := translation_action_coordinates routing_lower_bound m1 base_ad_cube_mul_vec c0 (b * D) (transpose_mul_mul_is_symm D hs)
  rw [← ((base_ad_cube_mul_vec g r').1 _ ((hPullData g r' _ c0).2.2.2 _ (lift_isLowFixing rho_inv_mul_rho (one_mem _) (b * D) (transpose_mul_mul_is_symm D hs))).1).1, b1, b2, hExistsRelation, c1, c2,
    hCoeffBounds4, pull, a1, a2, a3, rat_to_real_matrix_mul, rat_to_real_matrix_mul, rat_to_real_matrix_mul, pairing_mul_right, show realMatrix Dᵀ = (realMatrix D)ᵀ from rfl, ← Matrix.smul_mul,
    ← Matrix.mul_smul, ← Matrix.add_mul _ _ (realMatrix D), ← Matrix.add_mul _ _ (realMatrix D), ← Matrix.mul_add (realMatrix D)ᵀ, of_real_matrix_mul3, of_real_matrix_mul3,
    Matrix.mul_add, Matrix.add_mul _ _ (local_rules _)]
  rfl
omit m1 in
theorem estimates_of_local_uniformization (l1 : coefficientNorm2) (routing_lower_bound : GramDeterminantBounds) (exists_singleton_norm_lower_bound : Siegel2.hCoordBounds) (hLocalUnif2 : LocalUniformization) (minLie : MinimalLieDomainProperties) (m1 : LieBlockAlgebraStatement) (rho_inv_mul_rho : JacobiGroupLiftStatement) (base_ad_cube_mul_vec : MixedCoordinateStatement) (hPullData : ComplexStructureEquivariance)
    (hPullCompat : MumfordTateAlgebraStatement) (hAuxBound24 : ConjugationTransportStatement) (hAdmissible42 : UnipotentDecompositionStatement) : FaithfulEmbeddingsFromColumns := by
  refine fun g r r' D => ⟨fun T hT => ?_, fun 𝔩 hp A => mem_pull_lie_iff D m1 hp⟩
  have e := ((base_ad_cube_mul_vec g r).1 T hT).1
  have c0 := (pull_mem_and_coordinates D base_ad_cube_mul_vec hT).1
  refine ⟨c0, generic_algebra_pull D m1 base_ad_cube_mul_vec hPullData hPullCompat hT, ?_, ?_, fun 𝔩 h => ⟨compatible_pull D m1 base_ad_cube_mul_vec hPullData hPullCompat h, ?_⟩⟩
  · rw [← congrArg traceOrthogonalCenter e, pull, point_model_offdiag_block, point_model_offdiag_block, of_real_matrix_mul3, Matrix.mul_assoc]
  · rw [← congrArg (fun X : CoordinateFamily (g + r) => X.submatrix (Fin.natAdd g) (Fin.natAdd g)) e, pull, point_to_model_lower_right_block, point_to_model_lower_right_block,
      show (lowerUnit T * realMatrix D).toRows₂ = (lowerUnit T).toRows₂ * realMatrix D from rfl]
    simp only [of_real_matrix_mul3, transpose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_assoc]
  obtain ⟨⟨b, s, hs, hw⟩, -⟩ := hAdmissible42 g r T hT
  have hPq := lift_isLowFixing rho_inv_mul_rho (one_mem _) b hs
  have pq' := lift_isLowFixing rho_inv_mul_rho (one_mem _) (b * D) (transpose_mul_mul_is_symm D hs)
  obtain ⟨𝔪, c⟩ := exists_conj_image (det_isUnit_of_lowFixing hPq) 𝔩
  obtain ⟨a1, -, a2, a3⟩ := ((hAuxBound24 g r _ hPq).2.2.2 _ _ c).2.2 T hT
  have c' : HasBoundedDuplicationModel (jacobiBlockMatrix 1 (b * D) (Dᵀ * s * D)) (bracket2 D 𝔩) (bracket2 D 𝔪) := fun A => ⟨pullLie_conj_unipotent D m1 rho_inv_mul_rho b hs h.2.1 c A, fun hA => by
    have := pullLie_conj_unipotent D m1 rho_inv_mul_rho (-b) hs.neg (a1 h).2.1 (unipotent_inv rho_inv_mul_rho b s ▸ lie_conjugacy_inv (det_isUnit_of_lowFixing hPq) c) _ hA
    rwa [Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul, ← unipotent_inv rho_inv_mul_rho, nonsing_inv_nonsing_inv _ (det_isUnit_of_lowFixing pq'),
      Matrix.mul_assoc, nonsing_inv_mul_cancel_right _ _ (det_isUnit_of_lowFixing pq'),
      nonsing_inv_mul_cancel_left _ _ (det_isUnit_of_lowFixing pq')] at this⟩
  obtain ⟨-, -, b2, hExistsRelation⟩ := ((hAuxBound24 g r' _ pq').2.2.2 _ _ c').2.2 _ c0
  obtain ⟨k1_2, k2⟩ := pull_orbit_subset_and_dim_drop D m1 l1 exists_singleton_norm_lower_bound hLocalUnif2 minLie base_ad_cube_mul_vec hPullData hPullCompat hAdmissible42 (a1 h) hw
  rw [pull_action_unipotent D m1 routing_lower_bound rho_inv_mul_rho base_ad_cube_mul_vec hPullData b hs hT] at k1_2 k2
  rw [← a2, ← b2] at k1_2
  rw [a3, hExistsRelation] at k2
  refine ⟨(pull_image_subset_orbit D m1 base_ad_cube_mul_vec hPullData hT).antisymm fun X hX => ?_,
    fun 𝔢 h1 => k2 𝔢 ((conj_le_iff (det_isUnit_of_lowFixing hPq) ((hAuxBound24 g r _ hPq).2.1 𝔢) c).1 h1)⟩
  obtain ⟨_, ⟨Y, hY, rfl⟩, e1⟩ := k1_2 ⟨X, hX, rfl⟩
  have can := fun Z hZ => action_inv_cancel2 routing_lower_bound hPullData hAuxBound24 (hAuxBound24 g r' _ pq').1 (T := Z) hZ
  rw [nonsing_inv_nonsing_inv _ (det_isUnit_of_lowFixing pq')] at can
  rw [pull_action_unipotent D m1 routing_lower_bound rho_inv_mul_rho base_ad_cube_mul_vec hPullData b hs hY.1] at e1
  exact ⟨Y, hY, by rw [← can _ (pull_mem_and_coordinates D base_ad_cube_mul_vec hY.1).1, e1, can X hX.1]⟩

end MixedShimura2.ParabolicLieAlgebraBounds
