/- Reading edition
Proves monotonicity of rational spans, that subspaces stable under a positive period part
are complementary to their symplectic orthogonal, and an existence result for ambient Lie
data under many inputs.
-/

import P.MixedShimura.L.LieSubalgebraBoundAssembly
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace MixedShimura2.ParabolicLieAlgebraBounds
open Matrix Complex Siegel2 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {m n : Type} (K : Type) [Field K] [CharZero K]
omit [CharZero K] in
theorem rationalSpan_mono {A B : Submodule ℚ (Matrix m n ℚ)} (h : A ≤ B) : baseChangeSubmodule K A ≤ baseChangeSubmodule K B := Submodule.span_mono (Set.image_mono h)
theorem scalar_extension_le_sup {U A B : Submodule ℚ (Matrix m n ℚ)} (h : U ≤ A ⊔ B) : baseChangeSubmodule K U ≤ baseChangeSubmodule K A ⊔ baseChangeSubmodule K B :=
  scalar_extension_le_of_le_span K (s := A ∪ B) (by rwa [Submodule.span_union, Submodule.span_eq, Submodule.span_eq]) _ fun x hx => hx.elim
    (fun h => Submodule.mem_sup_left (Submodule.subset_span ⟨x, h, rfl⟩))
    fun h => Submodule.mem_sup_right (Submodule.subset_span ⟨x, h, rfl⟩)
omit [CharZero K] in
theorem isSymm_of_mem_span2 {L : Submodule ℚ (Matrix n n ℚ)} (h : ∀ S ∈ L, S.IsSymm) : ∀ Y ∈ baseChangeSubmodule K L, Y.IsSymm :=
  map_mem_of_mem_scalar_extension (LinearMap.eqLocus (transposeLinearEquiv n n K K).toLinearMap LinearMap.id) LinearMap.id
    fun S hS => (h S hS).map _
end
theorem is_nilpotent_lie_block_zero_zero (v : IsPowerProductForm g r ℚ) (S : ReducedFourVertexData r ℚ) : IsNilpotent (toSubmodule2 0 0 v S) :=
  IsNilpotent.map (r := fromBlocks 0 (fromCols 0 v) (fromRows (-(vᵀ * J (Fin g) ℚ)) 0)
    (fromBlocks (-(0 : ℚ) • 1) S 0 ((0 : ℚ) • 1))) ⟨3, by
      simp [pow_succ, fromBlocks_multiply, fromCols_mul_fromRows, fromCols_mul_fromBlocks, fromRows_mul_fromCols,
        fromBlocks_mul_fromRows]⟩ (reindexAlgEquiv ℚ ℚ (e3 g r))
theorem vanishes_of_commute_complex_structure (l1 : coefficientNorm2) {𝔩 : Lie g} {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) (h : ∀ A ∈ 𝔩, hcLe2 τ * toR A = toR A * hcLe2 τ) :
    Siegel2.hFinMod 𝔩 τ = 0 := by
  have : project2 𝔩 ⊓ anticommutingSubmodule τ = ⊥ := eq_bot_iff.2 fun Y hY => by
    have h1 : hcLe2 τ * Y = Y * hcLe2 τ := map_mem_of_mem_scalar_extension (U := 𝔩.toSubmodule)
      (LinearMap.eqLocus (LinearMap.mulLeft ℝ (hcLe2 τ)) (LinearMap.mulRight ℝ (hcLe2 τ))) LinearMap.id h Y hY.1
    have h2 : hcLe2 τ * Y + Y * hcLe2 τ = 0 := hY.2
    rw [← h1, ← two_smul ℝ, smul_eq_zero_iff_right two_ne_zero] at h2
    have h3 := congrArg (hcLe2 τ * ·) h2
    simpa only [← Matrix.mul_assoc, ((l1 g).1 τ hτ).1, neg_one_mul, mul_zero, neg_eq_zero, Submodule.mem_bot] using h3
  rw [Siegel2.hFinMod, this, finrank_bot]
def logDeriv2 (g r : ℕ) (R : Type) [Field R] : LinearMap.BilinForm R (IsPowerProductForm g r R) :=
  LinearMap.mk₂ R (fun x y => (xᵀ * (J (Fin g) R * y)).trace) (fun _ _ _ => by simp [Matrix.add_mul])
    (fun _ _ _ => by simp) (fun _ _ _ => by simp [Matrix.mul_add]) fun _ _ _ => by simp
theorem block_pairing_skew {R : Type} [Field R] (x y : IsPowerProductForm g r R) : logDeriv2 g r R x y = -logDeriv2 g r R y x := by
  simp only [logDeriv2, LinearMap.mk₂_apply]
  rw [← trace_transpose, transpose_mul, transpose_mul, transpose_transpose, J_transpose, Matrix.mul_neg,
    Matrix.neg_mul, trace_neg, Matrix.mul_assoc]
theorem block_pairing_symplectic_lie_skew_adjoint {R : Type} [Field R] {a : MatrixFamily g R} (h : IsInfinitesimallySymplectic a) (x y : IsPowerProductForm g r R) :
    logDeriv2 g r R x (a * y) = -logDeriv2 g r R (a * x) y := by
  simp only [logDeriv2, LinearMap.mk₂_apply]
  rw [← Matrix.mul_assoc (J _ _), eq_neg_of_add_eq_zero_right h, transpose_mul]
  simp only [Matrix.neg_mul, Matrix.mul_neg, trace_neg, Matrix.mul_assoc]
theorem isCompl_symplectic_orthogonal (l1 : coefficientNorm2) {B : Submodule ℚ (IsPowerProductForm g r ℚ)} {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g)
    (h : ∀ b ∈ B, hcLe2 τ * realMatrix b ∈ baseChangeSubmodule ℝ B) : IsCompl B ((logDeriv2 g r ℚ).orthogonal B) := by
  refine (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint fun x y h => by rw [block_pairing_skew, h, neg_zero]).2
    (Submodule.disjoint_def.2 fun x hx hx' => ?_)
  have h1 : logDeriv2 g r ℝ (realMatrix x) (hcLe2 τ * realMatrix x) = 0 := map_mem_of_mem_scalar_extension ⊥ (logDeriv2 g r ℝ (realMatrix x)) (fun y hy => by
    have h2 : logDeriv2 g r ℚ x y = 0 := by rw [block_pairing_skew, show logDeriv2 g r ℚ y x = 0 from hx' y hy, neg_zero]
    have h3 := (AddMonoidHom.map_trace (Rat.castHom ℝ) (xᵀ * (J (Fin g) ℚ * y))).symm.trans
      ((congrArg (Rat.castHom ℝ) h2).trans (map_zero _))
    rw [Matrix.map_mul, Matrix.map_mul, ← int_cast_symplecticJ ℚ, show (intMatrixCast2 ℚ (J (Fin g) ℤ)).map (Rat.castHom ℝ) = _ from ratCast_intCast_matrix2 ℝ _,
      int_cast_symplecticJ] at h3
    exact h3) _ (h x hx)
  have hp := ((l1 g).1 τ hτ).2.2.1
  have h2 : ∑ j, ((realMatrix x)ᵀ * (extendModuli τ * realMatrix x)) j j = 0 := by
    show ((realMatrix x)ᵀ * (extendModuli τ * realMatrix x)).trace = 0
    rw [extendModuli, Matrix.neg_mul, Matrix.mul_neg, trace_neg, Matrix.mul_assoc, neg_eq_zero]
    exact h1
  ext i j
  by_contra hNonzero
  exact (hp.dotProduct_mulVec_pos (x := (realMatrix x)ᵀ j) fun e => hNonzero (Rat.cast_eq_zero.1 (congrFun e i))).ne'
    ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => hp.posSemidef.dotProduct_mulVec_nonneg ((realMatrix x)ᵀ j)).1 h2 j
      (Finset.mem_univ j))

theorem exists_ambient_extension_data (l1 : coefficientNorm2) (hLocalUnif2 : LocalUniformization) (t0 : ExistsPointCommutingWithLieCentralizer) (m1 : LieBlockAlgebraStatement) (base_ad_cube_mul_vec : MixedCoordinateStatement) (hPullCompat : MumfordTateAlgebraStatement) (hAdmissible42 : UnipotentDecompositionStatement) (hInput33 : WeaklySpecialLatticeStatement) {𝔮 𝔟 : Lie (g + r)}
    {𝔲 : Sub r} {T : CoordinateFamily (g + r)} (hA : IsAdmissibleExtension 𝔮 T) (hw : lowerRightBlock2 g r ∈ 𝔮) (h1 : 𝔟 ≤ 𝔮) (h2 : 𝔮 ≤ 𝔟.normalizer) (h3 : modular_uniform_below_budget g 𝔲 ≤ 𝔟) :
    ∃ ambientLie uPrime2, 𝔲 ≤ uPrime2 ∧ AdmissibleLieDecomposition 𝔮 𝔟 ambientLie uPrime2 ∧ ((∀ x ∈ weight_polynomial_matrix_bound 𝔮, ∀ y ∈ weight_polynomial_matrix_bound 𝔮, scaledBoxBudget x y ∈ 𝔲) → uPrime2 = 𝔲) := by
  have hNilpotent := hA.2.1
  have pb : ∀ A ∈ 𝔟, IsParabolicInfinitesimal A := fun A h => hNilpotent A (h1 h)
  obtain ⟨normSub, -, eq, -⟩ := (hAdmissible42 g r T hA.1).2.2.1 𝔮 hNilpotent (𝔮.le_normalizer hw)
  replace eq := eq hw
  have nb : ∀ T, IsAdmissibleExtension 𝔮 T → TorsionMatrixCompatibility 𝔟 T := fun T h =>
    (((hPullCompat g r).2.2 T h.1).2.2.2.1 𝔟 pb).2 ((((hPullCompat g r).2.2 T h.1).2.1 𝔮 h.2.2).trans h2)
  have gb : ∀ T, IsAdmissibleExtension 𝔮 T → (Siegel2.TorsionMatrixCompatibility (baseBlockLieSubalgebra 𝔟) (tau2 T) ∧ ∀ b ∈ weight_polynomial_matrix_bound 𝔟, hcLe2 (tau2 T) * realMatrix b ∈ baseChangeSubmodule ℝ (weight_polynomial_matrix_bound 𝔟)) ∧ _ := fun T h =>
    have a := (hAdmissible42 g r T h.1).2.2.1 𝔟 pb (h2 hw)
    have b := ((hAdmissible42 g r T h.1).2.1 _ _ _ a.1).2.1 (a.2.2.2 (nb T h)).1
    ⟨⟨b.1, fun x hx => (b.2.1 x hx).1⟩, (a.2.2.2 (nb T h)).2.1⟩
  have cp := isCompl_symplectic_orthogonal l1 hA.1.2 (gb T hA).1.2
  have hFirstProjLe : baseBlockLieSubalgebra 𝔟 ≤ baseBlockLieSubalgebra 𝔮 := fun _ h => (mem_levi_iff m1 hNilpotent).2 (h1 ((mem_levi_iff m1 pb).1 h))
  have hSecondProjLe : weight_polynomial_matrix_bound 𝔟 ≤ weight_polynomial_matrix_bound 𝔮 := fun _ h => (mem_vectorPart_iff m1).2 (h1 ((mem_vectorPart_iff m1).1 h))
  have hThirdProjLe : two_pow_mono 𝔟 ≤ two_pow_mono 𝔮 := fun _ h => (mem_symPart_iff m1).2 (h1 ((mem_symPart_iff m1).1 h))
  have hLeIdeal : 𝔲 ≤ two_pow_mono 𝔟 := fun S h => (mem_symPart_iff m1).2 (h3 (((m1 g r).2.2.1 𝔲 _).2 ⟨S, h, rfl⟩))
  obtain ⟨L, L1, L2, hCoordBounds, LocalUniformization, hLastSpec⟩ : ∃ L : Sub r, 𝔲 ≤ L ∧ L ≤ two_pow_mono 𝔮 ∧ two_pow_mono 𝔮 ≤ L ⊔ two_pow_mono 𝔟 ∧ (∀ x ∈ weight_polynomial_matrix_bound 𝔮, ∀ y ∈ weight_polynomial_matrix_bound 𝔮, scaledBoxBudget x y ∈ L) ∧
      ((∀ x ∈ weight_polynomial_matrix_bound 𝔮, ∀ y ∈ weight_polynomial_matrix_bound 𝔮, scaledBoxBudget x y ∈ 𝔲) → L ⊓ two_pow_mono 𝔟 = 𝔲) := by
    by_cases hP : ∀ x ∈ weight_polynomial_matrix_bound 𝔮, ∀ y ∈ weight_polynomial_matrix_bound 𝔮, scaledBoxBudget x y ∈ 𝔲
    · obtain ⟨L, a1, a2⟩ := IsModularLattice.exists_inf_eq_and_sup_eq hLeIdeal hThirdProjLe
      have a3 : 𝔲 ≤ L := a1.ge.trans inf_le_right
      exact ⟨L, a3, le_sup_right.trans a2.le, a2.ge.trans (sup_comm _ _).le, fun x hx y hy => a3 (hP x hx y hy),
        fun _ => (inf_comm _ _).trans a1⟩
    · exact ⟨_, hLeIdeal.trans hThirdProjLe, le_rfl, le_sup_left, normSub.2.2.2, fun h => absurd h hP⟩
  obtain ⟨t, -, ht⟩ := t0 g (baseBlockLieSubalgebra 𝔟)
  obtain ⟨𝔷, hZMem, hSingletonSpec⟩ := (hLocalUnif2 g).2.2.2.1 {t}
  simp only [Set.forall_mem_singleton] at hZMem hSingletonSpec
  have tr : IsSplitGadget (baseBlockLieSubalgebra 𝔮 ⊓ 𝔷) (weight_polynomial_matrix_bound 𝔮 ⊓ (logDeriv2 g r ℚ).orthogonal (weight_polynomial_matrix_bound 𝔟)) L := ⟨fun a h => normSub.1 a h.1, fun S h => normSub.2.1 S (L2 h),
    fun a ha v hWitness => ⟨normSub.2.2.1 a ha.1 v hWitness.1, fun x hx => by
      have h4 := (𝔟.mem_normalizer_iff _).1 (h2 ((mem_levi_iff m1 hNilpotent).1 ha.1)) _ ((mem_vectorPart_iff m1).1 hx)
      rw [lie_bracket_lie_block _ _ _ _ _ _ m1 (normSub.1 a ha.1) is_symplectic_lie_zero2] at h4
      have h5 := (components_mem_of_grading_normalizes m1 pb (h2 hw) h4).2.1
      simp only [Matrix.mul_zero, smul_zero, sub_zero, add_zero, zero_smul] at h5
      exact (block_pairing_symplectic_lie_skew_adjoint (normSub.1 a ha.1) x v).trans (neg_eq_zero.2 (hWitness.2 _ h5))⟩, fun x hx y hy => LocalUniformization x hx.1 y hy.1⟩
  obtain ⟨hm, e0, e1, e2⟩ := (m1 g r).2.2.2 true _ _ _ tr
  have le : mk true (baseBlockLieSubalgebra 𝔮 ⊓ 𝔷) (weight_polynomial_matrix_bound 𝔮 ⊓ (logDeriv2 g r ℚ).orthogonal (weight_polynomial_matrix_bound 𝔟)) L ≤ 𝔮 := fun A hA => by
    obtain ⟨c, hc, a, ha, v, hWitness, S, hS, e⟩ := (hm A).1 hA
    exact eq.ge ((((m1 g r).2.2.2 true _ _ _ normSub).1 A).2 ⟨c, hc, a, ha.1, v, hWitness.1, S, L2 hS, e⟩)
  have hw' := weight_mem_normalizer_mk m1 tr true
  have hTraceConsequence := fun T h => ((hAdmissible42 g r T h).2.1 _ _ _ tr).1.2
  clear hm
  generalize mk true (baseBlockLieSubalgebra 𝔮 ⊓ 𝔷) (weight_polynomial_matrix_bound 𝔮 ⊓ (logDeriv2 g r ℚ).orthogonal (weight_polynomial_matrix_bound 𝔟)) L = ambientLie at *
  refine ⟨ambientLie, L ⊓ two_pow_mono 𝔟, le_inf L1 hLeIdeal, ⟨⟨h1, h2, le, fun A hA => ?_⟩, fun T h => ?_⟩, hLastSpec⟩
  · obtain ⟨S, hS, rfl⟩ := ((m1 g r).2.2.1 _ A).1 hA
    exact ⟨(mem_symPart_iff m1).1 (e2.ge hS.1), (mem_symPart_iff m1).1 hS.2⟩
  obtain ⟨a0, a1, a2⟩ := ((hAdmissible42 g r T h.1).2.1 _ _ _ normSub).1.1 (eq ▸ h :)
  obtain ⟨τ', b1, b2, hTauPrimeSpec⟩ := ht _ (gb T h).1.1
  obtain ⟨x, hx, v', hv', ev⟩ := Submodule.mem_sup.1 (scalar_extension_le_sup ℝ (A := weight_polynomial_matrix_bound 𝔟) (B := weight_polynomial_matrix_bound 𝔮 ⊓ (logDeriv2 g r ℚ).orthogonal (weight_polynomial_matrix_bound 𝔟))
    (by rw [inf_comm, ← sup_inf_assoc_of_le _ hSecondProjLe, cp.sup_eq_top, top_inf_eq]) a1)
  obtain ⟨s', hs', y, hy, hSumEq⟩ := Submodule.mem_sup.1 (scalar_extension_le_sup ℂ hCoordBounds a2)
  obtain ⟨c1, c2, hFirstCoeff, hSecondCoeff, -⟩ := (base_ad_cube_mul_vec g r).2.1 τ' b1.1 v' s' (isSymm_of_mem_span2 ℂ tr.2.1 _ hs')
  have d1 : IsAdmissibleExtension ambientLie (point2 τ' v' s') := hTraceConsequence _ c1 (by
    rw [c2, hFirstCoeff, hSecondCoeff]
    refine ⟨⟨b1.1, tr.1, ?_⟩, hv', hs'⟩
    have := (hLocalUnif2 g).1 {baseBlockLieSubalgebra 𝔮, 𝔷}
    rw [sInf_pair, iInf_pair] at this
    rw [this]
    exact ⟨sub_add_cancel (hcLe2 τ') (hcLe2 (tau2 T)) ▸ (project2 (baseBlockLieSubalgebra 𝔮)).add_mem (rationalSpan_mono ℝ (A := (baseBlockLieSubalgebra 𝔟).toSubmodule) hFirstProjLe b1.2)
      a0.2.2, (hSingletonSpec _).2 b2⟩)
  have d2 : point2 τ' v' s' ∈ lieLocus 𝔟 T := by
    rw [(gb T h).2]
    refine ⟨c1, c2.symm ▸ b1, ?_, ?_⟩
    · rw [hFirstCoeff, ← ev, sub_add_cancel_right]
      exact neg_mem hx
    · rw [hSecondCoeff, ← hSumEq, sub_add_cancel_left]
      exact neg_mem hy
  have d3 := ((hInput33 g r _ _ (((hPullCompat g r).2.2 _ c1).2.2.1 _ d1).1).2.2.2.1 𝔟 ((hInput33 g r 𝔟 T (nb T h)).2.1 _ d2).1).1
  have hNormSpec := (((hAdmissible42 g r _ c1).2.2.1 _ d3.2.1 ((LieSubalgebra.mem_normalizer_iff _ _).2 fun A hA =>
    ⟨(ambientLie.mem_normalizer_iff _).1 hw' A hA.1, (𝔟.mem_normalizer_iff _).1 (h2 hw) A hA.2⟩)).2.2.2 d3).2.2
  have f1 : weight_polynomial_matrix_bound (ambientLie ⊓ 𝔟) = ⊥ := eq_bot_iff.2 fun v hWitness => cp.disjoint.le_bot
    ⟨(mem_vectorPart_iff m1).2 ((mem_vectorPart_iff m1).1 hWitness).2, (e1.le ((mem_vectorPart_iff m1).2 ((mem_vectorPart_iff m1).1 hWitness).1)).2⟩
  have f2 : two_pow_mono (ambientLie ⊓ 𝔟) = L ⊓ two_pow_mono 𝔟 := Submodule.ext fun S => by
    rw [← e2, Submodule.mem_inf, mem_symPart_iff m1, mem_symPart_iff m1, mem_symPart_iff m1, LieSubalgebra.mem_inf]
  rw [f1, f2, c2, finrank_bot, vanishes_of_commute_complex_structure l1 b1.1 fun A hA => by
    have := (mem_levi_iff m1 d3.2.1).1 hA
    exact hTauPrimeSpec A ((mem_levi_iff m1 pb).2 this.2) ((hZMem A).1 (e0.le ((mem_levi_iff m1 d1.2.1).2 this.1)).2)] at hNormSpec
  exact ⟨_, d2, d1, by omega⟩

theorem certificateBoxes (l1 : coefficientNorm2) (routing_lower_bound : GramDeterminantBounds) (hLocalUnif2 : LocalUniformization) (t0 : ExistsPointCommutingWithLieCentralizer) (m1 : LieBlockAlgebraStatement) (rho_inv_mul_rho : JacobiGroupLiftStatement) (base_ad_cube_mul_vec : MixedCoordinateStatement) (hPullData : ComplexStructureEquivariance) (hPullCompat : MumfordTateAlgebraStatement) (hAuxBound24 : ConjugationTransportStatement)
    (hAdmissible42 : UnipotentDecompositionStatement) (hInput33 : WeaklySpecialLatticeStatement) : SL := by
  intro g r 𝔮 𝔟 𝔲 T hA h1 h2 h3
  obtain ⟨⟨v₀, s₀, hs, hw⟩, -⟩ := hAdmissible42 g r T hA.1
  have hNilpotent := lift_isLowFixing rho_inv_mul_rho (one_mem _) v₀ hs
  have hu := det_isUnit_of_lowFixing hNilpotent
  obtain ⟨pq', hPQAux, -, hPqSpec⟩ := hAuxBound24 g r _ hNilpotent
  obtain ⟨qPart, hqPart⟩ := exists_conj_image hu 𝔮
  obtain ⟨bIdeal, hbPart⟩ := exists_conj_image hu 𝔟
  have A1 := ((hPqSpec _ _ hqPart).2.2 T hA.1).2.1 hA
  obtain ⟨liePart, uPrime2, hAdjointPairs, ⟨⟨-, -, hkAddTwo, hLower⟩, hWeightedMul⟩, hMulLe⟩ := exists_ambient_extension_data l1 hLocalUnif2 t0 m1 base_ad_cube_mul_vec hPullCompat hAdmissible42 hInput33 A1
    (((hPullCompat g r).2.2 _ A1.1).2.1 _ A1.2.2 hw) ((conj_le_iff hu hbPart hqPart).1 h1) ((conj_le_iff hu hqPart (conjugates_normalizer hu hbPart)).1 h2)
    ((conj_le_iff hu (hPQAux 𝔲) hbPart).1 h3)
  obtain ⟨𝔨, hKSpec⟩ := exists_conjugate_lie2 hu liePart
  have ci : HasBoundedDuplicationModel (jacobiBlockMatrix 1 v₀ s₀) (𝔨 ⊓ 𝔟) (liePart ⊓ bIdeal) := fun A => and_congr (hKSpec A) (hbPart A)
  refine ⟨𝔨, uPrime2, hAdjointPairs, ⟨⟨h1, h2, (conj_le_iff hu hKSpec hqPart).2 hkAddTwo, (conj_le_iff hu (hPQAux uPrime2) ci).2 hLower⟩, fun T h => ?_⟩,
    fun hP => hMulLe fun x hx y hy => ?_⟩
  · obtain ⟨X, a1, a2, a3⟩ := hWeightedMul _ (((hPqSpec _ _ hqPart).2.2 T h.1).2.1 h)
    rw [← ((hPqSpec _ _ hbPart).2.2 T h.1).2.2.1] at a1
    obtain ⟨T', a1, rfl⟩ := a1
    have hAuxOfMem := (((hAuxBound24 g r _ pq').2.2.2 _ _ (lie_conjugacy_inv hu hKSpec)).2.2 _ a2.1).2.1 a2
    have hInvSpec := action_inv_cancel2 routing_lower_bound hPullData hAuxBound24 pq' a1.1
    rw [nonsing_inv_nonsing_inv _ hu] at hInvSpec
    exact ⟨T', a1, hInvSpec ▸ hAuxOfMem, ((hPqSpec _ _ ci).2.2 T' a1.1).2.2.2.symm.trans a3⟩
  · have hExistsS : ∀ x ∈ weight_polynomial_matrix_bound qPart, ∃ S, toSubmodule2 0 0 x S ∈ 𝔮 := fun x hx => by
      obtain ⟨v', S', b1, -, b2⟩ := exists_inverse_conjugate_lie_block m1 rho_inv_mul_rho (one_mem _) v₀ hs hA.2.1 hqPart ((mem_vectorPart_iff m1).1 hx)
      rw [(b2 rfl rfl).1, Matrix.mul_zero, Matrix.zero_mul, inv_one, Matrix.one_mul] at b1
      exact ⟨S', b1⟩
    obtain ⟨S, hS⟩ := hExistsS x hx
    obtain ⟨S', hS'⟩ := hExistsS y hy
    obtain ⟨Z, hZSpec, e⟩ := ((m1 g r).2.2.1 𝔲 _).1 (hP _ hS _ hS' (is_nilpotent_lie_block_zero_zero _ _) (is_nilpotent_lie_block_zero_zero _ _)
      ((m1 g r).1 ℚ 0 0 0 0 0 x x S S).2.2.1 ((m1 g r).1 ℚ 0 0 0 0 0 y y S' S').2.2.1)
    have := ((lie_block_eq_iff _ _ _ _ _ _ _ _ m1).1 ((lie_bracket_lie_block 0 0 x y S S' m1 is_symplectic_lie_zero2 is_symplectic_lie_zero2).symm.trans e)).2.2.2
    simp only [mul_zero, zero_smul, add_zero, sub_zero] at this
    exact this ▸ hZSpec

end MixedShimura2.ParabolicLieAlgebraBounds
