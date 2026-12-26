/- Reading edition
Studies pairs of mutually inverse rational block matrices whose complexified conjugation
preserves the block normal form, constructs such frames from unipotent blocks, and derives
commutator membership from invariance hypotheses.
-/

import P.MixedShimura.B.BlockMatrixEvaluationKernel
import P.MixedShimura.T.TraceFormProjectionOnComplexSpan
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.AnalyticUniformization.ThetaTensorPowerProperties
open Matrix Complex Filter Topology Metric Siegel2 Siegel2.AnalyticUniformization
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem map_matrix_block {R R' : Type} [Field R] [Field R'] (f : R →+* R') (a : MatrixFamily g R) (v : IsPowerProductForm g r R)
    (v' : Matrix (Fin r) (SymplecticIndex g) R) (S c d : ReducedFourVertexData r R) :
    (matrixBlock a v v' S c d).map f = matrixBlock (a.map f) (v.map f) (v'.map f) (S.map f) (c.map f) (d.map f) := by
  ext i j
  obtain ⟨i, rfl⟩ := (e3 g r).surjective i
  obtain ⟨j, rfl⟩ := (e3 g r).surjective j
  simp only [matrixBlock, map_apply, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  rcases i with i | i | i <;> rcases j with j | j | j <;> simp
theorem toC_one : MixedShimura2.toC (1 : MatrixFamily g ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem toC_unipotent_block (v : IsPowerProductForm g r ℚ) (s : ReducedFourVertexData r ℚ) : MixedShimura2.toC (jacobiBlockMatrix 1 v s) = jacobiBlockMatrix 1 (v.map Rat.cast) (s.map Rat.cast) := by
  have h : (vᵀ * J (Fin g) ℚ).map (Rat.cast : ℚ → ℂ) = (v.map (Rat.cast : ℚ → ℂ))ᵀ * J (Fin g) ℂ :=
    map_mul_J_right (Rat.castHom ℂ).toAddMonoidHom vᵀ
  have o : (1 : ReducedFourVertexData r ℚ).map (Rat.castHom ℂ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
  refine (map_matrix_block (Rat.castHom ℂ) _ _ _ _ _ _).trans ?_
  rw [jacobiBlockMatrix, o, ← h, ← ratCast_mul, Matrix.mul_one, Matrix.mul_one]
  congr 1
  · exact toC_one
  · ext i j; simp
  · ext i j; simp
theorem toC_intMatrix_eq_cast {G : ℕ} (γ : SubFamily G) : MixedShimura2.toC (intToRat γ.1) = repMatrix ℂ γ := by ext i j; simp [MixedShimura2.toC, intToRat, repMatrix]

structure Frame2 (α α' : MatrixFamily (g + r) ℚ) : Prop where
  hInv19 : IsLowFixingSymplectic α
  mul : α * α' = 1
  conj : ∀ t a x (S : ReducedFourVertexData r ℂ), IsInfinitesimallySymplectic a → S.IsSymm → ∃ x' S', S'.IsSymm ∧
    MixedShimura2.toC α * toSubmodule2 t a x S * MixedShimura2.toC α' = toSubmodule2 t a x' S'
theorem translation_inverse_pair (m1 : LieBlockAlgebraStatement) (rho_inv_mul_rho : JacobiGroupLiftStatement) (v : IsPowerProductForm g r ℚ) {s : ReducedFourVertexData r ℚ} (hs : s.IsSymm) : Frame2 (jacobiBlockMatrix 1 v s) (jacobiBlockMatrix 1 (-v) (-s)) := by
  obtain ⟨k1_2, k2, hRhoSpec⟩ := (rho_inv_mul_rho g r).1 ℚ
  have h : jacobiBlockMatrix 1 v s * jacobiBlockMatrix 1 (-v) (-s) = 1 := by
    rw [(hRhoSpec 1 (one_mem _) v s).2.1, ← pairing_bilin_apply, Matrix.one_mul, Matrix.one_mul, map_neg, pairing_bilin_apply, pairing_self_eq_zero,
      add_neg_cancel, add_neg_cancel, neg_zero, smul_zero, add_zero, k2]
  refine ⟨(k1_2 _).2 ⟨1, one_mem _, v, s, hs, rfl⟩, h, fun t a x S ha hS => ⟨_, _, ?_, by
    rw [toC_unipotent_block v s, ((((rho_inv_mul_rho g r).1 ℂ).2.2 1 (one_mem _) _ _).2.2 t a x S ha), ← toC_unipotent_block, Matrix.mul_assoc, ← toC_mul4,
      h, toC_one, Matrix.mul_one, inv_one, Matrix.mul_one, Matrix.one_mul a]⟩⟩
  exact ((hS.add (pairing_is_symm m1 _ _)).sub ((pairing_is_symm m1 _ _).smul _)).add ((hs.map _).smul _)
theorem exists_inverse_frame_pair (m1 : LieBlockAlgebraStatement) (rho_inv_mul_rho : JacobiGroupLiftStatement) (v : IsPowerProductForm g r ℚ) {s : ReducedFourVertexData r ℚ} (hs : s.IsSymm) :
    ∃ α', Frame2 (jacobiBlockMatrix 1 v s) α' ∧ Frame2 α' (jacobiBlockMatrix 1 v s) :=
  ⟨_, translation_inverse_pair m1 rho_inv_mul_rho v hs, by simpa only [neg_neg] using translation_inverse_pair m1 rho_inv_mul_rho (-v) hs.neg⟩
theorem Frame2.to_complex_mul_eq_one {α α' : MatrixFamily (g + r) ℚ} (h : Frame2 α α') : MixedShimura2.toC α * MixedShimura2.toC α' = 1 := by rw [← toC_mul4, h.mul, toC_one]
def sandwich {K : Type} [Field K] (a a' : MatrixFamily g K) : MatrixFamily g K →ₗ[K] MatrixFamily g K :=
  LinearMap.mulRight K a' ∘ₗ LinearMap.mulLeft K a
theorem sandwich_apply {K : Type} [Field K] (a a' y : MatrixFamily g K) : sandwich a a' y = a * y * a' := rfl
theorem sandwich_mul_of_left_inverse {K : Type} [Field K] {a a' : MatrixFamily g K} (h : a' * a = 1) (y z : MatrixFamily g K) :
    sandwich a a' (y * z) = sandwich a a' y * sandwich a a' z := by
  simp only [sandwich_apply, Matrix.mul_assoc, ← Matrix.mul_assoc a' a, h, Matrix.one_mul]
theorem sandwich_swap_cancel {K : Type} [Field K] {a a' : MatrixFamily g K} (h : a * a' = 1) (y : MatrixFamily g K) : sandwich a a' (sandwich a' a y) = y := by
  simp only [sandwich_apply, Matrix.mul_assoc, ← Matrix.mul_assoc a a', h, Matrix.one_mul, Matrix.mul_one]
theorem to_complex_sandwich (a a' y : MatrixFamily g ℚ) : MixedShimura2.toC (sandwich a a' y) = sandwich (MixedShimura2.toC a) (MixedShimura2.toC a') (MixedShimura2.toC y) := by
  rw [sandwich_apply, sandwich_apply, toC_mul4, toC_mul4]

theorem commutator_mem_of_invariance (m1 : LieBlockAlgebraStatement) {Γ : Subgroup (SubFamily (g + r))} {A : MatrixFamily (g + r) ℚ} (h : SequenceQuotientData Γ A) (V : Submodule ℂ (MatrixFamily (g + r) ℂ))
    {t : ℂ} {a : MatrixFamily g ℂ} {v : IsPowerProductForm g r ℂ} {S : ReducedFourVertexData r ℂ} (ha : IsInfinitesimallySymplectic a) (hS : S.IsSymm)
    (hV : ∀ γ ∈ Γ, conjAction3 ℂ γ (toSubmodule2 t a v S) - toSubmodule2 t a v S ∈ V) : MixedShimura2.toC A * toSubmodule2 t a v S - toSubmodule2 t a v S * MixedShimura2.toC A ∈ V := by
  obtain ⟨n, c, γ, hγ, h⟩ := h
  have h1 := mem_of_rational_projections_mem (LinearMap.eqLocus (LinearMap.mulLeft ℂ (MixedShimura2.toC A) - LinearMap.mulRight ℂ (MixedShimura2.toC A))
    (∑ i, (c i : ℂ) • (sandwich (repMatrix ℂ (γ i)) (repMatrix ℂ (γ i)⁻¹) - LinearMap.id))) (toSubmodule2 t a v S) fun l => by
      have h2 := ((m1 g r).2.1 ℚ _ (l t)).2 ⟨_, _, _, is_symplectic_lie_map l.toAddMonoidHom ha, hS.map _,
        map_lie_block2 l.toAddMonoidHom t a v S⟩
      have h3 := congrArg (Algebra.linearMap ℚ ℂ).mapMatrix (h _ ⟨h2.1, _, h2.2⟩)
      have e : ∀ x : MatrixFamily (g + r) ℚ, (Algebra.linearMap ℚ ℂ).mapMatrix x = MixedShimura2.toC x := fun _ => rfl
      rw [map_sum] at h3
      simp only [map_smul] at h3
      simp only [e, to_complex_sub, toC_mul4, toC_intMatrix_eq_cast, ← Rat.cast_smul_eq_qsmul ℂ] at h3
      rw [LinearMap.mem_eqLocus, LinearMap.sum_apply]
      exact h3
  rw [LinearMap.mem_eqLocus, LinearMap.sum_apply] at h1
  exact (congrArg (· ∈ V) h1).mpr (V.sum_mem fun i _ => V.smul_mem _ (hV _ (hγ i)))

theorem eq_top_of_base_and_generator_mem : UniformEvaluationFromInputs := by
  intro m1 rho_inv_mul_rho hHeightInput7 hKeyAux arithmetic_result_of_auxiliary_inputs g r B Γ 𝔩 𝔫 H M hH hLowBound hUp T hT A hA
  obtain ⟨v₀, s₀, B₁, L, hs, degree_blockSum_ge, hC⟩ := M.shape
  obtain ⟨α', F, F'⟩ := exists_inverse_frame_pair m1 rho_inv_mul_rho v₀ hs
  generalize jacobiBlockMatrix 1 v₀ s₀ = α at *
  have hMemIff20 : ∀ X, X ∈ mk false 𝔫 B₁ L ↔ sandwich α α' X ∈ 𝔩 := fun X => by
    rw [hC X, Matrix.inv_eq_right_inv F.mul]; rfl
  have hNormalizes : HasBoundedDuplicationModel α' 𝔩 (mk false 𝔫 B₁ L) := fun X => by
    rw [hMemIff20, Matrix.inv_eq_right_inv F'.mul, ← sandwich_apply, sandwich_swap_cancel F.mul]
  have hm : T ∈ siegelBlockMatrices g r := (M.left_combined_of_linear_input T hT).1.1
  obtain ⟨d1, -, -, k⟩ := hHeightInput7 g r T hm
  obtain ⟨k1_2, k2, -⟩ := k α' F'.hInv19
  obtain ⟨x, hx, e⟩ := arithmetic_result_of_auxiliary_inputs g r 𝔫 B₁ L (rationalSymplecticAction α' T) (H.comap (sandwich (MixedShimura2.toC α) (MixedShimura2.toC α'))) degree_blockSum_ge
    ((((hKeyAux g r α' F'.hInv19).2.2.2 _ _ hNormalizes).2.2 T hm).1 (M.left_combined_of_linear_input T hT).1) M.exists_pth_power_decomp
    (fun a ha b hb => by
      rw [Submodule.mem_comap, map_sub, sandwich_mul_of_left_inverse F'.to_complex_mul_eq_one, sandwich_mul_of_left_inverse F'.to_complex_mul_eq_one]
      exact hH _ ha _ hb)
    (fun y hy => by
      obtain ⟨a, v, S, h1, h2, h3, h4⟩ := hUp _ hy
      obtain ⟨v', S', h5, hDiffEq7⟩ := F'.conj 0 a v S h1 h2
      exact ⟨a, v', S', h1, h5, by rw [← hDiffEq7, ← h3, ← sandwich_apply, sandwich_swap_cancel F'.to_complex_mul_eq_one], h4⟩)
    (fun X hX V t a v S ha hS h1 h2 => by
      obtain ⟨v', S', h5, hDiffEq7⟩ := F.conj t a v S ha hS
      have h7 : ∀ x ∈ H, sandwich (MixedShimura2.toC α') (MixedShimura2.toC α) x ∈ H.comap (sandwich (MixedShimura2.toC α) (MixedShimura2.toC α')) := fun x hx => by
        rwa [Submodule.mem_comap, sandwich_swap_cancel F.to_complex_mul_eq_one]
      have hSpan32 := commutator_mem_of_invariance m1 (M.span _ ((hMemIff20 X).1 hX)) (V.comap (sandwich (MixedShimura2.toC α') (MixedShimura2.toC α))) (t := t) (v := v') ha h5
        fun γ hγ => hLowBound γ hγ _ _ (fun x hx z hz => by
          rw [Submodule.mem_comap, map_sub, sandwich_mul_of_left_inverse F.to_complex_mul_eq_one, sandwich_mul_of_left_inverse F.to_complex_mul_eq_one]
          exact h1 _ (h7 x hx) _ hz) fun x hx => by
          rw [Submodule.mem_comap, map_sub, sandwich_mul_of_left_inverse F.to_complex_mul_eq_one, sandwich_mul_of_left_inverse F.to_complex_mul_eq_one, ← hDiffEq7, ← sandwich_apply, sandwich_swap_cancel F'.to_complex_mul_eq_one]
          exact h2 _ (h7 x hx)
      rwa [Submodule.mem_comap, map_sub, sandwich_mul_of_left_inverse F.to_complex_mul_eq_one, sandwich_mul_of_left_inverse F.to_complex_mul_eq_one, ← hDiffEq7, ← sandwich_apply, to_complex_sandwich, sandwich_swap_cancel F'.to_complex_mul_eq_one,
        sandwich_swap_cancel F'.to_complex_mul_eq_one] at hSpan32)
    (sandwich α' α A) ((hMemIff20 _).2 (by rwa [sandwich_swap_cancel F.mul]))
  refine ⟨_, hx, ?_⟩
  rw [← sub_eq_zero, ← ev_sub2, ev_eq_zero_iff_sub_I_mul_mul_add_I (hHeightInput7 g r _ k1_2).1, k2, Matrix.inv_eq_right_inv F'.to_complex_mul_eq_one, ← sandwich_apply (MixedShimura2.toC α'),
    to_complex_sandwich] at e
  have h1 := congrArg (sandwich (MixedShimura2.toC α) (MixedShimura2.toC α')) e
  have o : sandwich (MixedShimura2.toC α) (MixedShimura2.toC α') 1 = 1 := by rw [sandwich_apply, Matrix.mul_one, F.to_complex_mul_eq_one]
  rw [sandwich_mul_of_left_inverse F'.to_complex_mul_eq_one, sandwich_mul_of_left_inverse F'.to_complex_mul_eq_one, map_sub, map_sub, map_add, map_smul, o, sandwich_swap_cancel F.to_complex_mul_eq_one, sandwich_swap_cancel F.to_complex_mul_eq_one,
    map_zero] at h1
  rwa [← sub_eq_zero, ← ev_sub2, ev_eq_zero_iff_sub_I_mul_mul_add_I d1]

theorem graph_matrix_block_form (m1 : LieBlockAlgebraStatement) (hHeightInput7 : ComplexStructureEquivariance) {T : CoordinateFamily (g + r)} (hT : T ∈ siegelBlockMatrices g r) :
    ∃ v S, S.IsSymm ∧ inducedMap T = toSubmodule2 I (local_rules (hcLe2 (tau2 T))) v S := by
  refine ⟨_, _, IsSymm.sub (IsSymm.smul ?_ _) (((pairing_is_symm m1 _ _).map _).smul _), (hHeightInput7 g r T hT).2.2.1⟩
  refine (hT.1.submatrix _).add (IsSymm.smul ?_ _)
  rw [IsSymm, transpose_add, transpose_mul, transpose_mul, transpose_transpose, transpose_transpose, add_comm]

theorem minimality_from_inputs_proof : MinimalityFromInputs2 := by
  intro hLie3 _ _ m1 rho_inv_mul_rho hHeightInput7 _ _ g r B Γ 𝔩 𝔫 M T hT hTSpec hB
  obtain ⟨v₀, s₀, B₁, L, hs, degree_blockSum_ge, hC⟩ := M.shape
  obtain ⟨α', F, F'⟩ := exists_inverse_frame_pair m1 rho_inv_mul_rho v₀ hs
  generalize jacobiBlockMatrix 1 v₀ s₀ = α at *
  have hMemIff20 : ∀ X, X ∈ mk false 𝔫 B₁ L ↔ sandwich α α' X ∈ 𝔩 := fun X => by
    rw [hC X, Matrix.inv_eq_right_inv F.mul]; rfl
  have hm : ∀ T ∈ B, T ∈ siegelBlockMatrices g r := fun T hT => (M.left_combined_of_linear_input T hT).1.1
  have hG : ∀ T ∈ B, ∃ v S, sandwich (MixedShimura2.toC α) (MixedShimura2.toC α') (toSubmodule2 I (local_rules (hcLe2 (tau2 T))) v S) = inducedMap T := fun T hT => by
    obtain ⟨v, S, h1, h2⟩ := graph_matrix_block_form m1 hHeightInput7 (hm T hT)
    obtain ⟨v', S', -, h3⟩ := F'.conj I _ v S (realPart_isInfSymplectic (τ := tau2 T) (hm T hT).2.1) h1
    exact ⟨v', S', by rw [← h3, ← sandwich_apply, sandwich_swap_cancel F.to_complex_mul_eq_one, h2]⟩
  have down : ∀ (𝔨 : Lie (g + r)) a v S, sandwich (MixedShimura2.toC α) (MixedShimura2.toC α') (toSubmodule2 0 a v S) ∈ MixedShimura2.degreeBlock 𝔨 → ∀ l : ℂ →ₗ[ℚ] ℚ,
      sandwich α α' (toSubmodule2 0 (a.map l) (v.map l) (S.map l)) ∈ 𝔨 := fun 𝔨 a v S h l => by
    have h1 := map_mem_of_mem_degreeBlock h l
    have h2 : (toSubmodule2 0 a v S).map l = toSubmodule2 (l 0) (a.map l) (v.map l) (S.map l) := map_lie_block2 l.toAddMonoidHom 0 a v S
    rwa [sandwich_apply, MixedShimura2.toC, MixedShimura2.toC, linear_map_mul_rat_right, linear_map_rat_mul_left, h2, map_zero] at h1
  have hBracketMem : ∀ A ∈ 𝔩, MixedShimura2.toC A * inducedMap T - inducedMap T * MixedShimura2.toC A ∈ MixedShimura2.degreeBlock hTSpec := fun A hA => by
    obtain ⟨v, S, h1, h2⟩ := graph_matrix_block_form m1 hHeightInput7 (hm T hT)
    rw [h2]
    refine commutator_mem_of_invariance m1 (M.span A hA) _ (realPart_isInfSymplectic (τ := tau2 T) (hm T hT).2.1) h1 fun γ hγ => ?_
    have h3 := (hB ((M.exists_stabilize_of_monotone γ hγ).2.1 T hT)).2
    rwa [(hLie3 _).1, ((hHeightInput7 g r T (hm T hT)).2.2.2 _ ((rho_inv_mul_rho g r).2.2.1 γ (M.exists_stabilize_of_monotone γ hγ).1).1).2.1, toC_intMatrix_eq_cast, inv_arithmetic_matrix,
      h2] at h3
  obtain ⟨l, hl⟩ := exists_rat_retraction_real
  obtain ⟨v₁, S₁, hGSpec⟩ := hG T hT
  have hLocalRules : IsInfinitesimallySymplectic (local_rules (hcLe2 (tau2 T))) := realPart_isInfSymplectic (τ := tau2 T) (hm T hT).2.1
  have key : ∀ v ∈ B₁, ∀ S ∈ L, ∃ S', (v = 0 → S' = (2 : ℚ) • S) ∧ S' ∈ L ∧ sandwich α α' (toSubmodule2 0 0 v S') ∈ hTSpec := by
    intro v hWitness S hS
    have hA := (hMemIff20 _).1 ((mem_mk_false_iff2 m1 degree_blockSum_ge _).2 ⟨0, 𝔫.zero_mem, v, hWitness, S, hS, rfl⟩)
    have h1 := hBracketMem _ hA
    have h2 := (MixedShimura2.degreeBlock 𝔩).neg_mem ((M.left_combined_of_linear_input T hT).1.2.2 _ hA)
    rw [neg_sub] at h2
    rw [← hGSpec, to_complex_sandwich, ← sandwich_mul_of_left_inverse F'.to_complex_mul_eq_one, ← sandwich_mul_of_left_inverse F'.to_complex_mul_eq_one, ← map_sub, toC_blockMatrix_zero_scalar, toC_zero, blockMatrix_commutator m1 is_symplectic_lie_zero hLocalRules,
      Matrix.zero_mul, Matrix.zero_mul, Matrix.mul_zero, sub_self] at h1 h2
    have h3 := down _ _ _ _ h1 (l ∘ₗ imLm.restrictScalars ℚ)
    have h4 := down _ _ _ _ h2 (l ∘ₗ imLm.restrictScalars ℚ)
    have e : (0 - local_rules (hcLe2 (tau2 T)) * v.map (Rat.cast : ℚ → ℂ) + I • v.map (Rat.cast : ℚ → ℂ) - (0 : ℂ) • v₁).map
        (l ∘ₗ imLm.restrictScalars ℚ) = v := by
      rw [← complexify_ratCast, ← local_rules_mul2]
      ext i j
      simp [local_rules, hl]
    rw [e, Matrix.map_zero _ (map_zero _)] at h3 h4
    obtain ⟨_, -, _, -, S', hS', h5⟩ := (mem_mk_false_iff2 m1 degree_blockSum_ge _).1 ((hMemIff20 _).2 h4)
    refine ⟨_, fun h0 => ?_, (toSubmodule_injective2 m1 h5).2.2 ▸ hS', h3⟩
    rw [h0, ratCast_map_zero, pairing_zero_left4]
    ext i j
    simpa using hl (2 * S i j)
  have hL : ∀ S ∈ L, sandwich α α' (toSubmodule2 0 0 0 S) ∈ hTSpec := fun S hS => by
    obtain ⟨S', h1, -, h2⟩ := key 0 B₁.zero_mem _ (L.smul_mem (2 : ℚ)⁻¹ hS)
    rwa [h1 rfl, smul_inv_smul₀ two_ne_zero] at h2
  have hV : ∀ v ∈ B₁, ∀ S ∈ L, sandwich α α' (toSubmodule2 0 0 v S) ∈ hTSpec := fun v hWitness S hS => by
    obtain ⟨S', -, h1, h2⟩ := key v hWitness S hS
    have h3 := hTSpec.add_mem h2 (hL _ (L.sub_mem hS h1))
    rwa [← map_add, lie_block_add_lie_block m1, add_zero, add_zero, add_zero, add_sub_cancel] at h3
  let 𝔪 : Lie g :=
    { infSymplecticSubmodule g ℚ ⊓ hTSpec.toSubmodule.comap (sandwich α α' ∘ₗ lieBlockLinearMap m1 ℚ ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inl ℚ _ _) with
      lie_mem' := fun {x y} hx hy => by
        have h1 : sandwich α α' (toSubmodule2 0 x 0 0) * sandwich α α' (toSubmodule2 0 y 0 0) - sandwich α α' (toSubmodule2 0 y 0 0) * sandwich α α' (toSubmodule2 0 x 0 0) ∈ hTSpec :=
          hTSpec.lie_mem hx.2 hy.2
        have h2 : xᵀ * J (Fin g) ℚ + J (Fin g) ℚ * x = 0 := hx.1
        have h3 : yᵀ * J (Fin g) ℚ + J (Fin g) ℚ * y = 0 := hy.1
        rw [← sandwich_mul_of_left_inverse F'.mul, ← sandwich_mul_of_left_inverse F'.mul, ← map_sub, blockMatrix_commutator_scalar_zero m1 hx.1 hy.1, Matrix.mul_zero, Matrix.mul_zero,
          sub_self, pairing_zero_right4] at h1
        refine ⟨?_, h1⟩
        change (x * y - y * x)ᵀ * J (Fin g) ℚ + J (Fin g) ℚ * (x * y - y * x) = 0
        rw [transpose_sub, transpose_mul, transpose_mul]
        linear_combination (norm := noncomm_ring) yᵀ * h2 - xᵀ * h3 + h2 * y - h3 * x }
  have hn : 𝔫 ≤ 𝔪 := M.least 𝔪 fun T₁ h₁ T₂ h₂ => mem_of_rational_projections_mem _ _ fun l' => by
    refine rat_cast_mem_scalar_extension (U := 𝔪.toSubmodule) ?_
    obtain ⟨w₁, R₁, e₁⟩ := hG T₁ h₁
    obtain ⟨w₂, R₂, e₂⟩ := hG T₂ h₂
    have h1 := (MixedShimura2.degreeBlock hTSpec).sub_mem (hB h₂).2 (hB h₁).2
    have h2 := ((M.left_combined_of_linear_input T₁ h₁).2.1 h₂).2
    rw [sub_sub_sub_cancel_right] at h1
    rw [← e₁, ← e₂, ← map_sub, lie_block_sub_lie_block m1, sub_self, ← complexify_sub] at h1 h2
    have h3 := down _ _ _ _ h1 (l' ∘ₗ reLm.restrictScalars ℚ)
    obtain ⟨a, ha, v, hWitness, S, hS, h5⟩ := (mem_mk_false_iff2 m1 degree_blockSum_ge _).1 ((hMemIff20 _).2 (down _ _ _ _ h2 (l' ∘ₗ reLm.restrictScalars ℚ)))
    have hDiffEq7 : (hcLe2 (tau2 T₂) - hcLe2 (tau2 T₁)).map l' = a := (toSubmodule_injective2 m1 h5).1
    rw [h5] at h3
    have h7 := hTSpec.sub_mem h3 (hV v hWitness S hS)
    rw [← map_sub, lie_block_sub_lie_block m1, sub_self, sub_self, sub_self, sub_zero] at h7
    rw [hDiffEq7]
    exact ⟨degree_blockSum_ge.1 a ha, h7⟩
  intro A hA
  obtain ⟨a, ha, v, hWitness, S, hS, e⟩ := (mem_mk_false_iff2 m1 degree_blockSum_ge _).1 ((hMemIff20 (sandwich α' α A)).2 (by rwa [sandwich_swap_cancel F.mul]))
  have h1 : sandwich α α' (toSubmodule2 0 a 0 0) ∈ hTSpec := (hn ha).2
  have h2 := hTSpec.add_mem h1 (hV v hWitness S hS)
  rwa [← map_add, lie_block_add_lie_block m1, add_zero, add_zero, zero_add, zero_add, ← e, sandwich_swap_cancel F.mul] at h2

theorem arithmetic_action_compatibility : CongruenceCompatibilityFromInputs := by
  intro hLie3 hFirstAux hSecondAux c2 rho_inv_mul_rho hBoundAux g r B Γ 𝔩 𝔫 M ⟨T, hT⟩ γ hγ h4
  obtain ⟨p1, p2, hGammaSpec⟩ := M.exists_stabilize_of_monotone γ hγ
  obtain ⟨hBoundedDef, γ₀, -, -, hScalarFormula, -⟩ := (rho_inv_mul_rho g r).2.2.1 γ p1
  obtain ⟨⟨hm, -⟩, -, ht, hw⟩ := M.left_combined_of_linear_input T hT
  obtain ⟨k1_2, -, k2⟩ := (rho_inv_mul_rho g r).1 ℚ
  obtain ⟨γ', h1, b, c, h2, h3⟩ := (k1_2 _).1 hBoundedDef
  have h5 : γ' = intToRat γ₀.1 := by rw [← (k2 γ' h1 b c).1, ← h3, hScalarFormula]; rfl
  subst h5
  have hDiffEq7 : tau2 (act2 γ.1 T) = rationalSymplecticAction (intToRat γ₀.1) (tau2 T) := by
    obtain ⟨a1, a2, -⟩ := (hBoundAux g r).1 T hm
    conv_lhs => rw [(hLie3 _).1, h3, ← a1, ((hBoundAux g r).2.1 _ ht.1.1 _ _ a2).2.2.2.2 _ h1 b c h2]
    ext i j
    simp [tau2, point2]
  rw [← hScalarFormula] at hGammaSpec h4
  have h7 : act2 γ₀.1 '' Siegel2.lieLocus 𝔫 (tau2 T) = Siegel2.lieLocus 𝔫 (tau2 T) := by
    rw [funext ((hLie3 g).1 γ₀.1), (((hSecondAux g _ h1).2.2 _ _ hGammaSpec).2.2 _ ht.1.1).2.2.2.1, ← hDiffEq7]
    exact ((hFirstAux g 𝔫 _ ht.1).2.1 _ (hw _ (p2 T hT))).2.1
  have hSpan32 : castBlock (repMatrix ℂ γ) = repMatrix ℂ γ₀ := by rw [repMatrix, repMatrix, hScalarFormula]; rfl
  rw [hSpan32]
  refine ⟨fun z hz => by rw [← toC_intMatrix_eq_cast, ← toC_mul4, ← toC_mul4, (c2 g 𝔫 _ γ₀ ht h7).2 h4 z hz], fun a ha => ?_⟩
  rw [inv_arithmetic_matrix]
  refine degreeBlock_le ((MixedShimura2.degreeBlock 𝔫).comap (sandwich (repMatrix ℂ γ₀) (repMatrix ℂ γ₀⁻¹))) (fun A hA => ?_) ha
  have hMemA := (hGammaSpec A).1 hA
  rw [show (intToRat γ₀.1)⁻¹ = intToRat γ₀⁻¹.1 from inv_arithmetic_matrix ℚ γ₀] at hMemA
  rw [Submodule.mem_comap, ← toC_intMatrix_eq_cast, ← toC_intMatrix_eq_cast, ← to_complex_sandwich]
  exact toC_mem_complexSpan3 hMemA

end MixedShimura2.AnalyticUniformization.ThetaTensorPowerProperties
