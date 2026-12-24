/- Reading edition
Computes inverses and weight conjugates of unipotent lifts, transports compatibility under
them, decomposes low fixing lattice elements, and bounds pairing entries to find small
nonzero weight elements.
-/

import P.MixedShimura.M.MatrixEntryBoundsAndRationalSpans
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace MixedShimura2.ParabolicLieAlgebraBounds
open Matrix Complex Siegel2 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem unipotent_inv (rho_inv_mul_rho : JacobiGroupLiftStatement) (b : IsPowerProductForm g r ℚ) (s : ReducedFourVertexData r ℚ) : (jacobiBlockMatrix 1 b s)⁻¹ = jacobiBlockMatrix 1 (-b) (-s) := Matrix.inv_eq_right_inv (by
  rw [(((rho_inv_mul_rho g r).1 ℚ).2.2 1 (one_mem _) b s).2.1, Matrix.one_mul, Matrix.one_mul, add_neg_cancel, add_neg_cancel,
    pairing_eq_bilinear_map, map_neg, pairing_bilinear_self, neg_zero, smul_zero, add_zero]
  exact ((rho_inv_mul_rho g r).1 ℚ).2.1)
theorem unipotent_conj_weight (rho_inv_mul_rho : JacobiGroupLiftStatement) (b : IsPowerProductForm g r ℚ) {s : ReducedFourVertexData r ℚ} (hs : s.IsSymm) :
    jacobiBlockMatrix 1 b s * lowerRightBlock2 g r * (jacobiBlockMatrix 1 b s)⁻¹ = toSubmodule2 1 0 b ((2 : ℚ) • s) := by
  rw [lowerRightBlock2, unipotent_conj_blocks_zero rho_inv_mul_rho (one_mem _) b hs]
  simp only [Matrix.mul_zero, zero_add, one_smul, pairing_zero_right5, mul_one]
theorem translation_action_coordinates (routing_lower_bound : GramDeterminantBounds) (m1 : LieBlockAlgebraStatement) (base_ad_cube_mul_vec : MixedCoordinateStatement) {T : CoordinateFamily (g + r)} (hT : T ∈ siegelBlockMatrices g r) (b : IsPowerProductForm g r ℚ) {s : ReducedFourVertexData r ℚ}
    (hs : s.IsSymm) : tau2 (rationalSymplecticAction (jacobiBlockMatrix 1 b s) T) = tau2 T ∧ lowerUnit (rationalSymplecticAction (jacobiBlockMatrix 1 b s) T) = lowerUnit T + realMatrix b ∧
      hSignSq (rationalSymplecticAction (jacobiBlockMatrix 1 b s) T) = hSignSq T + local_rules (realMatrix s + (2 : ℝ)⁻¹ • scaledBoxBudget (realMatrix b) (lowerUnit T)) := by
  obtain ⟨a1, a2, -⟩ := (base_ad_cube_mul_vec g r).1 T hT
  have a3 := ((base_ad_cube_mul_vec g r).2.1 (tau2 T) hT.2 (lowerUnit T) (hSignSq T) a2).2.2.2.2 1 (one_mem _) b s hs
  rw [show point2 _ _ _ = T from a1, ((routing_lower_bound g).2.2.1 _).1, show toR (1 : MatrixFamily g ℚ) = 1 from
    Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.one_mul] at a3
  have hMulLeftLe := ((base_ad_cube_mul_vec g r).2.1 (tau2 T) hT.2 (lowerUnit T + realMatrix b) _ (a2.add (((hs.map Rat.cast).add ((pairing_is_symm2 (realMatrix b) (lowerUnit T) m1).smul
    (2 : ℝ)⁻¹)).map ofReal))).2
  rw [a3]
  exact ⟨hMulLeftLe.1, hMulLeftLe.2.1, hMulLeftLe.2.2.1⟩
theorem compat_transport_unipotent (rho_inv_mul_rho : JacobiGroupLiftStatement) (hAuxBound24 : ConjugationTransportStatement) {𝔨 𝔩 : Lie (g + r)} {b : IsPowerProductForm g r ℚ} {s : ReducedFourVertexData r ℚ} (hs : s.IsSymm)
    (c : HasBoundedDuplicationModel (jacobiBlockMatrix 1 b s) 𝔨 𝔩) {T : CoordinateFamily (g + r)} (hT : T ∈ siegelBlockMatrices g r) :
    (TorsionMatrixCompatibility 𝔩 T → TorsionMatrixCompatibility 𝔨 (rationalSymplecticAction (jacobiBlockMatrix 1 (-b) (-s)) T)) ∧ (IsAdmissibleExtension 𝔩 T → IsAdmissibleExtension 𝔨 (rationalSymplecticAction (jacobiBlockMatrix 1 (-b) (-s)) T)) :=
  have h := ((hAuxBound24 g r _ (lift_isLowFixing rho_inv_mul_rho (one_mem _) (-b) hs.neg)).2.2.2 𝔩 𝔨
    (unipotent_inv rho_inv_mul_rho b s ▸ lie_conjugacy_inv (det_isUnit_of_lowFixing (lift_isLowFixing rho_inv_mul_rho (one_mem _) b hs)) c)).2.2 T hT
  ⟨h.1, h.2.1⟩
theorem low_fixing_decomposes (rho_inv_mul_rho : JacobiGroupLiftStatement) {γ : SubFamily (g + r)} (h : FixesLowVectors γ) : ∃ (γ₀ : SubFamily g) (b : IsPowerProductForm g r ℚ) (s : ReducedFourVertexData r ℚ),
    intToRat γ₀.1 ∈ symplecticGroup (Fin g) ℚ ∧ s.IsSymm ∧ intToRat γ.1 = jacobiBlockMatrix (intToRat γ₀.1) b s := by
  obtain ⟨h1, γ₀, -, -, h2, -⟩ := (rho_inv_mul_rho g r).2.2.1 γ h
  obtain ⟨γ', h3, b, s, hs, e⟩ := (((rho_inv_mul_rho g r).1 ℚ).1 _).1 h1
  obtain rfl : intToRat γ₀.1 = γ' := by
    rw [← (((rho_inv_mul_rho g r).1 ℚ).2.2 γ' h3 b s).1, ← e, h2]
    rfl
  exact ⟨γ₀, b, s, h3, hs, e⟩
theorem int_pairing_cast (x y : IsPowerProductForm g r ℤ) : intCastLinear ℚ (yᵀ * J (Fin g) ℤ * x - xᵀ * J (Fin g) ℤ * y) = scaledBoxBudget (intMatrixCast2 ℚ x) (intMatrixCast2 ℚ y) := by
  rw [map_sub, scaledBoxBudget, ← int_cast_symplecticJ ℚ]
  exact congrArg₂ _ ((intCast_matrix_mul2 ℚ _ _).trans (congrArg (· * _) (intCast_matrix_mul2 ℚ _ _)))
    ((intCast_matrix_mul2 ℚ _ _).trans (congrArg (· * _) (intCast_matrix_mul2 ℚ _ _)))
theorem pairing_entry_bound {x y : IsPowerProductForm g r ℝ} {X Y : ℝ} (h : ∀ i j, |x i j| ≤ X) (h' : ∀ i j, |y i j| ≤ Y) (i j) :
    |scaledBoxBudget x y i j| ≤ 2 * (Fintype.card (SymplecticIndex g) * (Fintype.card (SymplecticIndex g) * (X * Y))) := by
  have hJEntryAbsLeOne : ∀ i j, |J (Fin g) ℝ i j| ≤ 1 := fun i j => by
    rw [← int_cast_symplecticJ ℝ]
    show |((J (Fin g) ℤ i j : ℤ) : ℝ)| ≤ 1
    exact_mod_cast symplecticJ_entry_bound i j
  exact (abs_sub _ _).trans ((add_le_add (real_mul_entry_bound (real_mul_entry_bound (A := yᵀ) (fun i j => h' j i) hJEntryAbsLeOne) h i j)
    (real_mul_entry_bound (real_mul_entry_bound (A := xᵀ) (fun i j => h j i) hJEntryAbsLeOne) h' i j)).trans_eq (by ring))

theorem first (m1 : LieBlockAlgebraStatement) (rho_inv_mul_rho : JacobiGroupLiftStatement) (hPullData : ComplexStructureEquivariance) (hPullCompat : MumfordTateAlgebraStatement) (hAuxBound24 : ConjugationTransportStatement) (hAdmissible42 : UnipotentDecompositionStatement) (g r : ℕ) : ∃ f, Poly f ∧
    ∀ (𝔥 𝔪 : Lie (g + r)) T (γ : SubFamily (g + r)) N, FixesLowVectors γ → HasBoundedDuplicationModel (intToRat γ.1) 𝔥 𝔪 → SpannedByBounded 𝔪.toSubmodule N → IsAdmissibleExtension 𝔥 T →
      ∃ (z : ℤ) (v : IsPowerProductForm g r ℤ) (S : ReducedFourVertexData r ℤ), z ≠ 0 ∧ z.natAbs ≤ f N ∧ toSubmodule2 (z : ℚ) 0 (intMatrixCast2 ℚ v) (intMatrixCast2 ℚ S) ∈ 𝔥 := by
  obtain ⟨f, pf, hf⟩ := exists_poly_bound_inf (blockSubmodule (g := g) (r := r) m1 ⊤ ⊥ ⊤)
  refine ⟨_, (pf.comp (kernel_bound_poly (SymplecticIndex (g + r) × SymplecticIndex (g + r)))).add (.const 1), fun 𝔥 𝔪 T γ N hγ powAct hm hA => ?_⟩
  rcases Nat.eq_zero_or_pos r with hr | hr
  · refine ⟨1, 0, 0, one_ne_zero, Nat.le_add_left _ _, ?_⟩
    rw [(lie_block_eq_iff _ 0 _ 0 (intMatrixCast2 ℚ 0) 0 (intMatrixCast2 ℚ 0) 0 m1).2 ⟨.inl hr, rfl, (intCastLinear ℚ).map_zero, (intCastLinear ℚ).map_zero⟩, lie_block_zero3 m1]
    exact 𝔥.zero_mem
  obtain ⟨γ₀, b, s, h0, hs, e⟩ := low_fixing_decomposes rho_inv_mul_rho hγ
  obtain ⟨⟨v₀, s₀, h1, h2⟩, -⟩ := hAdmissible42 g r T hA.1
  have cartanForm_map_one := lift_isLowFixing rho_inv_mul_rho (one_mem _) v₀ h1
  obtain ⟨𝔨, c1⟩ := exists_conj_image (det_isUnit_of_lowFixing cartanForm_map_one) 𝔥
  obtain ⟨v, S, h3, -⟩ := exists_inverse_conjugate_lie_block m1 rho_inv_mul_rho (one_mem _) v₀ h1 hA.2.1 c1 (((hPullCompat g r).2.2 _ ((hPullData g r T hA.1).2.2.2 _ cartanForm_map_one).1).2.1 𝔨
    ((((hAuxBound24 g r _ cartanForm_map_one).2.2.2 _ _ c1).2.2 T hA.1).2.1 hA).2.2 h2)
  rw [Matrix.mul_zero, Matrix.zero_mul, powAct, e, unipotent_conj_blocks_zero rho_inv_mul_rho h0 b hs] at h3
  by_contra hn
  have h4 := push (hf _ _ (definingEquations_of_boundedBasis hm)) (entryLinearMap ℚ ℚ (e3 g r (.inr (.inr ⟨0, hr⟩))) (e3 g r (.inr (.inr ⟨0, hr⟩))))
    (s := {0}) (fun B hB hB' => by
      obtain ⟨t, -, _, rfl, v', -, S', e1⟩ := (mem_blockSubmodule_iff m1).1 hB'.2
      obtain ⟨v, S, b1, b2, -⟩ := exists_inverse_conjugate_lie_block m1 rho_inv_mul_rho h0 b hs hA.2.1 (e ▸ powAct) (e1.symm ▸ hB'.1 :)
      rw [Matrix.mul_zero, Matrix.zero_mul] at b1 b2
      rw [← e, e1, rat_matrix_inv, intToRat, intToRat, ← intCast_matrix_mul2, ← intCast_matrix_mul2] at b2
      have t1 := (blocks_diag_low t 0 v' S' ⟨0, hr⟩).symm.trans (congrFun (congrFun e1 _) _)
      by_contra h5
      refine hn ⟨_, vectorBlockLinearMap ℤ (γ⁻¹.1 * B * γ.1), centralBlockLinearMap ℤ (γ⁻¹.1 * B * γ.1), fun h => h5 (Int.cast_eq_zero.2 h),
        Nat.le_succ_of_le (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (hB _ _))), ?_⟩
      rw [t1, (vectorPart_blocks t 0 v S).symm.trans (congrArg (vectorBlockLinearMap ℚ) b2), (symPart_blocks t 0 v S).symm.trans (congrArg (centralBlockLinearMap ℚ) b2)] at b1
      exact b1) _ ⟨h3, (mem_blockSubmodule_iff m1).2 ⟨_, trivial, 0, rfl, _, trivial, _, rfl⟩⟩
  rw [Submodule.span_zero_singleton] at h4
  exact one_ne_zero ((blocks_diag_low _ _ _ _ _).symm.trans h4)

theorem exists_reduced_conjugate2 {𝔩 : Lie (g + r)} {N : ℕ} (routing_lower_bound : GramDeterminantBounds) (h : SizeAtMost2 𝔩 N) :
    ∃ γ 𝔪, FixesLowVectors γ ∧ HasBoundedDuplicationModel (intToRat γ.1) 𝔩 𝔪 ∧ SpannedByBounded 𝔪.toSubmodule N := by
  obtain ⟨γ, h1, h2⟩ := h
  have hu := SymplecticGroup.symplectic_det ((routing_lower_bound _).2.1 γ).1
  obtain ⟨𝔪, c⟩ := exists_conj_image hu 𝔩
  refine ⟨γ, 𝔪, h1, c, fun A hA => ?_⟩
  rw [← conj_inv_conj3 hu A] at hA ⊢
  refine Submodule.span_le (p := (Submodule.span ℚ _).comap (conjLinear (intToRat γ.1))) |>.2 ?_ (h2 ((c _).2 hA))
  rintro A ⟨a1, B, a2, a3⟩
  exact Submodule.subset_span ⟨(c _).1 a1, B, a2, a3.trans (congrArg _ (rat_matrix_inv γ).symm)⟩

theorem pairedConstruction (l1 : coefficientNorm2) (routing_lower_bound : GramDeterminantBounds) (overflow_le_bucket_capacity : SpecialLieStructure) (s1 : WeightedSlTwoNormEstimate) (mulVec_eq_zero_of_det_ne_zero : ReducedBoundProperties) (hIterAux5 : placesFour) (hSubstInv : TraceBoundedConjugatesInSet) (m1 : LieBlockAlgebraStatement) (rho_inv_mul_rho : JacobiGroupLiftStatement) (base_ad_cube_mul_vec : MixedCoordinateStatement)
    (hPullData : ComplexStructureEquivariance) (hPullCompat : MumfordTateAlgebraStatement) (hAuxBound24 : ConjugationTransportStatement) (hAdmissible42 : UnipotentDecompositionStatement) : weightSpan := by
  intro g r c hc
  obtain ⟨polyBound, pp, hp⟩ := exists_poly_bound_lie_components l1 routing_lower_bound overflow_le_bucket_capacity s1 mulVec_eq_zero_of_det_ne_zero hIterAux5 hSubstInv m1 rho_inv_mul_rho hAdmissible42 g r hc
  obtain ⟨f1, hFPoly, hf1⟩ := first m1 rho_inv_mul_rho hPullData hPullCompat hAuxBound24 hAdmissible42 g r
  obtain ⟨𝔭, hp1, hp2⟩ := (hPullCompat g r).2.1
  obtain ⟨fn, hFnPoly, hn⟩ := exists_poly_bound_normalizer (SymplecticIndex (g + r))
  obtain ⟨pullBound, pi, hi⟩ := exists_poly_bound_inf 𝔭.toSubmodule
  have P0 := Poly.id2.add (pi.comp hFnPoly)
  have hRectPoly := (Poly.const (Fintype.card (SymplecticIndex g × Fin r))).mul ((kernel_bound_poly (SymplecticIndex g × Fin r)).comp (pp.comp P0))
  have hSquarePoly := (Poly.const (Fintype.card (Fin r × Fin r))).mul ((kernel_bound_poly (Fin r × Fin r)).comp (pp.comp P0))
  have n0 := Poly.const (Fintype.card (SymplecticIndex g))
  obtain ⟨e, he⟩ := (((Poly.const 2).mul ((hFPoly.comp P0).pow 2)).mul ((((Poly.const 1).add hRectPoly).add hSquarePoly).add
    (n0.mul (n0.mul (((Poly.const 1).add hRectPoly).mul hRectPoly))))).add pp
  refine ⟨e, fun 𝔩 T N hT hN hS => ?_⟩
  replace he := he N
  beta_reduce at he
  obtain ⟨γ, 𝔪, hγ, powAct, hm⟩ := exists_reduced_conjugate2 routing_lower_bound hS
  have hGammaCondition := ((rho_inv_mul_rho g r).2.2.1 γ hγ).1
  obtain ⟨γ₀, b₀, s₀, h0, hs₀, eγ⟩ := low_fixing_decomposes rho_inv_mul_rho hγ
  have par : ∀ (𝔨 𝔥 𝔫 : Lie (g + r)) b s M, s.IsSymm → HasBoundedDuplicationModel (jacobiBlockMatrix 1 b s) 𝔨 𝔥 → HasBoundedDuplicationModel (intToRat γ.1) 𝔥 𝔫 → SpannedByBounded 𝔫.toSubmodule M →
      TorsionMatrixCompatibility 𝔥 T → lowerRightBlock2 g r ∈ 𝔨.normalizer → _ := fun 𝔨 𝔥 𝔫 b s M hs c1 c2 h1 h2 h3 =>
    hp 𝔨 𝔫 _ γ₀ _ _ M ((hs₀.add hs).add ((pairing_is_symm2 b₀ (intToRat γ₀.1 * b) m1).smul (2 : ℚ)⁻¹)) (by
      have := conjugates_mul2 c1 c2
      rwa [eγ, (((rho_inv_mul_rho g r).1 ℚ).2.2 _ h0 b₀ s₀).2.1, Matrix.mul_one] at this) h1 ((compat_transport_unipotent rho_inv_mul_rho hAuxBound24 hs c1 hT.1).1 h2)
      ((translation_action_coordinates routing_lower_bound m1 base_ad_cube_mul_vec hT.1 (-b) hs.neg).1.symm ▸ hT.2.1) h3
  obtain ⟨𝔥, 𝔫, c2, g1, g2, hHAux, hNAux⟩ : ∃ 𝔥 𝔫, HasBoundedDuplicationModel (intToRat γ.1) 𝔥 𝔫 ∧ SpannedByBounded 𝔫.toSubmodule (N + pullBound (fn N)) ∧ IsAdmissibleExtension 𝔥 T ∧
      𝔥 ≤ 𝔩.normalizer ∧ (IsAdmissibleExtension 𝔩 T → 𝔥 ≤ 𝔩) := by
    by_cases hA : IsAdmissibleExtension 𝔩 T
    · exact ⟨𝔩, 𝔪, powAct, generator_bound_mono hm (Nat.le_add_right _ _), hA, 𝔩.le_normalizer, fun _ => le_rfl⟩
    obtain ⟨a1, a2, -, hMulLeftLe, -⟩ := (hPullCompat g r).2.2 T hT.1
    refine ⟨𝔩.normalizer ⊓ 𝔭, 𝔪.normalizer ⊓ 𝔭, fun A => and_congr (conjugates_normalizer (det_isUnit_of_lowFixing hGammaCondition) powAct A) ?_,
      generator_bound_mono (hi _ _ (hn 𝔪 N hm)) (Nat.le_add_left _ _), ⟨hT.1, fun A h => (hp1 A).1 h.2, Submodule.span_mono
        (Set.image_mono (le_inf ((hMulLeftLe 𝔩 hN.2.1).1 hN) (a2 _ (hp2 T hT.1).1.2.2) :)) a1.2.2⟩, inf_le_left,
      fun h => absurd h hA⟩
    obtain ⟨𝔨, hCoeffBounds4⟩ := exists_conj_image (det_isUnit_of_lowFixing hGammaCondition) 𝔭
    obtain ⟨lieSubalgebra, hLieCondition⟩ := exists_conjugate_lie2 (det_isUnit_of_lowFixing hGammaCondition) 𝔭
    exact ⟨fun h => (hp1 _).2 (((((hAuxBound24 g r _ hGammaCondition).2.2.2 _ _ hCoeffBounds4).2.2 T hT.1).2.1 (hp2 T hT.1).1).2.1 _ ((hCoeffBounds4 A).1 h)),
      fun h => (hp1 _).2 (((((hAuxBound24 g r _ (hAuxBound24 g r _ hGammaCondition).1).2.2.2 _ _ (lie_conjugacy_inv (det_isUnit_of_lowFixing hGammaCondition) hLieCondition)).2.2 T hT.1).2.1
        (hp2 T hT.1).1).2.1 _ ((hLieCondition A).2 h))⟩
  obtain ⟨z, v, S, z0, hCoeffBound, hMemLie⟩ := hf1 𝔥 𝔫 T γ _ hγ c2 g1 g2
  have hZRatNeZero : (z : ℚ) ≠ 0 := Int.cast_ne_zero.2 z0
  obtain ⟨v0, ev⟩ : ∃ v0, v0 = (z : ℚ)⁻¹ • intMatrixCast2 ℚ v := ⟨_, rfl⟩
  obtain ⟨s0, hSZeroEq⟩ : ∃ s0, s0 = (2 : ℚ)⁻¹ • (z : ℚ)⁻¹ • intMatrixCast2 ℚ S := ⟨_, rfl⟩
  have hs0 : s0.IsSymm := hSZeroEq ▸ ((symplectic_lie_and_symm_of_block_condition m1 (g2.2.1 _ hMemLie)).2.smul _).smul _
  obtain ⟨𝔨, c1⟩ := exists_conjugate_lie2 (det_isUnit_of_lowFixing (lift_isLowFixing rho_inv_mul_rho (one_mem _) v0 hs0)) 𝔥
  have hBaseMemK : lowerRightBlock2 g r ∈ 𝔨 := by
    have := 𝔥.smul_mem (z : ℚ)⁻¹ hMemLie
    rw [smul_to_submodule _ _ _ _ _ m1, inv_mul_cancel₀ hZRatNeZero, smul_zero] at this
    rwa [c1, unipotent_conj_weight rho_inv_mul_rho v0 hs0, ev, hSZeroEq, smul_inv_smul₀ two_ne_zero]
  have A1 := (compat_transport_unipotent rho_inv_mul_rho hAuxBound24 hs0 c1 hT.1).2 g2
  obtain ⟨-, a2, a3, -⟩ := hAdmissible42 g r _ A1.1
  obtain ⟨t1, -, hNormalizerAux, -⟩ := a3 𝔨 A1.2.1 (𝔨.le_normalizer hBaseMemK)
  obtain ⟨-, u1, hUCondition⟩ := (a2 _ _ _ t1).1.1 (hNormalizerAux hBaseMemK ▸ A1 :)
  obtain ⟨-, hParamAux, hParamCondition⟩ := par 𝔨 𝔥 𝔫 v0 s0 _ hs0 c1 c2 g1 ((((hPullCompat g r).2.2 T hT.1).2.2.1 𝔥 g2).1) (𝔨.le_normalizer hBaseMemK)
  rw [(translation_action_coordinates routing_lower_bound m1 base_ad_cube_mul_vec hT.1 _ hs0.neg).2.1] at u1
  rw [(translation_action_coordinates routing_lower_bound m1 base_ad_cube_mul_vec hT.1 _ hs0.neg).2.2] at hUCondition
  obtain ⟨b, b1, b2⟩ := exists_nearby_int_matrix_mem hParamAux u1
  obtain ⟨d, hDecomp⟩ : ∃ d, lowerUnit T = ratToRealMatrixLinearMap v0 + ratToRealMatrixLinearMap (intMatrixCast2 ℚ b) + d := ⟨lowerUnit T - _, (add_sub_cancel _ _).symm⟩
  have d1 : lowerUnit T + realMatrix (-v0) - ratToRealMatrixLinearMap (intMatrixCast2 ℚ b) = d := by rw [hDecomp, realMatrix_eq_linear, map_neg]; abel
  have d2 : ∀ i j, |d i j| ≤ _ := fun i j => (congrArg abs ((congrFun (congrFun d1 i) j).symm.trans
    (congrArg ((lowerUnit T + realMatrix (-v0)) i j - ·) (Rat.cast_intCast (b i j))))).trans_le (b2 i j)
  have d3 : (hSignSq T).map re - (2 : ℝ)⁻¹ • scaledBoxBudget (realMatrix (v0 + intMatrixCast2 ℚ b)) d - realMatrix (s0 + (2 : ℚ)⁻¹ • scaledBoxBudget v0 (intMatrixCast2 ℚ b)) ∈ baseChangeSubmodule ℝ (two_pow_mono 𝔨) := by
    refine Set.mem_of_eq_of_mem ?_ (Submodule.sub_mem _ (re_smul_mem_rationalSpan hUCondition 1) (Submodule.smul_mem _ (2 : ℝ)⁻¹
      (rational_span_pairing_mem t1.2.2.2 _ (to_real_mem_scalar_extension b1) d (d1 ▸ Submodule.sub_mem _ u1 (to_real_mem_scalar_extension b1)))))
    rw [one_smul, show ∀ y : ReducedFourVertexData r ℝ, (hSignSq T + local_rules y).map re = (hSignSq T).map re + y from fun _ => rfl, hDecomp]
    simp only [realMatrix_eq_linear, map_add, map_neg, rat_to_real_matrix_smul, rat_to_real_matrix_pairing, Rat.cast_inv, Rat.cast_ofNat]
    simp only [pairing_eq_bilinear_map, map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply, pairing_bilinear_self]
    module
  obtain ⟨l, hLCondition, hLBound⟩ := exists_nearby_int_matrix_mem hParamCondition d3
  obtain ⟨v1, hVOneEq⟩ : ∃ v1, v1 = v0 + intMatrixCast2 ℚ b := ⟨_, rfl⟩
  obtain ⟨s1, hSOneEq⟩ : ∃ s1, s1 = s0 + (2 : ℚ)⁻¹ • scaledBoxBudget v0 (intMatrixCast2 ℚ b) + intMatrixCast2 ℚ l := ⟨_, rfl⟩
  have hs1 : s1.IsSymm := hSOneEq ▸ (hs0.add ((pairing_is_symm2 _ _ m1).smul _)).add (t1.2.1 _ hLCondition)
  have hConjMemH : jacobiBlockMatrix 1 v1 s1 * lowerRightBlock2 g r * (jacobiBlockMatrix 1 v1 s1)⁻¹ ∈ 𝔥 := by
    have := (c1 _).1 (lie_block_mem_of_components_mem m1 hBaseMemK b1 (Submodule.smul_mem _ (2 : ℚ) hLCondition))
    rw [unipotent_conj_blocks_zero rho_inv_mul_rho (one_mem _) v0 hs0, Matrix.one_mul] at this
    rw [unipotent_conj_weight rho_inv_mul_rho v1 hs1, hVOneEq, hSOneEq]
    convert this using 2 <;> module
  have cartanForm_map_one : ((2 * z.natAbs ^ 2 : ℕ) : ℚ) = 2 * z ^ 2 := by
    push_cast
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  have q0 : 0 < 2 * z.natAbs ^ 2 := by positivity
  obtain ⟨V, hVCastEq⟩ : ∃ V, intCastLinear ℚ V = ((2 * z.natAbs ^ 2 : ℕ) : ℚ) • v1 := by
    refine ⟨(2 * z) • v + (2 * z ^ 2) • b, ?_⟩
    rw [map_add, map_smul, map_smul, cartanForm_map_one, hVOneEq, ev]
    show _ • intMatrixCast2 ℚ v + _ • intMatrixCast2 ℚ b = _
    match_scalars <;> field_simp
  obtain ⟨W, is⟩ : ∃ W, intCastLinear ℚ W = ((2 * z.natAbs ^ 2 : ℕ) : ℚ) • s1 := by
    refine ⟨z • S + z • (bᵀ * J (Fin g) ℤ * v - vᵀ * J (Fin g) ℤ * b) + (2 * z ^ 2) • l, ?_⟩
    rw [map_add, map_add, map_smul, map_smul, map_smul, int_pairing_cast, cartanForm_map_one, hSOneEq, hSZeroEq, ev, pairing_eq_bilinear_map (_ • _), map_smul,
      LinearMap.smul_apply, ← pairing_eq_bilinear_map]
    show _ • intMatrixCast2 ℚ S + _ + _ • intMatrixCast2 ℚ l = _
    match_scalars <;> field_simp
  generalize Fintype.card (SymplecticIndex g × Fin r) * quadratic_schedule_bound (SymplecticIndex g × Fin r) (polyBound (N + pullBound (fn N))) = entryBound4 at he d2
  generalize Fintype.card (Fin r × Fin r) * quadratic_schedule_bound (Fin r × Fin r) (polyBound (N + pullBound (fn N))) = M2 at he hLBound
  have x1 : ∀ i j, |realMatrix v1 i j| ≤ 1 + entryBound4 := fun i j => by
    have : realMatrix v1 i j = lowerUnit T i j - d i j := by rw [hDecomp, hVOneEq, realMatrix_eq_linear, map_add]; simp
    rw [this]
    exact (abs_sub _ _).trans (add_le_add (hT.2.2.1 i j) (d2 i j))
  have hSOneEntryBound : ∀ i j, |realMatrix s1 i j| ≤ (1 + entryBound4 + M2 + Fintype.card (SymplecticIndex g) * (Fintype.card (SymplecticIndex g) * ((1 + entryBound4) * entryBound4)) : ℕ) :=
    fun i j => by
    have h1 := abs_le.1 (hLBound i j)
    have h2 := abs_le.1 (pairing_entry_bound x1 d2 i j)
    have h3 := abs_le.1 (hT.2.2.2 i j)
    have h4 : realMatrix s1 i j = realMatrix (s0 + (2 : ℚ)⁻¹ • scaledBoxBudget v0 (intMatrixCast2 ℚ b)) i j + l i j := by rw [hSOneEq]; simp [realMatrix]
    simp only [← hVOneEq, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_apply] at h1
    push_cast
    rw [abs_le]
    constructor <;> linarith [entryBound4.cast_nonneg (α := ℝ)]
  have hYBoundImp : ∀ Y ≤ 1 + entryBound4 + M2 + Fintype.card (SymplecticIndex g) * (Fintype.card (SymplecticIndex g) * ((1 + entryBound4) * entryBound4)),
      2 * z.natAbs ^ 2 * Y ≤ (N + 2) ^ e := fun Y hY =>
    (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hCoeffBound 2)) hY).trans ((Nat.le_add_right _ _).trans he)
  have hu := det_isUnit_of_lowFixing (lift_isLowFixing rho_inv_mul_rho (one_mem _) v1 hs1)
  obtain ⟨liePrime, hCoeffBounds4⟩ := exists_conjugate_lie2 hu 𝔩
  have hLiePrimeCondition := (conjugates_normalizer hu hCoeffBounds4 _).2 (hHAux hConjMemH)
  obtain ⟨hParamLeft, y2, hParamRight⟩ := par liePrime 𝔩 𝔪 v1 s1 N hs1 hCoeffBounds4 powAct hm hN hLiePrimeCondition
  have hSummandLe := (Nat.le_add_left _ _).trans he
  have hQRatNeZero := Nat.cast_ne_zero (R := ℚ).2 q0.ne'
  generalize 2 * z.natAbs ^ 2 = q at q0 hQRatNeZero hVCastEq is hYBoundImp
  have hWCastSymm : (intCastLinear ℚ W)ᵀ = intCastLinear ℚ W := by
    rw [is]
    exact hs1.smul _
  refine ⟨q, V, W, liePrime, q0, (mul_one q).ge.trans (hYBoundImp 1 (by omega)), Matrix.ext fun i j => Int.cast_injective (α := ℚ)
      (congrFun (congrFun hWCastSymm i) j),
    fun i j => (abs_entry_le_mul_of_cast_eq_smul (Y := 1 + entryBound4) hVCastEq (by exact_mod_cast x1) i j).trans (by exact_mod_cast hYBoundImp _ (by omega)),
    fun i j => (abs_entry_le_mul_of_cast_eq_smul is hSOneEntryBound i j).trans (by exact_mod_cast hYBoundImp _ le_rfl), ?_, hLiePrimeCondition, fun h => (hCoeffBounds4 _).2 (hNAux h hConjMemH),
    generator_bound_mono hParamLeft hSummandLe, generator_bound_mono y2 hSummandLe, generator_bound_mono hParamRight hSummandLe⟩
  rw [← inv_smul_smul₀ hQRatNeZero v1, ← inv_smul_smul₀ hQRatNeZero s1, ← hVCastEq, ← is] at hCoeffBounds4
  exact hCoeffBounds4

end MixedShimura2.ParabolicLieAlgebraBounds
