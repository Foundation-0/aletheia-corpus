/- Reading edition
Expresses theta coordinates on mixed spaces through abelian theta values and exponential
characters, proves trace positivity and growth bounds, and derives that the zero set of
suitable homogeneous forms is closed.
-/

import P.MixedShimura.J.JacobiCharacterSpans

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.ProjectiveTransfer
open Matrix Complex Siegel2 MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M k : ℕ} {μ : ReducedFourVertexData r ℚ} {f : CoordinateFamily (g + r) → ℂ} {Q : Set (ReducedFourVertexData r ℚ)} {c : ℝ} {𝒯 : Finset (Finset (LayeredIndex g M))}

def segmentProfile (o : UpperIndex r) : ReducedFourVertexData r ℚ := Matrix.of fun i j => pairIndicator o i * pairIndicator o j / 2
theorem tailWitt_segmentProfile (o : UpperIndex r) (S : CoordinateFamily r) :
    traceCharacter (segmentProfile o) S = ex ((fun j => (pairIndicator o j : ℂ)) ⬝ᵥ S *ᵥ (fun j => (pairIndicator o j : ℂ)) / 2) := by
  change ex _ = _
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_div,
    segmentProfile, Matrix.map_apply, Matrix.of_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by push_cast; ring
def IsNonnegativeIndex (μ : ReducedFourVertexData r ℚ) : Prop := μ.IsSymm ∧ ∀ Y : ReducedFourVertexData r ℝ, Y.PosDef → 0 ≤ (realMatrix μ * Y).trace
theorem traceNonneg_scaled_profile (t : ℚ) (o : UpperIndex r) : IsNonnegativeIndex ((t * t) • segmentProfile o) := by
  refine ⟨Matrix.IsSymm.ext fun i j => by simp [segmentProfile, mul_comm], fun Y h => ?_⟩
  have := h.posSemidef.dotProduct_mulVec_nonneg fun j => (t : ℝ) * pairIndicator o j
  refine (half_pos one_pos).le |> fun p => (mul_nonneg p this).trans_eq ?_
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, dotProduct, Matrix.mulVec, Finset.mul_sum, segmentProfile, realMatrix,
    Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, star_trivial, smul_eq_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by push_cast; ring
theorem respectsWeights_traceNonneg : respectsWeights fun _ => {μ : ReducedFourVertexData r ℚ | IsNonnegativeIndex μ} :=
  ⟨⟨isSymm_zero, fun Y _ => by simp [realMatrix]⟩, fun _ _ a h b h' => ⟨h.1.add h'.1, fun Y p => by
    rw [realMatrix, Matrix.map_add _ Rat.cast_add, Matrix.add_mul, trace_add]; exact add_nonneg (h.2 Y p) (h'.2 Y p)⟩⟩
theorem respectsWeights_univ : respectsWeights fun _ => (Set.univ : Set (ReducedFourVertexData r ℚ)) := ⟨trivial, fun _ _ _ _ _ _ => trivial⟩

theorem co_eq_theta_mul_trace_character (b1 : hBOne) {T : CoordinateFamily (g + r)} (h : T ∈ siegelBlockMatrices g r) (x : PreservesUpper g r M) :
    co M T x = eval2 M (tau2 T) (lowerUnit T *ᵥ fun j => pairIndicator x.1 j) x.2 * traceCharacter (segmentProfile x.1) (hSignSq T) := by
  rw [tailWitt_segmentProfile]; exact (((b1 g r).1 T h).2.2.2 M x).1
theorem coord_none_eq_thetaNull (b1 : hBOne) {T : CoordinateFamily (g + r)} (h : T ∈ siegelBlockMatrices g r) (x : LayeredIndex g M) : co M T (none, x) = thetaConstantAtLevel M (tau2 T) x :=
  (((b1 g r).1 T h).2.2.2 M (none, x)).2
theorem FiniteCoords.lowerUnit_add_corner (H : FiniteCoords) {T : CoordinateFamily (g + r)} (hT : T ∈ siegelBlockMatrices g r) {S : CoordinateFamily r} (hS : S.IsSymm) :
    lowerUnit (T + idempotent_combination_mul g S) = lowerUnit T := by
  obtain ⟨τ, hτ, v, s, hs, rfl⟩ := H.rep hT
  rw [← H.point_to_model_add_corner hτ v hs, H.lowerUnit_pointToModel hτ v hs, H.lowerUnit_pointToModel hτ v (hs.add hS)]
theorem theta_norm_lower_bound (G : Good g M c 𝒯) : ∃ δ : ℝ, 0 < δ ∧ ∀ τ : CoordinateFamily g, IsReduced3 c τ → δ ≤ ‖thetaConstantAtLevel M τ‖ :=
  let ⟨_, δ, p, h⟩ := G.base.decay
  ⟨δ, p, fun τ a => let ⟨i, b⟩ := (h τ a).1; b.trans (norm_le_pi_norm _ i)⟩

theorem growth_bound_of_reduced_bound (H : FiniteCoords) (G : Good g M c 𝒯) {C : ℝ} (p : 0 ≤ C) (h : ∀ γ, FixesLowVectors γ → ∀ T, IsReducedMixedPoint c T →
    ‖f (act2 γ.1 T)‖ ^ 2 ≤ ‖(den γ.1 T).det‖ ^ k * (C * ‖traceCharacter μ (hSignSq T)‖) ^ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T ∈ siegelBlockMatrices g r, ‖f T‖ ≤ C * ‖thetaConstantAtLevel M (tau2 T)‖ ^ k * ‖traceCharacter μ (hSignSq T)‖ := by
  obtain ⟨δ, d0, hd⟩ := theta_norm_lower_bound G
  refine ⟨C / δ ^ k, by positivity, fun T t => ?_⟩
  obtain ⟨γ, a, b⟩ := (H.base_ad_cube_mul_vec g r).2.2.2.2.2.2 c G.red.2 T t
  have e := H.action_mul_apply3 a (FixesLowVectors.inv2 a) t
  rw [inv_mul_cancel, CongruenceAndGaloisLifting.arithmeticAction_one_apply H.routing_lower_bound] at e
  have h1 := h _ (FixesLowVectors.inv2 a) _ b
  have h2 := H.theta_norm_transform G.grading_rep (FixesLowVectors.inv2 a) b.1 k
  rw [← e] at h1 h2
  rw [norm_tailWitt, H.im_fiber_arithmetic_action a t, ← norm_tailWitt] at h1
  have h3 : δ ^ (2 * k) ≤ ‖thetaConstantAtLevel M (tau2 (act2 γ.1 T))‖ ^ (2 * k) := pow_le_pow_left₀ d0.le (hd _ b.2.1) _
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (h1.trans ?_)
  rw [mul_pow, mul_pow, mul_pow, div_pow, ← pow_mul, ← pow_mul, mul_comm k, h2, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm _ (C ^ 2), mul_assoc]
  gcongr

theorem hasThetaTransport_coord (H : FiniteCoords) (b1 : hBOne) (G : Good g M c 𝒯) (blockSumEmbedding : ThetaFamilyStructure g r M 𝒯) (x : PreservesUpper g r M) :
    IsBoundedFourierJacobiFunction M 1 (segmentProfile x.1) fun T => co M T x := by
  refine ⟨fun T t => (((b1 g r).1 _ t).2.2.1 _).differentiableAt.differentiableWithinAt, fun T t S s => ?_, ?_⟩
  · obtain ⟨a, b, d, -⟩ := H.symmetric_corner_translation t s
    rw [co_eq_theta_mul_trace_character b1 a, co_eq_theta_mul_trace_character b1 t, b, d, H.lowerUnit_add_corner t s, tailWitt_add_right]; ring
  · obtain ⟨C, c0, hC⟩ := G.low
    obtain ⟨e, e0, hMono⟩ := blockSumEmbedding.mono
    refine growth_bound_of_reduced_bound H G c0.le fun γ a T t => ?_
    obtain ⟨π, ζ, z, -, h⟩ := hMono γ a
    obtain ⟨s, s1, s2⟩ := h T t.1
    have := s2 (x.1, (π x.1).symm x.2)
    simp only [Equiv.apply_symm_apply, Prod.mk.eta] at this
    have n1 : ‖ζ (x.1, (π x.1).symm x.2)‖ = 1 := norm_eq_one_of_pow_eq_one (z _) e0.ne'
    have hNormBound35 : ‖s‖ ^ 2 = ‖(den γ.1 T).det‖ := (pow_left_inj₀ (by positivity) (norm_nonneg _) e0.ne').1 (by
      rw [← pow_mul, ← norm_pow, s1, norm_pow])
    rw [this, norm_mul, norm_mul, n1, mul_one, mul_pow, hNormBound35, pow_one, co_eq_theta_mul_trace_character b1 t.1, norm_mul]
    gcongr
    exact (norm_le_pi_norm _ _).trans (hC _ t.2.1 _).2

theorem IsBoundedFourierJacobiFunction.is_fourier_jacobi_form (H : FiniteCoords) (exceptionRateNNReal : ThetaBoundAboveImaginaryFloor) (l : GradingRep g M 𝒯) {Γ : Subgroup (SubFamily (g + r))} (h : IsBoundedFourierJacobiFunction M (2 * k) μ f) (p : IsNonnegativeIndex μ)
    (i : HasModularTransformationLaw Γ k f) : IsFourierJacobiForm Γ k μ f := by
  refine ⟨h.holomorphic, i, h.idx, fun γ a c c0 => ?_⟩
  obtain ⟨C, C0, b⟩ := h.rowSchedule
  choose D hD using fun x : LayeredIndex g M => exceptionRateNNReal g (fun i => ((x i : ℕ) : ℚ) / M) c c0
  refine ⟨C * ‖D‖ ^ (2 * k), fun T t hT2 => (b _ (H.arithmetic_action_mem a t)).trans ?_⟩
  have n1 : ‖thetaConstantAtLevel M (tau2 T)‖ ≤ ‖D‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun x =>
    (hD x _ t.2 (by
      convert hT2.submatrix (Fin.castAdd r) using 1
      ext i j; simp [Matrix.one_apply])).trans ((le_abs_self _).trans (norm_le_pi_norm D x))
  have sg : T ∈ siegelProof (g + r) := ⟨t.1, by simpa using (PosDef.one.smul c0).add_posSemidef hT2⟩
  have hNormBound35 : ‖traceCharacter μ (hSignSq (act2 γ.1 T))‖ ≤ 1 := by
    rw [norm_tailWitt, H.im_fiber_arithmetic_action a t, Real.exp_le_one_iff, neg_nonpos]
    exact mul_nonneg (by positivity) (p.2 _ (((H.base_ad_cube_mul_vec g r).1 T t).2.2.1.1 sg))
  rw [H.theta_norm_transform l a t, mul_comm (‖_‖ ^ k), ← mul_assoc]
  exact (mul_le_of_le_one_right (by positivity) hNormBound35).trans (by gcongr)

theorem im_real_matrix_mul {l m n : Type} [Fintype m] (A : Matrix l m ℝ) (B : Matrix m n ℂ) : (local_rules A * B).map im = A * B.map im := by
  ext i j; simp [local_rules, Matrix.mul_apply, im_sum]
theorem fromBlocks_posSemidef_quadratic {P : Matrix (Fin g) (Fin g) ℝ} (h : P.PosSemidef) (a : Matrix (Fin g) (Fin r) ℝ) :
    (fromBlocks P (-(P * a)) (-(aᵀ * P)) (aᵀ * (P * a))).PosSemidef := by
  have := h.conjTranspose_mul_mul_same (fromCols (1 : Matrix (Fin g) (Fin g) ℝ) (-a))
  rw [conjTranspose_eq_transpose_of_trivial, transpose_fromCols, fromRows_mul, fromRows_mul_fromCols] at this
  simpa [Matrix.mul_assoc] using this
theorem pos_semidef_im_point_sub_scalar {τ : CoordinateFamily g} (c0 : 0 < c) (h : IsReduced3 c τ) (v : IsPowerProductForm g r ℝ) (s : CoordinateFamily r)
    (hs : s.map im = (c ^ 2 / 2) • 1 + c ^ 2 • (v.toRows₂ᵀ * v.toRows₂)) :
    ((point2 τ v s).map im - (c ^ 2 / 2) • (1 : Matrix (Fin (g + r)) (Fin (g + r)) ℝ)).PosSemidef := by
  have hImSymm : (τ.map im)ᵀ = τ.map im := h.1.1.map _
  have p1 : (τ.map im - c ^ 2 • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg (h.1.2.1.sub (by simp [Matrix.IsHermitian])) fun x => ?_
    rw [Matrix.sub_mulVec, dotProduct_sub, star_trivial, sub_nonneg, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul, sq, mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ c0.le) (h.2.2.2.1 x)
    rw [dotProduct, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by rw [← sq]; exact mul_le_mul_of_nonneg_right (h.2.1 i) (sq_nonneg _)
  have z : (periodGraphQuotient τ * local_rules v).map im = -(τ.map im * v.toRows₂) := by
    ext i j
    simp [periodGraphQuotient, local_rules, Matrix.mul_apply, im_sum, Fintype.sum_sum_type, Matrix.one_apply, apply_ite im, toRows₂]
  rw [point2]
  generalize periodGraphQuotient τ * local_rules v = Z at z ⊢
  generalize v.toRows₂ = a at z hs ⊢
  have w : (s - (2 : ℂ)⁻¹ • ((local_rules a)ᵀ * Z + Zᵀ * local_rules a)).map im = s.map im + aᵀ * (τ.map im * a) := by
    have x : ((local_rules a)ᵀ * Z).map im = -(aᵀ * (τ.map im * a)) := by
      rw [← Matrix.mul_neg, ← z]; exact im_real_matrix_mul aᵀ _
    have b := congrArg transpose x
    rw [← transpose_map, transpose_mul, transpose_transpose, transpose_neg, transpose_mul, transpose_mul, hImSymm,
      transpose_transpose, Matrix.mul_assoc] at b
    ext i j
    have a' := congrFun (congrFun x i) j
    have b' := congrFun (congrFun b i) j
    simp only [Matrix.map_apply, Matrix.neg_apply] at a' b'
    simp [a', b']; ring
  have p2 := (fromBlocks_posSemidef_quadratic p1 a).add ((fromBlocks_posSemidef_quadratic PosSemidef.one ((2 : ℝ) • a)).smul (show (0 : ℝ) ≤ c ^ 2 / 2 by positivity))
  convert p2.submatrix finSumFinEquiv.symm using 1
  rw [reindex_apply, ← submatrix_map, fromBlocks_map, transpose_map, z, w, hs,
    ← submatrix_one_equiv finSumFinEquiv.symm, ← fromBlocks_one]
  refine congrArg (fun A : Matrix (Fin g ⊕ Fin r) (Fin g ⊕ Fin r) ℝ => A.submatrix finSumFinEquiv.symm finSumFinEquiv.symm)
    (a₁ := fromBlocks _ _ _ _ - (c ^ 2 / 2) • fromBlocks 1 0 0 1) ?_
  simp only [fromBlocks_smul, fromBlocks_add, sub_eq_add_neg, fromBlocks_neg, fromBlocks_inj, transpose_neg,
    transpose_smul, transpose_mul, hImSymm, Matrix.one_mul, Matrix.mul_one, Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg,
    Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> module

def imaginaryShift (c : ℝ) (v : IsPowerProductForm g r ℝ) : CoordinateFamily r := I • local_rules ((c ^ 2 / 2) • 1 + c ^ 2 • (v.toRows₂ᵀ * v.toRows₂))
theorem coordFunction_isSymm (c : ℝ) (v : IsPowerProductForm g r ℝ) : (imaginaryShift c v).IsSymm :=
  have : (v.toRows₂ᵀ * v.toRows₂).IsSymm := by rw [Matrix.IsSymm, transpose_mul, transpose_transpose]
  (complexify_isSymm ((isSymm_one.smul (c ^ 2 / 2)).add (this.smul (c ^ 2)))).smul I
theorem coordFunction_im (c : ℝ) (v : IsPowerProductForm g r ℝ) : (imaginaryShift c v).map im = (c ^ 2 / 2) • 1 + c ^ 2 • (v.toRows₂ᵀ * v.toRows₂) := by
  unfold imaginaryShift
  generalize (c ^ 2 / 2) • (1 : ReducedFourVertexData r ℝ) + c ^ 2 • (v.toRows₂ᵀ * v.toRows₂) = Y
  ext i j; simp [local_rules]
theorem abs_im_neg_shift_le (c : ℝ) {v : IsPowerProductForm g r ℝ} (h : ∀ i j, |v i j| ≤ 1) (i j) : |((-imaginaryShift c v) i j).im| ≤ c ^ 2 / 2 + c ^ 2 * g := by
  have u : |(v.toRows₂ᵀ * v.toRows₂) i j| ≤ g := by
    rw [Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (1 : ℝ) fun l _ => ?_).trans (by simp))
    rw [abs_mul]; exact mul_le_one₀ (h _ _) (abs_nonneg _) (h _ _)
  have w : |(1 : ReducedFourVertexData r ℝ) i j| ≤ 1 := by rw [Matrix.one_apply]; split_ifs <;> simp
  have e : (imaginaryShift c v i j).im = _ := congrFun (congrFun (coordFunction_im c v) i) j
  rw [Matrix.neg_apply, neg_im, abs_neg, e, Matrix.add_apply]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;>
    rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (by positivity)]
  exacts [mul_le_of_le_one_right (by positivity) w, mul_le_mul_of_nonneg_left u (by positivity)]

theorem hasThetaTransport_of_fourierJacobi (H : FiniteCoords) (G : Good g M c 𝒯) {Γ : Subgroup (SubFamily (g + r))} (hΓ : IsLowCongruenceSubgroup Γ)
    (h : IsFourierJacobiForm Γ k μ f) : IsBoundedFourierJacobiFunction M (2 * k) μ f := by
  obtain ⟨N, hNPos, hN⟩ := hΓ.2
  obtain ⟨G₀, hFinite, hCover⟩ := exists_finite_congruence_representatives (g := g) (r := r) N hNPos FixesLowVectors
  have c0 := G.red.1
  have : ∀ γ : SubFamily (g + r), ∃ C : ℝ, FixesLowVectors γ → ∀ T ∈ siegelBlockMatrices g r,
      (T.map im - (c ^ 2 / 2) • (1 : Matrix (Fin (g + r)) (Fin (g + r)) ℝ)).PosSemidef →
        ‖f (act2 γ.1 T)‖ ≤ C * ‖(den γ.1 T).det‖ ^ k := fun γ => by
    by_cases a : FixesLowVectors γ
    · exact (h.bdd γ a _ (by positivity)).imp fun _ b _ => b
    · exact ⟨0, fun b => absurd b a⟩
  choose C hC using this
  obtain ⟨B, hB⟩ := (hFinite.image C).bddAbove
  obtain ⟨E, hENonneg, hE⟩ : ∃ E : ℝ, 0 ≤ E ∧ ∀ v : IsPowerProductForm g r ℝ, (∀ i j, |v i j| ≤ 1) → ‖traceCharacter μ (-imaginaryShift c v)‖ ≤ E :=
    ⟨_, (Real.exp_pos _).le, fun v a => norm_tailWitt_le μ _ (abs_im_neg_shift_le c a)⟩
  refine ⟨h.holo, h.index, growth_bound_of_reduced_bound H G (mul_nonneg (abs_nonneg B) hENonneg) fun γ a T t => ?_⟩
  obtain ⟨γ', x, y, -, z⟩ := hCover γ a
  have ε := FixesLowVectors.mul a (FixesLowVectors.inv2 y)
  obtain ⟨η, rfl⟩ : ∃ η, γ = η * γ' := ⟨_, (inv_mul_cancel_right _ _).symm⟩
  rw [mul_inv_cancel_right] at z ε
  obtain ⟨t, hTMem, bv, -⟩ := t
  obtain ⟨τ, hτ, v, s, hs, rfl⟩ := H.rep t
  rw [H.tau_point_to_model hτ v hs] at hTMem
  rw [H.lowerUnit_pointToModel hτ v hs] at bv
  have hSAddNeg := hs.add (coordFunction_isSymm c v).neg
  have m := H.mem_hom_iff_intertwines hτ v (coordFunction_isSymm c v)
  have b := (hC γ' y _ m (pos_semidef_im_point_sub_scalar c0 hTMem _ _ (coordFunction_im c v))).trans (mul_le_mul_of_nonneg_right
    ((hB ⟨γ', x, rfl⟩).trans (le_abs_self B)) (pow_nonneg (norm_nonneg _) k))
  have hRel := (H.symmetric_corner_translation m hSAddNeg).2.2.2 γ' y
  rw [← H.point_to_model_add_corner hτ v (coordFunction_isSymm c v), show imaginaryShift c v + (s + -imaginaryShift c v) = s by abel] at hRel
  have hFIndex : f _ = traceCharacter μ _ * _ := h.index _ (H.arithmetic_action_mem y m) _ hSAddNeg
  rw [← hRel.1, tailWitt_add_right] at hFIndex
  rw [← hRel.2] at b
  rw [mul_comm 2 k, pow_mul, ← mul_pow, H.subspaceBlock_pointToModel hτ v hs]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [H.action_mul_apply3 y ε t, H.den_det_mul y ε t, h.inv _ (hN _ ε z) _ (H.arithmetic_action_mem y t), hFIndex]
  simp only [norm_mul, norm_pow, mul_pow]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left (hE v bv) (norm_nonneg _)) b (norm_nonneg _)
    (mul_nonneg (norm_nonneg _) hENonneg)) (pow_nonneg (norm_nonneg _) k)).trans_eq (by ring)

theorem zero_set_closed_of_homogeneous (b1 : hBOne) (hSpecial3 : ClosedZeroLocusOfGrowthBound) (G : Good g M c 𝒯) (blockSumEmbedding : ThetaFamilyStructure g r M 𝒯) (h : f ∈ uniformAuxiliaryCoordinateData g M k Q)
    (hom : ∀ T ∈ siegelBlockMatrices g r, ∀ T' ∈ siegelBlockMatrices g r, ∀ s : ℂ, co M T' = s • co M T → f T' = s ^ k * f T) :
    F.Closed2 (siegelBlockMatrices g r) (F.coordForm (co M)) {T ∈ siegelBlockMatrices g r | f T = 0} := by
  obtain ⟨D, hD2⟩ := blockSumEmbedding.tagCoordMap
  obtain ⟨u, w, -, rfl⟩ := exists_finsupp_decomposition h
  choose C C0 hC using fun μ => (w μ).rowSchedule
  choose N hN using fun μ : ReducedFourVertexData r ℚ => exists_nat_ge (2 * Real.pi * (∑ i, ∑ j, |(μ i j : ℝ)|) * D)
  refine hSpecial3 g r M c 𝒯 G _ k (∑ μ ∈ u.support, N μ) (∑ μ ∈ u.support, C μ) ?_ hom fun T t U hU X x a b => ?_
  · simp only [Finset.sum_apply]
    exact DifferentiableOn.fun_sum fun μ _ => (w μ).holomorphic
  · rw [Finset.sum_apply, Finset.sum_mul, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun μ hμ => (hC μ T t).trans ?_
    have n1 : ‖thetaConstantAtLevel M (tau2 T)‖ ≤ ‖co M T‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i =>
      coord_none_eq_thetaNull b1 t i ▸ norm_le_pi_norm (co M T) _
    have x1 : 1 ≤ X := one_le_two.trans x
    have hNormBound35 : ‖traceCharacter μ (hSignSq T)‖ ≤ X ^ ∑ μ ∈ u.support, N μ := by
      refine (norm_tailWitt_le μ _ (hD2 T t U hU X x a b)).trans (le_trans ?_
        (pow_le_pow_right₀ x1 (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hμ)))
      rw [← Real.exp_log (pow_pos (one_pos.trans_le x1) _), Real.log_pow, ← mul_assoc]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (hN μ) (Real.log_nonneg x1))
    have := C0 μ
    rw [mul_right_comm]
    gcongr

theorem wt (H : FiniteCoords) (st : ModularAndThetaFormPowerComparison) (l : GradingRep g M 𝒯) {θ : CoordinateFamily (g + r) → PreservesUpper g r M → ℂ}
    (h0 : ∀ T ∈ siegelBlockMatrices g r, ∀ x, θ T (none, x) = thetaConstantAtLevel M (tau2 T) x) : ∃ e, 0 < e ∧ ∀ γ, FixesLowVectors γ →
      (∀ T ∈ siegelBlockMatrices g r, NonzeroScalarProportional (θ T) (θ (act2 γ.1 T))) → ∀ T ∈ siegelBlockMatrices g r, ∀ s, θ (act2 γ.1 T) = s • θ T →
        s ^ (2 * e) = (den γ.1 T).det ^ e := by
  obtain ⟨e, e0, -, h⟩ := st g M 𝒯 l
  refine ⟨e, e0, fun γ a p T t s hs => ?_⟩
  obtain ⟨γ₀, b, c, d⟩ := H.exists_scaled_trace_projection a
  have k : ∀ T ∈ siegelBlockMatrices g r, ∀ s : ℂ, θ (act2 γ.1 T) = s • θ T → thetaConstantAtLevel M (act2 γ₀.1 (tau2 T)) = s • thetaConstantAtLevel M (tau2 T) :=
    fun T t s hs => funext fun x => by rw [← H.tau_arithmetic_action d t, ← h0 _ (H.arithmetic_action_mem a t), hs, Pi.smul_apply, h0 T t]; rfl
  have m : γ₀ ∈ diagonal_equalizer_stable g M := ((H.a2 g M 𝒯 l).1 γ₀).2 fun τ hτ => by
    obtain ⟨s, x, y⟩ := p _ (H.mem_hom_iff_intertwines hτ 0 isSymm_zero)
    have := k _ (H.mem_hom_iff_intertwines hτ 0 isSymm_zero) s y
    rw [H.tau_point_to_model hτ 0 isSymm_zero] at this
    exact ⟨s, x, this⟩
  obtain ⟨x, hx⟩ := Function.ne_iff.1 ((H.a2 g M 𝒯 l).2.2.2.1 (tau2 T) t.2)
  have := (h 1 (X x) (isHomogeneous_X _ _)).inv γ₀ m (tau2 T) t.2
  simp only [eval_X, k T t s hs, Pi.smul_apply, smul_eq_mul, mul_pow, mul_one] at this
  rw [H.det_den_eq_det_den_base d]
  exact mul_right_cancel₀ (pow_ne_zero _ hx) this

end MixedShimura2.ProjectiveTransfer
