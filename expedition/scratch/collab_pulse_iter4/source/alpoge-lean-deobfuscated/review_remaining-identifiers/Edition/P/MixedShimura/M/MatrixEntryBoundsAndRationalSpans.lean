/- Reading edition
Bounds entries and traces of integer and real matrix products, relates rational matrices
to their real and complex spans, and shows the antisymmetric pairing respects ring maps
and rational spans.
-/

import P.MixedShimura.B.BlockParabolicLieAlgebra
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace MixedShimura2.ParabolicLieAlgebraBounds
open Matrix Complex Siegel2 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {k m n : Type}
theorem push {V : Type} [AddCommGroup V] [Module ℚ V] {U : Submodule ℚ (Matrix m n ℚ)} {N : ℕ} (h : SpannedByBounded U N)
    (Ψ : Matrix m n ℚ →ₗ[ℚ] V) {s : Set V} (hs : ∀ B : Matrix m n ℤ, (∀ i j, |B i j| ≤ N) → intMatrixCast2 ℚ B ∈ U → Ψ (intMatrixCast2 ℚ B) ∈ s) :
    ∀ A ∈ U, Ψ A ∈ Submodule.span ℚ s := fun _ hA => Submodule.span_le (p := (Submodule.span ℚ s).comap Ψ) |>.2
  (by rintro _ ⟨hB, B, h1, rfl⟩; exact Submodule.subset_span (hs B h1 hB)) (h hA)
theorem int_mul_entry_bound [Fintype m] {A : Matrix k m ℤ} {B : Matrix m n ℤ} {X Y : ℕ} (h : ∀ i j, |A i j| ≤ X)
    (h' : ∀ i j, |B i j| ≤ Y) (i j) : |(A * B) i j| ≤ (Fintype.card m * (X * Y) : ℕ) := abs_dot_product_le_card_mul (h i) fun l => h' l j
theorem int_trace_transpose_mul_bound [Fintype m] [Fintype n] {A B : Matrix m n ℤ} {X Y : ℕ} (h : ∀ i j, |A i j| ≤ X)
    (h' : ∀ i j, |B i j| ≤ Y) : |(Aᵀ * B).trace| ≤ (Fintype.card (m × n) * (X * Y) : ℕ) :=
  flatten_dot_eq_trace A B ▸ abs_dot_product_le_card_mul (fun _ => h _ _) fun _ => h' _ _
theorem real_mul_entry_bound [Fintype m] {A : Matrix k m ℝ} {B : Matrix m n ℝ} {X Y : ℝ} (h : ∀ i j, |A i j| ≤ X)
    (h' : ∀ i j, |B i j| ≤ Y) (i j) : |(A * B) i j| ≤ Fintype.card m * (X * Y) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (X * Y) fun l _ => ?_).trans_eq (by simp))
  rw [abs_mul]
  exact mul_le_mul (h i l) (h' l j) (abs_nonneg _) ((abs_nonneg _).trans (h i l))
def ratToRealMatrixLinearMap : Matrix m n ℚ →ₗ[ℚ] Matrix m n ℝ := (Algebra.linearMap ℚ ℝ).mapMatrix
theorem realMatrix_eq_linear (x : Matrix m n ℚ) : realMatrix x = ratToRealMatrixLinearMap x := rfl
theorem rat_to_real_matrix_smul (c : ℚ) (x : Matrix m n ℚ) : ratToRealMatrixLinearMap (c • x) = (c : ℝ) • ratToRealMatrixLinearMap x := by rw [map_smul, Rat.cast_smul_eq_qsmul]
theorem to_real_mem_scalar_extension {K : Submodule ℚ (Matrix m n ℚ)} {x : Matrix m n ℚ} (h : x ∈ K) : realMatrix x ∈ baseChangeSubmodule ℝ K :=
  Submodule.subset_span ⟨x, h, rfl⟩
theorem map_mem_of_mem_scalar_extension {K V : Type} [Field K] [AddCommGroup V] [Module K V] {U : Submodule ℚ (Matrix m n ℚ)} (N : Submodule K V)
    (T : Matrix m n K →ₗ[K] V) (h : ∀ x ∈ U, T (x.map (Rat.cast : ℚ → K)) ∈ N) : ∀ x ∈ baseChangeSubmodule K U, T x ∈ N := fun _ hx =>
  Submodule.span_le (p := N.comap T) |>.2 (Set.image_subset_iff.2 h) hx
theorem re_smul_mem_rationalSpan {U : Submodule ℚ (Matrix m n ℚ)} {Y : Matrix m n ℂ} (h : Y ∈ baseChangeSubmodule ℂ U) (c : ℂ) : (c • Y).map re ∈ baseChangeSubmodule ℝ U := by
  induction h using Submodule.span_induction generalizing c with
  | mem Y h =>
    obtain ⟨x, hx, rfl⟩ := h
    exact Set.mem_of_eq_of_mem (Matrix.ext fun i j => by simp [realMatrix]) ((baseChangeSubmodule ℝ U).smul_mem c.re (to_real_mem_scalar_extension hx))
  | zero => exact Set.mem_of_eq_of_mem (Matrix.ext fun i j => by simp) (baseChangeSubmodule ℝ U).zero_mem
  | add x y _ _ hx hy =>
    exact Set.mem_of_eq_of_mem (by rw [smul_add]; rfl) ((baseChangeSubmodule ℝ U).add_mem (hx c) (hy c))
  | smul a x _ hx => exact smul_smul c a x ▸ hx (c * a)
theorem abs_entry_le_mul_of_cast_eq_smul {A : Matrix m n ℚ} {B : Matrix m n ℤ} {q Y : ℕ} (h : intCastLinear ℚ B = (q : ℚ) • A)
    (hA : ∀ i j, |realMatrix A i j| ≤ Y) (i j) : |B i j| ≤ (q * Y : ℕ) := by
  have h1 : (B i j : ℚ) = q * A i j := congrFun (congrFun h i) j
  have h0 : |(A i j : ℝ)| ≤ Y := hA i j
  have h2 : |A i j| ≤ Y := by exact_mod_cast h0
  have h3 : |(B i j : ℚ)| ≤ q * Y := by
    rw [h1, abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
  exact_mod_cast h3
end
theorem symplecticJ_entry_bound (i j) : |J (Fin g) ℤ i j| ≤ (1 : ℕ) := by
  rcases i with i | i <;> rcases j with j | j <;> simp [J, one_apply] <;> split_ifs <;> simp
theorem int_cast_symplecticJ (K : Type) [CommRing K] : intMatrixCast2 K (J (Fin g) ℤ) = J (Fin g) K := by
  ext (i | i) (j | j) <;> simp [J, one_apply]
theorem pairing_map_ringHom {K K' : Type} [Field K] [Field K'] (f : K →+* K') (x y : IsPowerProductForm g r K) :
    (scaledBoxBudget x y).map f = scaledBoxBudget (x.map f) (y.map f) := by
  have hJMap : (J (Fin g) K).map f = J (Fin g) K' := by
    ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite f]
  simp only [scaledBoxBudget, Matrix.map_sub _ (map_sub f), Matrix.map_mul, hJMap, transpose_map]
theorem rat_to_real_matrix_pairing (x y : IsPowerProductForm g r ℚ) : ratToRealMatrixLinearMap (scaledBoxBudget x y) = scaledBoxBudget (ratToRealMatrixLinearMap x) (ratToRealMatrixLinearMap y) := pairing_map_ringHom (Rat.castHom ℝ) x y
theorem rational_span_pairing_mem {B : Submodule ℚ (IsPowerProductForm g r ℚ)} {L : Sub r} (h : ∀ v ∈ B, ∀ v' ∈ B, scaledBoxBudget v v' ∈ L) :
    ∀ x ∈ baseChangeSubmodule ℝ B, ∀ y ∈ baseChangeSubmodule ℝ B, scaledBoxBudget x y ∈ baseChangeSubmodule ℝ L := fun x hx => map_mem_of_mem_scalar_extension _ (pairingBilinearMap ℝ x) fun y hy =>
  map_mem_of_mem_scalar_extension _ ((pairingBilinearMap ℝ).flip (realMatrix y)) (fun z hz => Set.mem_of_eq_of_mem (rat_to_real_matrix_pairing z y).symm (to_real_mem_scalar_extension (h z hz y hy))) x hx

theorem exists_poly_bound_lie_components (l1 : coefficientNorm2) (routing_lower_bound : GramDeterminantBounds) (overflow_le_bucket_capacity : SpecialLieStructure) (s1 : WeightedSlTwoNormEstimate) (mulVec_eq_zero_of_det_ne_zero : ReducedBoundProperties) (hIterAux5 : placesFour) (hSubstInv : TraceBoundedConjugatesInSet) (m1 : LieBlockAlgebraStatement) (rho_inv_mul_rho : JacobiGroupLiftStatement) (hAdmissible42 : UnipotentDecompositionStatement)
    (g r : ℕ) {c : ℝ} (hc : 0 < c) : ∃ f, Poly f ∧ ∀ (𝔨 𝔪 : Lie (g + r)) T (γ : SubFamily g) b s N, s.IsSymm →
      HasBoundedDuplicationModel (jacobiBlockMatrix (intToRat γ.1) b s) 𝔨 𝔪 → SpannedByBounded 𝔪.toSubmodule N → TorsionMatrixCompatibility 𝔨 T → IsReduced3 c (tau2 T) → lowerRightBlock2 g r ∈ 𝔨.normalizer →
      SpannedByBounded (baseBlockLieSubalgebra 𝔨).toSubmodule (f N) ∧ SpannedByBounded (weight_polynomial_matrix_bound 𝔨) (f N) ∧ SpannedByBounded (two_pow_mono 𝔨) (f N) := by
  obtain ⟨c1, hc1, h4⟩ := hIterAux5 g c hc
  obtain ⟨c2, hc2Pos, h1⟩ := s1 (SymplecticIndex g) c1 hc1
  have hc3 : 0 < min (min c1 c2) 1 := by positivity
  obtain ⟨radius0, hr0Bound, hr0⟩ := reduce2 s1 mulVec_eq_zero_of_det_ne_zero hSubstInv (SymplecticIndex g) (SymplecticIndex g) hc3
  obtain ⟨r1, hr1Pos, hr1⟩ := reduce2 s1 mulVec_eq_zero_of_det_ne_zero hSubstInv (SymplecticIndex g) (Fin r) hc3
  obtain ⟨baseMap, hBaseCont, hBaseSpec⟩ := exists_poly_bound_inf (blockSubmodule (g := g) (r := r) m1 ⊥ ⊤ ⊤)
  obtain ⟨f1, hf1Cont, hf1⟩ := exists_poly_bound_inf (blockSubmodule (g := g) (r := r) m1 ⊥ ⊥ ⊤)
  obtain ⟨f2, pf2, hf2⟩ := exists_poly_bound_inf (blockSubmodule (g := g) (r := r) m1 ⊥ ⊥ ⊥)
  have hContComp := hBaseCont.comp (kernel_bound_poly (SymplecticIndex (g + r) × SymplecticIndex (g + r)))
  have hAuxComp := hf1Cont.comp (kernel_bound_poly (SymplecticIndex (g + r) × SymplecticIndex (g + r)))
  have n0 := Poly.const (Fintype.card (SymplecticIndex g))
  refine ⟨_, ((hr0Bound.comp ((Poly.const (Fintype.card (SymplecticIndex g × SymplecticIndex g))).mul
      ((n0.mul ((n0.mul ((Poly.const 1).mul hContComp)).mul (.const 1))).mul hContComp))).add
    (hr1Pos.comp ((Poly.const (Fintype.card (SymplecticIndex g × Fin r))).mul ((n0.mul ((Poly.const 1).mul hAuxComp)).mul hAuxComp)))).add
    (pf2.comp (kernel_bound_poly (SymplecticIndex (g + r) × SymplecticIndex (g + r)))), fun 𝔨 𝔪 T γ b s N hs hSub hm hN hr hw => ?_⟩
  have hγ := ((routing_lower_bound g).2.1 γ).1
  have hu := SymplecticGroup.symplectic_det hγ
  have hp := hN.2.1
  obtain ⟨-, a2, a3, -⟩ := hAdmissible42 g r T hN.1
  obtain ⟨t1, -, -, hNImp⟩ := a3 𝔨 hp hw
  obtain ⟨n1, hnEq, -⟩ := (a2 _ _ _ t1).2.1 (hNImp hN).1
  have hRBound := (h4 _ hr).1
  have hScaleC1 := (mulVec_eq_zero_of_det_ne_zero _ Unit c1 _ _ hc1 hRBound).1 _ hc3 ((min_le_left _ _).trans (min_le_left _ _))
  have hScaleC2 := (mulVec_eq_zero_of_det_ne_zero _ Unit c2 _ _ hc2Pos (h1 _ _ hRBound).2).1 _ hc3 ((min_le_left _ _).trans (min_le_right _ _))
  have hScaleOne := (mulVec_eq_zero_of_det_ne_zero (Fin r) Unit 1 1 (fun _ => 1) one_pos ⟨isSymm_one, fun _ => one_pos, fun i j => by
    rw [one_apply]; split_ifs <;> simp, fun m => by simp [dotProduct, sq]⟩).1 _ hc3 (min_le_right _ _)
  have e := definingEquations_of_boundedBasis hm
  have hMulInv : γ.1 * γ⁻¹.1 = 1 := by rw [← Submonoid.coe_mul, mul_inv_cancel]; rfl
  have hGammaSymp := SymplecticGroup.mem_iff'.1 γ.2
  have hInvSymp := SymplecticGroup.mem_iff.1 γ⁻¹.2
  have hz : intMatrixCast2 ℚ γ⁻¹.1 = (intToRat γ.1)⁻¹ := (rat_matrix_inv γ).symm
  refine ⟨generator_bound_mono (hr0 _ _ _ _ (J _ ℤ) (J _ ℤ) _ {z | intMatrixCast2 ℚ z ∈ baseBlockLieSubalgebra 𝔨 ∧ ∀ i j, |(γ.1 * z * γ⁻¹.1) i j| ≤ baseMap (quadratic_schedule_bound (SymplecticIndex (g + r) × SymplecticIndex (g + r)) N)} _
      hScaleC1 hScaleC2 (fun _ h => h.1) (fun x hx => ?_) (fun x hx y hy => ?_) fun x hx => ?_)
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)),
    generator_bound_mono (hr1 _ _ _ _ (J _ ℤ) 1 _ {z | intMatrixCast2 ℚ z ∈ weight_polynomial_matrix_bound 𝔨 ∧ ∀ i j, |(γ.1 * z) i j| ≤ f1 (quadratic_schedule_bound (SymplecticIndex (g + r) × SymplecticIndex (g + r)) N)} _
      hScaleC1 hScaleOne (fun _ h => h.1) (fun x hx => ?_) (fun x hx y hy => ?_) fun x hx => ?_)
      ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)), generator_bound_mono (fun x hx => ?_) (Nat.le_add_left _ _)⟩
  · have h2 := (hSub _).1 ((mem_levi_iff m1 hp).1 hx)
    rw [unipotent_conj_blocks rho_inv_mul_rho hγ b hs 0 (t1.1 x hx)] at h2
    refine Set.mem_of_eq_of_mem ?_ (push (hBaseSpec _ _ e) (mulRightLinearMap _ ℚ (intToRat γ.1) ∘ₗ
      mulLeftLinearMap _ ℚ (intToRat γ.1)⁻¹ ∘ₗ principalBlockLinearMap ℚ) (fun B hB hB' => ?_) _
      ⟨h2, (mem_blockSubmodule_iff m1).2 ⟨0, rfl, _, trivial, _, trivial, _, rfl⟩⟩)
    · show x = (intToRat γ.1)⁻¹ * principalBlockLinearMap ℚ _ * intToRat γ.1
      rw [topLeft_blocks, Matrix.mul_assoc, nonsing_inv_mul_cancel_right _ _ hu, nonsing_inv_mul_cancel_left _ _ hu]
    · obtain ⟨_, rfl, a, -, v, -, S, e1⟩ := (mem_blockSubmodule_iff m1).1 hB'.2
      obtain ⟨v', S', b1, -⟩ := exists_inverse_conjugate_lie_block m1 rho_inv_mul_rho hγ b hs hp hSub (e1.symm ▸ hB'.1 :)
      have e2 : intMatrixCast2 ℚ (γ⁻¹.1 * principalBlockLinearMap ℤ B * γ.1) = (intToRat γ.1)⁻¹ * principalBlockLinearMap ℚ (intMatrixCast2 ℚ B) * intToRat γ.1 := by
        rw [intCast_matrix_mul2, intCast_matrix_mul2, hz]; rfl
      refine ⟨_, ⟨?_, fun i j => ?_⟩, e2⟩
      · rw [e2, ← e1, topLeft_blocks]
        exact (mem_levi_iff m1 hp).2 (components_mem_of_grading_normalizes m1 hp hw b1).1
      · rw [Matrix.mul_assoc, Matrix.mul_assoc _ γ.1, hMulInv, Matrix.mul_one, ← Matrix.mul_assoc, hMulInv, Matrix.one_mul]
        exact hB _ _
  · have e1 : J (Fin g) ℤ * x * J (Fin g) ℤ =
        γ.1ᵀ * (J (Fin g) ℤ * (γ.1 * x * γ⁻¹.1) * J (Fin g) ℤ) * γ⁻¹.1ᵀ := by
      conv_lhs => rw [← congrArg₂ (fun A B => A * x * B) hGammaSymp hInvSymp]
      simp only [Matrix.mul_assoc]
    rw [e1, transpose_mul, transpose_mul γ.1ᵀ, transpose_transpose, transpose_transpose, Matrix.mul_assoc,
      trace_mul_comm, Matrix.mul_assoc _ γ.1, Matrix.mul_assoc _ (γ.1 * y)]
    exact int_trace_transpose_mul_bound (int_mul_entry_bound (int_mul_entry_bound symplecticJ_entry_bound hx.2) symplecticJ_entry_bound) hy.2
  · refine ⟨_, (overflow_le_bucket_capacity g _ _ n1).1 _ (to_real_mem_scalar_extension hx), ?_⟩
    have e1 : (extendModuli (tau2 T))⁻¹ = -(hcLe2 (tau2 T) * J (Fin g) ℝ) := Matrix.inv_eq_right_inv (by
      rw [extendModuli, neg_mul_neg, Matrix.mul_assoc, ← Matrix.mul_assoc (hcLe2 _), ((l1 g).1 _ hr.1).1, neg_one_mul, mul_neg,
        J_squared, neg_neg])
    rw [e1, extendModuli, int_cast_symplecticJ]
    simp only [neg_mul, mul_neg, neg_neg, Matrix.mul_assoc]
  · have h2 := (hSub _).1 ((mem_vectorPart_iff m1).1 hx)
    rw [unipotent_conj_blocks_zero rho_inv_mul_rho hγ b hs] at h2
    refine Set.mem_of_eq_of_mem ?_ (push (hf1 _ _ e) (mulLeftLinearMap _ ℚ (intToRat γ.1)⁻¹ ∘ₗ vectorBlockLinearMap ℚ) (fun B hB hB' => ?_) _
      ⟨h2, (mem_blockSubmodule_iff m1).2 ⟨0, rfl, 0, rfl, _, trivial, _, rfl⟩⟩)
    · rw [LinearMap.comp_apply, vectorPart_blocks, zero_smul, add_zero]
      exact (nonsing_inv_mul_cancel_left _ _ hu).symm
    · obtain ⟨_, rfl, _, rfl, v, -, S, e1⟩ := (mem_blockSubmodule_iff m1).1 hB'.2
      obtain ⟨v', S', b1, -, b2⟩ := exists_inverse_conjugate_lie_block m1 rho_inv_mul_rho hγ b hs hp hSub (e1.symm ▸ hB'.1 :)
      have e2 : intMatrixCast2 ℚ (γ⁻¹.1 * vectorBlockLinearMap ℤ B) = (intToRat γ.1)⁻¹ * vectorBlockLinearMap ℚ (intMatrixCast2 ℚ B) := by rw [intCast_matrix_mul2, hz]; rfl
      refine ⟨_, ⟨?_, fun i j => ?_⟩, e2⟩
      · rw [e2, ← e1, vectorPart_blocks, ← (b2 rfl rfl).1]
        exact (components_mem_of_grading_normalizes m1 hp hw b1).2.1
      · rw [← Matrix.mul_assoc, hMulInv, Matrix.one_mul]
        exact hB _ _
  · have e1 : J (Fin g) ℤ * x = γ.1ᵀ * (J (Fin g) ℤ * (γ.1 * x)) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hGammaSymp]
    rw [Matrix.mul_one, e1, transpose_mul γ.1ᵀ, transpose_transpose, Matrix.mul_assoc]
    exact int_trace_transpose_mul_bound (int_mul_entry_bound symplecticJ_entry_bound hx.2) hy.2
  · refine ⟨_, Submodule.neg_mem _ (hnEq x hx).1, ?_⟩
    rw [extendModuli, int_cast_symplecticJ, intMatrixCast2, Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc (J _ _)]
  · have h2 := (hSub _).1 ((mem_symPart_iff m1).1 hx)
    rw [unipotent_conj_blocks_zero rho_inv_mul_rho hγ b hs] at h2
    simp only [Matrix.mul_zero, zero_smul, add_zero, pairing_zero_right5, mul_zero] at h2
    refine Set.mem_of_eq_of_mem (symPart_blocks 0 0 0 x).symm (push (hf2 _ _ e) (centralBlockLinearMap ℚ) (fun B hB hB' => ?_) _
      ⟨h2, (mem_blockSubmodule_iff m1).2 ⟨0, rfl, 0, rfl, 0, rfl, _, rfl⟩⟩)
    obtain ⟨_, rfl, _, rfl, _, rfl, S, e1⟩ := (mem_blockSubmodule_iff m1).1 hB'.2
    obtain ⟨v', S', b1, -, b2⟩ := exists_inverse_conjugate_lie_block m1 rho_inv_mul_rho hγ b hs hp hSub (e1.symm ▸ hB'.1 :)
    refine ⟨?_, centralBlockLinearMap ℤ B, fun i j => hB _ _, rfl⟩
    rw [← e1, symPart_blocks, ← (b2 rfl rfl).2 rfl]
    exact (components_mem_of_grading_normalizes m1 hp hw b1).2.2

end MixedShimura2.ParabolicLieAlgebraBounds
