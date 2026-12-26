/- Reading edition
Develops Galois descent for families of conjugating matrices indexed by field embeddings,
relating commutant membership, projector compatibility, determinants and form preservation
to the existence of descended data.
-/

import P.PureShimura.G.GaloisTwistedRepresentationLemmas

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PureShimura2.LieFrameReduction.S
open Matrix Complex PureShimura2.L PureShimura2.LT.M
open W (reindexRat realSquareMatrix boundedIntegralGeneratorData FrameworkConditions)
open SubdataAndModularForms (hMem8 complexRho Intertwining2)
open LT.A (IsIntegralAutomorph Place2)
open Top.U (padicVal hqMem3)
variable {D : Datum2} {J : Vec2 D.n ℝ} {E : TriBits} {ι : Type} [Fintype ι] [DecidableEq ι] {h : ι → ℂ} {ν : IsIntegralAutomorph → ι → ℤ}
  {𝔪 : Submodule ℂ (weights5 ι)} {ρ : Vec2 D.n ℂ →ₗ[ℂ] weights5 ι} {m : ℕ} {β : Matrix ι (Fin m) ℂ} {ϱ : Fin D.n → SquareMatrix m ℚ} {ψ a : SquareMatrix m ℚ}
  {z : SquareMatrix m ℝ} {n : IsIntegralAutomorph → ℤ} {K : GaloisTraceDual E} {γ : Matrix (Fin m) ι ℂ} {α δ : ℂ} {X : IsIntegralAutomorph → weights5 ι} {c : SquareMatrix m ℂ}

theorem exists_pow_eval_lower_bound (R : IsRootOfBoundedPoly D J E h ν 𝔪 ρ) {Y : IsIntegralAutomorph → weights5 ι} (d : δ ≠ 0) (e : ∀ σ τ, (∀ x ∈ E, σ x = τ x) → Y σ = Y τ)
    (b : ∀ σ, matrixRingEquiv σ.symm (Y σ) ∈ 𝔪) (s : ∀ σ, (Y (postcomposeConjugation σ))ᵀ * (diagonal fun p => σ (δ * h p)) +
      (diagonal fun p => σ (δ * h p)) * Y σ = 0) : ∃ x, ∀ σ, bracket2 ρ σ x = Y σ := by
  have cm := R.mem.2.1
  have := cm.1
  obtain ⟨F, _, hF⟩ := exists_real_subfield E
  obtain ⟨K⟩ := closureToolkit_nonempty F
  choose x u v using fun σ => R.lift _ (b σ)
  refine ⟨∑ t, K.s t ∘ x (K.s t), fun σ => ?_⟩
  obtain ⟨t, a⟩ := K.cast_val_of_dvd σ
  have c : ∀ σ τ x, (∀ x ∈ E, σ x = τ x) → bracket2 ρ σ x = bracket2 ρ τ x := fun σ τ x k => by simp only [galoisTwist_eq_sum, map_eq_of_agree_on_field (R.partitionEntropy _) k]
  have y : bracket2 ρ (K.s t) (K.s t ∘ x (K.s t)) = Y (K.s t) := by rw [bracket2, symm_comp_comp, u, galoisMatrix_apply_symm]
  rw [show bracket2 ρ σ _ = ∑ t, bracket2 ρ σ (K.s t ∘ x (K.s t)) by
    simp only [galoisTwist_eq_sum, Finset.sum_apply, Finset.sum_smul]; exact Finset.sum_comm, Finset.sum_eq_single
    (f := fun t => bracket2 ρ σ (K.s t ∘ x (K.s t))) t (fun t' _ n =>
      (congrArg (matrixRingEquiv σ) ((v _ ((K.s t').trans σ.symm)).resolve_left fun k => n (GaloisTraceDual.huSpec3 fun w m =>
        (σ.symm_apply_eq.1 (k w ((hF w).1 m).1 ((hF w).1 m).2)).trans (a w m)))).trans (map_zero _)) (by simp)]
  rcases Place2.eq_zero_of_zsmul_eq_zero (σ := K.s t) (ρ := σ) cm fun b u v => (a b ((hF b).2 ⟨u, v⟩)).symm with k | k
  · rw [c _ _ _ k, e _ _ k, y]
  · rw [c σ (postcomposeConjugation (K.s t)) _ k, e σ (postcomposeConjugation (K.s t)) k]
    have := add_right_cancel ((y ▸ galoisTwist_skew_adjoint R δ (K.s t) (K.s t ∘ x (K.s t))).trans (s (K.s t)).symm)
    refine Matrix.ext fun p q => mul_right_cancel₀ ((K.s t).map_ne_zero_iff.2 (mul_ne_zero d (R.mem.2.2.2 p).2.2)) ?_
    simpa only [mul_diagonal, transpose_apply] using congrFun₂ this q p
section
variable (k : AlgebraicTermData J h ν 𝔪 ρ β ϱ ψ a z n K γ α δ) {H : Datum2} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {J' : Vec2 H.n ℝ} {subspace3 : Submodule ℂ (weights5 ι)}
  (R : IsRootOfBoundedPoly H J' E h ν subspace3 (ρ ∘ₗ (hMem8 φ).mulVecLin))
include k
theorem relation_comp (x) : Q β (fun σ => bracket2 (ρ ∘ₗ (hMem8 φ).mulVecLin) σ x) (complexRho ϱ (hMem8 φ *ᵥ x)) := (k.realMatrix _).congr fun σ => by
  rw [bracket2, bracket2, galois_comp_ratMatrix_mulVec]; rfl
theorem forall_of_section_reps (u : Q β X c) {P : IsIntegralAutomorph → weights5 ι → Prop} (e : ∀ σ τ Y, (∀ x ∈ E, σ x = τ x) → P τ Y → P σ Y)
    (b : ∀ t, P (K.s t) (X (K.s t))) (σ) : P σ (X σ) := by
  obtain ⟨t, d⟩ := K.cast_val_of_dvd σ
  rw [k.f.matrixBlock u, map_eq_of_agree_on_field k.f.leftMem d, map_eq_of_agree_on_field k.f.rightMem d, ← k.f.matrixBlock u]
  exact e _ _ _ d (b t)
include R
theorem exists_descent_of_commuting (b : c ∈ Intertwining2 ϱ a φ) : ∃ X, Q β X c ∧ ∀ σ, fiberTranslationCentralizer subspace3 (matrixRingEquiv σ.symm (X σ)) :=
  (k.countable_algebraicClosure_rat b.1).imp fun _ q => ⟨q, fun σ => (mem_iff_commute_digitLinearCombo R).2 fun x => k.f.inj (q.mul (relation_comp k x)) ((relation_comp k x).mul q) (b.2 x) σ⟩
theorem mem_commutant_of_descent (q : Q β X c) (b : ∀ t, fiberTranslationCentralizer subspace3 (matrixRingEquiv (K.s t).symm (X (K.s t)))) : c ∈ Intertwining2 ϱ a φ :=
  ⟨(k.commute_of_scalar_relation k.auxWidth q).symm, fun x => k.f.ext' (q.mul (relation_comp k x)) ((relation_comp k x).mul q) fun t => (mem_iff_commute_digitLinearCombo R).1 (b t) x⟩
theorem left_combined_of_linear_input {G : SquareMatrix m ℂ} (q : Q β X G) (s : Gᵀ * hMem8 ψ * G = hMem8 ψ)
    (b : ∀ t, ∃ G', G' * matrixRingEquiv (K.s t).symm (X (K.s t)) = 1 ∧ ∀ Y ∈ subspace3, matrixRingEquiv (K.s t).symm (X (K.s t)) * Y * G' ∈ subspace3) (x) :
    ∃ x', G * complexRho ϱ (hMem8 φ *ᵥ x) = complexRho ϱ (hMem8 φ *ᵥ x') * G := by
  choose W hWSpec17 b2 using b
  obtain ⟨G', X', q', e⟩ := k.f.exists_of_components fun t => matrixRingEquiv (K.s t) (W t)
  have i := k.f.ext' (q'.mul q) .one2 fun t => by simpa only [map_mul, galoisMatrix_apply_symm, map_one, e] using congrArg (matrixRingEquiv (K.s t)) (hWSpec17 t)
  have i' := mul_eq_one_comm.1 i
  have it := congrArg transpose i'
  have u := (q.mul (relation_comp k (φ := φ) x)).mul q'
  have w := k.fiberPerm (hMem8 φ *ᵥ x)
  rw [transpose_mul, transpose_one] at it
  have y : (G * complexRho ϱ (hMem8 φ *ᵥ x) * G')ᵀ * hMem8 ψ * 1 + 1ᵀ * hMem8 ψ * (G * complexRho ϱ (hMem8 φ *ᵥ x) * G') = ReducedFourVertexData β (fun _ => 0) K := by
    rw [transpose_mul, transpose_mul, transpose_one, show ReducedFourVertexData β (fun _ => 0) K = 0 by simp [ReducedFourVertexData]]
    generalize complexRho ϱ (hMem8 φ *ᵥ x) = r at w
    linear_combination (norm := noncomm_ring) G'ᵀ * w * G' + G'ᵀ * rᵀ * s * G' - G'ᵀ * rᵀ * Gᵀ * hMem8 ψ * i' + G'ᵀ * s * r * G' -
      it * hMem8 ψ * G * r * G'
  rw [k.hOrderAux, transpose_mul_form_mul .one2 u, transpose_mul_form_mul u .one2, galoisForm_add] at y
  have cg : ∀ σ τ : IsIntegralAutomorph, (∀ x ∈ E, σ x = τ x) → _ = _ := fun σ τ d => (k.f.matrixBlock u σ).trans ((by
    rw [map_eq_of_agree_on_field k.f.leftMem d, map_eq_of_agree_on_field k.f.rightMem d] : _ = _).trans (k.f.matrixBlock u τ).symm)
  have := index_nonempty2 R
  refine (exists_pow_eval_lower_bound R (δ := δ) (left_ne_zero_of_mul (k.cast_finrank_pos (.refl ℂ) (Classical.arbitrary ι))) cg (forall_of_section_reps k u
    (P := fun σ Y => matrixRingEquiv σ.symm Y ∈ subspace3) (fun σ τ Y d y => ?_) fun t => by
      simpa only [map_mul, e, bracket2, galoisMatrix_symm_apply] using b2 t _ (R.ran _)) fun σ => ?_).imp fun x' v => by
    rw [k.f.ext (relation_comp k x') u v, mul_assoc _ G', i, mul_one]
  · obtain ⟨w, y, -⟩ := R.lift _ y
    rw [← galoisMatrix_apply_symm τ Y, ← y, ← symm_comp_comp τ w, ← bracket2, galoisTwist_eq_sum]
    simp only [← map_eq_of_agree_on_field (R.partitionEntropy _) d, ← galoisTwist_eq_sum]
    rw [bracket2, galoisMatrix_symm_apply]; exact R.ran _
  · obtain ⟨t, d⟩ := K.cast_val_of_dvd σ
    have := congrArg (fun Y => (γ.map (K.s t))ᴴ * Y * γ.map (K.s t)) y
    rw [cg _ _ d, cg (postcomposeConjugation σ) (postcomposeConjugation (K.s t)) fun x m => congrArg star (d x m), funext fun p => d _ (k.scaledMem2 p)]
    simpa only [k.f.galoisForm_restrict, mul_one, transpose_one, one_mul] using this
variable {U : Finset ι} {e g : SquareMatrix m ℂ} (q : Q β (fun _ => blockProjectionMatrix U) e)
include q
theorem projector_conj_commutes_tagged (u : ∀ σ C, fiberTranslationCentralizer subspace3 C → blockProjectionMatrix U * C * blockProjectionMatrix U * degree4 (ν σ) = degree4 (ν σ) * (blockProjectionMatrix U * C * blockProjectionMatrix U)) (y : c ∈ Intertwining2 ϱ a φ) :
    e * c * e * complexRho ϱ (permutationTags J) = complexRho ϱ (permutationTags J) * (e * c * e) := by
  obtain ⟨w, exists_imaginary_scalar_relation⟩ := k.exists_imaginary_scalar_relation
  obtain ⟨X, v, y⟩ := exists_descent_of_commuting k R y
  replace v := (q.mul v).mul q
  have b := k.f.ext (v.mul k.evalMatrix) (k.evalMatrix.mul v) fun σ => by
    have := congrArg (matrixRingEquiv σ) (u σ _ (y σ))
    simp only [map_mul, galoisMatrix_apply_symm, galoisMatrix_blockProjection, galoisMatrix_degreeDiagonal] at this
    generalize blockProjectionMatrix U * X σ * blockProjectionMatrix U = Y at this
    ext p p'
    replace this := congrFun₂ this p p'
    simp only [degree4, ← diagonal_smul, mul_diagonal, diagonal_mul, Pi.smul_apply, smul_eq_mul] at this ⊢
    push_cast; linear_combination -2 * I * this
  rw [matrix_point_norm_two_sided, two_smul, map_add, map_add, localRules_sum_eq_complexRho, mul_add, add_mul, k.commute_of_scalar_relation exists_imaginary_scalar_relation v, add_left_inj, mul_add, add_mul, ← two_smul ℂ,
    ← two_smul ℂ] at b
  exact smul_right_injective _ two_ne_zero b
theorem blockProjected_commutes_conj (v : Q β X g) (s : ∀ c ∈ Intertwining2 ϱ a φ, e * c * e * g = g * (e * c * e)) (t C) (y : fiberTranslationCentralizer subspace3 C) :
    blockProjectionMatrix U * C * blockProjectionMatrix U * matrixRingEquiv (K.s t).symm (X (K.s t)) = matrixRingEquiv (K.s t).symm (X (K.s t)) * (blockProjectionMatrix U * C * blockProjectionMatrix U) := by
  obtain ⟨c, X', v', b⟩ := k.f.exists_of_components (Pi.single t (matrixRingEquiv (K.s t) C))
  have := s c (mem_commutant_of_descent k R v' fun t' => by
    rw [b]
    obtain rfl | d := eq_or_ne t' t
    · rwa [Pi.single_eq_same, galoisMatrix_symm_apply]
    · rw [Pi.single_eq_of_ne d, map_zero]; exact fun _ _ => by rw [zero_mul, mul_zero])
  replace v' := (q.mul v').mul q
  simpa only [map_mul, b, Pi.single_eq_same, galoisMatrix_symm_apply, galoisMatrix_blockProjection] using congrArg (matrixRingEquiv (K.s t).symm)
    (k.f.inj (v'.mul v) (v.mul v') this (K.s t))
omit R in
theorem exists_descent_of_projector_commutes (s2 : g * (1 - e) = 1 - e) (s : ∀ c ∈ Intertwining2 ϱ a φ, e * c * e * g = g * (e * c * e)) : ∃ X, Q β X g := by
  have e1 := k.f.ext (q.mul q) q fun _ => blockProjection_idempotent U
  have hQCondition := k.commute_of_scalar_relation k.auxWidth q
  have c1 := s 1 ⟨by rw [one_mul, mul_one], fun _ => by rw [one_mul, mul_one]⟩
  have c2 := s _ ⟨rfl, fun x => k.commute_of_scalar_relation k.auxWidth (k.realMatrix _)⟩
  rw [mul_one, e1] at c1
  rw [mul_assoc e, hQCondition, ← mul_assoc e, e1] at c2
  exact k.countable_algebraicClosure_rat (by linear_combination (norm := noncomm_ring) s2 * hMem8 a - hMem8 a * s2 - c2 + hMem8 a * c1 - hQCondition * g + hQCondition)
omit R q in
theorem det_conj_eq_one_of_projector_det (v : Q β X g) (s : ∀ p ∈ Algebra.adjoin ℂ {hMem8 a}, p * p = p → (1 - p + p * g).det = 1) (t) :
    (matrixRingEquiv (K.s t).symm (X (K.s t))).det = 1 := by
  obtain ⟨p, b⟩ := k.f.exists_poly_of_scalar k.pr k.auxWidth (k.f.mk' (c := γ.map (K.s t) * β.map (K.s t)) fun t' => ⟨if t' = t then 1 else 0, by
    rw [← Matrix.mul_assoc, k.f.exists_model_with_given_periods]; split_ifs with d <;> simp [d]⟩) fun t' => ⟨if t' = t then 1 else 0, by
      rw [← Matrix.mul_assoc, Matrix.mul_assoc _ (β.map _), k.f.exists_model_with_given_periods, k.f.exists_model_with_given_periods]; split_ifs <;> simp_all⟩
  have := s _ (by rw [b]; exact Polynomial.aeval_mem_adjoin_singleton ℂ _) (show γ.map (K.s t) * β.map (K.s t) * _ = _ by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (β.map _), k.f.one2, Matrix.one_mul])
  rw [k.f.det v] at this
  exact ((K.s t).symm.toRingHom.map_det (X (K.s t))).symm.trans (by rw [this, map_one])
omit q in
theorem preserves_form_of_transported_descent {G : SquareMatrix m ℂ} {Γ : weights5 ι → weights5 ι} (v : Q β X g) (hTransformed2 : Q β (fun σ => Γ (X σ)) G) (s : gᵀ * hMem8 ψ * g = hMem8 ψ)
    (o : ∀ (σ : IsIntegralAutomorph) Y, Γ (matrixRingEquiv σ Y) = matrixRingEquiv σ (Γ Y)) (y : ∀ t g', g'ᵀ * diagonal h * matrixRingEquiv (K.s t).symm (X (K.s t)) = diagonal h →
      (Γ g')ᵀ * diagonal h * matrixRingEquiv (K.s t).symm (Γ (X (K.s t))) = diagonal h) : Gᵀ * hMem8 ψ * G = hMem8 ψ := by
  rw [k.hOrderAux, transpose_mul_form_mul v v] at s
  rw [k.hOrderAux, transpose_mul_form_mul hTransformed2 hTransformed2]
  refine Finset.sum_congr rfl fun t _ => congrArg (fun Y : weights5 ι => (β.map (K.s t))ᴴ * Y * β.map (K.s t)) ?_
  have b := congrArg (fun Y => (γ.map (K.s t))ᴴ * Y * γ.map (K.s t)) s
  have d : (diagonal fun p => K.s t (δ * h p)) = K.s t δ • matrixRingEquiv (K.s t) (diagonal h) := by
    rw [galoisMatrix_diagonal, ← diagonal_smul]; exact congrArg _ (funext fun p => map_mul _ _ _)
  have := index_nonempty2 R
  have tr : ∀ (σ : IsIntegralAutomorph) (Y : weights5 ι), matrixRingEquiv σ Yᵀ = (matrixRingEquiv σ Y)ᵀ := fun _ _ => rfl
  simp only [k.f.galoisForm_restrict, d, mul_smul_comm, smul_mul_assoc] at b ⊢
  have := congrArg (matrixRingEquiv (K.s t)) (y t (matrixRingEquiv (K.s t).symm (X (postcomposeConjugation (K.s t)))) (by
    simpa only [map_mul, galoisMatrix_symm_apply, tr] using congrArg (matrixRingEquiv (K.s t).symm) (smul_right_injective _ (left_ne_zero_of_mul
      ((map_mul _ _ _).symm.trans_ne (k.cast_finrank_pos (K.s t) (Classical.arbitrary ι)))) b)))
  simp only [o, map_mul, tr, galoisMatrix_apply_symm] at this
  rw [this]
end
theorem map_polynomial_eval_galois (σ : IsIntegralAutomorph) (Ψ : Matrix ι ι (MvPolynomial (ι × ι) ℤ)) (Y : weights5 ι) :
    Ψ.map (MvPolynomial.aeval fun i => Y.map σ i.1 i.2) = (Ψ.map (MvPolynomial.aeval fun i => Y i.1 i.2)).map σ := by
  ext p q
  simpa only [Matrix.map_apply, RingHom.coe_coe] using (map_aeval_int21 (σ : ℂ →+* ℂ) (fun i => Y i.1 i.2) (Ψ p q)).symm
theorem wittVariables : HyperbolicityFromHeightBounds := fun D J E ι _ _ h ν 𝔪 ρ m β ϱ ψ a z n M H H' φ φ' J' hJInput subspace3 hJAux U U' e R' R u r => by
  obtain ⟨K, γ, α, δ, k⟩ := codeBit_closed M
  obtain ⟨e', (r' : Intertwines β _ e')⟩ := k.f.exists_rat_matrix_intertwining (blockProjection_entries_mem U')
  have q := intertwines_blockProjection r'
  obtain ⟨e1, e2, -⟩ := k.rational_projector_properties r'
  obtain ⟨u1, hSubRelation, hSubCondition, u4⟩ := u.sub
  obtain ⟨psiExt, hPsiExt⟩ := u.ext
  obtain ⟨Ψ, hΨ⟩ := k.f.exists_rat_polynomial_transfer psiExt
  extract_lets Γ at hPsiExt
  replace hΨ : ∀ g X, Q β X g → Q β (fun σ => Γ (X σ)) (Ψ.map (MvPolynomial.aeval fun i => g i.1 i.2)) := hΨ
  have o : ∀ (σ : IsIntegralAutomorph) Y, Γ (matrixRingEquiv σ Y) = matrixRingEquiv σ (Γ Y) := fun σ Y => by simp only [Γ, ← matrix_map_eq_galoisMatrix, map_polynomial_eval_galois]
  clear_value Γ
  refine ⟨e', complexMatrix_injective ((complexMatrix_mul _ _).trans (k.f.ext (q.mul (intertwines_blockProjection r)) q fun _ => ?_)), fun b y => ?_, ⟨e1, e2, mem_commutant_of_descent k R q fun t => by
    rwa [galoisMatrix_blockProjection], fun x y => R.inj x fun σ => u4 _ (R.ran _) ?_⟩, fun c => projector_conj_commutes_tagged k R q u.iso, Ψ, fun g G hG s1 s2 hSectionLeft hSectionRight hSectionRelation => ?_⟩
  · rw [blockProjectionMatrix, blockProjectionMatrix, diagonal_mul_diagonal]
    refine congrArg _ (funext fun p => ?_)
    by_cases d : p ∈ U' <;> simp [d, @u1 p]
  · obtain ⟨X, v, y⟩ := exists_descent_of_commuting k R' y
    exact k.f.ext (v.mul q) (q.mul v) fun σ => by simpa only [map_mul, galoisMatrix_apply_symm, galoisMatrix_blockProjection] using congrArg (matrixRingEquiv σ) (hSubCondition _ (y σ))
  · simpa only [map_mul, bracket2, galoisMatrix_apply_symm, galoisMatrix_blockProjection, map_zero, RingEquiv.symm_symm] using congrArg (matrixRingEquiv σ)
      (k.f.inj ((relation_comp k x).mul q) .topPath y σ.symm)
  obtain ⟨X, v⟩ := exists_descent_of_projector_commutes k q s2 hSectionLeft
  have hTransformed2 := hΨ g X v
  rw [← hG] at hTransformed2
  have y := fun t => hPsiExt.2 (matrixRingEquiv (K.s t).symm (X (K.s t))) (by
    simpa only [map_mul, map_sub, map_one, galoisMatrix_blockProjection] using congrArg (matrixRingEquiv (K.s t).symm)
      (k.f.inj (v.mul (Q.one2.sub2 q)) (Q.one2.sub2 q) s2 (K.s t))) (blockProjected_commutes_conj k R q v hSectionLeft t) (det_conj_eq_one_of_projector_det k v hSectionRight t) (k.f.spec v hSectionRelation _)
  simp only [o] at y
  have s := preserves_form_of_transported_descent k R v hTransformed2 s1 o fun t => (y t).2.2.2
  have R₁ : IsRootOfBoundedPoly D J E h ν 𝔪 (ρ ∘ₗ (hMem8 (1 : SquareMatrix D.n ℚ)).mulVecLin) := by
    rw [show hMem8 (1 : SquareMatrix D.n ℚ) = 1 from Top.U.castMatrix_one4, mulVecLin_one, LinearMap.comp_id]; exact M.hControl5.1
  refine ⟨fun d => k.f.ext hTransformed2 .one2 fun σ => by rw [k.f.inj v .one2 d σ, hPsiExt.1], k.f.ext' (hTransformed2.mul q) (v.mul q) fun t => by
    simpa only [map_mul, galoisMatrix_apply_symm, galoisMatrix_blockProjection] using congrArg (matrixRingEquiv (K.s t)) (y t).1, s, fun c b => ?_, fun x => ?_,
    left_combined_of_linear_input k R hTransformed2 s fun t => (y t).2.2.1 _ R.mem.2.2.1.lie⟩
  · obtain ⟨X', v', b⟩ := exists_descent_of_commuting k R b
    exact k.f.ext' (v'.mul hTransformed2) (hTransformed2.mul v') fun t => by
      simpa only [map_mul, galoisMatrix_apply_symm] using congrArg (matrixRingEquiv (K.s t)) ((y t).2.1 _ (b (K.s t)))
  · simpa only [show hMem8 (1 : SquareMatrix D.n ℚ) = 1 from Top.U.castMatrix_one4, one_mulVec] using left_combined_of_linear_input k R₁ hTransformed2 s (fun t => (y t).2.2.1 _
      fun Y b => M.hControl5.1.mem.2.2.1.lie _ ((R.lift Y b).elim fun x d => (congrArg (· ∈ 𝔪) d.1).mp (M.hControl5.1.ran _))) x
end PureShimura2.LieFrameReduction.S
