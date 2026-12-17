/- Reading edition
Studies Kronecker-type actions of integer matrices, adjointness under trace pairings, and
entry bounds for integer matrices satisfying twisted commutation with Hodge metric
products, assembled into a conjugated entry bound.
-/

import P.Siegel.C.CommutantTransportAndCongruences

set_option autoImplicit false
noncomputable section
namespace Siegel2.ThetaAndLieBounds.T
open Matrix Complex Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

open Kronecker

section
variable {R : Type} [CommRing R]

theorem tensorAction_mul2 (a b : TensorMatrix g R) (Y : MatrixFamily g R) : map_mem2 (a * b) Y = map_mem2 a (map_mem2 b Y) := by
  ext i j
  simp only [map_mem2, of_apply, mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem kronecker_action_eq_mul_transpose (P Q Y : MatrixFamily g R) : map_mem2 (P ⊗ₖ Q) Y = P * Y * Qᵀ := by
  ext i j
  simp only [map_mem2, of_apply, mul_apply, kroneckerMap_apply, transpose_apply, Finset.sum_mul,
    Fintype.sum_prod_type, mul_right_comm _ (Q _ _)]
  exact Finset.sum_comm

theorem tensor_action_single_apply (v : TensorMatrix g R) (p q : SymplecticIndex g × SymplecticIndex g) : map_mem2 v (single q.1 q.2 1) p.1 p.2 = v p q := by
  simp only [map_mem2, of_apply]
  rw [Finset.sum_eq_single q (fun r _ h => by
    rw [single_apply_of_ne _ _ _ _ _ fun e => h (Prod.ext e.1.symm e.2.symm), mul_zero]) (by simp),
    single_apply_same, mul_one]

theorem eq_transpose_of_trace_adjoint {a b : TensorMatrix g R} (h : ∀ Y Z : MatrixFamily g R, (Yᵀ * map_mem2 a Z).trace = (Zᵀ * map_mem2 b Y).trace) :
    a = bᵀ := Matrix.ext fun p q => by
  have := h (single p.1 p.2 1) (single q.1 q.2 1)
  rwa [transpose_single, transpose_single, trace_single_mul, trace_single_mul, one_smul, one_smul,
    tensor_action_single_apply, tensor_action_single_apply] at this

end

section
variable {κ : Type} [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
theorem intMatrixToReal_mul3 (A B : Matrix κ κ ℤ) : intMatrixToReal2 (A * B) = intMatrixToReal2 A * intMatrixToReal2 B :=
  Matrix.map_mul (f := Int.castRingHom ℝ)

theorem gradedProjector {P : Matrix κ κ ℝ} (h : P * P = P) : P.trace ≤ Fintype.card κ := by
  rw [← trace_toLin'_eq, ((LinearMap.isProj_range_iff_isIdempotentElem _).2
    (show toLin' P ∘ₗ toLin' P = toLin' P by rw [← toLin'_mul, h])).trace]
  exact_mod_cast (Submodule.finrank_le _).trans (Module.finrank_fintype_fun_eq_card ℝ).le

theorem entry_bound_of_twisted_commutation (s1 : WeightedSlTwoNormEstimate) (hFrame7 : TraceBoundedConjugatesInSet) {c : ℝ} (hc : 0 < c) : ∃ C : ℝ, ∀ (Q : Matrix κ κ ℝ) χ
    (A : Matrix κ κ ℤ) (ε ν : ℝ), LaurentPoly c Q χ → 0 < ν → (intMatrixToReal2 A)ᵀ * Q = ε • (Q * intMatrixToReal2 A) →
    ε * (intMatrixToReal2 A * intMatrixToReal2 A).trace ≤ ν → ∀ i j, |(A i j : ℝ)| ≤ C * ν := by
  obtain ⟨C, H⟩ := hFrame7 κ c hc
  obtain ⟨_, -, H'⟩ := s1 κ c hc
  refine ⟨C, fun Q χ A ε ν w hν h1 h2 => ?_⟩
  have u := (isUnit_iff_isUnit_det _).1 (H' Q χ w).1.isUnit
  refine H Q χ ν {A} w hν (fun B hB => ?_) A rfl ?_
  · rwa [hB, h1, trace_mul_comm, smul_mul_assoc, mul_smul_comm, mul_assoc,
      nonsing_inv_mul_cancel_left _ _ u, trace_smul]
  · rw [mul_assoc, h1, mul_smul_comm, nonsing_inv_mul_cancel_left _ _ u]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨A, rfl, rfl⟩)

theorem pair2 (s1 : WeightedSlTwoNormEstimate) (mulVec_eq_zero_of_det_ne_zero : ReducedBoundProperties) (hFrame7 : TraceBoundedConjugatesInSet) {c : ℝ} (hc : 0 < c) : ∃ C : ℝ, ∀ (Q Q' : Matrix κ κ ℝ) χ χ'
    (B B' : Matrix κ κ ℤ) (ν : ℝ), LaurentPoly c Q χ → LaurentPoly c Q' χ' → 0 < ν → Q * intMatrixToReal2 B' = (Q' * intMatrixToReal2 B)ᵀ →
    2 * (intMatrixToReal2 B' * intMatrixToReal2 B).trace ≤ ν → ∀ i j, |(B i j : ℝ)| ≤ C * ν := by
  obtain ⟨C, H⟩ := entry_bound_of_twisted_commutation (κ := κ ⊕ κ) s1 hFrame7 hc
  refine ⟨C, fun Q Q' χ χ' B B' ν w w' hν h1 h2 i j => ?_⟩
  have e : intMatrixToReal2 (fromBlocks 0 B' B 0) = fromBlocks 0 (intMatrixToReal2 B') (intMatrixToReal2 B) 0 := by
    simp [intMatrixToReal2, fromBlocks_map]
  have h3 := congrArg transpose h1
  rw [transpose_transpose, transpose_mul, w.1.eq] at h3
  rw [transpose_mul, w'.1.eq] at h1
  refine H _ _ (fromBlocks 0 B' B 0) 1 ν ((mulVec_eq_zero_of_det_ne_zero κ κ c Q χ hc w).2 Q' χ' w').2 hν
    (by simp [e, fromBlocks_transpose, fromBlocks_multiply, h1, h3]) ?_ (.inr i) (.inl j)
  rw [e, fromBlocks_multiply, show ∀ a b c d : Matrix κ κ ℝ, (fromBlocks a b c d).trace =
    a.trace + d.trace from fun _ _ _ _ => Fintype.sum_sum_type _]
  simpa [trace_mul_comm (intMatrixToReal2 B), two_mul] using h2

end

theorem wt (s1 : WeightedSlTwoNormEstimate) (mulVec_eq_zero_of_det_ne_zero : ReducedBoundProperties) (exists_lower_bound_of_four_places : placesFour) {c : ℝ} (hc : 0 < c) : ∃ c' : ℝ, 0 < c' ∧ ∀ τ : CoordinateFamily g,
    IsReduced3 c τ → ∃ χ, LaurentPoly c' (extendModuli τ ⊗ₖ (extendModuli τ)⁻¹) χ := by
  obtain ⟨a, ha, H⟩ := exists_lower_bound_of_four_places g c hc
  obtain ⟨b, hb, H'⟩ := s1 (SymplecticIndex g) a ha
  have := lt_min ha hb
  exact ⟨_, pow_pos this 2, fun τ h => ⟨_, ((mulVec_eq_zero_of_det_ne_zero _ _ _ _ _ this ((mulVec_eq_zero_of_det_ne_zero _ Unit _ _ _ ha (H τ h).1).1 _ this
    (min_le_left _ _))).2 _ _ ((mulVec_eq_zero_of_det_ne_zero _ Unit _ _ _ hb (H' _ _ (H τ h).1).2).1 _ this (min_le_right _ _))).1⟩⟩

theorem intMatrixToReal_inv_mul (γ : SubFamily g) : intMatrixToReal2 γ⁻¹.1 * intMatrixToReal2 γ.1 = 1 := by
  rw [← intMatrixToReal_mul3, inv_mul2]
  exact Matrix.map_one _ (by simp) (by simp)

theorem periodComplexStructure_action (h2 : GramDeterminantBounds) (γ : SubFamily g) {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) :
    hcLe2 (act2 γ.1 τ) = intMatrixToReal2 γ.1 * hcLe2 τ * intMatrixToReal2 γ⁻¹.1 := by
  rw [(h2 g).1, (((h2 g).2.2.2 _ ((h2 g).2.1 γ).1).2 τ h).2.1, toR_intCast2, inv_eq_left_inv (intMatrixToReal_inv_mul γ)]

theorem isInfinitesimallySymplectic_conj (γ : SubFamily g) {W : MatrixFamily g ℝ} (h : IsInfinitesimallySymplectic W) : IsInfinitesimallySymplectic (intMatrixToReal2 γ.1 * W * intMatrixToReal2 γ⁻¹.1) := by
  have k : ∀ γ : SubFamily g, (intMatrixToReal2 γ.1)ᵀ * J (Fin g) ℝ = J (Fin g) ℝ * intMatrixToReal2 γ⁻¹.1 := fun γ => by
    have : γ.1ᵀ * J (Fin g) ℤ = J (Fin g) ℤ * γ⁻¹.1 := by
      rw [SymplecticGroup.coe_inv]
      simp [← mul_assoc, J_squared]
    have := congrArg intMatrixToReal2 this
    rwa [intMatrixToReal_mul3, intMatrixToReal_mul3, ← toR_intCast2 (J _ _), intToRat_J, toR_J] at this
  have k1_2 := k γ⁻¹
  rw [inv_inv] at k1_2
  rw [IsInfinitesimallySymplectic] at h ⊢
  rw [transpose_mul, transpose_mul]
  linear_combination (norm := noncomm_ring) (intMatrixToReal2 γ⁻¹.1)ᵀ * (h * intMatrixToReal2 γ⁻¹.1 + Wᵀ * k γ) -
    k1_2 * (W * intMatrixToReal2 γ⁻¹.1)

theorem adjoin_eq_ev (h1 : coefficientNorm2) {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) {W : MatrixFamily g ℝ} (hW : IsInfinitesimallySymplectic W) (Y : MatrixFamily g ℝ) :
    (Yᵀ * (extendModuli τ * W * (extendModuli τ)⁻¹ᵀ)).trace = (hcLe2 τ * W * hcLe2 τ * Y).trace := by
  obtain ⟨hTauLeft, hTauRight, -⟩ := (h1 g).1 τ h
  have w := J_squared (Fin g) ℝ
  have w' : ∀ x : MatrixFamily g ℝ, x * J (Fin g) ℝ * J (Fin g) ℝ = -x := fun x => by
    rw [mul_assoc, w, mul_neg_one]
  have k : ∀ A : MatrixFamily g ℝ, IsInfinitesimallySymplectic A → Aᵀ = J (Fin g) ℝ * A * J (Fin g) ℝ := fun A (h : _ = _) => by
    linear_combination (norm := noncomm_ring) Aᵀ * w - h * J (Fin g) ℝ
  rw [← trace_transpose (_ * Y), transpose_mul, inv_eq_right_inv (B := -(hcLe2 τ * J (Fin g) ℝ)) (by
    rw [extendModuli]
    linear_combination (norm := noncomm_ring) J (Fin g) ℝ * hTauLeft * J (Fin g) ℝ - w), extendModuli]
  simp only [transpose_mul, transpose_neg, J_transpose, k _ hTauRight, k _ hW, ← mul_assoc, mul_neg, neg_mul,
    neg_neg, w, w', one_mul]

theorem conj_entry_bound_assembly (h1 : coefficientNorm2) (h2 : GramDeterminantBounds) (hEstimates7 : hCoordBounds) (h5 : SpecialLieStructure) (s1 : WeightedSlTwoNormEstimate) (mulVec_eq_zero_of_det_ne_zero : ReducedBoundProperties) (exists_lower_bound_of_four_places : placesFour) (hFrame7 : TraceBoundedConjugatesInSet)
    (hWeightAux7 : CentralizerTransposeConstancy) : CentralizerConjugationBound := fun g c hc => by
  obtain ⟨c', hc', w⟩ := wt (g := g) s1 mulVec_eq_zero_of_det_ne_zero exists_lower_bound_of_four_places hc
  obtain ⟨C, H⟩ := pair2 (κ := SymplecticIndex g × SymplecticIndex g) s1 mulVec_eq_zero_of_det_ne_zero hFrame7 hc'
  refine ⟨C * (2 * (Fintype.card (SymplecticIndex g × SymplecticIndex g) + 1)),
    fun 𝔫 𝔷 τ τ' γ D v r hn hz hc hw r' p a b i j => ?_⟩
  obtain ⟨χ, hChiSpec⟩ := w τ r
  obtain ⟨χ', hOtherChiSpec⟩ := w _ r'
  obtain ⟨q0, -, -, -, -, q⟩ := h5 g 𝔷 τ hz
  obtain ⟨hMapMem, hMapEqSmul, hMapAux, -⟩ : (∀ Y, map_mem2 (intMatrixToReal2 v) Y ∈ project2 𝔷) ∧ (∀ Y ∈ project2 𝔷, map_mem2 (intMatrixToReal2 v) Y = (D : ℝ) • Y) ∧
    (∀ Y Z, (map_mem2 (intMatrixToReal2 v) Y * Z).trace = (Y * map_mem2 (intMatrixToReal2 v) Z).trace) ∧ _ := q D v p
  have hDPos : (0 : ℝ) < D := Nat.cast_pos.2 p.1
  have hCastKroneckerTranspose : ∀ P Q : MatrixFamily g ℤ, intMatrixToReal2 (P ⊗ₖ Qᵀ) = intMatrixToReal2 P ⊗ₖ (intMatrixToReal2 Q)ᵀ := fun P Q =>
    Matrix.ext fun _ _ => Int.cast_mul _ _
  have hGammaSpec := intMatrixToReal_inv_mul γ
  have := H _ _ χ χ' (γ.1 ⊗ₖ γ⁻¹.1ᵀ * v) (v * γ⁻¹.1 ⊗ₖ γ.1ᵀ)
    (2 * (Fintype.card (SymplecticIndex g × SymplecticIndex g) + 1) * D ^ 2) hChiSpec hOtherChiSpec (by positivity) (eq_transpose_of_trace_adjoint fun Y Z => ?_) ?_
    (i, j) (a, b)
  · rwa [← tensor_action_single_apply (γ.1 ⊗ₖ γ⁻¹.1ᵀ * v), tensorAction_mul2, kronecker_action_eq_mul_transpose, transpose_transpose, ← mul_assoc C] at this
  · simp only [intMatrixToReal_mul3, hCastKroneckerTranspose, tensorAction_mul2, kronecker_action_eq_mul_transpose, transpose_transpose]
    rw [adjoin_eq_ev h1 r.1 (symplectic_of_mem_realSpan hz.2.1 (hMapMem _)), adjoin_eq_ev h1 r'.1 (isInfinitesimallySymplectic_conj γ (symplectic_of_mem_realSpan hz.2.1 (hMapMem _))), periodComplexStructure_action h2 γ hw.1]
    have k : ∀ W ∈ project2 𝔷, (hcLe2 τ' - hcLe2 τ) * W = W * (hcLe2 τ' - hcLe2 τ) := fun W hW => commute_of_mem_realSpan (fun B hB =>
      (commute_of_mem_realSpan (fun A hA => by rw [← toR_mul7, ← toR_mul7, hc A hA B hB]) hw.2).symm) hW
    have k1_2 : ∀ W ∈ project2 𝔷, hcLe2 τ' * W * hcLe2 τ' = hcLe2 τ * W * hcLe2 τ := fun W hW => by
      have j := ((h1 g).1 τ r.1).1
      have j' := ((h1 g).1 τ' hw.1).1
      refine smul_right_injective _ (two_ne_zero (α := ℝ)) ?_
      simp only [two_smul]
      linear_combination (norm := noncomm_ring) (j' - j) * W + W * (j' - j) - hcLe2 τ' * k W hW +
        k W hW * hcLe2 τ' - k _ (commutator_mem5 hz hW)
    have hScaledTraceEq : ∀ Y Z, D * (hcLe2 τ * map_mem2 (intMatrixToReal2 v) Y * hcLe2 τ * Z).trace =
        (hcLe2 τ * map_mem2 (intMatrixToReal2 v) Y * (hcLe2 τ * map_mem2 (intMatrixToReal2 v) Z)).trace := fun Y Z => by
      rw [← mul_assoc, ← hMapAux, hMapEqSmul _ (q0 _ (hMapMem Y)), smul_mul_assoc, trace_smul, smul_eq_mul]
    refine mul_left_cancel₀ hDPos.ne' ?_
    rw [hScaledTraceEq, trace_mul_comm, ← hScaledTraceEq, ← k1_2 _ (hMapMem Y), ← mul_assoc _ _ (intMatrixToReal2 γ.1), trace_mul_comm]
    simp only [← mul_assoc, show ∀ x, x * intMatrixToReal2 γ⁻¹.1 * intMatrixToReal2 γ.1 = x from fun x => by
      rw [mul_assoc, hGammaSpec, mul_one]]
  · have e : intMatrixToReal2 v * intMatrixToReal2 v = (D : ℝ) • intMatrixToReal2 v := Matrix.ext fun p q => by
      rw [← tensor_action_single_apply (intMatrixToReal2 v * intMatrixToReal2 v), tensorAction_mul2, hMapEqSmul _ (hMapMem _), Matrix.smul_apply, tensor_action_single_apply, Matrix.smul_apply]
    have := gradedProjector (P := (D : ℝ)⁻¹ • intMatrixToReal2 v) (by
      rw [smul_mul_assoc, mul_smul_comm, e, inv_smul_smul₀ hDPos.ne'])
    rw [trace_smul, smul_eq_mul, inv_mul_le_iff₀ hDPos] at this
    rw [intMatrixToReal_mul3, intMatrixToReal_mul3, hCastKroneckerTranspose, hCastKroneckerTranspose, mul_assoc (intMatrixToReal2 v), ← mul_assoc _ _ (intMatrixToReal2 v), ← mul_kronecker_mul,
      ← transpose_mul, hGammaSpec, transpose_one, one_kronecker_one, one_mul, e, trace_smul, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left this hDPos.le]

end Siegel2.ThetaAndLieBounds.T
