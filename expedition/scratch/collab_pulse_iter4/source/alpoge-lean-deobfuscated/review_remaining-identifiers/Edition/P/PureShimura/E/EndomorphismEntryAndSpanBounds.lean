/- Reading edition
Bounds entries of integer endomorphisms of Siegel points linearly in their trace height,
and bounds the level of commuting endomorphism families spanning the period matrix
polynomially.
-/

import P.PureShimura.E.EndomorphismCentralizerBounds
import P.SpecialPoints.B.BoundedWitnessBlocksForData
import P.SpecialPoints.E.ExplicitTowerBoundTransfer
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds2.WeightedTensor.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.T
open Matrix Complex Siegel2 Siegel2.ThetaAndLieBounds Siegel2.ThetaAndLieBounds.T IntermediateField
open W (IsBoundedAlgebraic HasBoundedRepresentative)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g m N : ℕ} {τ τ' : CoordinateFamily g} {V : Fin m → MatrixFamily g ℤ}
theorem endomorphism_entries_bounded (g : ℕ) {c : ℝ} (hc : 0 < c) : PureShimuraBounds2.WeightedTensor.ExponentVector ((PureShimuraBounds2.WeightedTensor.Condition g).conj2 (PureShimuraBounds2.WeightedTensor.Lower c)) (PureShimuraBounds2.WeightedTensor.affineLineGrading 3) PureShimuraBounds2.WeightedTensor.Condition fun (C : ℕ) => ∀ (τ : CoordinateFamily g) (A : MatrixFamily g ℤ) (N : ℕ), IsReduced3 c τ → intToRat A ∈ rationalCentralizer τ → symplecticTrace A ≤ N →
    ∀ i j, |(A i j : ℝ)| ≤ (C * (N + 1) : ℕ) := by
  have io := PureShimuraBounds2.WeightedTensor.FieldInequalityAt.logDetDefect (PureShimuraBounds2.WeightedTensor.ExplicitTowerTransfer.card_double_index_le (le_refl (g + g)))
  obtain ⟨c', hc', exists_lower_bound_of_four_places⟩ := PureShimuraBounds2.WeightedTensor.ExplicitTowerTransfer.exists_lower_bound_of_four_places g c hc
  obtain ⟨C, hFrame7⟩ := PureShimuraBounds2.WeightedTensor.ExplicitTowerTransfer.hFrame7 (SymplecticIndex g) c' hc'
  refine ⟨⌈C⌉₊, fun τ A N r a1 a2 i j => ?_⟩
  obtain ⟨-, hFirstEq, hSecondEq, -⟩ := (complex_structure_properties g).1 τ r.1
  replace hFirstEq : _ = _ := hFirstEq
  have hJCast : intMatrixToReal2 (J (Fin g) ℤ) = J (Fin g) ℝ := Matrix.map_J _ (Int.castRingHom ℝ)
  have hJSq := J_squared (Fin g) ℝ
  have ad : ∀ A : MatrixFamily g ℤ, intMatrixToReal2 (-(J _ ℤ * Aᵀ * J _ ℤ)) = -(J _ ℝ * (intMatrixToReal2 A)ᵀ * J _ ℝ) := fun A => by
    rw [← hJCast, show (intMatrixToReal2 A)ᵀ = intMatrixToReal2 Aᵀ from rfl, ← intMatrixToReal_mul3, ← intMatrixToReal_mul3]
    exact Matrix.map_neg _ (by simp) _
  have hClosed : ∀ A : MatrixFamily g ℤ, intToRat A ∈ rationalCentralizer τ → intToRat (-(J _ ℤ * Aᵀ * J _ ℤ)) ∈ rationalCentralizer τ := fun A (h : _ = _) => by
    have := congrArg transpose h
    rw [toR_intCast2, transpose_mul, transpose_mul] at this
    change _ = _
    rw [toR_intCast2, ad]
    have hJAnti : J (Fin g) ℝ * (hcLe2 τ)ᵀ + hcLe2 τ * J (Fin g) ℝ = 0 := by
      linear_combination (norm := noncomm_ring) J (Fin g) ℝ * (hcLe2 τ)ᵀ * hJSq + hJSq * hcLe2 τ * J (Fin g) ℝ -
        J (Fin g) ℝ * hFirstEq * J (Fin g) ℝ
    linear_combination (norm := noncomm_ring) J (Fin g) ℝ * (intMatrixToReal2 A)ᵀ * hFirstEq - hJAnti * (intMatrixToReal2 A)ᵀ * J (Fin g) ℝ -
      J (Fin g) ℝ * this * J (Fin g) ℝ
  have hConj : ∀ A : MatrixFamily g ℤ, intToRat A ∈ rationalCentralizer τ → (extendModuli τ)⁻¹ * (intMatrixToReal2 A)ᵀ * extendModuli τ = intMatrixToReal2 (-(J _ ℤ * Aᵀ * J _ ℤ)) := fun A h => by
    have : _ = _ := hClosed A h
    rw [toR_intCast2] at this
    rw [mul_assoc, ← nonsing_inv_mul_cancel_left _ (intMatrixToReal2 (-_)) hSecondEq.det_pos.ne'.isUnit, extendModuli, neg_mul, mul_assoc (J _ _), this, ad]
    congr 1
    linear_combination (norm := noncomm_ring) -hJSq * (intMatrixToReal2 A)ᵀ * J (Fin g) ℝ * hcLe2 τ
  refine (hFrame7 _ _ (N + 1) {A | intToRat A ∈ rationalCentralizer τ ∧ symplecticTrace A ≤ N} (exists_lower_bound_of_four_places τ r).1 (by positivity) (fun A hA => ?_) A ⟨a1, a2⟩
    (Submodule.subset_span ⟨_, ⟨hClosed A a1, le_of_eq_of_le ?_ a2⟩, (hConj A a1).symm⟩) i j).trans ?_
  · rw [trace_mul_comm, ← mul_assoc, ← mul_assoc, hConj A hA.1, ← intMatrixToReal_mul3, ← toR_intCast2, T.trace_to_real2, intToRat_trace, neg_mul, trace_neg]
    exact_mod_cast Int.le_add_one hA.2
  · rw [symplecticTrace, symplecticTrace, trace_mul_comm]
    simp only [transpose_neg, transpose_mul, J_transpose, transpose_transpose, mul_neg, neg_mul, neg_neg, mul_assoc, J_squared,
      ← mul_assoc (J (Fin g) ℤ) (J _ _), one_mul, mul_one]
  · push_cast
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity)
theorem commuting_endo_span_height_bound (base : PureShimuraBounds2.WeightedTensor.ThetaBaseExistence) (g : ℕ) {c : ℝ} (hc : 0 < c) : PureShimuraBounds2.WeightedTensor.ExponentVector ((PureShimuraBounds2.WeightedTensor.Condition g).conj2 (PureShimuraBounds2.WeightedTensor.Lower c)) (PureShimuraBounds2.WeightedTensor.affineLineGrading 4) PureShimuraBounds2.WeightedTensor.Condition fun (κ : ℕ) => ∀ (τ : CoordinateFamily g) m (V : Fin m → MatrixFamily g ℤ) (N : ℕ), IsReduced3 c τ →
    (∀ k, intToRat (V k) ∈ rationalCentralizer τ ∧ symplecticTrace (V k) ≤ N) → (∀ k l, V k * V l = V l * V k) →
    hcLe2 τ ∈ Submodule.span ℝ (Set.range fun k => intMatrixToReal2 (V k)) → ∃ N', KernelTestBounds τ N' ∧ (N' : ℝ) ≤ (N + 2) ^ κ := by
  obtain ⟨C, en⟩ := endomorphism_entries_bounded g hc
  have io := PureShimuraBounds2.WeightedTensor.FieldInequalityAt.logDetDefect (PureShimuraBounds2.WeightedTensor.ExplicitTowerTransfer.card_double_index_le (le_refl (g + g)))
  obtain ⟨b, Z⟩ := PureShimuraBounds2.WeightedTensor.ExplicitTowerTransfer.dvd_of_hat_eq_zero (SymplecticIndex g)
  obtain ⟨κ, H⟩ := PureShimuraBounds2.WeightedTensor.ExplicitTowerTransfer.hGLe4 (hGLe4 projection_structure_bounds (projection_bound_from_matrix_estimates complex_structure_properties estimates3 projection_structure_bounds inverse_weighted_coercivity dominance_closure_properties reduced_metric_and_complex_structure_bounds integer_entries_bounded_by_trace) ThetaMatrixArithmetic.Z.hOneLeZ2) g c hc
  refine ⟨((C + 1 + b + 2) * b + 2) * κ, fun τ m V N r h1 h2 h3 => ?_⟩
  obtain ⟨𝔞, a1, a2, a3⟩ := abel h2 h3
  obtain ⟨𝔰, s1, s2⟩ := (local_uniformization g).2.1
  have ad : IsAdmissibleExtension (𝔞 ⊓ 𝔰) τ := ⟨r.1, fun A hA => (s1 A).1 hA.2, (realSpan_inf local_uniformization _ _).ge ⟨a2, (s2 _).2 ((complex_structure_properties g).1 τ r.1).2.1⟩⟩
  have hNNonneg : (0 : ℝ) ≤ N := N.cast_nonneg
  have hTwoLe : (2 : ℝ) ≤ N + 2 := by linarith
  have x1 := one_le_two.trans hTwoLe
  have t2 : ThetaMatrixArithmetic.Small2 (intStep 𝔰) ((N + 2) ^ b) := by
    convert (Z N hNNonneg).2.1 _ (theta_standard_rational complex_structure_properties base (dist2 complex_structure_properties) g).1 using 1
    refine Set.ext fun A => (s1 A).trans ?_
    change _ ↔ Aᵀ * intToRat _ + intToRat _ * A = 0
    rw [← zero_sub, intToRat_sub, T.intToRat_J, show intToRat (0 : MatrixFamily g ℤ) = 0 from Matrix.map_zero _ Int.cast_zero,
      zero_sub, mul_neg, neg_mul, ← neg_add, neg_eq_zero, IsInfinitesimallySymplectic]
  obtain ⟨N', hScaled, hTag⟩ := (H _ τ ((block_lie_products_holds g τ).2.1 _ ad).1).2 _ (by positivity) ((Z ((N + 2) ^ (C + 1 + b)) (by positivity)).2.2
    𝔞.toSubmodule 𝔰.toSubmodule (fun A hA => Submodule.span_mono (by
      rintro _ ⟨k, rfl⟩
      refine ⟨a1.ge (Submodule.subset_span ⟨k, rfl⟩), V k, rfl, fun i j => (en τ _ N r (h1 k).1 (h1 k).2 i j).trans
        (le_trans ?_ ((doubleCoverPoly C 1 hTwoLe).trans (pow_le_pow_right₀ x1 (Nat.le_add_right _ _))))⟩
      push_cast
      exact mul_le_mul_of_nonneg_left (by linarith) C.cast_nonneg) (a1.le hA))
    ((Z _ (by positivity)).1 _ _ (pow_le_pow_right₀ x1 (Nat.le_add_left _ _)) t2)).2.1
  exact ⟨N', ⟨_, ⟨ad, fun A hA B hB => (a3 A hA.1 B hB.1).symm ▸ zero_mem _⟩, hScaled⟩,
    hTag.trans (T.up hTwoLe (by positivity) (T.up hTwoLe (by positivity) le_rfl b) κ)⟩
end PureShimura2.SubdataAndModularForms.T
