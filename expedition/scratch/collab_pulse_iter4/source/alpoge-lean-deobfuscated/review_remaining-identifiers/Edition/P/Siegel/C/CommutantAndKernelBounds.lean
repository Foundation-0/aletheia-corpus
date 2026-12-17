/- Reading edition
Combines adelic norm estimates and Lie algebra hypotheses to bound integer matrix entries,
centralizer sizes, orbit representatives, kernel test transfers, and field degrees with
explicit tower exponents.
-/

import P.Siegel.E.EffectiveTransferStatements
import P.AdditionalResults.E.EffectiveMatrixAndLieAlgebraBounds
import P.Siegel.E.ExplicitReducedHodgeMetricBounds
import P.Siegel.E.ExplicitTraceBoundIntegerMatrices
import P.Siegel.S.SubfoliationAssembly

set_option autoImplicit false
noncomputable section
namespace Siegel2.ThetaAndLieBounds.T
open Matrix Complex Filter Topology Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

section
variable {κ : Type} [Fintype κ] [DecidableEq κ]


theorem integer_entry_bound_of_trace {c : ℝ} (hc : 0 < c) {R₀ : ℕ} (hR : GrowthBounds.ScaleAtLeast65536 R₀) (hκ : Fintype.card κ ≤ R₀) (hcR : c⁻¹ ≤ R₀) :
    ∃ C : ℝ, C ≤ GrowthBounds.E 5 R₀ ∧ ∀ (Q : Matrix κ κ ℝ) χ
    (A : Matrix κ κ ℤ) (ε ν : ℝ), LaurentPoly c Q χ → 0 < ν → (intMatrixToReal2 A)ᵀ * Q = ε • (Q * intMatrixToReal2 A) →
    ε * (intMatrixToReal2 A * intMatrixToReal2 A).trace ≤ ν → ∀ i j, |(A i j : ℝ)| ≤ C * ν := by
  obtain ⟨C, b1, H⟩ := explicit_integer_entry_trace_bound κ c hc R₀ hR hκ hcR
  obtain ⟨_, -, -, H'⟩ := explicit_inverse_weighted_estimate κ c hc R₀ hR hκ hcR
  refine ⟨C, b1, fun Q χ A ε ν w hν h1 h2 => ?_⟩
  have u := (isUnit_iff_isUnit_det _).1 (H' Q χ w).1.isUnit
  refine H Q χ ν {A} w hν (fun B hB => ?_) A rfl ?_
  · rwa [hB, h1, trace_mul_comm, smul_mul_assoc, mul_smul_comm, mul_assoc,
      nonsing_inv_mul_cancel_left _ _ u, trace_smul]
  · rw [mul_assoc, h1, mul_smul_comm, nonsing_inv_mul_cancel_left _ _ u]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨A, rfl, rfl⟩)

theorem paired_lie_bounds_of_inputs (mulVec_eq_zero_of_det_ne_zero : ReducedBoundProperties) {c : ℝ} (hc : 0 < c) {R₀ : ℕ} (hR : GrowthBounds.ScaleAtLeast65536 R₀) (hκ : Fintype.card (κ ⊕ κ) ≤ R₀) (hcR : c⁻¹ ≤ R₀) :
    ∃ C : ℝ, C ≤ GrowthBounds.E 5 R₀ ∧ ∀ (Q Q' : Matrix κ κ ℝ) χ χ'
    (B B' : Matrix κ κ ℤ) (ν : ℝ), LaurentPoly c Q χ → LaurentPoly c Q' χ' → 0 < ν → Q * intMatrixToReal2 B' = (Q' * intMatrixToReal2 B)ᵀ →
    2 * (intMatrixToReal2 B' * intMatrixToReal2 B).trace ≤ ν → ∀ i j, |(B i j : ℝ)| ≤ C * ν := by
  obtain ⟨C, b1, H⟩ := integer_entry_bound_of_trace (κ := κ ⊕ κ) hc hR hκ hcR
  refine ⟨C, b1, fun Q Q' χ χ' B B' ν w w' hν h1 h2 i j => ?_⟩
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

theorem exists_adelic_norm_kronecker (mulVec_eq_zero_of_det_ne_zero : ReducedBoundProperties) {c : ℝ} (hc : 0 < c) {R₀ : ℕ} (hR : GrowthBounds.ScaleAtLeast65536 R₀) (hκ : g ≤ R₀) (hcR : c⁻¹ ≤ R₀) :
    ∃ c' : ℝ, c'⁻¹ ≤ GrowthBounds.E 4 R₀ ∧ 0 < c' ∧ ∀ τ : CoordinateFamily g,
    IsReduced3 c τ → ∃ χ, LaurentPoly c' (extendModuli τ ⊗ₖ (extendModuli τ)⁻¹) χ := by
  obtain ⟨a, b1, ha, H⟩ := explicit_reduced_metric_bounds g c hc R₀ hR hκ hcR
  obtain ⟨b, b2, hb, H'⟩ := explicit_inverse_weighted_estimate (SymplecticIndex g) a ha _ (hR.E 2) (GrowthBounds.up (GrowthBounds.hMeetEstimate hR hκ)) b1
  rw [GrowthBounds.E_comp] at b2
  have := lt_min ha hb
  exact ⟨_, GrowthBounds.real_le_E_succ_of_abs_le (k := 3) hR (by have := GrowthBounds.inv_min_le (GrowthBounds.real_le_E_of_le_E (k := 3) b1) (GrowthBounds.real_le_E_of_le_E b2); repeat' first | exact GrowthBounds.Le.pairSub (by with_reducible assumption) | exact GrowthBounds.AbsLe.mkLabeled (by with_reducible assumption) (by positivity) | exact GrowthBounds.AbsLe.sqrt_of_le_base (by with_reducible assumption) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.AbsLe.splitting_map | apply GrowthBounds.AbsLe.add | apply GrowthBounds.AbsLe.mul | apply GrowthBounds.AbsLe.pow | apply GrowthBounds.AbsLe.isBetweenAt_of_affine | apply GrowthBounds.AbsLe.sub2 | apply GrowthBounds.AbsLe.abs2 | apply GrowthBounds.AbsLe.valuation_derivation_le_of_over | apply GrowthBounds.AbsLe.inv_mul2 | apply GrowthBounds.AbsLe.inv_pow2 | apply GrowthBounds.AbsLe.inv_div2) | exact GrowthBounds.Le.discriminant_estimates_le_bound | exact GrowthBounds.AbsLe.discriminant_estimates_le_bound),
    pow_pos this 2, fun τ h => ⟨_, ((mulVec_eq_zero_of_det_ne_zero _ _ _ _ _ this ((mulVec_eq_zero_of_det_ne_zero _ Unit _ _ _ ha (H τ h).1).1 _ this
    (min_le_left _ _))).2 _ _ ((mulVec_eq_zero_of_det_ne_zero _ Unit _ _ _ hb (H' _ _ (H τ h).1).2).1 _ this (min_le_right _ _))).1⟩⟩

theorem commutant_conj_entry_bound_proof (h1 : coefficientNorm2) (h2 : GramDeterminantBounds) (h5 : SpecialLieStructure) (mulVec_eq_zero_of_det_ne_zero : ReducedBoundProperties) : CommutantConjEntryBound := fun g c hc R₀ hR hκ hcR => by
  obtain ⟨c', b1, hc', w⟩ := exists_adelic_norm_kronecker (g := g) mulVec_eq_zero_of_det_ne_zero hc hR hκ hcR
  obtain ⟨C, b2, H⟩ := paired_lie_bounds_of_inputs (κ := SymplecticIndex g × SymplecticIndex g) mulVec_eq_zero_of_det_ne_zero hc' (hR.E 4) (GrowthBounds.up (GrowthBounds.card_sum_index_products_le_E_one hR hκ)) b1
  rw [GrowthBounds.E_comp] at b2
  refine ⟨C * (2 * (Fintype.card (SymplecticIndex g × SymplecticIndex g) + 1)), GrowthBounds.mul_le_E_succ (k := 11) hR (GrowthBounds.real_le_E_of_le_E b2) (by positivity) (by have := GrowthBounds.up (k := 11) (GrowthBounds.hEvalBound3 hR hκ); repeat' first | exact GrowthBounds.Le.pairSub (by with_reducible assumption) | exact GrowthBounds.AbsLe.mkLabeled (by with_reducible assumption) (by positivity) | exact GrowthBounds.AbsLe.sqrt_of_le_base (by with_reducible assumption) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.AbsLe.splitting_map | apply GrowthBounds.AbsLe.add | apply GrowthBounds.AbsLe.mul | apply GrowthBounds.AbsLe.pow | apply GrowthBounds.AbsLe.isBetweenAt_of_affine | apply GrowthBounds.AbsLe.sub2 | apply GrowthBounds.AbsLe.abs2 | apply GrowthBounds.AbsLe.valuation_derivation_le_of_over | apply GrowthBounds.AbsLe.inv_mul2 | apply GrowthBounds.AbsLe.inv_pow2 | apply GrowthBounds.AbsLe.inv_div2) | exact GrowthBounds.Le.discriminant_estimates_le_bound | exact GrowthBounds.AbsLe.discriminant_estimates_le_bound),
    fun 𝔫 𝔷 τ τ' γ D v r hn hz hc hw r' p a b i j => ?_⟩
  clear b1 b2 hcR hκ hR
  obtain ⟨χ, hChiSpec⟩ := w τ r
  obtain ⟨χ', hOtherChiSpec⟩ := w _ r'
  obtain ⟨q0, -, -, -, -, q⟩ := h5 g 𝔷 τ hz
  obtain ⟨cartanForm_map_one, complement_mul_add, theta_structure_properties, -⟩ : (∀ Y, map_mem2 (intMatrixToReal2 v) Y ∈ project2 𝔷) ∧ (∀ Y ∈ project2 𝔷, map_mem2 (intMatrixToReal2 v) Y = (D : ℝ) • Y) ∧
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
    rw [adjoin_eq_ev h1 r.1 (symplectic_of_mem_realSpan hz.2.1 (cartanForm_map_one _)), adjoin_eq_ev h1 r'.1 (isInfinitesimallySymplectic_conj γ (symplectic_of_mem_realSpan hz.2.1 (cartanForm_map_one _))), periodComplexStructure_action h2 γ hw.1]
    have k : ∀ W ∈ project2 𝔷, (hcLe2 τ' - hcLe2 τ) * W = W * (hcLe2 τ' - hcLe2 τ) := fun W hW => commute_of_mem_realSpan (fun B hB =>
      (commute_of_mem_realSpan (fun A hA => by rw [← toR_mul7, ← toR_mul7, hc A hA B hB]) hw.2).symm) hW
    have hConjEq : ∀ W ∈ project2 𝔷, hcLe2 τ' * W * hcLe2 τ' = hcLe2 τ * W * hcLe2 τ := fun W hW => by
      have j := ((h1 g).1 τ r.1).1
      have j' := ((h1 g).1 τ' hw.1).1
      refine smul_right_injective _ (two_ne_zero (α := ℝ)) ?_
      simp only [two_smul]
      linear_combination (norm := noncomm_ring) (j' - j) * W + W * (j' - j) - hcLe2 τ' * k W hW +
        k W hW * hcLe2 τ' - k _ (commutator_mem5 hz hW)
    have hScaledTraceEq : ∀ Y Z, D * (hcLe2 τ * map_mem2 (intMatrixToReal2 v) Y * hcLe2 τ * Z).trace =
        (hcLe2 τ * map_mem2 (intMatrixToReal2 v) Y * (hcLe2 τ * map_mem2 (intMatrixToReal2 v) Z)).trace := fun Y Z => by
      rw [← mul_assoc, ← theta_structure_properties, complement_mul_add _ (q0 _ (cartanForm_map_one Y)), smul_mul_assoc, trace_smul, smul_eq_mul]
    refine mul_left_cancel₀ hDPos.ne' ?_
    rw [hScaledTraceEq, trace_mul_comm, ← hScaledTraceEq, ← hConjEq _ (cartanForm_map_one Y), ← mul_assoc _ _ (intMatrixToReal2 γ.1), trace_mul_comm]
    simp only [← mul_assoc, show ∀ x, x * intMatrixToReal2 γ⁻¹.1 * intMatrixToReal2 γ.1 = x from fun x => by
      rw [mul_assoc, hGammaSpec, mul_one]]
  · have e : intMatrixToReal2 v * intMatrixToReal2 v = (D : ℝ) • intMatrixToReal2 v := Matrix.ext fun p q => by
      rw [← tensor_action_single_apply (intMatrixToReal2 v * intMatrixToReal2 v), tensorAction_mul2, complement_mul_add _ (cartanForm_map_one _), Matrix.smul_apply, tensor_action_single_apply, Matrix.smul_apply]
    have := gradedProjector (P := (D : ℝ)⁻¹ • intMatrixToReal2 v) (by
      rw [smul_mul_assoc, mul_smul_comm, e, inv_smul_smul₀ hDPos.ne'])
    rw [trace_smul, smul_eq_mul, inv_mul_le_iff₀ hDPos] at this
    rw [intMatrixToReal_mul3, intMatrixToReal_mul3, hCastKroneckerTranspose, hCastKroneckerTranspose, mul_assoc (intMatrixToReal2 v), ← mul_assoc _ _ (intMatrixToReal2 v), ← mul_kronecker_mul,
      ← transpose_mul, hGammaSpec, transpose_one, one_kronecker_one, one_mul, e, trace_smul, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left this hDPos.le]

theorem exists_commutant_centralizer_bound (h1 : coefficientNorm2) (h3 : hCoordBounds) (h4 : LocalUniformization) (d1 : ThetaStandardAndRational) (dvd_of_hat_eq_zero : ThetaMatrixArithmetic.EffectiveMatrixSubspaceBounds) (hGLe4 : LieSizeExponentBound) {c : ℝ} (hc : 0 < c)
    {R₀ : ℕ} (hR : GrowthBounds.ScaleAtLeast65536 R₀) (hκ : g ≤ R₀) (hcR : c⁻¹ ≤ R₀) :
    ∃ a : ℕ, a ≤ GrowthBounds.E 14 R₀ ∧ ∀ (𝔫 : Lie g) τ (X : ℕ) (x : ℝ), X + 2 ≤ x → IsReduced3 c τ → TorsionMatrixCompatibility 𝔫 τ → PrimePowerOrbitLocalSpec (intStep 𝔫) X →
    ∃ (𝔷 : Lie g) (D : ℕ), TorsionMatrixCompatibility 𝔷 τ ∧ (∀ A ∈ 𝔫, ∀ B ∈ 𝔷, A * B = B * A) ∧
      (∀ Y, IsInfinitesimallySymplectic Y → (∀ A ∈ 𝔫, Y * toR A = toR A * Y) → Y ∈ project2 𝔷) ∧ PrimePowerOrbitLocalSpec (intStep 𝔷) D ∧ D ≤ x ^ a := by
  obtain ⟨κ, hKappaLe16, H⟩ := hGLe4 g c hc R₀ hR hκ hcR
  obtain ⟨b, hBoundLe7, Z⟩ := dvd_of_hat_eq_zero (SymplecticIndex g) _ (hR.E 1) (GrowthBounds.hMeetEstimate hR hκ)
  rw [GrowthBounds.E_comp] at hBoundLe7
  obtain ⟨-, ⟨𝔰, s1, s2⟩, -, mulVec_eq_zero_of_det_ne_zero, -⟩ := h4 g
  refine ⟨(((κ + 2) * b + 2) * b + 2) * κ, GrowthBounds.le_E_succ_of_Le (k := 13) hR (by have := GrowthBounds.up (k := 13) hBoundLe7; repeat' first | exact GrowthBounds.Le.pairSub (by with_reducible assumption) | exact GrowthBounds.AbsLe.mkLabeled (by with_reducible assumption) (by positivity) | exact GrowthBounds.AbsLe.sqrt_of_le_base (by with_reducible assumption) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.AbsLe.splitting_map | apply GrowthBounds.AbsLe.add | apply GrowthBounds.AbsLe.mul | apply GrowthBounds.AbsLe.pow | apply GrowthBounds.AbsLe.isBetweenAt_of_affine | apply GrowthBounds.AbsLe.sub2 | apply GrowthBounds.AbsLe.abs2 | apply GrowthBounds.AbsLe.valuation_derivation_le_of_over | apply GrowthBounds.AbsLe.inv_mul2 | apply GrowthBounds.AbsLe.inv_pow2 | apply GrowthBounds.AbsLe.inv_div2) | exact GrowthBounds.Le.discriminant_estimates_le_bound | exact GrowthBounds.AbsLe.discriminant_estimates_le_bound),
    fun 𝔫 τ X x hx r n d => ?_⟩
  clear hKappaLe16 hBoundLe7 hcR hκ hR
  obtain ⟨𝔷, hOneLeZ2, hDetNe22⟩ := mulVec_eq_zero_of_det_ne_zero (intStep 𝔫)
  have n' : TorsionMatrixCompatibility (𝔰 ⊓ 𝔷) τ := ⟨r.1, fun A hA => (s1 A).1 hA.1, fun A hA => (realSpan_inf h4 _ _).ge
    ⟨((h3 g).2.2 𝔰).2.2.1 _ ((s2 _).2 ((h1 g).1 τ r.1).2.1) _ (mem_real_span_iff_rho_add_central hA.1), (hDetNe22 _).2 fun B hB => by
      have k := (hDetNe22 _).1 (mem_real_span_iff_rho_add_central hA.2)
      linear_combination (norm := noncomm_ring) hcLe2 τ * k B hB - k B hB * hcLe2 τ -
        commute_of_mem_realSpan k (n.2.2 B hB)⟩⟩
  obtain ⟨-, a1, a2⟩ := Z ((X + 2) ^ κ) (by positivity)
  obtain ⟨D, b1, b2⟩ := (H _ τ n').2 _ (by positivity) ((Z (((X + 2) ^ κ + 2) ^ b)
    (by positivity)).2.2 𝔰.toSubmodule 𝔷.toSubmodule (by
      convert a1 _ (d1 g).1 using 1
      refine Set.ext fun A => (s1 A).trans ?_
      change _ ↔ Aᵀ * intToRat _ + intToRat _ * A = 0
      rw [← zero_sub, intToRat_sub, intToRat_J, show intToRat (0 : MatrixFamily g ℤ) = 0 from Matrix.map_zero _ Int.cast_zero,
        zero_sub, mul_neg, neg_mul, ← neg_add, neg_eq_zero, IsInfinitesimallySymplectic]) (by
      convert (a2 𝔫.toSubmodule ⊥ ((H 𝔫 τ n).1 X r d) fun A (hA : A = 0) => hA ▸ zero_mem _).2.2 using 1
      exact Set.ext fun A => (hOneLeZ2 A).trans (forall₂_congr fun B _ => sub_eq_zero.symm))).2.1
  have scaled_C_zero_add_beta_le_C_zero_aux : 2 ≤ x := le_trans (le_add_of_nonneg_left X.cast_nonneg) hx
  exact ⟨_, D, n', fun A hA B hB => ((hOneLeZ2 B).1 hB.2 A hA).symm, fun Y hY2 y2 => (realSpan_inf h4 _ _).ge
    ⟨(s2 Y).2 hY2, (hDetNe22 Y).2 y2⟩, b1, b2.trans (up scaled_C_zero_add_beta_le_C_zero_aux (by positivity) (up scaled_C_zero_add_beta_le_C_zero_aux (by positivity)
      (up scaled_C_zero_add_beta_le_C_zero_aux (by positivity) (pow_le_pow_left₀ (by positivity) hx κ) b) b) κ)⟩

theorem finite_orbit_representatives_proof (h1 : coefficientNorm2) (h2 : GramDeterminantBounds) (h3 : hCoordBounds) (h4 : LocalUniformization) (h5 : SpecialLieStructure) (hIntBound3 : SubvarietyBasicProperties) (hProdNonneg24 : MinimalLieDomainProperties) (h12 : LieDomainTransportByIsomorphism)
    (smul_of_isIntegral : GrowthBounds.ExplicitProjectionEntryBound) (d1 : ThetaStandardAndRational) (dvd_of_hat_eq_zero : ThetaMatrixArithmetic.EffectiveMatrixSubspaceBounds) (hGLe4 : LieSizeExponentBound) (ta : CommutantConjEntryBound) (tb : ProjectionFiberUnique) : FiniteOrbitRepresentatives :=
    fun g c hc R₀ hR hκ hcR => by
  obtain ⟨a, hASpec, Ha⟩ := exists_commutant_centralizer_bound (g := g) h1 h3 h4 d1 dvd_of_hat_eq_zero hGLe4 hc hR hκ hcR
  obtain ⟨C1, hKappaLe16, H1⟩ := ta g c hc R₀ hR hκ hcR
  obtain ⟨boundC, hBoundLe7, H2⟩ : ∃ C : ℝ, C ≤ GrowthBounds.E 12 R₀ ∧ GrowthBounds.projectionEntryBound g c C := ⟨_, le_rfl, smul_of_isIntegral g c R₀ hR hκ hc hcR⟩
  obtain ⟨c', hCardBound19, hc', w⟩ := explicit_reduced_metric_bounds g c hc R₀ hR hκ hcR
  obtain ⟨constB, hBoundSpec, hBoundAux⟩ := explicit_integer_entry_trace_bound (SymplecticIndex g) c' hc' _ (hR.E 2) (GrowthBounds.up (GrowthBounds.hMeetEstimate hR hκ)) hCardBound19
  rw [GrowthBounds.E_comp] at hBoundSpec
  obtain ⟨k, hkLe, hk⟩ : ∃ k : ℕ, k ≤ GrowthBounds.E 12 R₀ ∧ max (max C1 boundC) (max constB 1) < 2 ^ k := ⟨_, le_rfl,
    GrowthBounds.lt_two_pow_of_le (max_le (max_le hKappaLe16 hBoundLe7) (max_le (GrowthBounds.real_le_E_of_le_E hBoundSpec) (inv_one.symm.trans_le (hR.E 12).inv_one_le)))⟩
  simp only [max_lt_iff] at hk
  let ι := Option ((SymplecticIndex g × SymplecticIndex g) × SymplecticIndex g × SymplecticIndex g ⊕ (SymplecticIndex g × SymplecticIndex g) × SymplecticIndex g × SymplecticIndex g ⊕ SymplecticIndex g × SymplecticIndex g)
  refine ⟨(k + (a + 1) * 2 + 2) * Fintype.card ι, GrowthBounds.le_E_succ_of_Le (k := 14) hR (by
    simp only [ι, Fintype.card_option, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]; have := GrowthBounds.up (k := 14) hkLe; have := GrowthBounds.le_E_of_le 14 hκ; repeat' first | exact GrowthBounds.Le.pairSub (by with_reducible assumption) | exact GrowthBounds.AbsLe.mkLabeled (by with_reducible assumption) (by positivity) | exact GrowthBounds.AbsLe.sqrt_of_le_base (by with_reducible assumption) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.AbsLe.splitting_map | apply GrowthBounds.AbsLe.add | apply GrowthBounds.AbsLe.mul | apply GrowthBounds.AbsLe.pow | apply GrowthBounds.AbsLe.isBetweenAt_of_affine | apply GrowthBounds.AbsLe.sub2 | apply GrowthBounds.AbsLe.abs2 | apply GrowthBounds.AbsLe.valuation_derivation_le_of_over | apply GrowthBounds.AbsLe.inv_mul2 | apply GrowthBounds.AbsLe.inv_pow2 | apply GrowthBounds.AbsLe.inv_div2) | exact GrowthBounds.Le.discriminant_estimates_le_bound | exact GrowthBounds.AbsLe.discriminant_estimates_le_bound), fun τ X Y r => ?_⟩
  clear hASpec hKappaLe16 hBoundLe7 hCardBound19 hBoundSpec hkLe hcR hκ hR
  obtain ⟨S, S1, hSBound⟩ := count2 ((X + Y + 2) ^ (k + (a + 1) * 2)) (fun (d : ι → ℤ) (p : CoordinateFamily g) =>
    ∃ 𝔩, TorsionMatrixCompatibility 𝔩 p ∧ IsCellProjection 𝔩 X (of fun i j => d (some (.inr (.inl (i, j))))) ∧
      RationalSlTwoFrame 𝔩 (of fun i j => d (some (.inr (.inr (i, j))))) p ∧ (d none : ℝ) ≠ 0 ∧
      (d none : ℝ) • hcLe2 p - map_mem2 (intMatrixToReal2 (of fun i j => d (some (.inl (i, j))))) (hcLe2 τ) ∈ project2 𝔩) (by
    rintro d p q ⟨𝔩, p1, p2, hPSpec, hResidueMem, hQSpec⟩ ⟨liePrime, cartanForm_map_one, complement_mul_add, theta_structure_properties, -, hQAux⟩
    obtain rfl := le_antisymm (le_of_same_projection h3 h5 p1 cartanForm_map_one p2 complement_mul_add) (le_of_same_projection h3 h5 cartanForm_map_one p1 complement_mul_add p2)
    refine tb g 𝔩 _ q p cartanForm_map_one ⟨p1.1, ((project2 𝔩).smul_mem_iff hResidueMem).1 ?_⟩ theta_structure_properties hPSpec
    simpa only [smul_sub, sub_sub_sub_cancel_right] using sub_mem hQSpec hQAux)
  refine ⟨S, S1.trans ?_, fun 𝔫 t τ' γ h d hw p hY r' => ?_⟩
  · rw [pow_mul _ (_ + 2), pow_add _ _ 2]
    refine Nat.pow_le_pow_left ?_ _
    have := Nat.one_le_pow (k + (a + 1) * 2) (X + Y + 2) (by omega)
    have := Nat.mul_le_mul_left ((X + Y + 2) ^ (k + (a + 1) * 2))
      (Nat.pow_le_pow_left (Nat.le_add_left 2 (X + Y)) 2)
    omega
  have hXNonneg11 : (0 : ℝ) ≤ X := X.cast_nonneg
  have hYNonneg : (0 : ℝ) ≤ Y := Y.cast_nonneg
  obtain ⟨𝔷, D, hOneLeZ2, hDetNe22, hZSpec, hZAux, hDSpec⟩ := Ha 𝔫 τ X (X + Y + 2) (by linarith) r h.1 d
  obtain ⟨v, hvEq⟩ := ((h5 g 𝔷 τ hOneLeZ2).2.2.2.1 D).1 hZAux
  obtain ⟨a1, -, a2⟩ := h12 g _ ((h2 g).2.1 γ).1
  obtain ⟨𝔩, powAct⟩ := a1 𝔫
  obtain ⟨-, a3, hMulLeftLe⟩ := a2 _ _ powAct
  have n' := (hMulLeftLe τ' hw.1).1 ((hIntBound3 g 𝔫 τ h.1).2.1 τ' hw).1
  rw [← (h2 g).1] at n'
  obtain ⟨v', b1, b2⟩ := H2 𝔩 _ X r' n' (a3 γ rfl X d)
  have p' := frame_conj_action_transport h2 powAct hw.1 p
  refine hSBound (fun o => o.elim D (Sum.elim (fun i => (kroneckerMap (· * ·) γ.1 γ⁻¹.1ᵀ * v) i.1 i.2)
    (Sum.elim (fun i => v' i.1 i.2) fun i => (γ.1 * t * γ⁻¹.1) i.1 i.2))) _ ?_
    ⟨𝔩, n', ⟨d.1, b2⟩, p', by simpa using hZAux.1.ne', ?_⟩
  · have x1 : (1 : ℝ) ≤ X + Y + 2 := by linarith
    have e1 := le_self_pow₀ x1 a.succ_ne_zero
    have e2 := hDSpec.trans (pow_le_pow_right₀ x1 a.le_succ)
    have hSelfLePow := le_self_pow₀ (x1.trans e1) two_ne_zero
    have fin : ∀ {s C y : ℝ}, s ≤ C * y → C < 2 ^ k → 0 ≤ y → y ≤ ((X + Y + 2) ^ (a + 1)) ^ 2 →
        s ≤ ((X + Y + 2) ^ (k + (a + 1) * 2) : ℕ) := fun h0 h1 h2 h3 => h0.trans (by
      push_cast
      rw [pow_add _ k, pow_mul]
      exact mul_le_mul (h1.le.trans (pow_le_pow_left₀ zero_le_two (by linarith) k)) h3 h2
        (by positivity))
    rintro (_ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩)
    · exact fin (by simp) hk.2.2 D.cast_nonneg (e2.trans hSelfLePow)
    · refine fin ?_ hk.1.1 (sq_nonneg _) (pow_le_pow_left₀ D.cast_nonneg e2 2)
      have := H1 𝔫 𝔷 τ τ' γ D v r h.1 hOneLeZ2 hDetNe22 hw r' hvEq j.1 j.2 i.1 i.2
      rwa [← transpose_transpose γ⁻¹.1, ← kronecker_action_eq_mul_transpose, ← tensorAction_mul2, tensor_action_single_apply] at this
    · exact fin (b1 i j) hk.1.2 (sq_nonneg _) (pow_le_pow_left₀ hXNonneg11 (le_trans (by linarith) e1) 2)
    · have u := (isUnit_iff_isUnit_det _).1 ((h1 g).1 _ r'.1).2.2.1.isUnit
      have s : _ = _ := symplectic_of_mem_realSpan n'.2.1 (mem_real_span_iff_rho_add_central p'.1)
      have s' := p'.2 _ p'.1 rfl
      rw [toR_intCast2] at s s'
      have e : (intMatrixToReal2 (γ.1 * t * γ⁻¹.1))ᵀ * extendModuli (act2 γ.1 τ') =
          -(extendModuli (act2 γ.1 τ') * intMatrixToReal2 (γ.1 * t * γ⁻¹.1)) := by
        rw [extendModuli]
        linear_combination (norm := noncomm_ring) -(s * hcLe2 (act2 γ.1 τ')) - J (Fin g) ℝ * s'
      refine fin (hBoundAux _ _ (Y + 1) {γ.1 * t * γ⁻¹.1} (w _ r').1 (by linarith) (fun B hB => ?_) _ rfl ?_ i j)
        hk.2.1 (by linarith) (le_trans (by linarith) (e1.trans hSelfLePow))
      · rw [hB, e, trace_mul_comm, neg_mul, mul_neg, mul_assoc (extendModuli _), nonsing_inv_mul_cancel_left _ _ u,
          ← intMatrixToReal_mul3, trace_neg, ← toR_intCast2, trace_to_real2, intToRat_trace, ← mul_assoc, trace_mul_comm]
        simp only [← mul_assoc, inv_mul2, one_mul, show ∀ x, x * γ⁻¹.1 * γ.1 = x from fun x => by
          rw [mul_assoc, inv_mul2, mul_one]]
        exact_mod_cast ((neg_le_abs _).trans hY).trans (Int.le_add_one le_rfl)
      · rw [mul_assoc _ _ (extendModuli _), e, mul_neg, nonsing_inv_mul_cancel_left _ _ u]
        exact neg_mem (Submodule.subset_span ⟨_, rfl, rfl⟩)
  · change ((D : ℤ) : ℝ) • _ - map_mem2 (intMatrixToReal2 (kroneckerMap (· * ·) γ.1 γ⁻¹.1ᵀ * v)) _ ∈ _
    rw [intMatrixToReal_mul3, tensorAction_mul2, show intMatrixToReal2 (kroneckerMap (· * ·) γ.1 γ⁻¹.1ᵀ) = kroneckerMap (· * ·) (intMatrixToReal2 γ.1)
      (intMatrixToReal2 γ⁻¹.1)ᵀ from Matrix.ext fun _ _ => Int.cast_mul _ _, kronecker_action_eq_mul_transpose, transpose_transpose,
      periodComplexStructure_action h2 γ hw.1, ← smul_mul_assoc, ← mul_smul_comm, ← sub_mul, ← mul_sub, Int.cast_natCast]
    refine conj_mem_of_conjugate powAct ?_
    simpa only [smul_sub, sub_add_sub_cancel] using add_mem (Submodule.smul_mem _ (D : ℝ) hw.2)
      (agreeOff h1 h5 hProdNonneg24 h hOneLeZ2 hDetNe22 hZSpec hvEq)

theorem kernel_test_transfer_reduced (h4 : LocalUniformization) (hIntBound3 : SubvarietyBasicProperties) (blockLie : BlockLieProducts) (dvd_of_hat_eq_zero : ThetaMatrixArithmetic.EffectiveMatrixSubspaceBounds) (hGLe4 : LieSizeExponentBound) {c : ℝ} (hc : 0 < c)
    {R₀ : ℕ} (hR : GrowthBounds.ScaleAtLeast65536 R₀) (hκ : g ≤ R₀) (hcR : c⁻¹ ≤ R₀) :
    ∃ κ : ℕ, κ ≤ GrowthBounds.E 14 R₀ ∧ ∀ (𝔫 : Lie g) τ τ₁ X N₁, IsReduced3 c τ₁ → TorsionMatrixCompatibility 𝔫 τ → 𝔫 ≤ partner τ → τ₁ ∈ lieLocus 𝔫 τ → PrimePowerOrbitLocalSpec (intStep 𝔫) X →
      KernelTestBounds τ₁ N₁ → ∃ N, KernelTestBounds τ N ∧ N ≤ (X + N₁ + 2) ^ κ := by
  obtain ⟨κ, hKappaLe16, H⟩ := hGLe4 g c hc R₀ hR hκ hcR
  obtain ⟨b, hBoundLe7, Z⟩ := dvd_of_hat_eq_zero (SymplecticIndex g) _ (hR.E 1) (GrowthBounds.hMeetEstimate hR hκ)
  rw [GrowthBounds.E_comp] at hBoundLe7
  refine ⟨(((κ + 2) * b + κ + 2) * b + κ + 2) * κ, GrowthBounds.le_E_succ_of_Le (k := 13) hR (by have := GrowthBounds.up (k := 13) hBoundLe7; repeat' first | exact GrowthBounds.Le.pairSub (by with_reducible assumption) | exact GrowthBounds.AbsLe.mkLabeled (by with_reducible assumption) (by positivity) | exact GrowthBounds.AbsLe.sqrt_of_le_base (by with_reducible assumption) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.AbsLe.splitting_map | apply GrowthBounds.AbsLe.add | apply GrowthBounds.AbsLe.mul | apply GrowthBounds.AbsLe.pow | apply GrowthBounds.AbsLe.isBetweenAt_of_affine | apply GrowthBounds.AbsLe.sub2 | apply GrowthBounds.AbsLe.abs2 | apply GrowthBounds.AbsLe.valuation_derivation_le_of_over | apply GrowthBounds.AbsLe.inv_mul2 | apply GrowthBounds.AbsLe.inv_pow2 | apply GrowthBounds.AbsLe.inv_div2) | exact GrowthBounds.Le.discriminant_estimates_le_bound | exact GrowthBounds.AbsLe.discriminant_estimates_le_bound),
    fun 𝔫 τ τ₁ X N₁ r n hm hw d ⟨𝔨, ⟨a1, a2⟩, d'⟩ => ?_⟩
  clear hKappaLe16 hBoundLe7 hcR hκ hR
  have n1 := ((hIntBound3 g 𝔫 τ n).2.1 τ₁ hw).1
  have key : ∀ x ∈ 𝔫.toSubmodule ⊔ (𝔨 ⊓ 𝔫.normalizer).toSubmodule,
      ∀ y ∈ 𝔫.toSubmodule ⊔ (𝔨 ⊓ 𝔫.normalizer).toSubmodule, ∃ a ∈ 𝔫, ∃ b ∈ 𝔨 ⊓ 𝔫.normalizer,
        ∃ b' ∈ 𝔨 ⊓ 𝔫.normalizer, x * y - y * x = a + (b * b' - b' * b) := fun x hx y hy => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨a', ha', b', hb', rfl⟩ := Submodule.mem_sup.1 hy
    refine ⟨_, sub_mem (add_mem (𝔫.lie_mem ha ha') ((𝔫.mem_normalizer_iff b).1 hb.2 a' ha'))
      ((𝔫.mem_normalizer_iff b').1 hb'.2 a ha), b, hb, b', hb', ?_⟩
    simp only [Ring.lie_def]
    noncomm_ring
  let 𝔥 : Lie g := { 𝔫.toSubmodule ⊔ (𝔨 ⊓ 𝔫.normalizer).toSubmodule with
    lie_mem' := fun {x y} hx hy => by
      obtain ⟨a, ha, b, hb, b', hb', e⟩ := key x hx y hy
      exact Submodule.mem_sup.2 ⟨a, ha, _, (𝔨 ⊓ 𝔫.normalizer).lie_mem hb hb', e.symm⟩ }
  have ad : IsAdmissibleExtension 𝔥 τ := ⟨n.1, fun x hx => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    have s1 : _ = _ := n.2.1 a ha
    have s2 : _ = _ := a1.2.1 b hb.1
    rw [IsInfinitesimallySymplectic, transpose_add]
    linear_combination (norm := noncomm_ring) s1 + s2, sub_sub_cancel (hcLe2 τ₁) (hcLe2 τ) ▸ sub_mem
      (lie_image_span_mono (liePrime := 𝔥) (fun _ h => Submodule.mem_sup_right h) ((realSpan_inf h4 _ _).ge
        ⟨a1.2.2, ((h4 g).2.2.1 𝔫 _).2 n1.2.2⟩))
      (lie_image_span_mono (liePrime := 𝔥) (fun _ h => Submodule.mem_sup_left h) hw.2)⟩
  have hXNonneg11 : (0 : ℝ) ≤ X := X.cast_nonneg
  have hN1Nonneg : (0 : ℝ) ≤ N₁ := N₁.cast_nonneg
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = X + N₁ + 2 := ⟨_, rfl⟩
  have scaled_C_zero_add_beta_le_C_zero_aux : 2 ≤ x := by linarith
  have x1 := one_le_two.trans scaled_C_zero_add_beta_le_C_zero_aux
  have hPowNonneg14 := fun a => pow_nonneg (zero_le_one.trans x1) a
  have normExponent : ∀ {U : Set (MatrixFamily g ℚ)} {y : ℝ} {e a a' : ℕ}, ThetaMatrixArithmetic.Small2 U ((y + 2) ^ e) → 0 ≤ y →
      (y + 2) ^ e ≤ x ^ a → a ≤ a' → ThetaMatrixArithmetic.Small2 U (x ^ a') := fun h h0 h1 h2 =>
    (Z _ (by positivity)).1 _ _ (h1.trans (pow_le_pow_right₀ x1 h2)) h
  have s1 := fun a => normExponent (a' := a + κ) ((H 𝔫 τ₁ n1).1 X r d) hXNonneg11
    (pow_le_pow_left₀ (by positivity) (by linarith) κ) (Nat.le_add_left κ a)
  have s2 := normExponent ((H 𝔨 τ₁ ((blockLie g τ₁).2.1 𝔨 a1).1).1 N₁ r d') hN1Nonneg
    (pow_le_pow_left₀ (by positivity) (by linarith) κ) (Nat.le_add_left κ ((κ + 2) * b))
  have mulVec_eq_zero_of_det_ne_zero := normExponent ((Z _ (hPowNonneg14 _)).2.2 𝔫.toSubmodule 𝔫.toSubmodule (s1 0) (s1 0)).2.2 (hPowNonneg14 _)
    (up scaled_C_zero_add_beta_le_C_zero_aux (hPowNonneg14 _) (by rw [zero_add]) b) (Nat.le_add_right _ κ)
  have exists_lower_bound_of_four_places := normExponent ((Z _ (hPowNonneg14 _)).2.2 𝔨.toSubmodule 𝔫.normalizer.toSubmodule s2 (by
    convert mulVec_eq_zero_of_det_ne_zero using 1
    exact Set.ext fun A => 𝔫.mem_normalizer_iff A)).2.1 (hPowNonneg14 _) (up scaled_C_zero_add_beta_le_C_zero_aux (hPowNonneg14 _) le_rfl b)
      (Nat.le_add_right _ κ)
  obtain ⟨N, b1, b2⟩ := (H 𝔥 τ ((blockLie g τ).2.1 𝔥 ad).1).2 _ (hPowNonneg14 _)
    ((Z _ (hPowNonneg14 _)).2.2 𝔫.toSubmodule (𝔨 ⊓ 𝔫.normalizer).toSubmodule (s1 _) exists_lower_bound_of_four_places).1
  refine ⟨N, ⟨𝔥, ⟨ad, fun x hx y hy => ?_⟩, b1⟩, ?_⟩
  · obtain ⟨a, ha, b, hb, b', hb', e⟩ := key x hx y hy
    exact e ▸ add_mem (hm ha) (((h4 g).2.2.2.2 τ₁ hw.1).2 _ (sub_add_cancel (hcLe2 τ₁) (hcLe2 τ) ▸ add_mem
      (lie_image_span_mono hm hw.2) ((h4 g).2.2.2.2 τ n.1).1.2.2) (a2 b hb.1 b' hb'.1))
  · exact_mod_cast hx ▸ b2.trans (up scaled_C_zero_add_beta_le_C_zero_aux (hPowNonneg14 _) le_rfl κ)

theorem kernel_test_transfer_bound (h2 : GramDeterminantBounds) (h4 : LocalUniformization) (hIntBound3 : SubvarietyBasicProperties) (blockLie : BlockLieProducts) (h12 : LieDomainTransportByIsomorphism) (dvd_of_hat_eq_zero : ThetaMatrixArithmetic.EffectiveMatrixSubspaceBounds) (hComp11 : hTwoLeShift)
    (hGLe4 : LieSizeExponentBound) {c : ℝ} (hc : 0 < c) (R : ∀ τ ∈ siegelProof g, ∃ γ : SubFamily g, IsReduced3 c (act2 γ.1 τ))
    {R₀ : ℕ} (hR : GrowthBounds.ScaleAtLeast65536 R₀) (hκ : g ≤ R₀) (hcR : c⁻¹ ≤ R₀) : ∃ κ : ℕ, κ ≤ GrowthBounds.E 14 R₀ ∧
    ∀ (𝔫 : Lie g) τ τ₁ X N₁, TorsionMatrixCompatibility 𝔫 τ → 𝔫 ≤ partner τ → τ₁ ∈ lieLocus 𝔫 τ → PrimePowerOrbitLocalSpec (intStep 𝔫) X →
      KernelTestBounds τ₁ N₁ → ∃ N, KernelTestBounds τ N ∧ N ≤ (X + N₁ + 2) ^ κ := by
  obtain ⟨κ, β, H⟩ := kernel_test_transfer_reduced (g := g) h4 hIntBound3 blockLie dvd_of_hat_eq_zero hGLe4 hc hR hκ hcR
  refine ⟨κ, β, fun 𝔫 τ τ₁ X N₁ n hm hw d x => ?_⟩
  obtain ⟨γ, r⟩ := R τ₁ hw.1
  have s := ((h2 g).2.1 γ).1
  obtain ⟨a1, a0, a2⟩ := h12 g _ s
  obtain ⟨𝔩, powAct⟩ := a1 𝔫
  obtain ⟨-, a3, hMulLeftLe⟩ := a2 _ _ powAct
  obtain ⟨hTauSpec, -, -, hTauAux, -⟩ := hMulLeftLe τ n.1
  have u : IsUnit (intToRat γ.1).det := SymplecticGroup.symplectic_det s
  obtain ⟨N, b1, b2⟩ := H 𝔩 _ _ X N₁ r (hTauSpec n) (fun A hA => by
    have e : intToRat γ.1 * ((intToRat γ.1)⁻¹ * (A * intToRat γ.1)) * (intToRat γ.1)⁻¹ = A := by
      rw [mul_nonsing_inv_cancel_left _ _ u, mul_nonsing_inv_cancel_right _ _ u]
    exact e ▸ ((a0 τ n.1).1 _).1 (hm ((powAct _).2 (e.symm ▸ hA)))) (hTauAux.subset ⟨τ₁, hw, ((h2 g).1 _ _).symm⟩)
    (a3 γ rfl X d) ((hComp11 g γ τ₁).1 N₁ x)
  have := (hComp11 g γ⁻¹ _).1 N b1
  rw [(h2 g).1, ← (((h2 g).2.2.2 _ s).2 τ n.1).2.2 _ ((h2 g).2.1 γ⁻¹).1, ← rat_matrix_mul, inv_mul2, rat_matrix_one,
    ((h2 g).2.2.1 τ).1] at this
  exact ⟨N, this, b2⟩

theorem kernel_test_size_bound_proof (h4 : LocalUniformization) (blockLie : BlockLieProducts) (d1 : ThetaStandardAndRational) (dvd_of_hat_eq_zero : ThetaMatrixArithmetic.EffectiveMatrixSubspaceBounds) (hGLe4 : LieSizeExponentBound) (hDoubleG : PeriodMatrixStructure) : KernelTestSizeBound :=
    fun g c hc R₀ hR hκ hcR => by
  obtain ⟨κ, hKappaLe16, H⟩ := hGLe4 g c hc R₀ hR hκ hcR
  obtain ⟨b, hBoundLe7, Z⟩ := dvd_of_hat_eq_zero (SymplecticIndex g) _ (hR.E 1) (GrowthBounds.hMeetEstimate hR hκ)
  rw [GrowthBounds.E_comp] at hBoundLe7
  obtain ⟨-, ⟨𝔰, s1, -⟩, -, mulVec_eq_zero_of_det_ne_zero, exists_lower_bound_of_four_places⟩ := h4 g
  refine ⟨(((b + 1 + 2) * b + b + 2) * b + κ + 2) * κ, GrowthBounds.le_E_succ_of_Le (k := 13) hR (by have := GrowthBounds.up (k := 13) hBoundLe7; repeat' first | exact GrowthBounds.Le.pairSub (by with_reducible assumption) | exact GrowthBounds.AbsLe.mkLabeled (by with_reducible assumption) (by positivity) | exact GrowthBounds.AbsLe.sqrt_of_le_base (by with_reducible assumption) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.AbsLe.splitting_map | apply GrowthBounds.AbsLe.add | apply GrowthBounds.AbsLe.mul | apply GrowthBounds.AbsLe.pow | apply GrowthBounds.AbsLe.isBetweenAt_of_affine | apply GrowthBounds.AbsLe.sub2 | apply GrowthBounds.AbsLe.abs2 | apply GrowthBounds.AbsLe.valuation_derivation_le_of_over | apply GrowthBounds.AbsLe.inv_mul2 | apply GrowthBounds.AbsLe.inv_pow2 | apply GrowthBounds.AbsLe.inv_div2) | exact GrowthBounds.Le.discriminant_estimates_le_bound | exact GrowthBounds.AbsLe.discriminant_estimates_le_bound),
    fun 𝔩 τ N X r h d hX hD => ?_⟩
  clear hKappaLe16 hBoundLe7 hcR hκ hR
  obtain ⟨𝔢, e1, -⟩ := mulVec_eq_zero_of_det_ne_zero (intStep (partner τ))
  obtain ⟨𝔷, hOneLeZ2, -⟩ := mulVec_eq_zero_of_det_ne_zero (intStep 𝔢)
  obtain ⟨m1, -⟩ := exists_lower_bound_of_four_places τ r.1
  have e2 : ∀ A, A ∈ 𝔢 ↔ hcLe2 τ * toR A = toR A * hcLe2 τ := fun A => (e1 A).trans
    ⟨fun h => (commute_of_mem_realSpan (fun B hB => by rw [← toR_mul7, h B hB, toR_mul7]) m1.2.2).symm,
      fun h B hB => (commute_of_hodge_commute h4 r.1 h hB).symm⟩
  have key : ∀ x ∈ 𝔩.toSubmodule ⊔ (𝔰 ⊓ (𝔢 ⊓ 𝔷)).toSubmodule,
      ∀ y ∈ 𝔩.toSubmodule ⊔ (𝔰 ⊓ (𝔢 ⊓ 𝔷)).toSubmodule, x * y - y * x ∈ 𝔩 := fun x hx y hy => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨a', ha', b', hb', rfl⟩ := Submodule.mem_sup.1 hy
    rw [show (a + b) * (a' + b') - (a' + b') * (a + b) = a * a' - a' * a by
      linear_combination (norm := noncomm_ring) (e1 b).1 hb.2.1 a' (h.2.1 ha') -
        (e1 b').1 hb'.2.1 a (h.2.1 ha) + (hOneLeZ2 b).1 hb.2.2 b' hb'.2.1]
    exact 𝔩.lie_mem ha ha'
  let 𝔥 : Lie g := { 𝔩.toSubmodule ⊔ (𝔰 ⊓ (𝔢 ⊓ 𝔷)).toSubmodule with
    lie_mem' := fun {x y} hx hy => Submodule.mem_sup_left (key x hx y hy) }
  have ad : IsAdmissibleExtension 𝔥 τ := ⟨r.1, fun x hx => (s1 x).1 (sup_le (a := 𝔩.toSubmodule)
    (b := (𝔰 ⊓ (𝔢 ⊓ 𝔷)).toSubmodule) (c := 𝔰.toSubmodule) (fun A hA => (s1 A).2 (h.1.1.2.1 A hA)) (fun A hA => hA.1) hx), lie_image_span_mono (liePrime := 𝔥) (fun A hA => by
      obtain ⟨B, b1, b2⟩ := (hDoubleG g τ r.1).2.2.2.1 𝔩 h A hA
      have := sub_mem hA (h.2.1 b1)
      exact Submodule.mem_sup.2 ⟨B, b1, A - B, ⟨(s1 _).2 (m1.2.1 _ this), (e2 _).2 b2, (hOneLeZ2 _).2
        fun C hC => ((e1 C).1 hC _ this).symm⟩, add_sub_cancel _ _⟩) m1.2.2⟩
  have hXNonneg11 := N.cast_nonneg.trans hX
  have scaled_C_zero_add_beta_le_C_zero_aux : 2 ≤ X + 2 := by linarith
  have x1 := one_le_two.trans scaled_C_zero_add_beta_le_C_zero_aux
  have hPowNonneg14 := fun a => pow_nonneg (zero_le_one.trans x1) a
  have normExponent : ∀ {U : Set (MatrixFamily g ℚ)} {y : ℝ} {a a' : ℕ}, ThetaMatrixArithmetic.Small2 U y → 0 ≤ y →
      y ≤ (X + 2) ^ a → a ≤ a' → ThetaMatrixArithmetic.Small2 U ((X + 2) ^ a') := fun h h0 h1 h2 =>
    (Z _ h0).1 _ _ (h1.trans (pow_le_pow_right₀ x1 h2)) h
  replace hD : ThetaMatrixArithmetic.Small2 (intStep 𝔢) X := by
    convert hD using 1
    refine Set.ext fun A => (e2 A).trans ?_
    change _ ↔ -hcLe2 τ * toR A = toR A * -hcLe2 τ
    rw [neg_mul, mul_neg, neg_inj]
  have t1 : ThetaMatrixArithmetic.Small2 (intStep 𝔷) ((X + 2) ^ b) := by
    convert ((Z X hXNonneg11).2.2 𝔢.toSubmodule ⊥ hD fun A (hA : A = 0) => hA ▸ zero_mem _).2.2 using 1
    exact Set.ext fun A => (hOneLeZ2 A).trans (forall₂_congr fun B _ => sub_eq_zero.symm)
  have t2 : ThetaMatrixArithmetic.Small2 (intStep 𝔰) ((X + 2) ^ b) := by
    convert (Z X hXNonneg11).2.1 _ (d1 g).1 using 1
    refine Set.ext fun A => (s1 A).trans ?_
    change _ ↔ Aᵀ * intToRat _ + intToRat _ * A = 0
    rw [← zero_sub, intToRat_sub, intToRat_J, show intToRat (0 : MatrixFamily g ℤ) = 0 from Matrix.map_zero _ Int.cast_zero,
      zero_sub, mul_neg, neg_mul, ← neg_add, neg_eq_zero, IsInfinitesimallySymplectic]
  have hWeightBound := normExponent ((Z _ (hPowNonneg14 _)).2.2 𝔢.toSubmodule 𝔷.toSubmodule (normExponent (a := 1) hD hXNonneg11 (by linarith)
    (Nat.le_add_left 1 b)) (normExponent t1 (hPowNonneg14 _) le_rfl b.le_succ)).2.1 (by positivity) (up scaled_C_zero_add_beta_le_C_zero_aux (hPowNonneg14 _) le_rfl b)
    (Nat.le_add_right _ b)
  have hWeightAux := normExponent ((Z _ (hPowNonneg14 _)).2.2 𝔰.toSubmodule (𝔢 ⊓ 𝔷).toSubmodule (normExponent t2 (hPowNonneg14 _) le_rfl
    (Nat.le_add_left b _)) hWeightBound).2.1 (by positivity) (up scaled_C_zero_add_beta_le_C_zero_aux (hPowNonneg14 _) le_rfl b) (Nat.le_add_right _ κ)
  obtain ⟨N', b1, b2⟩ := (H 𝔥 τ ((blockLie g τ).2.1 𝔥 ad).1).2 _ (hPowNonneg14 _) ((Z _ (hPowNonneg14 _)).2.2 𝔩.toSubmodule
    (𝔰 ⊓ (𝔢 ⊓ 𝔷)).toSubmodule (normExponent ((H 𝔩 τ h.1.1).1 N r d) (by positivity)
      (pow_le_pow_left₀ (by positivity) (by linarith) κ) (Nat.le_add_left κ _)) hWeightAux).1
  exact ⟨N', ⟨𝔥, ⟨ad, fun x hx y hy => h.2.1 (key x hx y hy)⟩, b1⟩, b2.trans (up scaled_C_zero_add_beta_le_C_zero_aux (hPowNonneg14 _) le_rfl κ)⟩

theorem field_degree_orbit_bound_proof (h2 : GramDeterminantBounds) (d1 : ThetaStandardAndRational) (f1 : ThetaMatrixArithmetic.pairedRowProduct) : FieldDegreeOrbitBound := fun g M c 𝒯 b hM R₀ hR hKappaLe16 hBoundLe7 => by
  classical
  have hMPos : 0 < 8 * M ^ 2 := by positivity
  let F := (Finset.univ : Finset (LayeredIndex g M → LayeredIndex g M)) ×ˢ
    Fintype.piFinset fun _ : LayeredIndex g M => Polynomial.nthRootsFinset (8 * M ^ 2) (1 : ℂ)
  have hCardBound19 : F.card ≤ (M ^ (2 * g)) ^ M ^ (2 * g) * (8 * M ^ 2) ^ M ^ (2 * g) := by
    simp only [F, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_piFinset, Finset.prod_const,
      Fintype.card_fin, Fintype.card_sum, ← two_mul]
    gcongr
    rw [Polynomial.nthRootsFinset_def]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  refine ⟨F.card, hCardBound19.trans (GrowthBounds.le_E_one_of_Le hR (by repeat' first | exact GrowthBounds.Le.pairSub (by with_reducible assumption) | exact GrowthBounds.AbsLe.mkLabeled (by with_reducible assumption) (by positivity) | exact GrowthBounds.AbsLe.sqrt_of_le_base (by with_reducible assumption) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.AbsLe.splitting_map | apply GrowthBounds.AbsLe.add | apply GrowthBounds.AbsLe.mul | apply GrowthBounds.AbsLe.pow | apply GrowthBounds.AbsLe.isBetweenAt_of_affine | apply GrowthBounds.AbsLe.sub2 | apply GrowthBounds.AbsLe.abs2 | apply GrowthBounds.AbsLe.valuation_derivation_le_of_over | apply GrowthBounds.AbsLe.inv_mul2 | apply GrowthBounds.AbsLe.inv_pow2 | apply GrowthBounds.AbsLe.inv_div2) | exact GrowthBounds.Le.discriminant_estimates_le_bound | exact GrowthBounds.AbsLe.discriminant_estimates_le_bound)), fun τ k S hk hζ H => ?_⟩
  obtain ⟨_, _, -, m, -⟩ := H (RingEquiv.refl ℂ) fun _ _ => rfl
  obtain ⟨k₁, a1, a2, a3, hMulLeftLe⟩ := f1 k (LayeredIndex g M × LayeredIndex g M) (fun p => valueRatio M p.1 τ p.2) ((F ×ˢ S).image
    fun w p => w.1.2 p.2 * thetaConstantAtLevel M w.2 (w.1.1 p.2) / (w.1.2 p.1 * thetaConstantAtLevel M w.2 (w.1.1 p.1))) fun σ hσ => by
      obtain ⟨τ', u, γ, m, hS⟩ := H σ hσ
      obtain ⟨κ, hKappa, v⟩ := m.val
      obtain ⟨π, ζ, hOneLeZ2, -, dvd_of_hat_eq_zero⟩ := b.mono γ
      obtain ⟨s, s1, s2⟩ := dvd_of_hat_eq_zero τ' m.tgt
      have s0 : s ≠ 0 := fun h => (((h2 g).2.1 γ).2 τ' m.tgt).1 (pow_eq_zero_iff hMPos.ne' |>.1 (by
        rw [← s1, h, zero_pow (by positivity)]))
      choose f ξ x1 scaled_C_zero_add_beta_le_C_zero_aux using fun c : LayeredIndex g M => shift d1 hM m.tgt (u (2 * M ^ 2) *ᵥ fun i => (c i : ℕ))
      have k : ∀ c, σ (thetaConstantAtLevel M τ c) = κ / s * (ξ c / ζ (f c) * thetaConstantAtLevel M (act2 γ.1 τ') (π (f c))) := fun c => by
        have := v M _ (by positivity) dvd_rfl fun i => (c i : ℕ)
        have z0 : ζ (f c) ≠ 0 := fun h => by simpa [h, hM.ne'] using hOneLeZ2 (f c)
        rw [scaled_C_zero_add_beta_le_C_zero_aux] at this
        rw [s2, show σ (thetaConstantAtLevel M τ c) = _ from this]
        field_simp
      refine Finset.mem_image.2 ⟨((fun c => π (f c), fun c => ξ c / ζ (f c)), act2 γ.1 τ'),
        Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Fintype.mem_piFinset.2 fun c =>
          (Polynomial.mem_nthRootsFinset hMPos _).2 (by rw [div_pow, x1, hOneLeZ2, div_one])⟩, hS⟩,
        funext fun p => ?_⟩
      rw [valueRatio, map_div₀, k, k, mul_div_mul_left _ _ (div_ne_zero hKappa s0)]
  exact ⟨k₁, ⟨m.src, a1, a2 hζ, fun c₀ c => hMulLeftLe (c₀, c)⟩, a3.trans (Nat.mul_le_mul_left _
    (Finset.card_image_le.trans (Finset.card_product _ _).le))⟩

end Siegel2.ThetaAndLieBounds.T
