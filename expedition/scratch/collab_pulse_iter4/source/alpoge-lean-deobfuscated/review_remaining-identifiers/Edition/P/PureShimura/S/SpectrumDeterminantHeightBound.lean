/- Reading edition
Shows that a complex matrix whose spectrum lies in the nonzero bounded spectrum of an
integer matrix has nonzero determinant with an explicit bounded algebraic height.
-/

import P.PureShimura.K.KroneckerThetaProducts
import P.PureShimura.F.FurtherPropertiesHypothesisCatalogue

set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.T.H
open Matrix Complex Siegel2
open Siegel2.GaloisActionOnDomainPoints hiding hMem8 realSquareMatrix matrixCentralizer
open FurtherProperties (IsBoundedAlgebraic)
open FurtherProperties.P HasPermutationExpansion
open Polynomial (aeval)
theorem natPow_isBoundedAlgebraic (R k : ℕ) : IsBoundedAlgebraic (k * R) ((R : ℂ) ^ k) := by simpa using int (B := k * R) (R ^ k) (by simpa using pow_le_exp_mul2 R k)
theorem add_le_pow_succ4 {x a : ℝ} {c : ℕ} (scaled_C_zero_add_beta_le_C_zero_aux : 2 ≤ x) (h : a ≤ x ^ c) (E : ℕ) : a + E ≤ x ^ (c + E + 1) := by
  have x1 := one_le_two.trans scaled_C_zero_add_beta_le_C_zero_aux
  have : (E : ℝ) ≤ x ^ E := le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two scaled_C_zero_add_beta_le_C_zero_aux E)
  rw [pow_succ]
  nlinarith [pow_le_pow_right₀ x1 (Nat.le_add_right c E), pow_le_pow_right₀ x1 (Nat.le_add_left E c), one_le_pow₀ (n := c + E) x1]
theorem det_nonzero_bounded_of_spectrum {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (β : Matrix ι ι ℤ) {X : ℝ} (b : Matrix κ κ ℂ)
    (h : ∀ x ∈ spectrum ℂ (β.map (Int.cast : ℤ → ℂ)), x ≠ 0 ∧ ‖x‖ ≤ X) (hb : spectrum ℂ b ⊆ spectrum ℂ (β.map (Int.cast : ℤ → ℂ))) :
    b.det ≠ 0 ∧ IsBoundedAlgebraic (Fintype.card κ * (X + Fintype.card ι)) b.det := by
  have m : ∀ x, x ∈ spectrum ℂ (β.map (Int.cast : ℤ → ℂ)) ↔ Polynomial.aeval x β.charpoly = 0 := fun x => by
    rw [mem_spectrum_iff_isRoot_charpoly, ← Polynomial.eval_map_algebraMap, ← charpoly_map]; rfl
  have k : ∀ x ∈ b.charpoly.roots, x ∈ spectrum ℂ (β.map (Int.cast : ℤ → ℂ)) := fun x hx =>
    hb (mem_spectrum_iff_isRoot_charpoly.2 (Polynomial.isRoot_of_mem_roots hx))
  rw [det_eq_prod_roots_charpoly, ← b.charpoly_natDegree_eq_dim, ← IsAlgClosed.card_roots_eq_natDegree]
  generalize b.charpoly.roots = s at k
  induction s using Multiset.induction_on with
  | empty => simpa using one2
  | cons a s ih =>
    obtain ⟨one_le_I_two, alpha_add_three_le_two_pow_I_two⟩ := ih fun x hx => k x (Multiset.mem_cons_of_mem hx)
    have hHead := k a (Multiset.mem_cons_self _ _)
    rw [Multiset.prod_cons, Multiset.card_cons, Nat.cast_succ, add_one_mul, add_comm]
    have c0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    obtain ⟨L, l1, -, hLBound⟩ := FurtherProperties.coordinate_data_bot.exists_root_of_pow_eq (y := Fintype.card ι) (β.charpoly_monic.map (algebraMap ℤ ℂ)).ne_zero
      (fun i => by rw [Polynomial.coeff_map]; exact intCast_mem _ _) ((Polynomial.eval_map_algebraMap _ _).trans ((m a).1 hHead)) (by
        rw [β.charpoly_monic.natDegree_map, charpoly_natDegree_eq_dim]; linarith [FurtherProperties.le_exp_sub_one (Fintype.card ι)])
    exact ⟨mul_ne_zero (h a hHead).1 one_le_I_two, mul (.of_dist_le2 ⟨⟨_, β.charpoly_monic, (m a).1 hHead⟩, fun σ => (h (σ a) ((m _).2
      ((Polynomial.aeval_algHom_apply σ.toRingHom.toIntAlgHom a _).trans (by rw [(m a).1 hHead, map_zero])))).2.trans (by
        linarith [FurtherProperties.le_exp_sub_one (X + Fintype.card ι)])⟩ l1 hLBound (by
          linarith [FurtherProperties.le_exp_sub_one (X + Fintype.card ι), (norm_nonneg a).trans (h a hHead).2])) alpha_add_three_le_two_pow_I_two⟩
theorem first_joint_of_inputs : FurtherProperties.boundedCoordinateWitness → polynomialMatrixSquareRoot → FurtherProperties.LinearDescentOfTrivialTorsionFiber := fun exceptionRateNNReal cf g => by
  obtain ⟨c₀, r, hExponentSpec, cf⟩ := cf (g + g)
  obtain ⟨M₀, m0, exceptionRateNNReal⟩ := exceptionRateNNReal (g * r)
  refine ⟨M₀, m0, fun M hM hd => ?_⟩
  obtain ⟨c₁, exceptionRateNNReal⟩ := exceptionRateNNReal M hM hd
  refine ⟨g * r + 1 + ((r + 2 + (3 * c₀ + 3 * (g + g) + 1)) * c₁ + 3) + (r * (g * (g + g)) + 2 + r) + 1,
    fun τ hτ τ' hτ' φ N B Λ hB ⟨hMatrixCondition, ⟨q₀, q0, hScaleCondition, hq⟩, hLatticeCondition, hLatticeAux⟩ hΛ
    ⟨n0, s, s0, hs⟩ => ?_⟩
  let ε : Fin (g * r) ≃ Fin g × Fin r := finProdFinEquiv.symm
  obtain ⟨F, hF : intToRat F = _⟩ := clear hq
  obtain ⟨F', hF'⟩ : ∃ F', F' = -(J (Fin g) ℤ * Fᵀ * J (Fin g) ℤ) := ⟨_, rfl⟩
  obtain ⟨h1, W, h2⟩ := dual_period_intertwine hτ.1 hτ'.1 (X := GaloisActionOnDomainPoints.hMem8 F) (Λ := (q₀ : ℂ) • Λ) (by
    rw [← complexMatrix_intCast, hF, complexMatrix_smul, Matrix.mul_smul, hΛ, Matrix.smul_mul, Rat.cast_natCast])
  rw [← Matrix.map_J _ (Int.castRingHom ℂ)] at h1
  replace h1 : GaloisActionOnDomainPoints.hMem8 F' * periodGraphInclusion τ' = periodGraphInclusion τ * ((q₀ : ℂ) • Λ)ᵀ := by rw [hF', map_neg, map_mul, map_mul]; exact h1
  have sp : ∀ x ∈ spectrum ℂ ((F' * F).map (Int.cast : ℤ → ℂ)), x.im = 0 ∧ 0 < x.re ∧ x.re ≤ (N ^ 3 : ℕ) := fun x hx => by
    obtain ⟨-, one_le_I_two, alpha_add_three_le_two_pow_I_two, -⟩ := (complex_structure_properties g).1 τ hτ
    obtain ⟨-, hOtherTauCondition, hOtherTauSpec, -⟩ := (complex_structure_properties g).1 τ' hτ'
    have c1 : GaloisActionOnDomainPoints.realSquareMatrix F * hcLe2 τ = hcLe2 τ' * GaloisActionOnDomainPoints.realSquareMatrix F := by rw [← toR_intCast_eq_real, hF, toR_smul, smul_mul_assoc, mul_smul_comm, hLatticeAux]
    have c2 : extendModuli τ * GaloisActionOnDomainPoints.realSquareMatrix (F' * F) = (GaloisActionOnDomainPoints.realSquareMatrix F)ᴴ * extendModuli τ' * GaloisActionOnDomainPoints.realSquareMatrix F := by
      rw [extendModuli, extendModuli, ← eq_neg_of_add_eq_zero_left one_le_I_two, ← eq_neg_of_add_eq_zero_left hOtherTauCondition, conjTranspose_eq_transpose_of_trivial,
        ← mul_assoc, ← transpose_mul, ← c1, transpose_mul, hF', map_mul, map_neg, map_mul, map_mul, realCast_J, intToReal_transpose]
      simp only [mul_assoc, neg_mul, mul_neg, ← mul_assoc (J (Fin g) ℝ) (J _ _), J_squared, neg_neg, one_mul]
    have hRealDetNeZero : (GaloisActionOnDomainPoints.realSquareMatrix F).det ≠ 0 := by
      rw [← toR_intCast_eq_real, hF, toR_smul, det_smul, show (toR φ).det = φ.det from ((Rat.castHom ℝ).map_det φ).symm]
      simp [hMatrixCondition, q0.ne']
    obtain ⟨k1_2, k2, hLower8⟩ := spec alpha_add_three_le_two_pow_I_two (c2 ▸ hOtherTauSpec.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.2
      ((isUnit_iff_isUnit_det _).2 hRealDetNeZero.isUnit))) x (by convert hx using 2; exact ofReal_realMatrix _)
    refine ⟨k1_2, k2, hLower8.trans ?_⟩
    have : (intToRat (F' * F)).trace = q₀ ^ 2 * symplecticTrace φ := by
      rw [hF', neg_mul, ← neg_one_smul ℤ, intToRat_smul, rat_matrix_mul, rat_matrix_mul, rat_matrix_mul, ratCast_transpose, intToRat_J, hF, symplecticTrace]
      simp
      ring
    rw [← toR_intCast_eq_real, ThetaAndLieBounds.T.trace_to_real2, this]
    have : (q₀ : ℚ) ^ 2 * symplecticTrace φ ≤ N ^ 2 * N := (mul_le_mul_of_nonneg_left hLatticeCondition (by positivity)).trans (by gcongr)
    exact_mod_cast this
  have hSpectrumNonzeroNormLe : ∀ x ∈ spectrum ℂ ((F' * F).map (Int.cast : ℤ → ℂ)), x ≠ 0 ∧ ‖x‖ ≤ (N ^ 3 : ℕ) := fun x hx => by
    obtain ⟨k1_2, k2, hLower8⟩ := sp x hx
    exact ⟨fun h => by simp [h] at k2, by rwa [← abs_re_eq_norm.2 k1_2, abs_of_pos k2]⟩
  obtain ⟨d1, -, d2⟩ := det_isIntegral_bound _ _ hSpectrumNonzeroNormLe subset_rfl
  obtain ⟨e1, e2⟩ := det_nonzero_bounded_of_spectrum _ (((q₀ : ℂ) • Λ)ᵀ * W) hSpectrumNonzeroNormLe fun x hx => by
    obtain ⟨v, v0, hEigenvectorEq⟩ := norm_charpoly_root_le.1 hx
    refine norm_charpoly_root_le.2 ⟨periodGraphInclusion τ *ᵥ v, fun h => v0 (funext fun i => by simpa [periodGraphInclusion] using congrFun h (.inr i)), ?_⟩
    change GaloisActionOnDomainPoints.hMem8 (F' * F) *ᵥ _ = _
    rw [mulVec_mulVec, map_mul, Matrix.mul_assoc, h2, ← Matrix.mul_assoc, h1, Matrix.mul_assoc, ← mulVec_mulVec, hEigenvectorEq, mulVec_smul]
  replace d2 := d2 (RingEquiv.refl ℂ)
  rw [← Int.cast_det, det_mul] at d1 d2
  have d3 : F'.det.natAbs ≤ (N ^ 3) ^ (g + g) := by
    refine (Int.natAbs_le_of_dvd_ne_zero (dvd_mul_right _ F.det) (by exact_mod_cast d1)).trans ?_
    rw [RingEquiv.refl_apply, Complex.norm_intCast, ← Int.cast_abs, ← Nat.cast_natAbs, Fintype.card_sum, Fintype.card_fin] at d2
    exact_mod_cast d2
  have d0 : F'.det ≠ 0 := fun h => d1 (by simp [h])
  let ρ := reindexAlgEquiv ℤ ℤ (finSumFinEquiv (m := g) (n := g))
  obtain ⟨T, q, hq, qc, t1, -, t2⟩ := cf (ρ (F' * F)) (N ^ 3) fun x hx =>
    sp x (AlgHom.spectrum_apply_subset (reindexAlgEquiv ℂ ℂ (finSumFinEquiv (m := g) (n := g))) _ hx)
  obtain ⟨α, a1, a2, a3, hAlphaSpec⟩ := exists_symplectic_map_tensorEmbed ε F F' hF' d0 h1 h2 e1 T hq t1 (by
    ext1 k l
    have := congrFun (congrFun t2 k) l
    rw [map_apply, Polynomial.aeval_algHom_apply, diagonal_apply] at this
    refine ρ.injective (this.trans ?_)
    rw [diagonal_apply]
    split_ifs
    exacts [(map_nsmul _ _ _).symm, (map_zero _).symm])
  obtain ⟨i₀, hi⟩ := Function.ne_iff.1 n0
  have dg : ∀ σ ∈ siegelProof g, ∀ i : LayeredIndex g M, thetaConstantAtLevel M (tensorEmbed ε ℂ σ) (fun j => i (hIdem4 ε j).1) = thetaConstantAtLevel M σ i ^ r := fun σ h i => by
    rw [theta_const_kronecker_prod ε h, ← Fin.prod_const]
    exact Finset.prod_congr rfl fun k _ => congrArg _ (funext fun j => by simp [valClosure])
  obtain ⟨-, t, t0, ht⟩ := (exceptionRateNNReal _ (tensor_embed_mem_siegel ε hτ).1 (r * B) _ (by positivity) (Nat.mul_pos hq (Int.natAbs_pos.2 d0))
    ⟨Function.ne_iff.2 ⟨_, (dg τ hτ i₀).trans_ne (pow_ne_zero r hi)⟩, s ^ r, pow_ne_zero r s0, fun c => by
      simpa [theta_const_kronecker_prod ε hτ, Finset.prod_mul_distrib] using
        abelianProd Finset.univ _ (fun _ => B) fun k _ => hs (valClosure (hIdem4 ε) c k)⟩).2 α a1 a2
  rw [a3] at ht
  generalize ((hMem8 α).toBlocks₂₁ * tensorEmbed ε ℂ τ + (hMem8 α).toBlocks₂₂).det = Δ at hAlphaSpec ht
  rw [det_transpose, det_smul, Fintype.card_fin] at hAlphaSpec
  have hNNonneg : (0 : ℝ) ≤ N := N.cast_nonneg
  have scaled_C_zero_add_beta_le_C_zero_aux : 2 ≤ B + N + 2 := by linarith
  have x1 := one_le_two.trans scaled_C_zero_add_beta_le_C_zero_aux
  have hCubeAddTwoLeBaseCube : (N : ℝ) ^ 3 + 2 ≤ (B + N + 2) ^ 3 := le_trans (by nlinarith [sq_nonneg (N : ℝ)])
    (pow_le_pow_left₀ (by positivity) (show (N : ℝ) + 2 ≤ B + N + 2 by linarith) 3)
  have hCombinedPowerBound : (g * r : ℕ) * (N ^ 3 : ℕ) + (r * B + (q * F'.det.natAbs : ℕ) + 2) ^ c₁ ≤
      (B + N + 2) ^ (g * r + 1 + ((r + 2 + (3 * c₀ + 3 * (g + g) + 1)) * c₁ + 3)) := by
    have hScaledDetLePow : ((q * F'.det.natAbs : ℕ) : ℝ) ≤ (B + N + 2) ^ (3 * c₀ + 3 * (g + g) + 1) := by
      refine le_trans (by exact_mod_cast Nat.mul_le_mul qc d3) (le_trans (b := (B + N + 2) ^ (3 * c₀ + 3 * (g + g))) ?_
        (pow_le_pow_right₀ x1 (Nat.le_succ _))) (b := ((N : ℝ) ^ 3 + 2) ^ c₀ * (N ^ 3) ^ (g + g))
      rw [pow_add _ (3 * c₀), pow_mul, pow_mul]
      gcongr
      linarith
    have hBaseLePow := le_self_pow₀ x1 (n := 3 * c₀ + 3 * (g + g) + 1) (by omega)
    have hLinearSumLePow : r * B + (q * F'.det.natAbs : ℕ) + 2 ≤ (B + N + 2) ^ (r + 2 + (3 * c₀ + 3 * (g + g) + 1)) := by
      refine le_trans ?_ (doubleCoverPoly _ _ scaled_C_zero_add_beta_le_C_zero_aux)
      rw [Nat.cast_add, Nat.cast_two]
      nlinarith [mul_le_mul_of_nonneg_left (show B ≤ _ from le_trans (by linarith) hBaseLePow) (r.cast_nonneg (α := ℝ))]
    have hPoweredSumLePow := (pow_le_pow_left₀ (by positivity) hLinearSumLePow c₁).trans ((pow_mul _ _ _).ge.trans (pow_le_pow_right₀ x1 (Nat.le_add_right _ 3)))
    have hCubicTermLePow := hCubeAddTwoLeBaseCube.trans (pow_le_pow_right₀ x1 (Nat.le_add_left 3 ((r + 2 + (3 * c₀ + 3 * (g + g) + 1)) * c₁)))
    refine le_trans ?_ (doubleCoverPoly _ _ scaled_C_zero_add_beta_le_C_zero_aux)
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, Nat.cast_pow]
    exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)) hPoweredSumLePow
  obtain ⟨s', hs'⟩ := IsAlgClosed.exists_pow_nat_eq (t * Δ * q₀ ^ (g * r)) hExponentSpec
  have hDeltaNeZero : Δ ≠ 0 := fun h => pow_ne_zero r e1 (by rw [← hAlphaSpec, h]; simp)
  refine ⟨Function.ne_iff.2 ⟨.inl i₀, pow_ne_zero 2 hi⟩, s', fun h => ?_, fun i => mono (of_pow2 (B := (g * r : ℕ) * (N ^ 3 : ℕ) + (r * (g * (g + g)) : ℕ) +
    (2 : ℕ) + (r * B + (q * F'.det.natAbs : ℕ) + 2) ^ c₁) hExponentSpec (by positivity) ?_) (le_of_eq_of_le (by push_cast; ring) (add_le_pow_succ4 scaled_C_zero_add_beta_le_C_zero_aux hCombinedPowerBound _))⟩
  · rw [h, zero_pow hExponentSpec.ne'] at hs'
    exact absurd hs'.symm (by simp [t0, hDeltaNeZero, q0.ne'])
  rw [mul_pow, hs']
  obtain i | i := i
  · convert mul (mono (B' := (g * r : ℕ) * (N ^ 3 : ℕ) + (r * (g * (g + g)) : ℕ) + (2 : ℕ))
      (natPow_isBoundedAlgebraic q₀ (g * r)) ?_) (ht (.inr fun j => i (hIdem4 ε j).1)) using 1
    · rw [Sum.elim_inl, Sum.elim_inr, dg τ hτ]
      ring
    · exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (by
        exact_mod_cast hScaleCondition.trans (Nat.le_self_pow three_ne_zero N)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  · convert mul (of_pow2 (B := (g * r : ℕ) * (N ^ 3 : ℕ) + (r * (g * (g + g)) : ℕ)) two_pos (by positivity)
      (hAlphaSpec.symm ▸ mono (pow e2 r) ?_))
      (ht (.inl fun j => i (hIdem4 ε j).1)) using 1
    · rw [Sum.elim_inl, Sum.elim_inr, dg τ' hτ']
      ring
    · simp only [Fintype.card_sum, Fintype.card_fin]
      exact le_of_eq (by push_cast; ring)
end PureShimura2.SubdataAndModularForms.T.H
