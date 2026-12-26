/- Reading edition
Transfers real bracket relations to complexified adjoint commutators, shows adjoint
matrices are Killing-antisymmetric under conjugate transpose, and derives the Galois
equivariance of theta ratios.
-/

import P.PureShimura.T.TruncatedExponentialDeterminants
import P.PureShimura.C.ComplexStructureProjectors
import P.PureShimura.S.Sl2FrameCoordinatesAndEigenvalues

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace PureShimura2.L
open Matrix Complex Finset
variable {n : ℕ} {L : LieLattice2 n} {y u v w : Fin n → ℝ}

theorem ad_commutator_of_bracket (e : ad L ℝ u *ᵥ v = w) : ad L ℂ (permutationTags u) * ad L ℂ (permutationTags v) - ad L ℂ (permutationTags v) * ad L ℂ (permutationTags u) = ad L ℂ (permutationTags w) := by
  rw [← ad_bracket_eq_commutator, ← e, complexify_mulVec2, ad_complexify u]
theorem ad_commutator_of_bracket_neg (e : ad L ℝ u *ᵥ v = -w) : ad L ℂ (permutationTags u) * ad L ℂ (permutationTags v) - ad L ℂ (permutationTags v) * ad L ℂ (permutationTags u) = -ad L ℂ (permutationTags w) := by
  rw [ad_commutator_of_bracket e, ← ad_neg]; exact congrArg _ (funext fun _ => ofReal_neg _)
theorem commute_ad_of_bracket_zero (e : ad L ℝ u *ᵥ v = 0) : Commute (ad L ℂ (permutationTags u)) (ad L ℂ (permutationTags v)) := sub_eq_zero.1 ((ad_commutator_of_bracket e).trans ad_zero)
theorem trace_ad_sq_mul_eq_zero (h : y ∈ periodPoints2 L) (a b : Fin n → ℂ) : (ad L ℂ a * (ad L ℂ a * ad L ℂ b)).trace = 0 := by
  have i := (killing_det_ne_zero (R := ℂ) h).isUnit
  have e : (ad L ℂ a * (ad L ℂ a * ad L ℂ b))ᵀ * killingMatrix2 L ℂ = -(killingMatrix2 L ℂ * (ad L ℂ b * ad L ℂ a * ad L ℂ a)) := by
    rw [transpose_mul, transpose_mul]
    linear_combination (norm := noncomm_ring) (ad L ℂ b)ᵀ * (ad L ℂ a)ᵀ * ad_skew_killing a - (ad L ℂ b)ᵀ * ad_skew_killing a * ad L ℂ a +
      ad_skew_killing b * ad L ℂ a * ad L ℂ a
  have := congrArg (fun M => (M * (killingMatrix2 L ℂ)⁻¹).trace) e
  simp only [mul_nonsing_inv_cancel_right _ _ i, trace_transpose, neg_mul, trace_neg] at this
  rw [trace_mul_comm _ (killingMatrix2 L ℂ)⁻¹, nonsing_inv_mul_cancel_left _ _ i, mul_assoc, trace_mul_comm (ad L ℂ b), mul_assoc] at this
  exact CharZero.eq_neg_self_iff.1 this
theorem conjTranspose_truncExp_killing {X Y K : Matrix (Fin n) (Fin n) ℂ} (e : Yᴴ * K = -(K * X)) : (quadraticExp Y)ᴴ * K = K * quadraticExp (-X) := by
  simp only [quadraticExp, pow_two, conjTranspose_add, conjTranspose_one, conjTranspose_smul, conjTranspose_mul, star_inv₀, star_ofNat]
  linear_combination (norm := (simp only [posProj, negProj, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) e + (2 : ℂ)⁻¹ • (Yᴴ * e - e * X)
theorem ad_conjTranspose_killing_antisymm (u : Fin n → ℝ) : (ad L ℂ (permutationTags u))ᴴ * killingMatrix2 L ℂ = -(killingMatrix2 L ℂ * ad L ℂ (permutationTags u)) := by
  rw [← ad_transpose_killing, ad_complexify]
  exact congrArg (· * _) (Matrix.ext fun _ _ => conj_ofReal _)

theorem galois_equiv_theta_ratios : Lie.GaloisEquivThetaRatios := by
  rintro n L y h b - s t c ⟨f1, f2, hMonoElt, -⟩ B hB
  simp only [Lie.monoElt] at hMonoElt
  have hAdYSqNeg : ∀ a, ad L ℝ y *ᵥ ad L ℝ y *ᵥ c a = -c a := fun a => isOdd_iff_ad_sq.1 (mem_pp_iff.1 (f2 a).2.2.1)
  have hAdCAdYZero : ∀ a b, a ≠ b → ad L ℝ (c a) *ᵥ ad L ℝ y *ᵥ c b = 0 := fun a b d => by
    rw [ad_mul_vec_antisymm y, mulVec_neg, (hMonoElt a b d).2, neg_zero]
  have hAdYCCommute : ∀ a b, a ≠ b → ad L ℝ (ad L ℝ y *ᵥ c a) *ᵥ ad L ℝ y *ᵥ c b = 0 := fun a b d => by
    have := base_scale_input (L := L) y (c a) (ad L ℝ y *ᵥ c b)
    rwa [hAdCAdYZero a b d, hAdYSqNeg, mulVec_neg, (hMonoElt a b d).1, mulVec_zero, neg_zero, add_zero, eq_comm] at this
  have hBracketOnC : ∀ a, ad L ℝ (ad L ℝ (c a) *ᵥ ad L ℝ y *ᵥ c a) *ᵥ c a = -(ad L ℝ y *ᵥ c a) := fun a => by
    rw [ad_mul_vec_antisymm, ad_mul_vec_antisymm y, mulVec_neg, mulVec_neg, mulVec_mulVec, mulVec_mulVec, ← pow_three', (f2 a).2.2.2]
  have hBracketOnAdYC : ∀ a, ad L ℝ (ad L ℝ (c a) *ᵥ ad L ℝ y *ᵥ c a) *ᵥ ad L ℝ y *ᵥ c a = c a := fun a => by
    rw [base_scale_input, hBracketOnC, ad_mul_vec_antisymm _ y, base_scale_input y (c a), ad_mulVec_self, mulVec_neg, hAdYSqNeg, mulVec_neg, ad_mulVec_self]
    simp [ad_zero]
  have tr : ∀ a, (ad L ℂ (permutationTags y) * ad L ℂ (permutationTags (ad L ℝ (c a) *ᵥ ad L ℝ y *ᵥ c a))).trace = (c a ⬝ᵥ killingMatrix2 L ℝ *ᵥ c a : ℝ) := fun a => by
    have k1_2 := killing_ad_mulVec_left (L := L) (c a) y (ad L ℝ y *ᵥ c a)
    rw [ad_mul_vec_antisymm (c a) y, neg_dotProduct, neg_inj, killing_ad_mulVec_left, hAdYSqNeg, mulVec_neg, dotProduct_neg, neg_neg, killing_eq_trace_ad_mul y] at k1_2
    rw [k1_2]
    generalize ad L ℝ (c a) *ᵥ ad L ℝ y *ᵥ c a = k
    simp [ad_complexify, trace, mul_apply]
  have g := (HermitianTransfer.FrameCompactness.blockMinGram hB).isUnit
  obtain ⟨k, k1_2, hkSpec⟩ := det_compressed_truncExp_product (H := iSmulAd L (permutationTags y)) (X := fun a => ad L ℂ (permutationTags (c a)) - I • ad L ℂ (permutationTags (ad L ℝ y *ᵥ c a)))
    (Y := fun a => ad L ℂ (permutationTags (c a)) + I • ad L ℂ (permutationTags (ad L ℝ y *ᵥ c a)))
    (h := fun a => (2 * I) • ad L ℂ (permutationTags (ad L ℝ (c a) *ᵥ ad L ℝ y *ᵥ c a))) (tripotent_of_mem_period h)
    ((HermitianTransfer.FrameCompactness.projector_eq_frame_formula hB).symm.trans (by rw [negProj, iad_sq_eq_neg_ad_sq, iSmulAd, ad_complexify, pow_two]; rfl))
    (by rw [Matrix.mul_assoc, nonsing_inv_mul _ g])
    (fun a => mem_lowerEigenspace_iff.2 (by
      rw [iSmulAd]
      linear_combination (norm := (simp only [posProj, negProj, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module))
        I • ad_commutator_of_bracket (L := L) (u := y) (v := c a) rfl - (I * I) • ad_commutator_of_bracket_neg (hAdYSqNeg a) + I_mul_I • ad L ℂ (permutationTags (c a))))
    (fun a => mem_lowerEigenspace_iff.2 (by
      rw [iSmulAd]
      linear_combination (norm := (simp only [posProj, negProj, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module))
        -(I • ad_commutator_of_bracket (L := L) (u := y) (v := c a) rfl) - (I * I) • ad_commutator_of_bracket_neg (hAdYSqNeg a) + I_mul_I • ad L ℂ (permutationTags (c a))))
    (fun a => by
      constructor
      · linear_combination (norm := (simp only [posProj, negProj, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module))
          (2 * I) • ad_commutator_of_bracket (L := L) (u := c a) (v := ad L ℝ y *ᵥ c a) rfl
      · linear_combination (norm := (simp only [posProj, negProj, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module))
          (2 * I) • ad_commutator_of_bracket_neg (hBracketOnC a) + (2 * I * I) • ad_commutator_of_bracket (hBracketOnAdYC a) + (2 * I_mul_I) • ad L ℂ (permutationTags (c a)))
    fun a b d => by
      have hAdCCommute := commute_ad_of_bracket_zero (hMonoElt a b d).1
      have hAdYSmulRight := (commute_ad_of_bracket_zero (hAdCAdYZero a b d)).smul_right I
      have hAdYSmulLeft := (commute_ad_of_bracket_zero (hAdCAdYZero b a d.symm)).symm.smul_left I
      have hAdYSmulBoth := ((commute_ad_of_bracket_zero (hAdYCCommute a b d)).smul_left I).smul_right I
      exact ⟨(hAdCCommute.sub_left hAdYSmulLeft).sub_right (hAdYSmulRight.sub_left hAdYSmulBoth), (hAdCCommute.add_left hAdYSmulLeft).add_right (hAdYSmulRight.add_left hAdYSmulBoth),
        (hAdCCommute.sub_left hAdYSmulLeft).add_right (hAdYSmulRight.sub_left hAdYSmulBoth)⟩
  have hQuadraticFormEqK : ∀ a, c a ⬝ᵥ killingMatrix2 L ℝ *ᵥ c a = k a := fun a => ofReal_injective (by
    rw [ofReal_natCast, ← k1_2, ← tr]
    simp only [negProj, iSmulAd, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, trace_smul, trace_sub, trace_ad_sq_mul_eq_zero h, smul_eq_mul]
    linear_combination (ad L ℂ (permutationTags y) * ad L ℂ (permutationTags (ad L ℝ (c a) *ᵥ ad L ℝ y *ᵥ c a))).trace * I_mul_I)
  have cs : ∀ f : Fin s → Fin n → ℝ, ∑ a, (t a : ℂ) • ad L ℂ (permutationTags (f a)) = ad L ℂ (permutationTags (∑ a, t a • f a)) := fun f => by
    simp only [← ad_smul, ← ad_sum]
    exact congrArg _ (funext fun i => by simp [permutationTags])
  replace hkSpec := hkSpec (fun a => t a) univ
  simp only [smul_sub, smul_add, sum_sub_distrib, sum_add_distrib, smul_comm _ I, ← smul_sum, cs, ← mulVec_smul,
    ← mulVec_sum, ← f1] at hkSpec
  have e : Lie.truncatedExp L (Lie.residue_partition_sum_mem L y b) = quadraticExp (ad L ℂ (permutationTags b) + I • ad L ℂ (permutationTags (ad L ℝ y *ᵥ b))) := by
    rw [← ad_smul, ← ad_add]; rfl
  simp only [hQuadraticFormEqK, Real.rpow_natCast]
  push_cast
  rw [e, ← hkSpec, mul_comm, ← det_mul, conjTranspose_mul, Matrix.mul_assoc (of B)ᴴ (quadraticExp _)ᴴ,
    conjTranspose_truncExp_killing (X := ad L ℂ (permutationTags b) - I • ad L ℂ (permutationTags (ad L ℝ y *ᵥ b))) (by
      rw [conjTranspose_add, conjTranspose_smul, add_mul, smul_mul_assoc, ad_conjTranspose_killing_antisymm, ad_conjTranspose_killing_antisymm, mul_sub, mul_smul_comm, star_def, conj_I]
      module), Matrix.mul_assoc (_ * _)⁻¹, Matrix.mul_assoc (_ * _)⁻¹, mul_nonsing_inv_cancel_left _ _ g]
  simp only [Matrix.mul_assoc]

end PureShimura2.L
