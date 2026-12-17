/- Reading edition
Defines norms adapted to the Hodge metric and Killing form, proves their existence, and
expresses distances between shifted block points and the base through weighted sums.
-/

import P.PureShimura.R.ReductionCellsPeakFormsAndFourierVanishing
import P.PureShimura.P.PositiveDefiniteNormAndProductEstimates
import P.PureShimura.M.MatrixExponentialEigenTools
import P.PureShimura.G.GramFactorContinuityAndBounds
import P.PureShimura.D.DomainCayleySurjectivity
import P.PureShimura.S.Sl2FrameCoordinatesAndEigenvalues
import P.PureShimura.C.ComplexifiedAdjointKillingIdentities

set_option autoImplicit false
noncomputable section
namespace PureShimura2.GrowthHypothesis
open Matrix Complex Finset PureShimura2.L
open SubdataAndModularForms (hPolar domainSeparation rho2 ModelDimensionFormula NumericalBounds)
open EntrywiseAnalyticAt (tensor2)
open NormedSpace (exp)

section
variable {n : ℕ} {L : LieLattice2 n} {y b : Vec2 n ℝ} {N : Seminorm ℝ (Vec2 n ℝ)}
variable (L) in
structure IsPlaneNorm (y : Vec2 n ℝ) (N : Seminorm ℝ (Vec2 n ℝ)) : Prop where
  sq : ∀ v, N v ^ 2 = v ⬝ᵥ extendModuli L y *ᵥ v
  cs : ∀ u v, |u ⬝ᵥ extendModuli L y *ᵥ v| ≤ N u * N v
  z : ∀ v, N v ≤ 0 → v = 0
  monoElt : ∀ v w, N (ad L ℝ v *ᵥ w) ≤ N v * N w
  kl : ∀ u v, |u ⬝ᵥ killingMatrix2 L ℝ *ᵥ v| ≤ N u * N v
  J : ∀ w, N (ad L ℝ y *ᵥ w) ≤ N w
  pp : ∀ v, weightAt L y v → N (ad L ℝ v *ᵥ y) = N v ∧ N v ^ 2 = v ⬝ᵥ killingMatrix2 L ℝ *ᵥ v
  top : ∀ v, (∀ w, N (ad L ℝ v *ᵥ w) ≤ N w) → N v ^ 2 ≤ n
  cellsFromWires : ∀ v w, weightAt L y v → weightAt L y w → 2 * N (ad L ℝ v *ᵥ w) ^ 2 ≤ N v ^ 2 * N w ^ 2
theorem dot_extendModuli_mulVec_eq (u v : Vec2 n ℝ) : u ⬝ᵥ extendModuli L y *ᵥ v = -(u ⬝ᵥ killingMatrix2 L ℝ *ᵥ twistMatrix L y *ᵥ v) := by
  rw [mulVec_mulVec, ← dotProduct_neg, ← neg_mulVec, extendModuli]
theorem le_of_sq_le_sq_nonneg4 {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (z : 0 ≤ b := by positivity) : a ≤ b := (abs_le_of_sq_le_sq' h z).2
theorem ad_transpose_metric (h : y ∈ periodPoints2 L) (v : Vec2 n ℝ) : (ad L ℝ v)ᵀ * extendModuli L y = extendModuli L y * ad L ℝ (-(twistMatrix L y *ᵥ v)) := by
  rw [extendModuli, mul_neg, ← mul_assoc, ad_transpose_killing, ad_neg, neg_mul, neg_neg, neg_mul_neg, mul_assoc, mul_assoc, isAut_involution h.1, encoding_of_combined_input h]
theorem exists_plane_norm (h : y ∈ periodPoints2 L) : ∃ N, IsPlaneNorm L y N := by
  obtain ⟨N, n1, hNormProperty, hNormBound⟩ := exists_seminorm_of_posDef (hodgeMetric_posDef2 h)
  have kl : ∀ u v, |u ⬝ᵥ killingMatrix2 L ℝ *ᵥ v| ≤ N u * N v := fun u v => by
    have := hNormProperty u (twistMatrix L y *ᵥ v)
    rwa [dot_extendModuli_mulVec_eq, encoding_of_combined_input h, abs_neg, (pow_left_inj₀ (apply_nonneg N (twistMatrix L y *ᵥ v)) (apply_nonneg N v) two_ne_zero).1 (by
      rw [n1, n1, dot_extendModuli_mulVec_eq, dot_extendModuli_mulVec_eq, encoding_of_combined_input h, killing_symm])] at this
  have j : ∀ w, N (ad L ℝ y *ᵥ w) ^ 2 = -(w ⬝ᵥ extendModuli L y *ᵥ ad L ℝ y *ᵥ ad L ℝ y *ᵥ w) := fun w => by
    rw [n1, adjoin_eq_ev (ad_transpose_metric h y), involution_mulVec_self, ad_neg, neg_mulVec, mulVec_neg, dotProduct_neg]
  have hNormSqEqKilling : ∀ v, weightAt L y v → N v ^ 2 = v ⬝ᵥ killingMatrix2 L ℝ *ᵥ v := fun v p => by rw [n1, dot_extendModuli_mulVec_eq, p, mulVec_neg, dotProduct_neg, neg_neg]
  refine ⟨N, n1, hNormProperty, fun v l => by_contra fun o => ?_, fun v w => le_of_sq_le_sq_nonneg4 ?_, kl, fun w => le_of_sq_le_sq_nonneg4 ?_, fun v p => ⟨?_, hNormSqEqKilling v p⟩,
    fun v l => ?_, fun v w p q => ?_⟩
  · have : 0 < v ⬝ᵥ _ := (hodgeMetric_posDef2 h).dotProduct_mulVec_pos o
    rw [← n1, le_antisymm l (apply_nonneg N v)] at this
    simp at this
  · have := (hNormBound _ _ (ad_transpose_metric h (-(twistMatrix L y *ᵥ v)))).1 w
    rwa [mulVec_neg, encoding_of_combined_input h, neg_neg, ← killing_eq_trace_ad_mul, mulVec_neg, dotProduct_neg, ← dot_extendModuli_mulVec_eq, ← n1, ← mul_pow] at this
  · have a := dot_extendModuli_mulVec_eq (L := L) (y := y) w (twistMatrix L y *ᵥ w)
    rw [encoding_of_combined_input h, twistMatrix, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, mulVec_add, mulVec_smul, dotProduct_add,
      dotProduct_smul, smul_eq_mul, ← n1] at a
    linarith [j w, (abs_le.1 (kl w w)).2]
  · refine (pow_left_inj₀ (apply_nonneg N _) (apply_nonneg N v) two_ne_zero).1 ?_
    rw [ad_mul_vec_antisymm, map_neg_eq_map, j, isOdd_iff_ad_sq.1 p, mulVec_neg, dotProduct_neg, neg_neg, n1]
  · have := (hNormBound _ _ (ad_transpose_metric h v)).2 l
    rwa [← killing_eq_trace_ad_mul, killing_symm, mulVec_neg, dotProduct_neg, ← dot_extendModuli_mulVec_eq, ← n1] at this
  · have a := p.lower_left_trace_eq_zero h
    have t := involution_mul_self h.1
    have := (hNormBound ((1 - twistMatrix L y) * ad L ℝ v) (ad L ℝ v * (1 - twistMatrix L y)) (by
      rw [transpose_mul, ← mul_assoc (extendModuli L y), ← p.sym h, transpose_sub, transpose_one, extendModuli]
      linear_combination (norm := noncomm_ring) (ad L ℝ v)ᵀ * involution_transpose_killing h * twistMatrix L y)).1 w
    rw [show ad L ℝ v * (1 - twistMatrix L y) * ((1 - twistMatrix L y) * ad L ℝ v) = ad L ℝ v * ad L ℝ v + ad L ℝ v * ad L ℝ v +
      (ad L ℝ v * (ad L ℝ v * twistMatrix L y) - ad L ℝ v * twistMatrix L y * ad L ℝ v) by
        linear_combination (norm := noncomm_ring) ad L ℝ v * t * ad L ℝ v - ad L ℝ v * a, trace_add, trace_add, trace_sub,
      trace_mul_comm _ (_ * twistMatrix L y), ← killing_eq_trace_ad_mul, ← hNormSqEqKilling v p, ← mulVec_mulVec, sub_mulVec, one_mulVec, q, sub_neg_eq_add, ← two_smul ℝ,
      mulVec_smul, map_smul_eq_mul, Real.norm_two] at this
    linarith
theorem IsPlaneNorm.composeLeft (m : IsPlaneNorm L y N) (x v : Vec2 n ℝ) : v ⬝ᵥ extendModuli L x *ᵥ v ≤ (1 + N (x - y)) ^ 4 * N v ^ 2 := by
  obtain ⟨d, rfl⟩ : ∃ d, x = y + d := ⟨x - y, by simp⟩
  have e : twistMatrix L (y + d) *ᵥ v = twistMatrix L y *ᵥ v + (2 : ℝ) • (ad L ℝ y *ᵥ ad L ℝ d *ᵥ v + ad L ℝ d *ᵥ ad L ℝ y *ᵥ v +
      ad L ℝ d *ᵥ ad L ℝ d *ᵥ v) := by
    simp only [twistMatrix, ad_add, pow_two, add_mulVec, smul_mulVec, ← mulVec_mulVec, mulVec_add]; module
  have d0 := apply_nonneg N d
  have v0 := apply_nonneg N v
  have a := (neg_le_abs _).trans ((m.kl v _).trans (mul_le_mul_of_nonneg_left ((map_add_le_add N _ _).trans (add_le_add
    ((map_add_le_add N _ _).trans (add_le_add ((m.J _).trans (m.monoElt d v)) ((m.monoElt d _).trans (mul_le_mul_of_nonneg_left (m.J v) d0))))
    ((m.monoElt d _).trans (mul_le_mul_of_nonneg_left (m.monoElt d v) d0)))) v0))
  rw [add_sub_cancel_left, dot_extendModuli_mulVec_eq, e, mulVec_add, dotProduct_add, neg_add, ← dot_extendModuli_mulVec_eq, ← m.sq, mulVec_smul, dotProduct_smul, smul_eq_mul]
  nlinarith [mul_nonneg (sq_nonneg (N v * N d)) (show 0 ≤ 4 + 4 * N d + N d ^ 2 by positivity)]
theorem shifted_block_identity2 (k : b ∈ shiftedVertexProduct L y) : twistedBlock L y b - y - ad L ℝ b *ᵥ (twistedBlock L y b - y) = (2 : ℝ) • ad L ℝ b *ᵥ y := by
  have := (cayley_eq_iff (z := y) k).1 rfl
  rw [sub_mulVec, add_mulVec, one_mulVec, one_mulVec] at this
  rw [mulVec_sub]; linear_combination (norm := module) this
theorem IsPlaneNorm.residue_partition_sum_mem (m : IsPlaneNorm L y N) (h : y ∈ periodPoints2 L) (p : weightAt L y b) :
    ‖star (Lie.residue_partition_sum_mem L y b) ⬝ᵥ (extendModuli L y).map ofReal *ᵥ Lie.residue_partition_sum_mem L y b‖ = 2 * N b ^ 2 := by
  have e : ∀ u v, star (permutationTags u) ⬝ᵥ (extendModuli L y).map ofReal *ᵥ permutationTags v = (u ⬝ᵥ extendModuli L y *ᵥ v : ℝ) := fun u v => by
    rw [← complexify_mulVec2]; simp [permutationTags, dotProduct]
  have s : ∀ u v, u ⬝ᵥ extendModuli L y *ᵥ v = v ⬝ᵥ extendModuli L y *ᵥ u := fun u v => by
    rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm, show (extendModuli L y)ᵀ = _ from (hodgeMetric_posDef2 h).1]
  have j : N (ad L ℝ y *ᵥ b) = N b := by rw [ad_mul_vec_antisymm, map_neg_eq_map, (m.pp b p).1]
  refine (congrArg norm ?_).trans (Complex.norm_of_nonneg (by positivity))
  simp only [Lie.residue_partition_sum_mem, Lie.monoElt, star_add, star_smul, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, e, s b (_ *ᵥ b), ← m.sq, j, smul_eq_mul, star_def, conj_I]
  push_cast
  linear_combination -(N b : ℂ) ^ 2 * I_mul_I
theorem IsPlaneNorm.survives (m : IsPlaneNorm L y N) (h : y ∈ periodPoints2 L) (k : b ∈ shiftedVertexProduct L y) {s : ℕ} {t : Fin s → ℝ} {c} (f : Lie.OrthogonalTripotentDecomposition L y b t c)
    (l : ∀ a, 1 - t a ^ 2 ≠ 0) : (∀ a, 2 ≤ N (c a) ^ 2) ∧ ∑ a, N (c a) ^ 2 ≤ n ∧ N (twistedBlock L y b - y) ^ 2 =
      ∑ a, 4 * (t a ^ 2 / (1 - t a ^ 2)) * (1 + 2 * (t a ^ 2 / (1 - t a ^ 2))) * N (c a) ^ 2 ∧
      (twistedBlock L y b - y) ⬝ᵥ extendModuli L y *ᵥ y = ∑ a, 2 * (t a ^ 2 / (1 - t a ^ 2)) * N (c a) ^ 2 := by
  have p : ∀ a, weightAt L y (c a) := fun a => mem_pp_iff.1 (f.pos a).2.2.1
  obtain ⟨u, hu⟩ : ∃ u : Fin s → Vec2 n ℝ, ∀ a, ad L ℝ (c a) *ᵥ y = u a := ⟨_, fun _ => rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : Fin s → Vec2 n ℝ, ∀ a, ad L ℝ (c a) *ᵥ u a = w a := ⟨_, fun _ => rfl⟩
  have h3 : ∀ a, ad L ℝ (c a) *ᵥ w a = u a := fun a => by
    rw [← hw, ← hu, mulVec_mulVec, mulVec_mulVec, ← pow_three', (f.pos a).2.2.2]
  have o : ∀ a a', a' ≠ a → ad L ℝ (c a') *ᵥ u a = 0 ∧ ad L ℝ (c a') *ᵥ w a = 0 := fun a a' d => by
    have : ad L ℝ (c a') *ᵥ u a = 0 := hu a ▸ (f.kernel_iff_of_simple_factors _ _ d).2
    exact ⟨this, by rw [← hw, base_scale_input, this, show ad L ℝ (c a') *ᵥ c a = 0 from (f.kernel_iff_of_simple_factors _ _ d).1]; simp [ad_zero]⟩
  have A : ∀ v, ad L ℝ b *ᵥ v = ∑ a, t a • ad L ℝ (c a) *ᵥ v := fun v => by
    simp only [f.sum, ad_sum, sum_mulVec, ad_smul, smul_mulVec]
  have IsIntegralAutomorph : ∀ a, ad L ℝ b *ᵥ u a = t a • w a := fun a => by
    rw [A, sum_eq_single a (fun a' _ d => by rw [(o _ _ d).1, smul_zero]) (by simp), hw]
  have expressionSubmodule : ∀ a, ad L ℝ b *ᵥ w a = t a • u a := fun a => by
    rw [A, sum_eq_single a (fun a' _ d => by rw [(o _ _ d).2, smul_zero]) (by simp), h3]
  have nu : ∀ a, u a ⬝ᵥ extendModuli L y *ᵥ u a = N (c a) ^ 2 := fun a => by rw [← m.sq, ← hu, (m.pp _ (p a)).1]
  have hPairingAd : ∀ a v, w a ⬝ᵥ extendModuli L y *ᵥ v = u a ⬝ᵥ extendModuli L y *ᵥ ad L ℝ (c a) *ᵥ v := fun a v => by rw [← hw, adjoin_eq_ev ((p a).sym h)]
  have uy : ∀ a, u a ⬝ᵥ extendModuli L y *ᵥ y = 0 := fun a => by
    have := killing_ad_mulVec_left (L := L) (c a) y y
    rw [hu, killing_symm y] at this
    rw [dot_extendModuli_mulVec_eq, involution_mulVec_self]; linarith
  have hPairingEqNormSq : ∀ a, w a ⬝ᵥ extendModuli L y *ᵥ y = N (c a) ^ 2 := fun a => by rw [hPairingAd, hu, nu]
  have d : twistedBlock L y b - y = ∑ a, (2 * t a / (1 - t a ^ 2)) • (u a + t a • w a) := sub_eq_of_eq_add' ((cayley_eq_iff k).2 (by
    have : ∀ a, (1 - ad L ℝ b) *ᵥ (2 * t a / (1 - t a ^ 2)) • (u a + t a • w a) = (2 : ℝ) • t a • u a := fun a => by
      have := l a
      rw [mulVec_smul, sub_mulVec, one_mulVec, mulVec_add, mulVec_smul, IsIntegralAutomorph, expressionSubmodule]
      match_scalars <;> field_simp <;> ring
    simp only [mulVec_add (1 - _) y, mulVec_sum, this, ← smul_sum]
    simp only [← hu, ← A, sub_mulVec, add_mulVec]; module)).symm
  refine ⟨fun a => ?_, ?_, ?_, ?_⟩
  · have := m.cellsFromWires _ (u a) (p a) (by rw [← hu, ad_mul_vec_antisymm, ← mulVec_neg]; exact isOdd_ad_self h _)
    rw [hw, m.sq (w a), hPairingAd, h3, m.sq (u a), nu] at this
    exact le_of_mul_le_mul_right this (pow_pos (lt_of_not_ge fun z => (f.pos a).2.1 (m.z _ z)) 2)
  · have e : N (∑ a, w a) ^ 2 = ∑ a, N (c a) ^ 2 := by
      rw [m.sq, sum_dotProduct]
      exact sum_congr rfl fun a _ => by rw [hPairingAd, mulVec_sum (ad _ _ _), sum_eq_single a (fun a' _ d => (o _ _ d.symm).2) (by simp), h3, nu]
    have := (le_abs_self _).trans (m.cs (∑ a, w a) y)
    simp only [sum_dotProduct, hPairingEqNormSq] at this
    nlinarith [m.top y m.J, sq_nonneg (N (∑ a, w a) - N y)]
  · rw [m.sq]
    nth_rw 1 [d]
    rw [sum_dotProduct]
    refine sum_congr rfl fun a _ => ?_
    have e := congrArg (((1 + t a ^ 2) • u a + (2 * t a) • w a) ⬝ᵥ extendModuli L y *ᵥ ·) (shifted_block_identity2 k)
    generalize twistedBlock L y b - y = d at e ⊢
    simp only [mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, ← adjoin_eq_ev (k.1.sym h), mulVec_add, IsIntegralAutomorph, expressionSubmodule, add_dotProduct,
      smul_dotProduct, uy, hPairingEqNormSq, smul_eq_mul] at e ⊢
    have := l a
    field_simp
    linear_combination 2 * t a * e
  · simp only [d, sum_dotProduct, smul_dotProduct, add_dotProduct, uy, hPairingEqNormSq, smul_eq_mul]
    exact sum_congr rfl fun a _ => by ring
end

variable {D : Datum2} {x y : Vec2 D.n ℝ}
open EntrywiseAnalyticAt.P in
theorem blockMinGram_twistedBlock_eq_prod {b : Vec2 D.n ℝ} (h : b ∈ Lie.boundedDomain D.L D.y₀) {s : ℕ} {t : Fin s → ℝ} {c} (f : Lie.OrthogonalTripotentDecomposition D.L D.y₀ b t c)
    (q : ∀ i, 0 < 1 - t i ^ 2) : EntrywiseAnalyticAt.blockMinGram D (twistedBlock D.L D.y₀ b) = ∏ a, (1 - t a ^ 2) ^ (c a ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ c a) := by
  obtain ⟨B, hB⟩ := eventual_base_mem (D := D)
  have e := galois_equiv_theta_ratios _ D.L _ D.mem b h s t c f B hB
  have a := det_lift_mul_gram hB (degree4 D (Lie.truncatedExp D.L (Lie.residue_partition_sum_mem D.L D.y₀ b)) * Lie.truncatedExp D.L (Lie.residue_partition_sum_mem D.L D.y₀ b))
  rw [Matrix.mul_assoc (degree4 _ _), ← Matrix.mul_assoc _ (degree4 _ _), Matrix.mul_assoc _ _ (degree4 _ _),
    show ∀ M, killingMatrix2 D.L ℂ * degree4 D M = Mᴴ * killingMatrix2 D.L ℂ from fun M => mul_nonsing_inv_cancel_left _ _ isUnit_killingMatrix_det,
    ← Matrix.mul_assoc (of B)ᴴ, ← conjTranspose_mul, e] at a
  rw [blockMinGram_eq, E, coord_cayley_eq_residue D.mem ((lie_ball_eq_shifted D.mem).le h)]
  refine (congrArg norm (mul_right_cancel₀ (HermitianTransfer.FrameCompactness.blockMinGram hB) a)).trans ?_
  rw [norm_real, Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => (Real.rpow_pos_of_pos (q i) _).le)]
theorem exists_shift_eq (hx : x ∈ D.X) (hy : y ∈ D.X) : ∃ b ∈ shiftedVertexProduct D.L y, twistedBlock D.L y b = x := (hermitianDomain_complexModel_eq_image (mem_periods_of_mem_domain hy)).1.le ((component_eq_domain hy).ge hx)
theorem rho_bounds (hx : x ∈ D.X) (hy : y ∈ D.X) {c : ℕ} (hc : 8 * D.n < c) : (0 < rho2 D x y ∧ rho2 D x y * (1 + domainSeparation D y x / c) ≤ 1 ∧
    1 ≤ rho2 D x y * (1 + domainSeparation D y x) ^ c) ∧ domainSeparation D y x ≤ 2 * ((x - y) ⬝ᵥ extendModuli D.L y *ᵥ y) + ((x - y) ⬝ᵥ extendModuli D.L y *ᵥ y) ^ 2 ∧
      0 ≤ (x - y) ⬝ᵥ extendModuli D.L y *ᵥ y := by
  obtain ⟨b, k, rfl⟩ := exists_shift_eq hx hy
  have h := mem_periods_of_mem_domain hy
  have k' := (lie_ball_eq_shifted h).ge k
  obtain ⟨N, m⟩ := exists_plane_norm h
  obtain ⟨s, t, e, f, ht, -⟩ := analytic_frame_coordinates_exist _ D.L _ h b k'.1
  have q : ∀ i, 0 < 1 - t i ^ 2 := fun i => sub_pos.2 (pow_lt_one₀ (f.pos i).1.le (ht.1 k' i) two_ne_zero)
  obtain ⟨f1, f2, hFactorProperty, hFactorBound⟩ := m.survives h k f fun a => (q a).ne'
  have r : rho2 D (twistedBlock D.L y b) y = ∏ a, (1 - t a ^ 2) ^ N (e a) ^ 2 := by
    have a := EntrywiseAnalyticAt.P.nsmul_eq_zero_of_mem_kernel bounded_frobenius_prime_holds domain_automorphism_properties3 hy hx
    rw [rho2, mul_comm, ← a, mul_div_cancel_right₀ _ (right_ne_zero_of_mul (a.trans_ne (mul_pos (EntrywiseAnalyticAt.P.blockMinGram_pos2 bounded_frobenius_prime_holds domain_automorphism_properties3 hy)
      (EntrywiseAnalyticAt.P.blockMinGram_pos2 bounded_frobenius_prime_holds domain_automorphism_properties3 hx)).ne'))]
    exact (blockMinGram_twistedBlock_eq_prod (D := EntrywiseAnalyticAt.P.channelSide hy) k' f q).trans (prod_congr rfl fun a _ => by rw [(m.pp _ (mem_pp_iff.1 (f.pos a).2.2.1)).2])
  have := prod_pow_bounds (c := c) (fun a => ⟨q a, div_nonneg (sq_nonneg _) (q a).le, by have := (q a).ne'; field_simp; ring, f1 a⟩)
    (by have : (8 * D.n : ℝ) < c := by exact_mod_cast hc
        linarith) ((m.sq _).symm.trans hFactorProperty)
  rw [r, hFactorBound]
  exact ⟨this.1, this.2, sum_nonneg fun a _ => by have := q a; positivity⟩

theorem IsPlaneNorm.rowSchedule {N} (m : IsPlaneNorm D.L y N) (h : y ∈ periodPoints2 D.L) {b} (k : b ∈ shiftedVertexProduct D.L y) : N b ^ 2 ≤ D.n ∧ N b ≤ N (twistedBlock D.L y b - y) := by
  have A : ∀ w, N (ad D.L ℝ b *ᵥ w) ≤ N w := fun w => le_of_sq_le_sq_nonneg4 (by
    have : 0 ≤ w ⬝ᵥ (extendModuli D.L y * (1 - ad D.L ℝ b ^ 2)) *ᵥ w := ((lie_ball_eq_shifted h).ge k).2.posSemidef.dotProduct_mulVec_nonneg w
    rwa [← mulVec_mulVec, sub_mulVec, one_mulVec, pow_two, ← mulVec_mulVec, mulVec_sub, dotProduct_sub, ← adjoin_eq_ev (k.1.sym h), ← m.sq,
      ← m.sq, sub_nonneg] at this)
  have B := (map_sub_le_add N (twistedBlock D.L y b - y) _).trans (add_le_add le_rfl (A (twistedBlock D.L y b - y)))
  rw [shifted_block_identity2 k, map_smul_eq_mul, Real.norm_two, (m.pp b k.1).1] at B
  exact ⟨m.top b A, by linarith⟩

theorem discriminant_estimates_le_bound (hkLe3 : ModelDimensionFormula) : NumericalBounds := fun n => ⟨8 * n + 4, by omega, fun D hn x hx y hy => by
  obtain ⟨⟨a1, a2, a3⟩, -⟩ := rho_bounds hx hy (c := 8 * n + 4) (by omega)
  have h := mem_periods_of_mem_domain hy
  obtain ⟨N, m⟩ := exists_plane_norm h
  obtain ⟨N', m'⟩ := exists_plane_norm (mem_periods_of_mem_domain hx)
  have e : ∀ v, hPolar D y v = N v ^ 2 := fun v => (m.sq v).symm
  have e' : ∀ v, hPolar D x v = N' v ^ 2 := fun v => (m'.sq v).symm
  have l : (D.n : ℝ) ≤ n := Nat.cast_le.2 hn
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have t := (m.top y m.J).trans l
  refine ⟨a1, a2, a3, fun v => (m.composeLeft x v).trans ?_, fun T p hTCondition => ?_, ?_, by rw [e]; push_cast; linarith, fun v w => ?_⟩
  · rw [domainSeparation, e, e, Real.sqrt_sq (apply_nonneg _ _)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (le_add_of_nonneg_right (apply_nonneg _ _)) (by omega)) (sq_nonneg _)
  · have := p y
    rw [e, e'] at this
    rw [((hkLe3 D y hy).2.2.1 x hx).2.2.1, domainSeparation, e']
    push_cast
    nlinarith [(m'.top x m'.J).trans l, pow_le_pow_left₀ (apply_nonneg _ _) (map_sub_le_add N' y x) 2, sq_nonneg (N' y - N' x),
      mul_le_mul_of_nonneg_left t hTCondition, mul_nonneg n0 hTCondition]
  · obtain ⟨b, k, rfl⟩ := exists_shift_eq hx hy
    obtain ⟨A, B⟩ := m.rowSchedule h k
    rw [coord_cayley_eq_residue h k, mul_min_of_nonneg _ _ (Nat.cast_nonneg _), domainSeparation, e]
    refine (m.residue_partition_sum_mem h k.1).trans_le (le_min (by push_cast; linarith) (mul_le_mul (by push_cast; linarith)
      (pow_le_pow_left₀ (apply_nonneg _ _) B 2) (sq_nonneg _) (Nat.cast_nonneg _)))
  · rw [e, e, e, ← mul_pow, ← sq_abs (v ⬝ᵥ _)]
    exact ⟨pow_le_pow_left₀ (apply_nonneg _ _) (m.monoElt v w) 2, pow_le_pow_left₀ (abs_nonneg _) (m.kl v w) 2⟩⟩

theorem hPrimeCase : SubdataAndModularForms.CharacterizationStatement := fun _ => ⟨400, by norm_num, fun D _ x hx v hv => by
  have h := mem_periods_of_mem_domain hx
  obtain ⟨N, m⟩ := exists_plane_norm h
  have e : ∀ v, domainSeparation D x v = N (v - x) ^ 2 := fun v => (m.sq _).symm
  have hNormSubNonneg := apply_nonneg N (v - x)
  have η : N (v - x) ≤ 1 / 20 := le_of_sq_le_sq_nonneg4 (by rw [e] at hv; push_cast at hv; linarith)
  have H : ∀ z ∈ D.X, -(z ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ v) ≤ -(x ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ v) → N (z - x) ≤ 3 * N (v - x) := fun z hz l => by
    obtain ⟨-, a, b⟩ := rho_bounds hz hx (Nat.lt_succ_self _)
    have c : (z - x) ⬝ᵥ extendModuli D.L x *ᵥ x ≤ N (z - x) * N (v - x) := le_trans (by
      rw [dot_extendModuli_mulVec_eq, involution_mulVec_self, mulVec_sub, dotProduct_sub, sub_dotProduct z x (_ *ᵥ v)]; linarith) (abs_le.1 (m.kl (z - x) (v - x))).2
    have d := apply_nonneg N (z - x)
    rw [e] at a
    have := pow_le_pow_left₀ b (c.trans (mul_le_mul_of_nonneg_left η d)) 2
    by_contra o
    nlinarith
  have cf : Continuous fun z => -(z ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ v) := (continuous_id.dotProduct continuous_const).neg
  obtain ⟨y, ⟨hy, hNegPairingLe⟩, hMin⟩ := (hCompact2 (hodgeMetric_posDef2 h) ((1 + N x) ^ 2) (S := {z ∈ D.X | -(z ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ v) ≤ -(x ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ v)})
    ((hermitianDomain_complexModel_eq_image D.mem).2.inter (isClosed_le cf continuous_const)) fun z hz => (m.sq z).ge.trans (pow_le_pow_left₀ (apply_nonneg _ _) (by
      have := map_add_le_add N (z - x) x
      rw [sub_add_cancel] at this
      linarith [H z hz.1 hz.2]) 2)).exists_isMinOn ⟨x, hx, le_rfl⟩ cf.continuousOn
  have h' := mem_periods_of_mem_domain hy
  have y2 := H y hy hNegPairingLe
  have hAdYVZero : ad D.L ℝ y *ᵥ v = 0 := eq_zero_of_mulVec_eq_zero (killing_det_ne_zero h) (dotProduct_eq_zero _ fun w => by
    have : -((ad D.L ℝ w * 1 + 1 * 0) *ᵥ y ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ v) = 0 := WellFormed.linear_comm_eq_zero_of_exp_minimum (ad D.L ℝ w) 0 1
      ⟨⟨fun M => -(M *ᵥ y ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ v), fun A B => by rw [add_mulVec, add_dotProduct, neg_add]⟩, fun r A => by
        simp only [smul_mulVec, smul_dotProduct, smul_neg, RingHom.id_apply]⟩ fun s => by
      rw [smul_zero, NormedSpace.exp_zero, mul_one, mul_one, ← ad_smul]
      refine (congrArg (fun z => -(z ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ v)) (one_mulVec y)).trans_le ?_
      exact (le_total _ _).elim (fun o => hMin ⟨exp_ad_mem_hermitianDomain _ hy, o⟩) hNegPairingLe.trans
    rwa [mul_one, mul_zero, add_zero, ad_mul_vec_antisymm, neg_dotProduct, neg_neg, killing_ad_mulVec_left, neg_eq_zero, dotProduct_comm] at this)
  have hAdVYZero : ad D.L ℝ v *ᵥ y = 0 := by rw [ad_mul_vec_antisymm, hAdYVZero, neg_zero]
  obtain ⟨N', m'⟩ := exists_plane_norm h'
  have hNormSubLeHalf : N' (y - v) ≤ 1 / 2 := le_of_sq_le_sq_nonneg4 (by
    have := map_sub_le_add N (y - x) (v - x)
    rw [sub_sub_sub_cancel_right] at this
    refine (m'.sq _).trans_le ((m.composeLeft y _).trans (le_trans (b := (1 + 1 / 5) ^ 4 * (1 / 5) ^ 2) ?_ (by norm_num)))
    gcongr <;> linarith)
  have hAdKerInclusion : ∀ w, ad D.L ℝ v *ᵥ w = 0 → ad D.L ℝ y *ᵥ w = 0 := fun w z => m'.z _ (by
    have a := m'.monoElt (y - v) (ad D.L ℝ y *ᵥ w)
    rw [ad_sub, sub_mulVec, base_scale_input v, hAdVYZero, z, ad_zero, zero_mulVec, mulVec_zero, add_zero, sub_zero, ad_mul_vec_antisymm, map_neg_eq_map,
      (m'.pp _ (isOdd_ad_self h' w)).1] at a
    nlinarith [apply_nonneg N' (ad D.L ℝ y *ᵥ w)])
  refine ⟨y, hy, by rw [e, e]; push_cast; nlinarith [apply_nonneg N (y - x)], fun z hz => ⟨fun o => ?_, fun o => o ▸ hAdVYZero⟩, hAdKerInclusion⟩
  obtain ⟨b, k, rfl⟩ := exists_shift_eq hz hy
  have t : twistMatrix D.L y *ᵥ (twistedBlock D.L y b - y) = twistedBlock D.L y b - y := by
    rw [mulVec_sub, involution_mulVec_self, twistMatrix, add_mulVec, smul_mulVec, sq, ← mulVec_mulVec, hAdKerInclusion _ o, mulVec_zero, smul_zero, add_zero,
      one_mulVec]
  have a := congrArg (twistMatrix D.L y *ᵥ ·) (shifted_block_identity2 k)
  simp only [mulVec_sub _ _ (_ *ᵥ _), mulVec_smul, (isAut_involution h'.1).monoElt, t, show twistMatrix D.L y *ᵥ b = -b from k.1, involution_mulVec_self, ad_neg,
    neg_mulVec] at a
  linear_combination (norm := module) (2⁻¹ : ℝ) • a + (2⁻¹ : ℝ) • shifted_block_identity2 k⟩
end PureShimura2.GrowthHypothesis
