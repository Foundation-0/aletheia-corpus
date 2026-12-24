/- Reading edition
Expresses Gram and Killing form quantities as explicit products, proves holomorphy of
determinant and period coordinates, and links norms of point maps with imaginary parts of
period matrices.
-/

import P.PureShimura.S.SiegelPeriodMatrixCoordinates

set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.R
open Matrix Complex PureShimura2.L
open Siegel2 (CoordinateFamily MatrixFamily SymplecticIndex siegelProof hcLe2 periodGraphQuotient periodGraphInclusion toR intToRat intMatrixToReal2 IsInfinitesimallySymplectic conjugateTauMatrix complex_structure_properties gram_bounds)
open Siegel2.GaloisActionOnDomainPoints (local_rules)
open W (IsBoundedAlgebraic HasBoundedRepresentative IsTrivialOn realSquareMatrix reindexRat IsReduced2 isIrreducibleDatum hasBoundedDenominator)
open EntrywiseAnalyticAt (blockMinGram tensor2 domainActionMatrix)
open EntrywiseAnalyticAt.P (channelSide rebased_domain_eq nsmul_eq_zero_of_mem_kernel blockMinGram_pos2 base_point_mem_domain det_lift_mul_gram degree4 E blockMinGram_eq liftToGenericFiber)
variable {D : Datum2} {g B : ℕ} {q : ℚ} {l : SquareMatrix D.n ℚ} {r : Fin D.n → MatrixFamily g ℚ} {τ : Vec2 D.n ℝ → CoordinateFamily g} {x x' y v : Vec2 D.n ℝ} {ξ : Vec2 D.n ℂ}

theorem killing_mul_adjoint_eq (M : SquareMatrix D.n ℂ) : killingMatrix2 D.L ℂ * degree4 D M = Mᴴ * killingMatrix2 D.L ℂ := mul_nonsing_inv_cancel_left _ _ EntrywiseAnalyticAt.P.isUnit_killingMatrix_det
theorem det_eq_prod {b : Vec2 D.n ℝ} (h : b ∈ Lie.boundedDomain D.L D.y₀) {s : ℕ} {t : Fin s → ℝ} {c : Fin s → Vec2 D.n ℝ} (f : Lie.OrthogonalTripotentDecomposition D.L D.y₀ b t c)
    (q : ∀ a, 0 < 1 - t a ^ 2) : blockMinGram D (Lie.constrainedValue D.L D.y₀ b) = ∏ a, (1 - t a ^ 2) ^ (c a ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ c a) := by
  obtain ⟨B, hB⟩ := EntrywiseAnalyticAt.P.eventual_base_mem (D := D)
  have e := galois_equiv_theta_ratios _ D.L _ D.mem b h s t c f B hB
  have a := det_lift_mul_gram hB (degree4 D (Lie.truncatedExp D.L (Lie.residue_partition_sum_mem D.L D.y₀ b)) * Lie.truncatedExp D.L (Lie.residue_partition_sum_mem D.L D.y₀ b))
  rw [Matrix.mul_assoc (degree4 _ _), ← Matrix.mul_assoc _ (degree4 _ _), Matrix.mul_assoc _ _ (degree4 _ _), killing_mul_adjoint_eq,
    ← Matrix.mul_assoc (of B)ᴴ, ← conjTranspose_mul, e] at a
  rw [blockMinGram_eq, E, ((lie_domain_chart_structure D _ base_point_mem_domain).2.2 b h).1]
  refine (congrArg norm (mul_right_cancel₀ (HermitianTransfer.FrameCompactness.blockMinGram hB) a)).trans ?_
  rw [norm_real, Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => (Real.rpow_pos_of_pos (q i) _).le)]
theorem det_one_sub_projector_sum {ι κ : Type} [Fintype κ] [DecidableEq κ] (e : ι → Matrix κ κ ℝ) (u : ι → ℝ) (h1 : ∀ a, e a * e a = e a)
    (h2 : ∀ a b, a ≠ b → e a * e b = 0) (s : Finset ι) : (1 - ∑ a ∈ s, u a • e a).det = ∏ a ∈ s, (1 - u a) ^ (e a).trace := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have z : e a * ∑ b ∈ s, u b • e b = 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun b hb => by rw [mul_smul_comm, h2 a b (ne_of_mem_of_not_mem hb ha).symm, smul_zero]
    have i : local_rules (e a) * local_rules (e a) = local_rules (e a) := by rw [← map_mul, h1]
    have t : (e a).trace = (local_rules (e a)).rank := ofReal_injective (by
      rw [ofReal_natCast, ← HermitianTransfer.FrameCompactness.trace_eq_rank_of_idempotent3 i]; exact AddMonoidHom.map_trace ofRealHom _)
    rw [Finset.sum_insert ha, Finset.prod_insert ha, ← ih, t, Real.rpow_natCast,
      show 1 - (u a • e a + ∑ b ∈ s, u b • e b) = (1 - u a • e a) * (1 - ∑ b ∈ s, u b • e b) by
        linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) -u a • z, det_mul]
    congr 1
    refine ofReal_injective ((ofRealHom.map_det _).trans ?_)
    push_cast
    rw [← det_one_sub_smul_idempotent i, map_sub, map_one]
    exact congrArg (fun M : Matrix κ κ ℂ => (1 - M).det) (Matrix.ext fun i j => ofReal_mul _ _)
theorem domainPairMatrix_eq_killing_of_mem (hy : y ∈ D.X) (p : v ∈ D.pp y) : hPolar D y v = v ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ v := by
  rw [hPolar, show D.twistedKillingForm y = -(killingMatrix2 D.L ℝ * twistMatrix D.L y) from rfl, neg_mulVec, ← mulVec_mulVec, (mem_pp_iff_anti_fixed (mem_periods_of_mem_domain hy)).1 p, mulVec_neg, neg_neg]
theorem holomorphic_det2 {κ : Type} [Fintype κ] [DecidableEq κ] {A : Vec2 D.n ℝ → Matrix κ κ ℂ} (a : ∀ i j, D.IsHolomorphicAtIdentity fun x => A x i j) :
    D.IsHolomorphicAtIdentity fun x => (A x).det := by
  simp only [det_apply']
  exact HasLocalProductExpansion.adjustedPlaceLogSum (R := HasLocalProductExpansion.holomorphic D) fun σ _ => mul_mem ⟨_, differentiableOn_const _, fun _ _ => rfl⟩ (HasLocalProductExpansion.prod_mem_subring fun i _ => a _ _)
theorem hVarMem (M : SquareMatrix D.n ℂ) : D.IsHolomorphicAtIdentity (D.idx5 M) :=
  (HasLocalProductExpansion.holomorphic_axioms_of_frame (HasLocalProductExpansion.height_condition_of_subgroup_vanishing cayley_param_bijection lie_domain_chart_structure) (HasLocalProductExpansion.chartBound_scale cayley_param_bijection lie_domain_chart_structure (HasLocalProductExpansion.height_condition_of_subgroup_vanishing cayley_param_bijection lie_domain_chart_structure)) D).1 M
theorem fourPermutations (hy : y ∈ D.X) : 0 < blockMinGram D y := blockMinGram_pos2 bounded_frobenius_prime_holds domain_automorphism_properties3 hy

variable (h : ApproximableFamily D l r τ B q)
include h
theorem lower_left_trace_eq_zero (hy : y ∈ IsTrivialOn D (realSquareMatrix l)) (b : realSquareMatrix l *ᵥ v = v) (p : v ∈ D.pp y) :
    rhoLinear r v * hcLe2 (τ y) = -(hcLe2 (τ y) * rhoLinear r v) ∧ rhoLinear r (ad D.L ℝ y *ᵥ v) = hcLe2 (τ y) * rhoLinear r v := by
  have e1 := commutator_rhoLinear h hy b
  have e2 := commutator_rhoLinear h hy (fixed_ad_mulVec h hy.2 b)
  have j := ((complex_structure_properties g).1 _ (signMatrix h hy)).1
  rw [ad_sq_on_pp_eq_neg hy.1 p, map_neg] at e2
  generalize hcLe2 (τ y) = J, rhoLinear r v = A, rhoLinear r (ad D.L ℝ y *ᵥ v) = R at e1 e2 j
  have a : J * A * J = A := by
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (2⁻¹ : ℝ) • (j * A + A * j - (J * e1 - e1 * J + (2 : ℝ) • e2))
  have c : A * J = -(J * A) := by linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) j * A * J - J * a
  exact ⟨c, by linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (-2⁻¹ : ℝ) • (e1 + c)⟩
theorem exists_scale_relating_det_and_gram (hx : x ∈ IsTrivialOn D (realSquareMatrix l)) (hy : y ∈ IsTrivialOn D (realSquareMatrix l)) : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ρ * ‖D.idx5 (tensor2 D y) x‖ ^ 2 = blockMinGram D y * blockMinGram D x ∧
    ‖(τ x - conjugateTauMatrix (τ y)).det‖ ^ 2 * ρ ^ (2 * q : ℝ) = 4 ^ g * (((τ y).map im).det * ((τ x).map im).det) := by
  obtain ⟨b, m, e, hEq⟩ := squareInterp hy.1 hx.1
  have s1 : Lie.Sub D.L (LinearMap.eqLocus (realSquareMatrix l).mulVecLin LinearMap.id) := fun u a v b => fixed_ad_mulVec h a b
  have fb : realSquareMatrix l *ᵥ b = b := (((cayley_param_bijection _ D.L y (mem_periods_of_mem_domain hy.1)).2.2.2.2.2.2 b m).2.2 _ s1 (s1 y hy.2)).1 (e ▸ sub_mem hx.2 hy.2)
  obtain ⟨s, t, c, f, ht, hDecomp⟩ := analytic_frame_coordinates_exist _ D.L y (mem_periods_of_mem_domain hy.1) b m.1
  replace hDecomp : ∀ a, realSquareMatrix l *ᵥ c a = c a := hDecomp _ s1 (s1 y hy.2) fb
  have pc : ∀ a, c a ∈ D.pp y := fun a => (lie_domain_chart_structure D y hy.1).2.1.le (f.pos a).2.2.1
  have t1 : ∀ i, 0 < 1 - t i ^ 2 := fun i => sub_pos.2 (pow_lt_one₀ (f.pos i).1.le (ht.1 m i) two_ne_zero)
  have hK6 : ∀ a, 0 ≤ c a ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ c a := fun a =>
    domainPairMatrix_eq_killing_of_mem hy.1 (pc a) ▸ (hodgeMetric_posDef2 (mem_periods_of_mem_domain hy.1)).posSemidef.dotProduct_mulVec_nonneg (c a)
  have hValEq := (congrArg (blockMinGram (channelSide hy.1)) e).symm.trans (det_eq_prod (D := channelSide hy.1) m f t1)
  have hStepAux5 := fourPermutations (D := channelSide hy.1) ((rebased_domain_eq hy.1).ge hx.1)
  refine ⟨_, hStepAux5, hValEq.trans_le (Finset.prod_le_one₀ (fun a _ => (Real.rpow_pos_of_pos (t1 a) _).le) fun a _ =>
    Real.rpow_le_one (t1 a).le (sub_le_self _ (sq_nonneg _)) (hK6 a)), nsmul_eq_zero_of_mem_kernel bounded_frobenius_prime_holds domain_automorphism_properties3 hy.1 hx.1, ?_⟩
  have j := ((complex_structure_properties g).1 _ (signMatrix h hy)).1
  have lie : ∀ u v, realSquareMatrix l *ᵥ u = u → realSquareMatrix l *ᵥ v = v → rhoLinear r (ad D.L ℝ u *ᵥ v) = rhoLinear r u * rhoLinear r v - rhoLinear r v * rhoLinear r u :=
    fun u v a b => (h.lie u v a b).2.symm
  have hEigen := fun a => (lower_left_trace_eq_zero h hy (hDecomp a) (pc a)).1
  have r1 : ∀ a, rhoLinear r (ad D.L ℝ (c a) *ᵥ y) = rhoLinear r (c a) * hcLe2 (τ y) := fun a => by
    rw [ad_mul_vec_antisymm, map_neg, (lower_left_trace_eq_zero h hy (hDecomp a) (pc a)).2, hEigen]
  have hOrthogonal : ∀ a a', a ≠ a' → rhoLinear r (c a) * rhoLinear r (c a') = 0 := fun a a' d => by
    have k1_2 := lie _ _ (hDecomp a) (hDecomp a')
    have hLie := lie _ _ (hDecomp a) (fixed_ad_mulVec h (hDecomp a') hy.2)
    rw [show ad D.L ℝ _ *ᵥ _ = 0 from (f.kernel_iff_of_simple_factors a a' d).1, map_zero] at k1_2
    rw [show ad D.L ℝ _ *ᵥ ad D.L ℝ _ *ᵥ y = 0 from (f.kernel_iff_of_simple_factors a a' d).2, map_zero, r1] at hLie
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (2⁻¹ : ℝ) • (hLie * hcLe2 (τ y) - rhoLinear r (c a') * hEigen a * hcLe2 (τ y) + k1_2 * hcLe2 (τ y) * hcLe2 (τ y)) +
      rhoLinear r (c a) * rhoLinear r (c a') * j
  have hCubic : ∀ a, (4 : ℝ) • rhoLinear r (c a) ^ 3 = rhoLinear r (c a) := fun a => by
    have k := congrArg (rhoLinear r) (f.pos a).2.2.2
    rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec, lie _ _ (hDecomp a) (fixed_ad_mulVec h (hDecomp a) (fixed_ad_mulVec h (hDecomp a) hy.2)),
      lie _ _ (hDecomp a) (fixed_ad_mulVec h (hDecomp a) hy.2), r1] at k
    have := hEigen a
    generalize hcLe2 (τ y) = J, rhoLinear r (c a) = A at k j this
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) ((4 : ℝ) • A ^ 3 - A) * j - (k + (3 : ℝ) • (A * A * this) - A * this * A) * J
  obtain ⟨a1, a2⟩ := lower_left_trace_eq_zero h hy fb ((lie_domain_chart_structure D y hy.1).2.1.le m.1)
  have hDetSq : (1 + (2 : ℝ) • rhoLinear r b).det ^ 2 = (blockMinGram (channelSide hy.1) x ^ (2 * q : ℝ)) ^ 2 := by
    have d0 : (hcLe2 (τ y)).det ≠ 0 := left_ne_zero_of_mul (by rw [← det_mul, j, det_neg]; simp)
    have d1 : (1 + (2 : ℝ) • rhoLinear r b).det = (1 - (2 : ℝ) • rhoLinear r b).det := mul_left_cancel₀ d0 (by
      rw [mul_comm _ (det (1 - _)), ← det_mul, ← det_mul]
      exact congrArg det (by linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (2 : ℝ) • a1))
    have d2 : rhoLinear r b * rhoLinear r b = ∑ a, t a ^ 2 • rhoLinear r (c a) ^ 2 := by
      rw [f.sum, map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a _ => (Finset.sum_eq_single a (fun a' _ d => ?_) (by simp)).trans ?_ <;>
        simp only [map_smul, smul_mul_smul_comm, sq]
      rw [hOrthogonal _ _ d.symm, smul_zero]
    rw [sq, ← Real.rpow_mul_natCast hStepAux5.le, hValEq, ← Real.finsetProd_rpow _ _ fun a _ => (Real.rpow_pos_of_pos (t1 a) _).le]
    nth_rw 1 [d1]
    rw [← det_mul, show (1 - (2 : ℝ) • rhoLinear r b) * (1 + (2 : ℝ) • rhoLinear r b) = 1 - ∑ a, t a ^ 2 • (4 : ℝ) • rhoLinear r (c a) ^ 2 by
      simp only [smul_comm _ (4 : ℝ), ← Finset.smul_sum, ← d2]; ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module), det_one_sub_projector_sum _ _ (fun a => by
        linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (4 : ℝ) • (hCubic a * rhoLinear r (c a))) fun a a' d => by
        linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (16 : ℝ) • (rhoLinear r (c a) * hOrthogonal a a' d * rhoLinear r (c a'))]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [← Real.rpow_mul (t1 a).le, trace_smul, ← rho_linear_apply, (h.trace_height_bound y hy _ (hDecomp a)).1 (pc a), domainPairMatrix_eq_killing_of_mem hy.1 (pc a), smul_eq_mul]
    congr 1
    push_cast
    ring
  obtain ⟨W, hWMem, hWSpec⟩ := sigma_equivariant h hx hy
  have hyPos := (signMatrix h hy).2.det_pos
  have x0 := (signMatrix h hx).2.det_pos
  have v := det_imaginary_transform (M := 1 + (2 : ℝ) • rhoLinear r b) (Eq.trans (by
    rw [hEq, Lie.residue_partition_sum_mem, map_add (coordinateLinearMap r), map_smul, ← map_ofReal_rhoLinear, ← map_ofReal_rhoLinear, Lie.monoElt, a2, ← neg_eq_iff_eq_neg.2 a1, map_add, map_one, map_ofReal_two_smul,
      map_neg, map_mul]
    simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.neg_mul, Matrix.mul_assoc, (norm_charpoly_root_le (signMatrix h hy)).2.1, Matrix.mul_smul, smul_neg,
      smul_smul, I_mul_I]
    module) hWMem)
  have n := congrArg (fun M => ‖det M‖) hWSpec
  simp only [det_mul, norm_mul, det_sub_conj, norm_pow, norm_I, Complex.norm_ofNat, mul_one, norm_real, Real.norm_of_nonneg hyPos.le] at n
  rw [← (pow_left_inj₀ (nonneg_of_mul_nonneg_left (v ▸ by positivity) hyPos) (by positivity) two_ne_zero).1 hDetSq,
    show (4 : ℝ) ^ g = 2 ^ g * 2 ^ g by rw [← mul_pow]; norm_num]
  refine mul_right_cancel₀ hyPos.ne' ?_
  linear_combination ‖(τ x - conjugateTauMatrix (τ y)).det‖ ^ 2 * v +
    ((τ x).map im).det * (‖(τ x - conjugateTauMatrix (τ y)).det‖ * ‖W.det‖ + 2 ^ g * ((τ y).map im).det) * n
theorem hKer (k : ModelDimensionFormula) (σ : CoordinateFamily g) : ∃ f, D.IsHolomorphicAtIdentity f ∧ ∀ x ∈ IsTrivialOn D (realSquareMatrix l), (τ x - σ).det = f x := by
  choose f a b using holomorphic h k
  exact ⟨fun x => (of fun i j => f i j x - σ i j).det, holomorphic_det2 fun i j => sub_mem (S := Subring _) (H := HasLocalProductExpansion.holomorphic D) (a i j)
    ⟨_, differentiableOn_const (σ i j), fun _ _ => rfl⟩, fun x hx => congrArg det (Matrix.ext fun i j => congrArg (· - _) (b i j x hx))⟩
omit h in
theorem canonical_height_bound_proof (k : ModelDimensionFormula) : jacobianIdentity := fun n g q => by
  refine ⟨max (2 * q.num).toNat 1, q.den, by omega, q.den_pos, fun D l r τ B _ _ h => ?_⟩
  obtain e | ⟨y, hy⟩ := (IsTrivialOn D (realSquareMatrix l)).eq_empty_or_nonempty
  · exact ⟨0, zero_mem (HasLocalProductExpansion.holomorphic D), by simp [e]⟩
  have e : (2 * q : ℝ) * q.den = (max (2 * q.num).toNat 1 : ℕ) := by
    have := Rat.num_pos.2 h.inv.2.2.2.2
    rw [show ((max (2 * q.num).toNat 1 : ℕ) : ℝ) = ((2 * q.num : ℤ) : ℝ) from mod_cast (by omega), mul_assoc]
    have := congrArg (Rat.cast : ℚ → ℝ) (Rat.mul_den_eq_num q)
    push_cast at this ⊢
    rw [this]
  generalize max (2 * q.num).toNat 1 = p, q.den = b at e
  obtain ⟨f, f1, f2⟩ := hKer h k (conjugateTauMatrix (τ y))
  have hK6 := fun x hx => ((k D y hy.1).2.2.1 x hx).2.1
  refine ⟨fun x => (√(blockMinGram D y ^ p / (4 ^ g * ((τ y).map im).det) ^ b) : ℝ) * f x ^ b / D.idx5 (tensor2 D y) x ^ p,
    EntrywiseAnalyticAt.P.holomorphic_div_pow ((HasLocalProductExpansion.holomorphic D).mul_mem ⟨_, differentiableOn_const _, fun _ _ => rfl⟩ ((HasLocalProductExpansion.holomorphic D).pow_mem f1 b)) (hVarMem _) hK6 p, fun x hx => ?_⟩
  obtain ⟨ρ, hRhoMem13, -, n1, hRhoRel⟩ := exists_scale_relating_det_and_gram h hx hy
  have hyPos := (signMatrix h hy).2.det_pos
  have hStepAux5 := fourPermutations hy.1
  have k1_2 := norm_pos_iff.2 (hK6 x hx.1)
  replace hRhoRel := congrArg (· ^ b) hRhoRel
  replace n1 := congrArg (· ^ p) n1
  simp only [mul_pow, ← Real.rpow_mul_natCast hRhoMem13.le, e, Real.rpow_natCast] at n1 hRhoRel
  rw [norm_div, norm_mul, norm_pow, norm_pow, ← f2 x hx, norm_real, div_pow, mul_pow, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (by positivity), mul_pow]
  field_simp
  linear_combination (‖D.idx5 (tensor2 D y) x‖ ^ 2) ^ p * hRhoRel - (‖(τ x - conjugateTauMatrix (τ y)).det‖ ^ 2) ^ b * n1
variable (k : ModelDimensionFormula) {𝒥 : Vec2 D.n ℝ → ℂ} {C : ℝ} {p b : ℕ} (a : D.IsHolomorphicAtIdentity 𝒥) (C0 : 0 < C)
  (e : ∀ y ∈ IsTrivialOn D (realSquareMatrix l), ‖𝒥 y‖ ^ 2 * blockMinGram D y ^ p = C * ((τ y).map im).det ^ b)
include C0 e
theorem automorphyFactor_ne_zero (hx : x ∈ IsTrivialOn D (realSquareMatrix l)) : 𝒥 x ≠ 0 := fun z => by
  have := e x hx
  have x0 := (signMatrix h hx).2.det_pos
  rw [z, norm_zero, zero_pow two_ne_zero, zero_mul] at this
  exact absurd this (by positivity)
include k a
theorem right_base_of_compatible_forms (hx : x ∈ IsTrivialOn D (realSquareMatrix l)) (hy : y ∈ IsTrivialOn D (realSquareMatrix l)) :
    𝒥 x * star (𝒥 y) * D.idx5 (tensor2 D y) x ^ p * ((2 * I) ^ g) ^ b = C * (τ x - conjugateTauMatrix (τ y)).det ^ b := by
  obtain ⟨f, f1, f2⟩ := hKer h k (conjugateTauMatrix (τ y))
  have hK6 := fun x hx => ((k D y hy.1).2.2.1 x hx).2.1
  have hyPos := (signMatrix h hy).2.det_pos
  have hStepAux5 := fourPermutations hy.1
  have n : ∀ x ∈ IsTrivialOn D (realSquareMatrix l), 𝒥 x * D.idx5 (tensor2 D y) x ^ p ≠ 0 ∧ f x ^ b ≠ 0 ∧ ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ (x = y → ρ = 1) ∧
      ‖𝒥 x * D.idx5 (tensor2 D y) x ^ p / f x ^ b‖ ^ 2 = C * blockMinGram D y ^ p / (4 ^ g * ((τ y).map im).det) ^ b * ρ ^ (2 * q * b - p : ℝ) :=
    fun x hx => by
      obtain ⟨ρ, hRhoMem13, hRhoSpec11, n1, hRhoRel⟩ := exists_scale_relating_det_and_gram h hx hy
      have d := det_sub_conj_pair_ne_zero h hx hy
      refine ⟨mul_ne_zero (automorphyFactor_ne_zero h C0 e hx) (pow_ne_zero _ (hK6 x hx.1)), f2 x hx ▸ pow_ne_zero _ d, ρ, hRhoMem13, hRhoSpec11, fun z => ?_, ?_⟩
      · rw [z, show ‖D.idx5 (tensor2 D y) y‖ = blockMinGram D y from rfl, sq] at n1
        exact (mul_eq_right₀ (mul_pos hStepAux5 hStepAux5).ne').1 n1
      replace hRhoRel := congrArg (· ^ b) hRhoRel
      replace n1 := congrArg (· ^ p) n1
      have := norm_pos_iff.2 d
      simp only [mul_pow] at n1 hRhoRel
      rw [norm_div, norm_mul, norm_pow, norm_pow, ← f2 x hx, Real.rpow_sub hRhoMem13, Real.rpow_mul_natCast hRhoMem13.le, Real.rpow_natCast, mul_pow]
      field_simp
      linear_combination ‖𝒥 x‖ ^ 2 * (4 ^ g) ^ b * ((τ y).map im).det ^ b * n1 +
        blockMinGram D y ^ p * (4 ^ g) ^ b * ((τ y).map im).det ^ b * e x hx - C * blockMinGram D y ^ p * hRhoRel
  have a1 : D.IsHolomorphicAtIdentity fun x => 𝒥 x * D.idx5 (tensor2 D y) x ^ p := (HasLocalProductExpansion.holomorphic D).mul_mem a ((HasLocalProductExpansion.holomorphic D).pow_mem (hVarMem _) p)
  have a2 : D.IsHolomorphicAtIdentity fun x => f x ^ b := (HasLocalProductExpansion.holomorphic D).pow_mem f1 b
  obtain ⟨oneLeY, y2, _, -, -, hCubeAux, deltaFourthValue⟩ := n y hy
  rw [hCubeAux rfl, Real.one_rpow] at deltaFourthValue
  have c : 𝒥 x * D.idx5 (tensor2 D y) x ^ p / f x ^ b = 𝒥 y * D.idx5 (tensor2 D y) y ^ p / f y ^ b := by
    obtain z | z := le_total 0 (2 * q * b - p : ℝ)
    · refine constantLift h k hy a1 a2 (fun x hx => ?_) hx
      obtain ⟨-, hXData, ρ, hRhoMem13, hRhoSpec11, -, hNormEq30⟩ := n x hx
      exact ⟨hXData, pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero |>.1 (hNormEq30 ▸ deltaFourthValue ▸
        mul_le_mul_of_nonneg_left (Real.rpow_le_one hRhoMem13.le hRhoSpec11 z) (by positivity))⟩
    · rw [← inv_div, ← inv_div (f y ^ b)]
      refine congrArg Inv.inv (constantLift h k hy a2 a1 (fun x hx => ?_) hx)
      obtain ⟨x1, -, ρ, hRhoMem13, hRhoSpec11, -, hNormEq30⟩ := n x hx
      refine ⟨x1, ?_⟩
      rw [← inv_div, ← inv_div _ (f y ^ b), norm_inv, norm_inv]
      exact inv_anti₀ (norm_pos_iff.2 (div_ne_zero oneLeY y2)) (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero |>.1
        (hNormEq30 ▸ deltaFourthValue ▸ mul_le_mul_of_nonneg_left (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hRhoMem13 hRhoSpec11 z) (by positivity)))
  have hOfRealEq := congrArg ofReal (e y hy)
  rw [div_eq_div_iff (n x hx).2.1 y2, ← f2 x hx, ← f2 y hy, det_sub_conj, (k D y hy.1).2.1, mul_pow] at c
  generalize ((τ y).map im).det = Y at c hOfRealEq hyPos
  push_cast at hOfRealEq
  rw [← mul_conj', starRingEnd_apply] at hOfRealEq
  refine mul_right_cancel₀ (pow_ne_zero b (ofReal_ne_zero.2 hyPos.ne')) ?_
  linear_combination star (𝒥 y) * c + (τ x - conjugateTauMatrix (τ y)).det ^ b * hOfRealEq

end PureShimura2.SubdataAndModularForms.R
