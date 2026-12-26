/- Reading edition
Develops Siegel upper half space period matrix algebra, showing complex structure
eigen-relations, injectivity of domain coordinates and nonvanishing of τₓ minus conjugate
τ_y determinants.
-/

import P.PureShimura.T.ThetaNonvanishingAndRationalCasts
import P.PureShimura.L.LieIntertwinerTransport
import P.PureShimura.M.ModularFunctionBoundStatements
import P.PureShimura.P.PolynomialGrowthAutomorphicForms
import P.PureShimura.C.CayleyParametrizationOfDomain
import P.PureShimura.C.ComplexifiedAdjointKillingIdentities

set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.R
open Matrix Complex PureShimura2.L
open Siegel2 (CoordinateFamily MatrixFamily SymplecticIndex siegelProof hcLe2 periodGraphQuotient periodGraphInclusion toR intToRat intMatrixToReal2 IsInfinitesimallySymplectic conjugateTauMatrix complex_structure_properties gram_bounds)
open Siegel2.GaloisActionOnDomainPoints (local_rules)
open W (IsBoundedAlgebraic HasBoundedRepresentative IsTrivialOn realSquareMatrix reindexRat IsReduced2 isIrreducibleDatum hasBoundedDenominator)
open EntrywiseAnalyticAt (blockMinGram tensor2 domainActionMatrix)
open Filter Topology
section
variable {g : ℕ} {τ σ : CoordinateFamily g}
theorem wt {A : Type} [Ring A] [Algebra ℂ A] {J N : A} {s : ℂ} (j : J * J = -1) (s0 : s ≠ 0)
    (h : J * N - N * J = (2 : ℂ) • s • N) : J * N = s • N ∧ N * N = 0 := by
  have a : N * J = -(J * N) := eq_neg_of_add_eq_zero_right ((smul_eq_zero.1 (show (2 * s) • (J * N + N * J) = 0 by
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) j * N - N * j - J * h - h * J)).resolve_left (mul_ne_zero two_ne_zero s0))
  have c : J * N = s • N := smul_right_injective A (two_ne_zero (α := ℂ)) (show (2 : ℂ) • (J * N) = (2 : ℂ) • s • N by
    rw [← h, a, two_smul, sub_neg_eq_add])
  have d := mul_assoc N J N
  rw [a, c, neg_mul, smul_mul_assoc, mul_smul_comm, neg_eq_iff_add_eq_zero, ← add_smul] at d
  exact ⟨c, (smul_eq_zero.1 d).resolve_left (by rwa [add_self_eq_zero])⟩
theorem map_J_ofReal : local_rules (J (Fin g) ℝ) = J (Fin g) ℂ := Matrix.map_J _ ofRealHom
theorem periodGraph_adjoint_relations (h : τ.IsSymm) : (periodGraphInclusion τ)ᴴ * J (Fin g) ℂ = periodGraphQuotient (conjugateTauMatrix τ) ∧ (periodGraphInclusion τ)ᵀ * J (Fin g) ℂ = periodGraphQuotient τ := by
  have : τᴴ = conjugateTauMatrix τ := by rw [conjTranspose, h.eq]; rfl
  rw [periodGraphInclusion, conjTranspose_fromRows_eq_fromCols_conjTranspose, transpose_fromRows, J, fromCols_mul_fromBlocks,
    fromCols_mul_fromBlocks, this, h.eq]
  simp [periodGraphQuotient]
theorem quotient_mul_inclusion3 (σ τ : CoordinateFamily g) : periodGraphQuotient σ * periodGraphInclusion τ = τ - σ := by rw [periodGraphQuotient, periodGraphInclusion, fromCols_mul_fromRows]; simp [sub_eq_add_neg]
theorem norm_charpoly_root_le (h : τ ∈ siegelProof g) : local_rules (hcLe2 τ) * local_rules (hcLe2 τ) = -1 ∧ local_rules (hcLe2 τ) * periodGraphInclusion τ = I • periodGraphInclusion τ ∧ periodGraphQuotient τ * local_rules (hcLe2 τ) = -I • periodGraphQuotient τ ∧
    periodGraphQuotient (conjugateTauMatrix τ) * local_rules (hcLe2 τ) = I • periodGraphQuotient (conjugateTauMatrix τ) := by
  obtain ⟨hTauCondition, hTauBound, -, -, hTauConclusion⟩ := (complex_structure_properties g).1 τ h
  have e : local_rules (hcLe2 τ) * periodGraphInclusion τ = I • periodGraphInclusion τ := (hTauConclusion _).2 rfl
  have k : J (Fin g) ℂ * local_rules (hcLe2 τ) = -((local_rules (hcLe2 τ))ᵀ * J (Fin g) ℂ) := by
    rw [← map_J_ofReal, ← Siegel2.GaloisActionOnDomainPoints.realToComplex_transpose, ← map_mul, ← map_mul, ← map_neg, eq_neg_of_add_eq_zero_right hTauBound]
  refine ⟨by rw [← map_mul, hTauCondition, map_neg, map_one], e, ?_, ?_⟩
  · rw [← (periodGraph_adjoint_relations h.1).2, Matrix.mul_assoc, k, Matrix.mul_neg, ← Matrix.mul_assoc, ← transpose_mul, e, transpose_smul,
      Matrix.smul_mul, neg_smul]
  · rw [← (periodGraph_adjoint_relations h.1).1, Matrix.mul_assoc, k, Matrix.mul_neg, ← Matrix.mul_assoc,
      show (local_rules (hcLe2 τ))ᵀ = (local_rules (hcLe2 τ))ᴴ from Matrix.ext fun i j => (conj_ofReal _).symm, ← conjTranspose_mul, e,
      conjTranspose_smul, Matrix.smul_mul, ← neg_smul]
    simp
theorem map_filter_compl {κ : Type} {Y : Matrix κ (SymplecticIndex g) ℂ} {J N : MatrixFamily g ℂ} {s : ℂ} (s0 : s ≠ 0) (a : Y * J = -s • Y) (b : J * N = s • N) :
    Y * N = 0 := by
  have := Matrix.mul_assoc Y J N
  rw [a, b, Matrix.smul_mul, Matrix.mul_smul, neg_smul, neg_eq_iff_add_eq_zero, ← add_smul] at this
  exact (smul_eq_zero.1 this).resolve_left (by rwa [add_self_eq_zero])
theorem eq_period_mul_of_left_annihilated {κ : Type} {Y : Matrix (SymplecticIndex g) κ ℂ} (h : periodGraphQuotient τ * Y = 0) : Y = periodGraphInclusion τ * Y.toRows₂ := by
  rw [← fromRows_toRows Y, periodGraphQuotient, fromCols_mul_fromRows, Matrix.one_mul, Matrix.neg_mul, add_neg_eq_zero] at h
  rw [periodGraphInclusion, fromRows_mul, Matrix.one_mul, ← h, fromRows_toRows]
theorem eq_mul_quotient_of_mul_zero {κ : Type} {Y : Matrix κ (SymplecticIndex g) ℂ} (h : Y * periodGraphInclusion τ = 0) : Y = Y.toCols₁ * periodGraphQuotient τ := by
  rw [← fromCols_toCols Y, periodGraphInclusion, fromCols_mul_fromRows, Matrix.mul_one, add_eq_zero_iff_neg_eq] at h
  rw [periodGraphQuotient, mul_fromCols, Matrix.mul_one, Matrix.mul_neg, h, fromCols_toCols]
theorem det_sub_conj (τ : CoordinateFamily g) : (τ - conjugateTauMatrix τ).det = (2 * I) ^ g * ((τ.map im).det : ℝ) := by
  rw [show τ - conjugateTauMatrix τ = (2 * I) • local_rules (τ.map im) from Matrix.ext fun i j => (sub_conj _).trans (by
    simp [Siegel2.GaloisActionOnDomainPoints.realToComplex_apply]; ring), det_smul, Fintype.card_fin]
  exact congrArg _ (ofRealHom.map_det _).symm
theorem det_sub_conj_ne_zero (h : τ ∈ siegelProof g) : (τ - conjugateTauMatrix τ).det ≠ 0 := by
  rw [det_sub_conj]; simp [h.2.det_pos.ne']
theorem det_imaginary_transform {M : MatrixFamily g ℝ} {W : CoordinateFamily g} (h : local_rules M * periodGraphInclusion τ = periodGraphInclusion σ * W) :
    M.det * (τ.map im).det = (σ.map im).det * ‖W.det‖ ^ 2 := by
  have k : ∀ τ : CoordinateFamily g, (periodGraphInclusion τ).map (starRingEnd ℂ) = periodGraphInclusion (conjugateTauMatrix τ) := fun τ => by
    ext (i | i) j <;> simp [periodGraphInclusion, conjugateTauMatrix, one_apply, apply_ite]
  have h' := congrArg (·.map (starRingEnd ℂ)) h
  simp only [Matrix.map_mul, k, show (local_rules M).map (starRingEnd ℂ) = local_rules M from Matrix.ext fun i j => conj_ofReal _] at h'
  have e : local_rules M * fromCols (periodGraphInclusion τ) (periodGraphInclusion (conjugateTauMatrix τ)) = fromCols (periodGraphInclusion σ) (periodGraphInclusion (conjugateTauMatrix σ)) * fromBlocks W 0 0 (W.map (starRingEnd ℂ)) := by
    rw [mul_fromCols, fromCols_mul_fromBlocks, h, h']; simp
  replace e := congrArg det e
  simp only [periodGraphInclusion, fromCols_fromRows_eq_fromBlocks, det_mul, det_fromBlocks_one₂₂, Matrix.mul_one, det_fromBlocks_zero₂₁,
    det_sub_conj, show (local_rules M).det = (M.det : ℝ) from (ofRealHom.map_det _).symm,
    show (W.map (starRingEnd ℂ)).det = starRingEnd ℂ W.det from ((starRingEnd ℂ).map_det _).symm, mul_conj'] at e
  rw [mul_left_comm, mul_assoc, mul_right_inj' (by simp)] at e
  exact_mod_cast e
theorem differentiable_det {E κ : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype κ] [DecidableEq κ] {A : E → Matrix κ κ ℂ}
    (h : ∀ i j, Differentiable ℂ fun x => A x i j) : Differentiable ℂ fun x => (A x).det := by
  simp only [det_apply']
  fun_prop
end

variable {D : Datum2} {g B : ℕ} {q : ℚ} {l : SquareMatrix D.n ℚ} {r : Fin D.n → MatrixFamily g ℚ} {τ : Vec2 D.n ℝ → CoordinateFamily g} {x x' y v : Vec2 D.n ℝ} {ξ : Vec2 D.n ℂ}
theorem squareInterp (hy : y ∈ D.X) (hx : x ∈ D.X) : ∃ b ∈ Lie.boundedDomain D.L y, Lie.constrainedValue D.L y b = x ∧ D.co y x = Lie.residue_partition_sum_mem D.L y b := by
  obtain ⟨b, m, rfl⟩ := (cayley_param_bijection _ D.L y (mem_periods_of_mem_domain hy)).1.surjOn ((component_eq_domain hy).ge hx)
  exact ⟨b, m, rfl, ((lie_domain_chart_structure D y hy).2.2 b m).1⟩
theorem coord_injective_on_domain (hy : y ∈ D.X) (hx : x ∈ D.X) (hx' : x' ∈ D.X) (e : D.co y x = D.co y x') : x = x' := by
  obtain ⟨b, -, rfl, h⟩ := squareInterp hy hx
  obtain ⟨b', -, rfl, h'⟩ := squareInterp hy hx'
  rw [← residue_re_eq y b, ← h, e, h', residue_re_eq]
theorem coeff_monomial_sum_of_not_mem (e : ad D.L ℝ x *ᵥ y = 0) : D.co y x = 0 := by
  rw [Datum2.co, (projectors_on_eigenvector (s := 0) (by rw [complexAdjoint_complexify, e, zero_smul, complexify_eq_linear, map_zero])).1]
  simp
theorem convex_on (hy : y ∈ D.X) : Convex ℝ (D.co y '' D.X) := by
  convert (cayley_param_bijection _ D.L y (mem_periods_of_mem_domain hy)).2.1.is_linear_image (f := Lie.residue_partition_sum_mem D.L y) ⟨fun a b => ?_, fun c a => ?_⟩ using 1
  · refine Set.ext fun ξ => ⟨fun ⟨x, hx, e⟩ => (squareInterp hy hx).imp fun b h => ⟨h.1, h.2.2.symm.trans e⟩, ?_⟩
    rintro ⟨b, m, rfl⟩
    exact ⟨_, ((lie_domain_chart_structure D y hy).2.2 b m).2.1, ((lie_domain_chart_structure D y hy).2.2 b m).1⟩
  · simp only [Lie.residue_partition_sum_mem, Lie.monoElt, mulVec_add, complexify_eq_linear, map_add, smul_add]
    abel
  · simp only [Lie.residue_partition_sum_mem, Lie.monoElt, mulVec_smul, complexify_eq_linear, map_smul, smul_add, smul_comm c I]
theorem exists_finite_valuation_conditions (hy : y ∈ D.X) (p : D.pm y *ᵥ ξ = ξ) : IsOpen {t : ℂ | t • ξ ∈ D.co y '' D.X} := isOpen_iff_mem_nhds.2 fun t ⟨x, hx, e⟩ => by
  have := (((bounded_frobenius_prime_holds D).1 y hy).2 x hx).2.2.2 _ self_mem_nhdsWithin
  rw [e] at this
  have c : Tendsto (fun s : ℂ => s • ξ) (𝓝 t) (𝓝[{ξ | D.pm y *ᵥ ξ = ξ}] (t • ξ)) := tendsto_nhdsWithin_iff.2
    ⟨(continuous_id.smul continuous_const).tendsto t, .of_forall fun s => show D.pm y *ᵥ s • ξ = s • ξ by rw [mulVec_smul, p]⟩
  exact c this
theorem exists_iterated_contraction {M : SquareMatrix D.n ℝ} (e : M.map ofReal *ᵥ ξ = ξ) : ∃ a b, M *ᵥ a = a ∧ M *ᵥ b = b ∧ ξ = permutationTags a + I • permutationTags b :=
  ⟨fun i => (ξ i).re, fun i => (ξ i).im, funext fun i => by simpa [mulVec, dotProduct] using congrArg re (congrFun e i),
    funext fun i => by simpa [mulVec, dotProduct] using congrArg im (congrFun e i), funext fun i => by simp [permutationTags, mul_comm I]⟩

def coordinateLinearMap (r : Fin D.n → MatrixFamily g ℚ) : Vec2 D.n ℂ →ₗ[ℂ] MatrixFamily g ℂ := Fintype.linearCombination ℂ fun k => hMem8 (r k)
def rhoLinear (r : Fin D.n → MatrixFamily g ℚ) : Vec2 D.n ℝ →ₗ[ℝ] MatrixFamily g ℝ := Fintype.linearCombination ℝ fun k => toR (r k)
theorem rho_linear_apply (x : Vec2 D.n ℝ) : taggedConsistencyRows D r x = rhoLinear r x := rfl
theorem map_ofReal_rhoLinear (x : Vec2 D.n ℝ) : local_rules (rhoLinear r x) = coordinateLinearMap r (permutationTags x) := by
  ext i j
  simp [rhoLinear, coordinateLinearMap, Fintype.linearCombination_apply, Siegel2.GaloisActionOnDomainPoints.realToComplex_apply, Matrix.sum_apply, toR, hMem8, permutationTags]
theorem map_ofReal_two_smul (M : MatrixFamily g ℝ) : local_rules ((2 : ℝ) • M) = (2 : ℂ) • local_rules M := by rw [two_smul, two_smul, map_add]
abbrev padded_tensor_map_iff (l : SquareMatrix D.n ℚ) : SquareMatrix D.n ℂ := (realSquareMatrix l).map ofReal

variable (h : ApproximableFamily D l r τ B q)
include h
theorem isIntertwiner : A.Is D.L D.L (realSquareMatrix l) (realSquareMatrix l) := ⟨(ratMatrixToReal_mul l l).symm.trans ((congrArg realMatrix h.inv.2.1).trans realMatrix_one), realMatrix_mul_ad_eq_ad_mul h.inv.1.2.2⟩
theorem fixed_ad_mulVec (a : realSquareMatrix l *ᵥ x = x) (b : realSquareMatrix l *ᵥ v = v) : realSquareMatrix l *ᵥ ad D.L ℝ x *ᵥ v = ad D.L ℝ x *ᵥ v := by
  rw [harm.monoElt (isIntertwiner h).h, a, b]
theorem coordinates_mulVec (hy : y ∈ IsTrivialOn D (realSquareMatrix l)) (x : Vec2 D.n ℝ) : D.co y (realSquareMatrix l *ᵥ x) = padded_tensor_map_iff l *ᵥ D.co y x := by
  have := (isIntertwiner h).co (m := D.mem) (m' := D.mem) y x
  rwa [hy.2] at this
theorem smul_up_eq_self (hy : y ∈ IsTrivialOn D (realSquareMatrix l)) (hx : x ∈ D.X) (e : padded_tensor_map_iff l *ᵥ D.co y x = D.co y x) : x ∈ IsTrivialOn D (realSquareMatrix l) :=
  ⟨hx, coord_injective_on_domain hy.1 (h.inv.1.2.2.2 x hx) hx ((coordinates_mulVec h hy x).trans e)⟩
theorem signMatrix (hy : y ∈ IsTrivialOn D (realSquareMatrix l)) : τ y ∈ siegelProof g := let ⟨_, _, _, _, k⟩ := h.lieCenter; (k y hy).1
theorem commutator_rhoLinear (hy : y ∈ IsTrivialOn D (realSquareMatrix l)) (b : realSquareMatrix l *ᵥ v = v) :
    hcLe2 (τ y) * rhoLinear r v - rhoLinear r v * hcLe2 (τ y) = (2 : ℝ) • rhoLinear r (ad D.L ℝ y *ᵥ v) := by
  obtain ⟨ζ, Z, hZetaMemSpan, hZProperties, k⟩ := h.lieCenter
  have c : ζ * rhoLinear r v = rhoLinear r v * ζ := (Commute.span_left (by rintro _ ⟨A, a, rfl⟩; exact (hZProperties A a).2.2.2 v b) ζ hZetaMemSpan).eq
  rw [(k y hy).2, ← rho_linear_apply (_ *ᵥ _), ← (h.lie y v hy.2 b).2, add_mul, mul_add, c, smul_mul_assoc, mul_smul_comm, smul_sub, rho_linear_apply v]
  abel
theorem biquadratic_eval_difference_bounds (hx : x ∈ IsTrivialOn D (realSquareMatrix l)) (hy : y ∈ IsTrivialOn D (realSquareMatrix l)) : hcLe2 (τ x) - hcLe2 (τ y) = (2 : ℝ) • rhoLinear r (x - y) := by
  obtain ⟨ζ, Z, -, -, k⟩ := h.lieCenter
  rw [(k y hy).2, (k x hx).2, add_sub_add_right_eq_sub, map_sub, smul_sub, rho_linear_apply, rho_linear_apply]
theorem eigen_action_and_square_zero (hy : y ∈ IsTrivialOn D (realSquareMatrix l)) (b : padded_tensor_map_iff l *ᵥ ξ = ξ) {s : ℂ} (s0 : s ≠ 0) (e : D.complexAdjoint y *ᵥ ξ = s • ξ) :
    local_rules (hcLe2 (τ y)) * coordinateLinearMap r ξ = s • coordinateLinearMap r ξ ∧ coordinateLinearMap r ξ * coordinateLinearMap r ξ = 0 := by
  refine wt (norm_charpoly_root_le (signMatrix h hy)).1 s0 ?_
  rw [← map_smul, ← e]
  obtain ⟨u, v, a, b', rfl⟩ := exists_iterated_contraction b
  have k : ∀ v, realSquareMatrix l *ᵥ v = v → local_rules (hcLe2 (τ y)) * coordinateLinearMap r (permutationTags v) - coordinateLinearMap r (permutationTags v) * local_rules (hcLe2 (τ y)) = (2 : ℂ) • coordinateLinearMap r (D.complexAdjoint y *ᵥ permutationTags v) :=
    fun v b => by rw [complexAdjoint_complexify, ← map_ofReal_rhoLinear, ← map_ofReal_rhoLinear, ← map_mul, ← map_mul, ← map_sub, commutator_rhoLinear h hy b, map_ofReal_two_smul]
  simp only [mulVec_add, mulVec_smul, map_add, map_smul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_add]
  linear_combination (norm := module) k u a + I • k v b'
theorem low (hy : y ∈ IsTrivialOn D (realSquareMatrix l)) (b : padded_tensor_map_iff l *ᵥ ξ = ξ) (p : D.pm y *ᵥ ξ = ξ) :
    periodGraphQuotient (conjugateTauMatrix (τ y)) * coordinateLinearMap r ξ = 0 ∧ (1 - coordinateLinearMap r ξ) * (1 + coordinateLinearMap r ξ) = 1 := by
  obtain ⟨k1_2, k2⟩ := eigen_action_and_square_zero h hy b (neg_ne_zero.2 I_ne_zero) ((HasLocalProductExpansion.range_projector_iff_eigen (mem_periods_of_mem_domain hy.1)).1.1 ⟨ξ, p⟩)
  exact ⟨map_filter_compl (neg_ne_zero.2 I_ne_zero) (by rw [neg_neg]; exact (norm_charpoly_root_le (signMatrix h hy)).2.2.2) k1_2, by
    linear_combination (norm := noncomm_ring) -k2⟩
theorem coordinates_fixed (hx : x ∈ IsTrivialOn D (realSquareMatrix l)) (hy : y ∈ IsTrivialOn D (realSquareMatrix l)) : padded_tensor_map_iff l *ᵥ D.co y x = D.co y x ∧ D.pm y *ᵥ D.co y x = D.co y x :=
  ⟨(coordinates_mulVec h hy x).symm.trans (congrArg _ hx.2), (((bounded_frobenius_prime_holds D).1 y hy.1).2 x hx.1).1⟩
theorem period_transform_annihilated (hx : x ∈ IsTrivialOn D (realSquareMatrix l)) (hy : y ∈ IsTrivialOn D (realSquareMatrix l)) : periodGraphQuotient (τ x) * ((1 + coordinateLinearMap r (D.co y x)) * periodGraphInclusion (τ y)) = 0 := by
  obtain ⟨b, p⟩ := coordinates_fixed h hx hy
  have t := (((bounded_frobenius_prime_holds D).1 y hy.1).2 x hx.1).2.1.2
  rw [e2_mulVec_basepoint ((HasLocalProductExpansion.range_projector_iff_eigen (mem_periods_of_mem_domain hy.1)).1.1 ⟨_, p⟩)] at t
  have k := map_filter_compl I_ne_zero (norm_charpoly_root_le (signMatrix h hx)).2.2.1 (eigen_action_and_square_zero h hx (ξ := permutationTags x - (permutationTags y + I • D.co y x)) (by
    rw [mulVec_sub, mulVec_add, mulVec_smul, b, ← complexify_mulVec2, ← complexify_mulVec2, hx.2, hy.2]) I_ne_zero (by
      rw [← t, mulVec_mulVec, EntrywiseAnalyticAt.P.complexAdjoint_mul_projector hx.1, smul_mulVec])).1
  have d := congrArg (fun M => periodGraphQuotient (τ x) * local_rules M * periodGraphInclusion (τ y)) (biquadratic_eval_difference_bounds h hx hy)
  rw [← sub_sub, map_sub, map_smul, Matrix.mul_sub, sub_eq_zero] at k
  simp only [map_sub local_rules, map_ofReal_two_smul, map_ofReal_rhoLinear, complexify_eq_linear, map_sub (complexifyLinear _), Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    (norm_charpoly_root_le (signMatrix h hx)).2.2.1, Matrix.mul_assoc _ (local_rules (hcLe2 (τ y))), (norm_charpoly_root_le (signMatrix h hy)).2.1] at d k
  rw [k, Matrix.smul_mul] at d
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, ← Matrix.mul_assoc]
  refine (smul_eq_zero.1 ?_).resolve_left (mul_ne_zero two_ne_zero I_ne_zero)
  linear_combination (norm := module) -d
theorem sigma_equivariant (hx : x ∈ IsTrivialOn D (realSquareMatrix l)) (hy : y ∈ IsTrivialOn D (realSquareMatrix l)) : ∃ W : CoordinateFamily g, (1 + coordinateLinearMap r (D.co y x)) * periodGraphInclusion (τ y) = periodGraphInclusion (τ x) * W ∧
    (τ x - conjugateTauMatrix (τ y)) * W = τ y - conjugateTauMatrix (τ y) := by
  refine ⟨_, eq_period_mul_of_left_annihilated (period_transform_annihilated h hx hy), ?_⟩
  rw [← quotient_mul_inclusion3, Matrix.mul_assoc, ← eq_period_mul_of_left_annihilated (period_transform_annihilated h hx hy), ← Matrix.mul_assoc, Matrix.mul_add, (low h hy (coordinates_fixed h hx hy).1 (coordinates_fixed h hx hy).2).1,
    add_zero, Matrix.mul_one, quotient_mul_inclusion3]
theorem det_sub_conj_pair_ne_zero (hx : x ∈ IsTrivialOn D (realSquareMatrix l)) (hy : y ∈ IsTrivialOn D (realSquareMatrix l)) : (τ x - conjugateTauMatrix (τ y)).det ≠ 0 :=
  let ⟨_, _, e⟩ := sigma_equivariant h hx hy; left_ne_zero_of_mul (by rw [← det_mul, e]; exact det_sub_conj_ne_zero (signMatrix h hy))
theorem holomorphic (k : ModelDimensionFormula) (i j : Fin g) : ∃ f, D.IsHolomorphicAtIdentity f ∧ ∀ y ∈ IsTrivialOn D (realSquareMatrix l), τ y i j = f y := by
  obtain e | ⟨y, hy⟩ := (IsTrivialOn D (realSquareMatrix l)).eq_empty_or_nonempty
  · exact ⟨0, zero_mem (HasLocalProductExpansion.holomorphic D), by simp [e]⟩
  let W : Vec2 D.n ℂ → CoordinateFamily g := fun ξ => ((1 + coordinateLinearMap r ((2 : ℂ)⁻¹ • (ξ + padded_tensor_map_iff l *ᵥ ξ))) * periodGraphInclusion (τ y)).toRows₂
  have hEntryDifferentiable : ∀ a b, Differentiable ℂ fun ξ => W ξ a b := fun a b => by
    simp only [W, toRows₂_apply, mul_apply, Matrix.add_apply, coordinateLinearMap, Fintype.linearCombination_apply, Matrix.sum_apply,
      Matrix.smul_apply, Pi.smul_apply, Pi.add_apply, mulVec, dotProduct, smul_eq_mul]
    fun_prop
  have k1_2 : ∀ ξ, ∀ x ∈ IsTrivialOn D (realSquareMatrix l), D.co y x = (2 : ℂ)⁻¹ • (ξ + padded_tensor_map_iff l *ᵥ ξ) → (τ x - conjugateTauMatrix (τ y)) * W ξ = τ y - conjugateTauMatrix (τ y) :=
    fun ξ x hx e => by
      obtain ⟨V, v1, v2⟩ := sigma_equivariant h hx hy
      simp only [W, ← e, v1]
      rwa [periodGraphInclusion, fromRows_mul, toRows₂_fromRows, Matrix.one_mul]
  have k2 : ∀ x ∈ D.X, (W (D.co y x)).det ≠ 0 := fun x hx => by
    obtain ⟨z, hz, e⟩ := convex_on hy.1 ⟨x, hx, rfl⟩ ⟨_, h.inv.1.2.2.2 x hx, coordinates_mulVec h hy x⟩ (a := 2⁻¹) (b := 2⁻¹) (by norm_num) (by norm_num)
      (by norm_num)
    replace e : D.co y z = (2 : ℂ)⁻¹ • (D.co y x + padded_tensor_map_iff l *ᵥ D.co y x) := e.trans (funext fun i => by simp [mul_add])
    refine right_ne_zero_of_mul (a := (τ z - conjugateTauMatrix (τ y)).det) ?_
    rw [← det_mul, k1_2 _ z (smul_up_eq_self h hy hz (by rw [e, mulVec_smul, mulVec_add, mulVec_mulVec, (isIntertwiner h).map_ofReal_mul_inv_eq_one, one_mulVec, add_comm])) e]
    exact det_sub_conj_ne_zero (signMatrix h hy)
  refine ⟨_, ((k D y hy.1).1 _).2 ⟨fun ξ => conjugateTauMatrix (τ y) i j + ((τ y - conjugateTauMatrix (τ y)) * (W ξ).adjugate) i j * (W ξ).det⁻¹,
    (DifferentiableOn.mul (Differentiable.differentiableOn ?_) ((differentiable_det hEntryDifferentiable).differentiableOn.inv
      (Set.forall_mem_image (p := fun ξ => (W ξ).det ≠ 0).2 k2))).const_add _,
      fun _ _ => rfl⟩, fun x hx => ?_⟩
  · simp only [mul_apply, adjugate_apply]
    refine Differentiable.fun_sum fun a _ => Differentiable.const_mul (differentiable_det fun b c => ?_) _
    simp only [updateRow_apply]
    split_ifs
    exacts [differentiable_const _, hEntryDifferentiable _ _]
  · have := congrArg (· * (W (D.co y x)).adjugate) (k1_2 (D.co y x) x hx (by rw [(coordinates_fixed h hx hy).1]; module))
    simp only [mul_assoc, mul_adjugate] at this
    simp only [← this]
    rw [mul_smul_comm, mul_one, Matrix.smul_apply, smul_eq_mul, mul_comm (det _), mul_inv_cancel_right₀ (k2 x hx.1),
      Matrix.sub_apply, add_sub_cancel]
theorem constantLift (k : ModelDimensionFormula) (hy : y ∈ IsTrivialOn D (realSquareMatrix l)) {f f' : Vec2 D.n ℝ → ℂ} (a : D.IsHolomorphicAtIdentity f) (a' : D.IsHolomorphicAtIdentity f')
    (b : ∀ x ∈ IsTrivialOn D (realSquareMatrix l), f' x ≠ 0 ∧ ‖f x / f' x‖ ≤ ‖f y / f' y‖) (hx : x ∈ IsTrivialOn D (realSquareMatrix l)) : f x / f' x = f y / f' y := by
  obtain ⟨φ, p1, p2⟩ := ((k D y hy.1).1 f).1 a
  obtain ⟨φ', hPhiProperty, hPhiCondition⟩ := ((k D y hy.1).1 f').1 a'
  obtain ⟨c1, c2⟩ := coordinates_fixed h hx hy
  have m : ∀ t : ℂ, t • D.co y x ∈ D.co y '' D.X → ∃ z ∈ IsTrivialOn D (realSquareMatrix l), φ (t • D.co y x) = f z ∧ φ' (t • D.co y x) = f' z :=
    fun t ⟨z, hz, e⟩ => ⟨z, smul_up_eq_self h hy hz (by rw [e, mulVec_smul, c1]), e ▸ (p2 z hz).symm, e ▸ (hPhiCondition z hz).symm⟩
  have z0 : (0 : ℂ) • D.co y x = D.co y y := (zero_smul _ _).trans (coeff_monomial_sum_of_not_mem (ad_mulVec_self y)).symm
  have hInvol : Differentiable ℂ fun t : ℂ => t • D.co y x := by fun_prop
  have := eqOn_of_isPreconnected_of_isMaxOn_norm (f := fun t : ℂ => φ (t • D.co y x) / φ' (t • D.co y x)) (c := 0)
    ((convex_on hy.1).is_linear_preimage ⟨fun a b => add_smul _ _ _, fun a b => smul_assoc _ _ _⟩).isPreconnected (exists_finite_valuation_conditions hy.1 c2)
    ((p1.comp hInvol.differentiableOn fun _ => id).div (hPhiProperty.comp hInvol.differentiableOn fun _ => id) fun t ht => by
      obtain ⟨z, hz, -, e⟩ := m t ht
      exact e.trans_ne (b z hz).1) ⟨y, hy.1, z0.symm⟩ (fun t ht => by
      obtain ⟨z, hz, e, e'⟩ := m t ht
      simpa only [Set.mem_setOf, Function.comp, e, e', z0, ← p2 y hy.1, ← hPhiCondition y hy.1] using (b z hz).2)
    (x := 1) ⟨x, hx.1, (one_smul _ _).symm⟩
  simpa only [Function.const, one_smul, z0, ← p2 y hy.1, ← hPhiCondition y hy.1, ← p2 x hx.1, ← hPhiCondition x hx.1] using this
theorem ext1 (hy : y ∈ IsTrivialOn D (realSquareMatrix l)) (b : padded_tensor_map_iff l *ᵥ ξ = ξ) (p : D.pm y *ᵥ ξ = ξ) {F G : Vec2 D.n ℂ → ℂ} (a : Differentiable ℂ F)
    (a' : Differentiable ℂ G) (e : ∀ x ∈ IsTrivialOn D (realSquareMatrix l), F (D.co y x) = G (D.co y x)) : F ξ = G ξ := by
  have hInvol : Differentiable ℂ fun t : ℂ => t • ξ := by fun_prop
  have := AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => (a.comp hInvol).analyticAt z) (fun z _ => (a'.comp hInvol).analyticAt z) (z₀ := 0)
    (mem_of_superset ((exists_finite_valuation_conditions hy.1 p).mem_nhds ⟨y, hy.1, (coeff_monomial_sum_of_not_mem (ad_mulVec_self y)).trans (zero_smul _ _).symm⟩) fun t ⟨z, hz, k⟩ =>
      show F (t • ξ) = G (t • ξ) from k ▸ e z (smul_up_eq_self h hy hz (by rw [k, mulVec_smul, b])))
  simpa using congrFun this 1

end PureShimura2.SubdataAndModularForms.R
