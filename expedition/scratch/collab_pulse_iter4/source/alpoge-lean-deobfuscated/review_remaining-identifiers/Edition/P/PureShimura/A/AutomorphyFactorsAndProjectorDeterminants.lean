/- Reading edition
Studies automorphy factors of congruence elements, proving a Hermitian determinant
transformation identity, their nonvanishing, and that projector determinants lie in the
conjugation-stable subfield, then assembles a weight basis statement.
-/

import P.PureShimura.P.PeriodMatricesAndCompatibleForms

set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.R
open Matrix Complex PureShimura2.L
open Siegel2 (CoordinateFamily MatrixFamily SymplecticIndex siegelProof hcLe2 periodGraphQuotient periodGraphInclusion toR intToRat intMatrixToReal2 IsInfinitesimallySymplectic conjugateTauMatrix complex_structure_properties gram_bounds)
open Siegel2.GaloisActionOnDomainPoints (local_rules)
open W (IsBoundedAlgebraic HasBoundedRepresentative IsTrivialOn realSquareMatrix reindexRat IsReduced2 isIrreducibleDatum hasBoundedDenominator)
open EntrywiseAnalyticAt (blockMinGram tensor2 domainActionMatrix)
open HasLocalProductExpansion (parameterFiber)
variable {D : Datum2} {g B : ℕ} {q : ℚ} {l : SquareMatrix D.n ℚ} {r : Fin D.n → MatrixFamily g ℚ} {τ : Vec2 D.n ℝ → CoordinateFamily g} {x y : Vec2 D.n ℝ} {B₀ : Frame2 D.L D.y₀}

theorem approximable_family_mono_bound (h : ApproximableFamily D l r τ B q) {B' : ℕ} (k : B ≤ B') : ApproximableFamily D l r τ B' q := by
  obtain ⟨⟨a1, a2, a3, hACondition, hAConclusion⟩, b, ⟨ζ, Z, c1, c2, finiteness_branch_of_auxiliary_results⟩, d⟩ := h
  exact ⟨⟨a1, a2, a3.imp fun _ e => ⟨e.1, e.2.1.trans k, e.2.2⟩, fun i => (hACondition i).imp fun _ e => ⟨e.1, e.2.1.trans k, e.2.2⟩, hAConclusion⟩, b,
    ⟨ζ, Z, c1, fun A a => ⟨(c2 A a).1.trans (Nat.cast_le.2 k), (c2 A a).2⟩, finiteness_branch_of_auxiliary_results⟩, fun y hy v f => ⟨(d y hy v f).1, fun e =>
      ((d y hy v f).2 e).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 k) (domainPairMatrix_nonneg2 hy.1 v))⟩⟩
theorem intToComplex_J : intToComplex (J (Fin g) ℤ) = J (Fin g) ℂ := Matrix.map_J _ (Int.castRingHom ℂ)
section
variable {ι d : Type} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d]
theorem conjTranspose_intToComplex (A : Matrix ι ι ℤ) : (intToComplex A)ᴴ = (intToComplex A)ᵀ := Matrix.ext fun i j => map_intCast (starRingEnd ℂ) (A j i)
theorem det_hermitian_form_transform {K M : Matrix ι ι ℂ} (e : Mᴴ * K * M = K) {F F' G G' : Matrix ι d ℂ} {u u' : Matrix d d ℂ} (a : M * F = F' * u)
    (b : M * G = G' * u') : (G'ᴴ * K * F').det * u.det * star u'.det = (Gᴴ * K * F).det := by
  rw [← det_conjTranspose, ← det_mul, mul_comm, ← det_mul, Matrix.mul_assoc, ← a, ← Matrix.mul_assoc, ← Matrix.mul_assoc u'ᴴ,
    ← conjTranspose_mul, ← b, conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Gᴴ, Matrix.mul_assoc Gᴴ, e]
theorem finite_entropy_projector {H : Matrix ι ι ℂ} (h : IsSeparatelyHolomorphic genericFiberMap.toSubring H) : IsSeparatelyHolomorphic genericFiberMap.toSubring (negProj H) :=
  fun i j => mul_mem (genericFiberMap.inv_mem (ofNat_mem genericFiberMap 2)) (sub_mem (h.mul h i j) (h i j))
theorem projector_det_mem_subfield {H : Matrix ι ι ℂ} (h : IsSeparatelyHolomorphic genericFiberMap.toSubring H) (M : Matrix ι ι ℤ) : (negProj H * intToComplex M * negProj H + (1 - negProj H)).det ∈ genericFiberMap :=
  IsSeparatelyHolomorphic.det (S := genericFiberMap.toSubring) fun i j => add_mem (((finite_entropy_projector h).mul (intToComplex_entries_mem _ M)).mul (finite_entropy_projector h) i j)
    (sub_mem (map_one (intToComplex (ι := ι)) ▸ intToComplex_entries_mem _ 1 i j) (finite_entropy_projector h i j))
end

section
variable (h : ApproximableFamily D l r τ B q) (hB : IsAdaptedFrame2 D.L D.y₀ D.y₀ B₀) {𝒥 : Vec2 D.n ℝ → ℂ} {p b : ℕ} {C : ℂ} (P : ArithmeticCompatibleForms l τ B₀ p b 𝒥 C)
  (hy : y ∈ IsTrivialOn D (realSquareMatrix l))
include hB
theorem conjugation_invariance {γ : IntGL D.n} (a : γ ∈ D.level2 3) (hx : x ∈ D.X) : ∃ u : Matrix (Fin (W.domainComplexDimension D)) (Fin (W.domainComplexDimension D)) ℂ,
    intToComplex γ.1 * parameterFiber D B₀ x = parameterFiber D B₀ (act2 γ x) * u ∧ u.det = D.idx5 (domainActionMatrix D γ) x :=
  exists_fiber_transfer_matrix hB hx (EntrywiseAnalyticAt.P.integral_automorph_props (isAut_unipotent_real a)).1 ((EntrywiseAnalyticAt.P.integral_automorph_props (isAut_unipotent_real a)).2.2 x hx)
theorem hermitian_det_transform_identity {γ : IntGL D.n} (a : γ ∈ D.level2 3) (hx : x ∈ D.X) (hy : y ∈ D.X) : ((parameterFiber D B₀ (act2 γ y))ᴴ * killingMatrix2 D.L ℂ * parameterFiber D B₀ (act2 γ x)).det *
    D.idx5 (domainActionMatrix D γ) x * star (D.idx5 (domainActionMatrix D γ) y) = ((parameterFiber D B₀ y)ᴴ * killingMatrix2 D.L ℂ * parameterFiber D B₀ x).det := by
  obtain ⟨u, u1, hLeMul3⟩ := conjugation_invariance hB a hx
  obtain ⟨u', hUSpec, hUEq⟩ := conjugation_invariance hB a hy
  rw [← hLeMul3, ← hUEq]
  exact det_hermitian_form_transform (by rw [conjTranspose_intToComplex]; exact cast_matrix_preserves_killing (isAut_unipotent_real a)) u1 hUSpec
theorem automorphy_factor_ne_zero5 {γ : IntGL D.n} (a : γ ∈ D.level2 3) (hx : x ∈ D.X) : D.idx5 (domainActionMatrix D γ) x ≠ 0 :=
  right_ne_zero_of_mul (left_ne_zero_of_mul ((hermitian_det_transform_identity hB a hx hx).trans_ne (gram_det_ne_zero_and_projection_eq hB hx).1))
omit hB in
theorem periodMatrix_transform (a : pairConsistencyIndicator h 3) (hx : x ∈ IsTrivialOn D (realSquareMatrix l)) : intToComplex a.1.2.1 * periodGraphInclusion (τ x) = periodGraphInclusion (τ (act2 a.1.1 x)) * Siegel2.den a.1.2.1 (τ x) := by
  rw [a.2.2.2.2 x hx, periodGraph_transform_integral _ (signMatrix h hx)]
include P hy
theorem ratIndicator : ∃ φ : pairConsistencyIndicator h 3 →* ℂ, ∀ a, φ a * star (φ a) = 1 ∧ ∀ x ∈ IsTrivialOn D (realSquareMatrix l),
    𝒥 (act2 a.1.1 x) * (Siegel2.den a.1.2.1 (τ x)).det ^ b = φ a * (D.idx5 (domainActionMatrix D a.1.1) x ^ p * 𝒥 x) := by
  have fx : ∀ a : pairConsistencyIndicator h 3, ∀ x ∈ IsTrivialOn D (realSquareMatrix l), act2 a.1.1 x ∈ IsTrivialOn D (realSquareMatrix l) := fun a x => action_mem_fixed_locus_of_commute a.2.1 a.2.2.2.1
  have hPowMulJNeZero : ∀ a : pairConsistencyIndicator h 3, ∀ x ∈ IsTrivialOn D (realSquareMatrix l), D.idx5 (domainActionMatrix D a.1.1) x ^ p * 𝒥 x ≠ 0 := fun a x hx =>
    mul_ne_zero (pow_ne_zero _ (automorphy_factor_ne_zero5 hB a.2.1 hx.1)) (P.2 x hx).1
  obtain ⟨χ, c0⟩ : ∃ χ : pairConsistencyIndicator h 3 → Vec2 D.n ℝ → ℂ, ∀ a, ∀ x ∈ IsTrivialOn D (realSquareMatrix l),
      𝒥 (act2 a.1.1 x) * (Siegel2.den a.1.2.1 (τ x)).det ^ b = χ a x * (D.idx5 (domainActionMatrix D a.1.1) x ^ p * 𝒥 x) :=
    ⟨fun a x => 𝒥 (act2 a.1.1 x) * (Siegel2.den a.1.2.1 (τ x)).det ^ b / (D.idx5 (domainActionMatrix D a.1.1) x ^ p * 𝒥 x),
      fun a x hx => (div_mul_cancel₀ _ (hPowMulJNeZero a x hx)).symm⟩
  have c1 : ∀ a, ∀ x ∈ IsTrivialOn D (realSquareMatrix l), χ a x * star (χ a y) = 1 := fun a x hx => by
    have hSymplecticIdentity := det_hermitian_form_transform (K := J (Fin g) ℂ) (by
      rw [conjTranspose_intToComplex, ← Siegel2.GaloisActionOnDomainPoints.intToComplex_transpose, ← intToComplex_J, ← map_mul, ← map_mul, SymplecticGroup.mem_iff'.1 a.1.2.2]) (periodMatrix_transform h a hx) (periodMatrix_transform h a hy)
    have e1 := (P.2 _ (fx a x hx)).2 _ (fx a y hy)
    have e2 := (P.2 x hx).2 y hy
    have e3 := congrArg star (c0 a y hy)
    have hXYRelation := det_sub_conj_pair_ne_zero h hx hy
    rw [(periodGraph_adjoint_relations (signMatrix h hy).1).1, (periodGraph_adjoint_relations (signMatrix h (fx a y hy)).1).1] at hSymplecticIdentity
    rw [← quotient_mul_inclusion3] at hXYRelation
    simp only [star_mul', star_pow] at e3
    refine mul_right_cancel₀ (mul_ne_zero P.1 (pow_ne_zero b hXYRelation)) ?_
    nth_rw 1 [← e2]
    rw [← hSymplecticIdentity, ← hermitian_det_transform_identity hB a.2.1 hx.1 hy.1]
    linear_combination (Siegel2.den a.1.2.1 (τ x)).det ^ b * star (Siegel2.den a.1.2.1 (τ y)).det ^ b * e1 -
      ((parameterFiber D B₀ (act2 a.1.1 y))ᴴ * killingMatrix2 D.L ℂ * parameterFiber D B₀ (act2 a.1.1 x)).det ^ p * (star (𝒥 (act2 a.1.1 y)) *
        star (Siegel2.den a.1.2.1 (τ y)).det ^ b * c0 a x hx + χ a x * (D.idx5 (domainActionMatrix D a.1.1) x ^ p * 𝒥 x) * e3)
  have c2 : ∀ a, ∀ x ∈ IsTrivialOn D (realSquareMatrix l), χ a x = χ a y := fun a x hx =>
    mul_right_cancel₀ (right_ne_zero_of_mul_eq_one (c1 a y hy)) ((c1 a x hx).trans (c1 a y hy).symm)
  have finiteness_branch_of_auxiliary_results : ∀ a a', χ (a * a') y = χ a y * χ a' y := fun a a' => mul_right_cancel₀ (hPowMulJNeZero (a * a') y hy) (by
    rw [← c0 _ y hy, Subgroup.coe_mul, Prod.fst_mul, Prod.snd_mul, action_mul5, (((gram_bounds g).2.1 a'.1.2).2 _ (signMatrix h hy)).2,
      ← a'.2.2.2.2 y hy, show domainActionMatrix D (a.1.1 * a'.1.1) = domainActionMatrix D a.1.1 * domainActionMatrix D a'.1.1 from cast_integral_matrix_mul _ _, EntrywiseAnalyticAt.P.automorphyFactor_mul2 bounded_frobenius_prime_holds domain_automorphism_properties3 hy.1
        (EntrywiseAnalyticAt.P.integral_automorph_props (isAut_unipotent_real a'.2.1)).1 ((EntrywiseAnalyticAt.P.integral_automorph_props (isAut_unipotent_real a'.2.1)).2.2 y hy.1), det_mul, ← c2 a _ (fx a' y hy)]
    linear_combination (Siegel2.den a'.1.2.1 (τ y)).det ^ b * c0 a _ (fx a' y hy) +
      χ a (act2 a'.1.1 y) * D.idx5 (domainActionMatrix D a.1.1) (act2 a'.1.1 y) ^ p * c0 a' y hy)
  exact ⟨⟨⟨fun a => χ a y, mul_right_cancel₀ (left_ne_zero_of_mul_eq_one (c1 1 y hy)) (by rw [← finiteness_branch_of_auxiliary_results, one_mul, one_mul])⟩, finiteness_branch_of_auxiliary_results⟩,
    fun a => ⟨c1 a y hy, fun x hx => (c0 a x hx).trans (congrArg (· * _) (c2 a x hx))⟩⟩
theorem automorphy_factor_transform (s1 : IsSeparatelyHolomorphic genericFiberMap.toSubring (iSmulAd D.L (permutationTags y))) (s2 : IsSeparatelyHolomorphic genericFiberMap.toSubring (I • local_rules (hcLe2 (τ y)))) (a : pairConsistencyIndicator h 3)
    (hx : x ∈ IsTrivialOn D (realSquareMatrix l)) : 𝒥 (act2 a.1.1 x) * (Siegel2.den a.1.2.1 (τ x)).det ^ b = D.idx5 (domainActionMatrix D a.1.1) x ^ p * 𝒥 x := by
  obtain ⟨φ, c⟩ := ratIndicator h hB P hy
  have g2 := det_sub_conj_ne_zero (signMatrix h hy)
  rw [← quotient_mul_inclusion3] at g2
  have p1 := (upperProj_eq D y).symm.trans (gram_det_ne_zero_and_projection_eq hB hy.1).2
  have p2 := complex_structure_eq_period_projection (signMatrix h hy)
  generalize iSmulAd D.L (permutationTags y) = H, I • local_rules (hcLe2 (τ y)) = H' at s1 s2 p1 p2
  have hPhiMulDetPow : ∀ a : pairConsistencyIndicator h 3, φ a * (negProj H * intToComplex a.1.1.1 * negProj H + (1 - negProj H)).det ^ p = (negProj H' * intToComplex a.1.2.1 * negProj H' + (1 - negProj H')).det ^ b ∧
      (negProj H' * intToComplex a.1.2.1 * negProj H' + (1 - negProj H')).det ^ b ≠ 0 := fun a => by
    obtain ⟨u, u1, hLeMul3⟩ := conjugation_invariance hB a.2.1 hy.1
    have f := action_mem_fixed_locus_of_commute a.2.1 a.2.2.2.1 hy
    have e1 := det_projection_mul_eq (gram_det_ne_zero_and_projection_eq hB hy.1).1 p1 (intToComplex a.1.1.1)
    have e2 := det_projection_mul_eq g2 p2 (intToComplex a.1.2.1)
    have e3 := det_sub_conj_pair_ne_zero h f hy
    rw [← quotient_mul_inclusion3] at e3
    rw [u1, ← Matrix.mul_assoc _ _ u, det_mul _ u, hLeMul3] at e1
    rw [periodMatrix_transform h a hy, ← Matrix.mul_assoc (periodGraphQuotient _), det_mul] at e2
    refine ⟨mul_right_cancel₀ (mul_ne_zero P.1 (pow_ne_zero b g2)) ?_, pow_ne_zero _ (left_ne_zero_of_mul (e2.trans_ne
      (mul_ne_zero e3 (((gram_bounds g).2.1 _).2 _ (signMatrix h hy)).1)))⟩
    nth_rw 1 [← (P.2 y hy).2 y hy]
    rw [mul_left_comm _ C, ← mul_pow, e2, mul_mul_mul_comm, ← mul_pow, e1]
    linear_combination (Siegel2.den a.1.2.1 (τ y)).det ^ b * (P.2 _ f).2 y hy -
      star (𝒥 y) * ((parameterFiber D B₀ y)ᴴ * killingMatrix2 D.L ℂ * parameterFiber D B₀ (act2 a.1.1 y)).det ^ p * (c a).2 y hy
  have u0 := fun a => right_ne_zero_of_mul ((hPhiMulDetPow a).1.trans_ne (hPhiMulDetPow a).2)
  have g1 := pow_mem (det_affine_mem_shiftAlgebra (A := fun m : ℤ => intToComplex (a ^ m).1.1.1) (matrix_power_entries_mem_shiftAlgebra ((Units.coeHom _).comp ((MonoidHom.fst _ _).comp
    (pairConsistencyIndicator h 3).subtype)) (γ := a) (((canonical_heights_holds3 D 3).1 _).1 a.2.1).2) (negProj H) (negProj H) (1 - negProj H)) p
  have hPowMem := pow_mem (det_affine_mem_shiftAlgebra (A := fun m : ℤ => intToComplex (a ^ m).1.2.1) (matrix_power_entries_mem_shiftAlgebra ((Submonoid.subtype _).comp ((MonoidHom.snd _ _).comp
    (pairConsistencyIndicator h 3).subtype)) (γ := a) a.2.2.1) (negProj H') (negProj H') (1 - negProj H')) b
  have i := isIntegral_of_twisted_bounded (left_ne_zero_of_mul_eq_one (c a).1) (Function.ne_iff.2 ⟨0, u0 (a ^ (0 : ℤ))⟩) g1 (Set.mem_of_eq_of_mem
    (funext fun m => (congrArg (· * _) (map_zpow φ a m).symm).trans (hPhiMulDetPow (a ^ m)).1) hPowMem)
  have z : φ a ∈ genericFiberMap := Set.mem_of_eq_of_mem (eq_div_of_mul_eq (u0 a) (hPhiMulDetPow a).1)
    (genericFiberMap.div_mem (pow_mem (projector_det_mem_subfield s2 _) b) (pow_mem (projector_det_mem_subfield s1 _) p))
  have := small i fun σ => by
    have := norm_sq_eq_norm_mul_star z σ
    rw [(c a).1, map_one, norm_one, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero] at this
    rw [map_div₀, map_sub, map_one, map_ofNat, norm_div, Complex.norm_ofNat, div_lt_one three_pos]
    linarith [norm_sub_le (σ (φ a)) 1, norm_one (α := ℂ)]
  rw [(c a).2 x hx, sub_eq_zero.1 ((div_eq_zero_iff.1 this).resolve_right three_ne_zero), one_mul]
end

theorem weight_basis_from_core_statements (k : ModelDimensionFormula) (gatherAt : Siegel2.AdaptedPolynomialBasis) (nu : NumericalBounds) (hRate3 : boundedBasisAndDisplacement) (periodInput2 : boundedIntegralKernelStatement) (sp : ComplexStructureAlgebraicBound) (exceptionRateNNReal : nearbyBoundedFixedPoint) (hkLe3 : fixedPointRationalApprox) : ModularFunctionBounds.jacobianPowerRepresentation2 := fun n g =>
  ⟨1, one_pos, fun D l r τ B q p b 𝒥 C n1 s1 h a _ C0 e => by
    rw [one_mul, one_mul, pow_one]
    refine ⟨⟨a, holomorphic h k⟩, ⟨C, C0, e⟩, fun γ m δ c1 c2 finiteness_branch_of_auxiliary_results x hx => ?_⟩
    replace h := approximable_family_mono_bound h (Nat.le_add_right B (killingMatrix2 D.L ℤ).det.natAbs)
    have hAbsKillingDetLe : |(killingMatrix2 D.L ℤ).det| ≤ (B + (killingMatrix2 D.L ℤ).det.natAbs : ℕ) := by push_cast; omega
    obtain ⟨B₀, hB⟩ := EntrywiseAnalyticAt.P.eventual_base_mem (D := D)
    obtain ⟨C', P⟩ := exists_compatible_forms_of_norm_identity h hB k a C0 e
    obtain ⟨y, hy, Z, -, s⟩ := (main_statement_of_component_inputs exceptionRateNNReal hkLe3 n g q).choose_spec D l r τ _ n1 s1 hAbsKillingDetLe h x hx
    obtain ⟨_, _, _, -, t⟩ := (height_bound_of_coordinate_selection gatherAt nu hRate3 periodInput2 sp n g q).choose_spec D l r τ _ n1 s1 hAbsKillingDetLe h
    obtain ⟨_, _, -, t1, t2⟩ := (t Z _ le_rfl).2 y hy s
    exact automorphy_factor_transform h hB P hy t1.1 t2.1 ⟨(γ, δ), m, c1, c2, finiteness_branch_of_auxiliary_results⟩ hx⟩

end PureShimura2.SubdataAndModularForms.R
