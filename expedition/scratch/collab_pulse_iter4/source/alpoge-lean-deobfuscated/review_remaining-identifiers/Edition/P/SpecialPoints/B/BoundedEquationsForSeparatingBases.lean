/- Reading edition
Constructs bases from dimension and separation hypotheses, characterizes independence
through polynomial vanishing, and obtains bounded equations for replacement families.
-/

import P.SpecialPoints.P.ProjectiveModelReductionCriteria
import P.SpecialPoints.S.SeparatingFormsAndCosetFamilies
import P.SpecialPoints.B.BoundedFiberPolynomialReplacement

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds2.ProjectiveModelReduction.IntegralSpansAndAdjointDegrees
open PureShimura2 PureShimuraBounds2.K MvPolynomial PureShimura2.EntrywiseAnalyticAt.P PureShimura2.ModelValuationsAndHeights.K Function ThetaEval ThetaEval.ProjectiveImageBounds
open ThetaEval.EquivariantFiberConstruction (slash_apply_arithmetic_action slash_mul_of_mem_subgroup)
open Closure3 (natSmulCancels)
open HasLocalProductExpansion (AutomorphyHypothesis)
open EntrywiseAnalyticAt (domainActionMatrix certificateBoxes ProjectiveThetaImageInvariance automorphicFormsClosure)
open FunctionalTranscendence.HasBoundedAnnihilatingPolynomial (isAut_of_mem_congruence)
variable {D : Datum2} {M w N m b : ℕ} {Γ : Subgroup (IntGL D.n)} {u : Vec2 D.n ℝ → Fin N → Fin m → ℂ} {o : Fin N}

theorem distinguished_coordinate_is_form (h : ApproximableFamily D M w u Γ o) (i) : (u · o i) ∈ D.polynomialGrowthFunctions ∧ AutomorphyHypothesis D Γ w (u · o i) :=
  ⟨h.1.1 o i, fun γ g y hy => congrFun ((h.2.2.2.1 γ (h.2.2.1 g)).1 g y hy) i⟩
theorem basis_of_independent_same_size {η η' : Vec2 D.n ℝ → Fin m → ℂ} (h : ThetaCoordinateBounds.LinearIndependentCoords D η ∧ (∀ i, (η · i) ∈ D.polynomialGrowthFunctions ∧ AutomorphyHypothesis D Γ w (η · i)) ∧
    ∀ φ, φ ∈ D.polynomialGrowthFunctions ∧ AutomorphyHypothesis D Γ w φ → ∃ c : Fin m → ℂ, ∀ y ∈ D.X, φ y = ∑ i, c i * η y i) (l : ThetaCoordinateBounds.LinearIndependentCoords D η')
    (f : ∀ i, (η' · i) ∈ D.polynomialGrowthFunctions ∧ AutomorphyHypothesis D Γ w (η' · i)) : IntegralBasisChange D Γ w η' := by
  have k (φ) (p : φ ∈ D.polynomialGrowthFunctions ∧ AutomorphyHypothesis D Γ w φ) : (fun y : D.X => φ y) ∈ Submodule.span ℂ (Set.range fun i (y : D.X) => η y i) :=
    (Submodule.mem_span_range_iff_exists_fun ℂ).2 ((h.2.2 φ p).imp fun c e => funext fun y => by simp [e y y.2])
  haveI := FiniteDimensional.span_of_finite ℂ (Set.finite_range fun i (y : D.X) => η y i)
  have e := Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => k _ (f i)))
    ((finrank_span_eq_card h.1).trans (finrank_span_eq_card l).symm).le
  refine ⟨l, f, fun φ p q => ((Submodule.mem_span_range_iff_exists_fun ℂ).1 (e.ge (k φ ⟨p, q⟩))).imp fun c e y hy => ?_⟩
  exact (congrFun e ⟨y, hy⟩).symm.trans (by simp [dotProduct])
theorem exists_basis_of_independent_card_bound {A : Type} (Y : Set A) (S : (A → ℂ) → Prop) (d : ℕ)
    (h : ∀ n (f : A → Fin n → ℂ), (∀ i, S (f · i)) → (LinearIndependent ℂ fun i (y : Y) => f y i) → n ≤ d) :
    ∃ m ≤ d, ∃ f : A → Fin m → ℂ, (∀ i, S (f · i)) ∧ (LinearIndependent ℂ fun i (y : Y) => f y i) ∧
      ∀ φ, S φ → ∃ c : Fin m → ℂ, ∀ y ∈ Y, φ y = ∑ i, c i * f y i := by
  classical
  let T : ℕ → Prop := fun n => ∃ f : A → Fin n → ℂ, (∀ i, S (f · i)) ∧ LinearIndependent ℂ fun i (y : Y) => f y i
  obtain ⟨f, a, b⟩ : T (Nat.findGreatest T d) := Nat.findGreatest_spec d.zero_le ⟨fun _ => Fin.elim0, fun i => i.elim0, linearIndependent_empty_type⟩
  refine ⟨_, Nat.findGreatest_le d, f, a, b, fun φ p => ?_⟩
  have m : (fun y : Y => φ y) ∈ Submodule.span ℂ (Set.range fun i (y : Y) => f y i) := by
    by_contra n
    have t : T (Nat.findGreatest T d + 1) := ⟨fun y => Fin.cons (φ y) (f y), fun i => Fin.cases p a i, by
      convert linearIndependent_finCons.2 ⟨b, n⟩ using 1
      funext i
      refine Fin.cases rfl (fun _ => rfl) i⟩
    obtain ⟨f', a', b'⟩ := id t
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (h _ f' a' b') t
  obtain ⟨c, e⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 m
  exact ⟨c, fun y hy => (congrFun e ⟨y, hy⟩).symm.trans (by simp)⟩

theorem separating_basis_construction (cn : ProjectiveThetaImageInvariance) (haStep : automorphicFormsClosure) (lv : F.CanonicalHeights2) : separatingBasisConstruction := fun D M w d Γ le _ hGamma dim sep => by
  have hCongruenceAction : ∀ g : D.level2 M, IsAut2 D.L D.y₀ g.1 := fun g => (((lv D M).1 g.1).1 g.2).1
  obtain ⟨m, hMProp, f, a, li, b⟩ := exists_basis_of_independent_card_bound D.X (fun φ => φ ∈ D.polynomialGrowthFunctions ∧ AutomorphyHypothesis D Γ w φ) d fun n f a b => dim n f (fun i =>
    let ⟨⟨p, B, c, q⟩, l⟩ := a i
    ⟨⟨p, B, c, fun y hy => q y hy.1⟩, fun γ hγ _ y hy => l γ hγ y hy.1⟩) b
  let H := Γ.subgroupOf (D.level2 M)
  let φ : D.level2 M ⧸ H ≃ Fin (Γ.relIndex (D.level2 M)) := Nat.equivFinOfCardPos hGamma
  let U : D.level2 M → Vec2 D.n ℝ → Fin m → ℂ := fun g y i => certificateBoxes D g⁻¹.1 w (f · i) y
  have u1 : ∀ g g' : D.level2 M, ∀ y ∈ D.X, U g y = U g' y ↔ (g : D.level2 M ⧸ H) = g' := fun g g' y hy => by
    rw [QuotientGroup.eq]
    refine ⟨fun e => by_contra fun n => ?_, fun e => funext fun i => ?_⟩
    · obtain ⟨ψ, p1, p2, hPsiSep, hPsiSepAux⟩ := sep _ (arithmeticAction_mem_of_terms (hCongruenceAction g'⁻¹) hy)
      obtain ⟨c, q⟩ := b ψ ⟨p1, p2⟩
      have s : ∀ x : D.level2 M, certificateBoxes D x⁻¹.1 w ψ y = ∑ i, c i * U x y i := fun x => by
        simp only [U, certificateBoxes, q _ (arithmeticAction_mem_of_terms (hCongruenceAction x⁻¹) hy), Finset.sum_div, mul_div_assoc]
      have z := hPsiSepAux _ (g⁻¹ * g').2 n
      rw [← arithmeticAction_mul_apply, ← Subgroup.coe_mul, mul_inv_cancel_right] at z
      have r := s g
      rw [e, ← s g', certificateBoxes, z, zero_div] at r
      exact div_ne_zero hPsiSep (pow_ne_zero _ (finite_coord_valuations_below_one cn (hCongruenceAction g'⁻¹) hy).1) r.symm
    · have := slash_mul_of_mem_subgroup cn (a i).2 (δ := (g⁻¹ * g').1) e (hCongruenceAction _) (hCongruenceAction g'⁻¹) hy
      rwa [← Subgroup.coe_mul, mul_inv_cancel_right] at this
  let u : Vec2 D.n ℝ → Fin (Γ.relIndex (D.level2 M)) → Fin m → ℂ := fun y q => U (φ.symm q).out y
  have inj : ∀ y ∈ D.X, Function.Injective (u y) := fun y hy q q' e => φ.symm.injective (by
    have := (u1 _ _ y hy).1 e
    rwa [QuotientGroup.out_eq', QuotientGroup.out_eq'] at this)
  have mv : ∀ (γ : D.level2 M) q, SingleStepContraction D w u γ.1 q (φ (γ⁻¹ • φ.symm q)) := fun γ q y hy => by
    have e : U (γ⁻¹ * (φ.symm q).out) y = u y (φ (γ⁻¹ • φ.symm q)) := (u1 _ _ y hy).2 (by
      rw [QuotientGroup.out_eq', Equiv.symm_apply_apply]
      exact MulAction.Quotient.mk_smul_out H γ⁻¹ _)
    rw [← e]
    funext i
    have := slash_apply_arithmetic_action cn (w := w) (f := (f · i)) (δ := (φ.symm q).out⁻¹.1) (hCongruenceAction γ) hy
    rw [← Subgroup.coe_mul, show (φ.symm q).out⁻¹ * γ = (γ⁻¹ * (φ.symm q).out)⁻¹ by rw [mul_inv_rev, inv_inv]] at this
    exact this
  have hTranslateRelation : ∀ γ : D.level2 M, SingleStepContraction D w u γ.1 (φ (1 : D.level2 M)) (φ (γ⁻¹ : D.level2 M)) := fun γ => by
    have := mv γ (φ (1 : D.level2 M))
    rwa [Equiv.symm_apply_apply, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one] at this
  have u0 : ∀ y ∈ D.X, u y (φ (1 : D.level2 M)) = f y := fun y hy => ((u1 _ 1 y hy).2 (by
    rw [QuotientGroup.out_eq', Equiv.symm_apply_apply])).trans (funext fun i => by
      show certificateBoxes D (1 : D.level2 M)⁻¹.1 w (f · i) y = _
      rw [inv_one, OneMemClass.coe_one, certificateBoxes, arithmeticAction_one_apply, show domainActionMatrix D 1 = 1 from L.cast_integral_matrix_one, matrixPointMap_one cn hy, one_pow, div_one])
  suffices intCast_mulVec_eq : ApproximableFamily D M w u Γ (φ (1 : D.level2 M)) from ⟨m, hMProp, u, _, intCast_mulVec_eq, basis_of_independent_same_size ⟨li, a, b⟩ (by
    rw [ThetaCoordinateBounds.LinearIndependentCoords, show (fun i (y : D.X) => u y (φ (1 : D.level2 M)) i) = fun i (y : D.X) => f y i from
      funext fun i => funext fun y => congrFun (u0 y y.2) i]; exact li) (distinguished_coordinate_is_form intCast_mulVec_eq)⟩
  refine ⟨⟨fun q i => ((haStep D).2.2 _ w _ (hCongruenceAction _)).1 (a i).1, fun γ hγ =>
    ⟨(φ.symm.trans (MulAction.toPerm (⟨γ, hγ⟩ : D.level2 M)⁻¹)).trans φ, mv ⟨γ, hγ⟩⟩⟩, inj, le, fun γ hγ => ⟨fun p => ?_, fun p => ?_⟩,
    fun q => ⟨_, (φ.symm q).out⁻¹.2, ?_⟩⟩
  · have := hTranslateRelation ⟨γ, hγ⟩
    rwa [show (((⟨γ, hγ⟩ : D.level2 M)⁻¹ : D.level2 M) : D.level2 M ⧸ H) = (1 : D.level2 M) from QuotientGroup.eq.2 (by rw [inv_inv, mul_one]; exact p)] at this
  · have e := smul_right_injective _ (pow_ne_zero w (finite_coord_valuations_below_one cn (hCongruenceAction ⟨γ, hγ⟩) base_point_mem_domain).1) ((hTranslateRelation ⟨γ, hγ⟩ _ base_point_mem_domain).symm.trans (p _ base_point_mem_domain))
    have := QuotientGroup.eq.1 (φ.injective (inj _ base_point_mem_domain e))
    rwa [inv_inv, mul_one] at this
  · have := hTranslateRelation (φ.symm q).out⁻¹
    rwa [inv_inv, QuotientGroup.out_eq', Equiv.apply_symm_apply] at this

section
variable {κ μ : Type} [Fintype μ] [Fintype κ] [DecidableEq κ] [DecidableEq μ] {d : ℕ}
def VanishingDetectsZeroParameters (Y : (κ → ℂ) → Prop) (c : polynomialGrowthLiftSubring (κ ⊕ Option μ) d → ℂ) : Prop :=
  ∀ T : Option μ → ℂ, T none = 0 → (∀ x, Y x → eval (Sum.elim x T) (normalize_permutation_endpoints c) = 0) → ∀ a, T (some a) = 0
theorem polynomial_nondegeneracy_bound (s : Sc) [CompatibleData complexEquality s] [levelPowerOperator s (Fintype.card κ) 2] [levelPowerOperator s d 2] {Y : (κ → ℂ) → Prop} (h : coeffBound2 (s.affineLineGrading 0) Y) [levelPowerOperator s (Fintype.card μ) 3] :
    coeffBound2 (s.affineLineGrading 50) (VanishingDetectsZeroParameters (μ := μ) (d := d) Y) := by
  have := (IsBoundedDefinable.of_dist_le2 (s := s) h).comp
  unfold VanishingDetectsZeroParameters
  exact predicate_bound_at_level s 50
end
theorem exists_bounded_related_equation (exists_common_evaluation_basis2 : BoundedRelatedRepresentativeProperty) {r m j n c : ℕ} {Y : (Fin r → ℂ) → Prop} (exists_model_with_given_periods : ScaleAtLeast65536 b) (l : n + r + j + N + m ≤ b) (t1 : c ≤ (2 * b + 1) ^ (n * n))
    (complex_invariant_of_bounded_image : coeffBound2 b Y) (h : ∀ a : Fin (N.factorial ^ c + 1) → polynomialGrowthLiftSubring (Fin r ⊕ Option (Fin m)) (N * (j + 1)) → ℂ, (∀ i, HasDistinctWeightedFibers Y j N (a i)) →
      ∃ i l, i ≠ l ∧ hCoeffIdentity Y j N (a i, a l)) {a : polynomialGrowthLiftSubring (Fin r ⊕ Option (Fin m)) (N * (j + 1)) → ℂ} (g : HasDistinctWeightedFibers Y j N a ∧ VanishingDetectsZeroParameters Y a) :
    ∃ a', (HasDistinctWeightedFibers Y j N a' ∧ VanishingDetectsZeroParameters Y a') ∧ productCoeff (A 20 b) (normalize_permutation_endpoints a') ∧ (hCoeffIdentity Y j N (a, a') ∨ hCoeffIdentity Y j N (a', a)) := by
  have e0 : (hFrame7 exists_model_with_given_periods).affineLineGrading 0 = b := rfl
  have nn : ∀ a i, a ≤ b → levelPowerOperator (hFrame7 exists_model_with_given_periods) a i := fun a i h => ⟨(h.trans e0.ge).trans (hFrame7 exists_model_with_given_periods).up⟩
  have := nn n 0 (by omega)
  have := nn r 2 (by omega)
  have := nn m 2 (by omega)
  have : levelPowerOperator (hFrame7 exists_model_with_given_periods) (N * (j + 1)) 2 := have := nn j 0 (by omega); have := nn N 0 (by omega); ⟨le_affineLineGrading_of_le _ _ _⟩
  have := nn j 2 (by omega)
  have := nn N 2 (by omega)
  have : levelPowerOperator (hFrame7 exists_model_with_given_periods) c 9 := ⟨t1.trans (le_affineLineGrading_of_le _ _ _)⟩
  have l1 : Fintype.card (polynomialGrowthLiftSubring (Fin r ⊕ Option (Fin m)) (N * (j + 1))) ≤ A 1 b := le_ack_six_of_scale_bound exists_model_with_given_periods _
  have hFactorialLe : N.factorial ^ c ≤ A 1 b := le_ack_six_of_scale_bound exists_model_with_given_periods _
  have hCardLe : Fintype.card (Fin r ⊕ Option (Fin m)) * (N * (j + 1)) ≤ A 1 b := le_ack_six_of_scale_bound exists_model_with_given_periods _
  have d0 : coeffBound2 ((hFrame7 exists_model_with_given_periods).affineLineGrading 0) Y := P.predicate_bound_mono complex_invariant_of_bounded_image e0.ge
  have d2 := P.predicate_bound_mono (joint_factorization_predicate_bound (μ := Fin m) (j := j) (N := N) (d := N * (j + 1)) (hFrame7 exists_model_with_given_periods) d0) (double_ack_level_le_ack_six exists_model_with_given_periods 60)
  have := nn (Fintype.card (Fin m)) 3 ((Fintype.card_fin m).trans_le (by omega))
  have d1 := P.predicate_bound_mono (distinct_fiber_predicate_bound (μ := Fin m) (j := j) (N := N) (d := N * (j + 1)) (hFrame7 exists_model_with_given_periods) d0) (double_ack_level_le_ack_six exists_model_with_given_periods 50)
  have d3 := P.predicate_bound_mono (polynomial_nondegeneracy_bound (μ := Fin m) (d := N * (j + 1)) (hFrame7 exists_model_with_given_periods) d0) (double_ack_level_le_ack_six exists_model_with_given_periods 50)
  obtain ⟨a', p, q, e⟩ := exists_common_evaluation_basis2 _ (A 1 b) _ (fun a => HasDistinctWeightedFibers Y j N a ∧ VanishingDetectsZeroParameters Y a) (hCoeffIdentity Y j N) (exists_model_with_given_periods.trans (P.le_ack_iterate2 1 b)) l1 hFactorialLe
    (fun _ _ _ _ e => .imp (d1 _ _ _ _ e) (d3 _ _ _ _ e)) d2 (fun a p => h a fun i => (p i).1) a g
  exact ⟨a', p, polynomial_bound_of_coeff_bounds (fun i => AlgebraicHeight.alg_bound_mono (q (i, ())) ((ThetaCoordinateBounds.ack_iterate_comp 9 1 b).trans_le (ThetaCoordinateBounds.ack_iterate_mono_index2 (by omega) b))) (hCardLe.trans (ThetaCoordinateBounds.ack_iterate_mono_index2 (by omega) b)), e⟩
variable {r j d : ℕ} {θ : Vec2 D.n ℝ → Fin r → ℂ} {c : polynomialGrowthLiftSubring (Fin r ⊕ Option (Fin m)) d → ℂ} (p : ∀ y ∈ D.X, HasWeightedFiberFactorization (normalize_permutation_endpoints c) j (θ y) (u y))
include p
theorem independent_of_nondegenerate_equation (n : VanishingDetectsZeroParameters (· ∈ natSmulCancels D.X θ) c) : ThetaCoordinateBounds.LinearIndependentCoords D (u · o) := Fintype.linearIndependent_iff.2 fun g e => n (fun a => a.elim 0 g) rfl (by
  rintro _ ⟨y, hy, s, s0, rfl⟩
  refine (p y hy s s0 0 g).trans (Finset.prod_eq_zero (Finset.mem_univ o) ?_)
  rw [Pi.smul_apply, dotProduct_smul, show g ⬝ᵥ u y o = 0 by simpa [dotProduct] using congrFun e ⟨y, hy⟩, smul_zero, sub_zero])
theorem nondegenerate_equation_of_independent (monoElt : ModelValuationsAndHeights.ModelChartReductionBridge) (intCast_mulVec_eq : ApproximableFamily D M w u Γ o) (l : ThetaCoordinateBounds.LinearIndependentCoords D (u · o)) : VanishingDetectsZeroParameters (· ∈ natSmulCancels D.X θ) c := fun T z h => by
  obtain ⟨β, hβ⟩ := (monoElt D).1
  obtain ⟨cd, ch⟩ := ModelValuationsAndHeights.K.ex monoElt hβ
  obtain ⟨y₀, m₀, modelPoint⟩ := ch.modelPoint (fun q : Fin N => ∑ a, T (some a) • (u · q a)) fun q =>
    (holomorphicAtIdentitySubalgebra D).sum_mem fun a _ => (holomorphicAtIdentitySubalgebra D).smul_mem (intCast_mulVec_eq.1.1 q a).1 _
  obtain ⟨q, -, e⟩ := Finset.prod_eq_zero_iff.1 ((factorization_of_scaled_factorization (p y₀ m₀) 0 fun a => T (some a)).symm.trans (Eq.trans
    (congrArg (fun z => eval (Sum.elim (θ y₀) z) (normalize_permutation_endpoints c)) (funext fun a => a.casesOn z.symm fun _ => rfl)) (h _ (theta_mem_projective_cone m₀))))
  obtain ⟨γ, g, v⟩ := intCast_mulVec_eq.2.2.2.2 q
  refine Fintype.linearIndependent_iff.1 l (fun a => T (some a)) (funext fun y => ?_)
  have m := arithmeticAction_mem_of_terms (isAut_of_mem_congruence (inv_mem g)) y.2
  have t := v _ m
  rw [← arithmeticAction_mul_apply, mul_inv_cancel, arithmeticAction_one_apply] at t
  have := modelPoint q (by simpa [dotProduct] using e) _ m
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, t, mul_left_comm _ (_ ^ w), ← Finset.mul_sum] at this ⊢
  rw [this, mul_zero]
omit p
attribute [local irreducible] normalize_permutation_endpoints A
theorem bounded_family_equation_replacement (cn : ProjectiveThetaImageInvariance) (compatible_family_of_fiber_data : EquivariantFiberLiftExists) (monoElt : ModelValuationsAndHeights.ModelChartReductionBridge) (sym : AuxiliaryPolynomialExistence4) (shiftDerivation : existsWeightZeroQuotient) (exists_common_evaluation_basis2 : BoundedRelatedRepresentativeProperty) : boundedFamilyEquationReplacement := by
  intro D M k r θ _ _ _ B W j N m u Γ o b exists_model_with_given_periods l ge complex_invariant_of_bounded_image intCast_mulVec_eq hLast
  have pm : ∀ {ν : Type} [Fintype ν] {Φ : MvPolynomial (Fin r ⊕ Option ν) ℂ} {x} {u : Fin N → ν → ℂ}, pairConsistencyIndicator Φ x u → Injective u →
    ∀ u', pairConsistencyIndicator Φ x u' ↔ ∃ e : Equiv.Perm (Fin N), u' = u ∘ e := fun h i => ((shiftDerivation _ _ _ _ _ _ h).2.1 i).2
  obtain ⟨c₀, g₀, p₀⟩ := exists_fiber_polynomial_of_injective_family W sym intCast_mulVec_eq.1 intCast_mulVec_eq.2.1
  obtain ⟨T, t1, t2⟩ := ThetaChartSetup.exists_finset_bounded_matrices D.n b
  have hModel := exists_pair_joint_factorization (j := j) (ν := Fin m) cn W compatible_family_of_fiber_data B.model.ne @pm sym ge t2
  obtain ⟨c, gc, al, e⟩ := exists_bounded_related_equation (Y := (· ∈ natSmulCancels D.X θ)) exists_common_evaluation_basis2 exists_model_with_given_periods l t1 complex_invariant_of_bounded_image hModel ⟨g₀, nondegenerate_equation_of_independent p₀ monoElt intCast_mulVec_eq hLast.1⟩
  obtain ⟨u', o', h, v⟩ := transfer_family_of_joint_factorization cn W compatible_family_of_fiber_data B.model.ne @pm monoElt intCast_mulVec_eq p₀ gc.1 e
  exact ⟨normalize_permutation_endpoints c, u', o', al, h, v, basis_of_independent_same_size ⟨hLast.1, hLast.2.1, fun φ q => hLast.2.2 φ q.1 q.2⟩ (independent_of_nondegenerate_equation v.1 gc.2) (distinguished_coordinate_is_form h)⟩

end PureShimuraBounds2.ProjectiveModelReduction.IntegralSpansAndAdjointDegrees
