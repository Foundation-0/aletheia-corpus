/- Reading edition
Constructs bounded local coordinate rings using nonvanishing evaluations, dehomogenized
polynomials and controlled numerators for derivatives of coordinate ratios.
-/

import P.PureShimura.C.ChartCoefficientBoundsAndFrameReduction
import P.SpecialPoints.G.GrowthFactorMonotonicity
import P.PureShimura.I.InvariantFunctionFieldValuations

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.C.LocalCoordinateBounds
open MvPolynomial hiding funext
open PureShimura2 PureShimura2.matrixSubring2 Fintype
open matrixSubring2.P (iota_injective)
open MatrixGroup (AuxiliaryBounds AlgNumbers)
open M (hCrossIntegral SubFamily FrobeniusNorm HasBoundedModelData GeneralPosition2)
open AlgebraicHeight (alg_bound_mono permutation_expansion_mono boundedPoly_C poly_bound_X boundedPoly_rename)
open scoped Classical
variable {T : AuxiliaryBounds} {m : T.termModel} {R R' b e j n : ℕ} {F : ℕ → ℕ} {x : T.X} {Φ u : T.R} {f : T.F}

theorem val_mul52 {G : Subgroup T.G} {z : ℂ} (h : Val G x f z) (q : T.φ f * T.ι u = T.ι Φ) : z * T.ev x u = T.ev x Φ := by
  obtain ⟨_, p, -, g, -, -, -, hStepAux5, a, c⟩ := h
  refine mul_right_cancel₀ hStepAux5 ?_
  rw [mul_right_comm, c, ← map_mul, ← map_mul]
  exact congrArg _ (iota_injective (by rw [map_mul, map_mul, ← a, ← q, mul_right_comm]))
theorem fourPermutations (h : GeneralPosition2 x) : ∃ ε, FrameworkConditions x ε := by
  obtain ⟨L, ε, a, -⟩ := exists_local_eval_subring T ⊥ x
  have : ∀ f, f ∈ L := fun f => by
    obtain ⟨j, p, g, p1, g1, e⟩ := (T.mem_const_range_iff _).1 ⟨f, rfl⟩
    obtain rfl | hStepAux5 := eq_or_ne g 0
    · rw [(map_eq_zero T.φ).1 (e.trans (by simp))]; exact L.zero_mem
    have := (map_ne_zero_iff _ h).2 hStepAux5
    exact ((a f _).1 ⟨j, p, mem_invariant_bot p, g, mem_invariant_bot g, p1, g1, this, e ▸ div_mul_cancel₀ _ ((map_ne_zero_iff _ iota_injective).2 hStepAux5),
      div_mul_cancel₀ _ this⟩).1
  exact ⟨ε.comp ((RingHom.id _).codRestrict L this), h, fun f => (a f _).2 ⟨this f, rfl⟩⟩
theorem frobenius_norm_mono2 (h : FrobeniusNorm m R) (l : R ≤ R') : FrobeniusNorm m R' := ⟨le_trans h.1 l, h.2.1.trans l, h.2.2.1.trans l, h.2.2.2.1.trans l,
  h.2.2.2.2.1.trans l, fun w a w' a' q => h.2.2.2.2.2 w a w' a' fun P Q p r => q P Q (permutation_expansion_mono p l) (permutation_expansion_mono r l)⟩
theorem polynomial_representation_mono (h : SubFamily m R Φ) (l : R ≤ R') : SubFamily m R' Φ := h.imp fun _ q => ⟨permutation_expansion_mono q.1 l, q.2⟩
theorem subfamily_bounds_of_model_bounds (h : FrobeniusNorm m b) : ArithmeticBoundSystem b fun j => SubFamily m (A j b) := evaluated_polynomial_bound_system (c := algebraMap AlgNumbers T.R) (ρ := m.z) h.1 h.2.1
theorem embed_ne_zero_of_eval_ne_zero (h : T.ev x u ≠ 0) : T.ι u ≠ 0 := (map_ne_zero_iff _ iota_injective).2 fun z => h (by rw [z, map_zero])
theorem coordinate_and_jacobian_ne_zero {a : complementDigitSum m n} (h : a.Support2 x) : hCrossIntegral m x (a.I 0) ≠ 0 ∧ T.ev x (m.J a.I) ≠ 0 := mul_ne_zero_iff.1 ((map_mul _ _ _).symm.trans_ne h)
theorem exists_bounded_dehomogenization {i : m.κ} (z : T.ι (m.z i) ≠ 0) (h : SubFamily m (A j b) Φ) (d : T.extendedDegree e Φ) :
    ∃ y, T.φ y * T.ι (m.z i) ^ e = T.ι Φ ∧ polyQbar b (algebraicToField T) (coordRatio m i) j y := by
  obtain ⟨P, p, rfl⟩ := h
  obtain ⟨h1, h2⟩ := homogeneous_sum_components d (fun i => isHomogeneous_aeval2 m (homogeneousComponent_isHomogeneous i P))
    (show _ = ∑ i ∈ Finset.range (P.totalDegree + 1), _ by rw [← map_sum, sum_homogeneousComponent])
  have s : ∀ a, (homogeneousComponent e P).coeff a = 0 ∨ (homogeneousComponent e P).coeff a = P.coeff a := fun a => by
    rw [coeff_homogeneousComponent]; split_ifs <;> simp
  refine ⟨dehomogenizeEval m i (homogeneousComponent e P), ?_, _, ⟨(Finset.sup_mono fun a v => mem_support_iff.2 fun w => mem_support_iff.1 v
    ((s a).elim id (·.trans w))).trans p.1, fun a => (s a).elim (· ▸ AlgebraicHeight.bounded_zero3 (AlgebraicHeight.one_le_of_bounded (p.2 a))) (· ▸ p.2 a)⟩, rfl⟩
  rw [phi_dehomogenizeEval m i z (homogeneousComponent_isHomogeneous e P), div_mul_cancel₀ _ (pow_ne_zero _ z)]
  by_cases l : e ∈ Finset.range (P.totalDegree + 1)
  · rw [h1 e l, if_pos rfl]
  · rw [h2 l, homogeneousComponent_eq_zero _ _ (by simpa using l), map_zero]
theorem monomial_value_eq_aeval (c : m.κ →₀ ℕ) : m.generatorMonomial c = aeval m.z (monomial c (1 : AlgNumbers)) := by rw [aeval_monomial, map_one, one_mul]; rfl
theorem monomial_bound_of_mem_support (h : FrobeniusNorm m b) {c} (k : c ∈ m.χ) : productCoeff b (monomial c (1 : AlgNumbers)) :=
  ⟨(isHomogeneous_monomial _ (m.mapSub.2 c k)).totalDegree_le.trans h.2.2.1, AlgebraicHeight.monomial_coeff ((algebraic_bound_system h.1).mem_of_eq_zero_or_one_or_neg_one (j := 0) (.inr (.inl rfl))) _⟩
theorem jacobian_degree_of_supported (a : complementDigitSum m n) (h : a.Support2 x) : T.extendedDegree (T.k * (T.n + 1) + 1) (m.J a.I) := by
  obtain ⟨I, rfl, t, d, ht⟩ := a
  exact isHomogeneous_jacobian m I t (fun b => (ht b).1) fun z => h (by rw [z, mul_zero, map_zero])
theorem exists_bounded_derivative_numerator (g : MonotoneWithAckermannLowerBound F) (noether_normalization2 : M.PrimeAvoidanceFiniteness F) (generic_derivative_bound_of_inputs : genericDerivativeBound F) (partitionEntropy : M.BoundedIntegralProps F) (s : HasBoundedModelData m R) (a : complementDigitSum m n) (h : a.Support2 x) (i l) : ∃ r,
    T.extendedDegree (T.k * (T.n + 1) + 1) r ∧ SubFamily m (F^[8] R) r ∧ T.φ (a.d i (coordRatio m (a.I 0) l)) * T.ι (m.J a.I) = T.ι r := by
  obtain ⟨r, r1, r2, hPowLe45⟩ : ∃ r ∈ T.fixedPoints m.Γ, T.extendedDegree (T.k * (T.n + 1) + 1) r ∧ T.φ (a.d i (coordRatio m (a.I 0) l)) * T.ι (m.J a.I) = T.ι r := by
    obtain ⟨I, rfl, t, d, ht⟩ := a
    exact exists_invariant_numerator_derivation m I t d (fun b => (ht b).1) (fun i b => (ht b).2 i) x h i l
  obtain ⟨ξ, ge⟩ := (noether_normalization2 T m R s.1).2.1
  obtain ⟨ε, p⟩ := fourPermutations ge
  have s' := fun j : ℕ => frobenius_norm_mono2 s.1 (J.ground_iterate_mono_count g j.zero_le R)
  have st := fun j => (Function.iterate_succ_apply' F j R).ge
  have v : a.Support2 ξ := (map_ne_zero_iff _ ge).2 fun z => h (by rw [z, map_zero])
  have v0 := (coordinate_and_jacobian_ne_zero v).1
  have o := le_trans (by decide : 1 ≤ 65536) s.1.1
  have t : K.R.HasLocalFactorNetwork R (hCrossIntegral m ξ) (ε (coordRatio m (a.I 0) l)) :=
    ⟨Polynomial.C (X (a.I 0)) * Polynomial.X + Polynomial.C (-X l), Polynomial.natDegree_linear_le.trans o,
      fun k => by
        rcases k with _ | _ | k
        · simpa using show productCoeff R (-X l : MvPolynomial m.κ AlgNumbers) from ⟨by simpa using o, fun a => by
            rw [coeff_neg, coeff_X]; exact (algebraic_bound_system s.1.1).mem_of_eq_zero_or_one_or_neg_one (j := 0) (by split_ifs <;> simp)⟩
        · simpa using poly_bound_X o (a.I 0)
        · simpa [Polynomial.coeff_X] using boundedPoly_C (σ := m.κ) (AlgebraicHeight.bounded_zero3 (K := AlgNumbers) o), by
        rw [Polynomial.eval₂_add, Polynomial.eval₂_mul_X, Polynomial.eval₂_C, Polynomial.eval₂_C, map_neg, add_neg_eq_zero, mul_comm]
        simpa only [RingHom.coe_coe, aeval_X, hCrossIntegral] using val_mul52 (p.2 _) ((congrArg (· * _) (phi_coordRatio m (a.I 0) l)).trans
          (div_mul_cancel₀ _ (embed_ne_zero_of_eval_ne_zero v0))), fun z => v0 (by simpa using congrArg (·.coeff 1) z)⟩
  obtain ⟨q, hqNetworkInput, hqNetworkSpec, hDeltaLe, hqNetworkOutput⟩ : K.R.HasLocalFactorNetwork (F^[3] R) (hCrossIntegral m ξ) (ε (a.d i (coordRatio m (a.I 0) l))) := K.R.coordinate_polynomial_dependence (K.R.algebraic_over_mono
    (generic_derivative_bound_of_inputs T m _ (s' 2) ξ ε p n a i _ v (K.R.algebraic_over_mono (K.R.algebraic_of_local_factor_network s.1.1 s.1.2.1 t) (ValuationMatrixBounds.A_iterate_le_iterate (i := 0) g R))) (st 2)) ()
  obtain ⟨P, p1, p2⟩ := s.2 a.I
  have c := polynomial_bound_system (K := AlgNumbers) (s' 3).1 (s' 3).2.1
  have w : aeval (hCrossIntegral m ξ) P = T.ev ξ (m.J a.I) := by rw [p2, ev_aeval_coords]; rfl
  have B := s.1.1
  refine ⟨r, r2, polynomial_representation_mono (((partitionEntropy T m _ (s' 7) r).2 ?_).2.2.1 _ ((Setup6.ad B (Setup6.segmentProfile B (Setup6.standardProductBasis s.1.2.2.2.2.1) (Setup6.ad B (j := 0) s.1.2.2.2.1 o))
    (Setup6.standardProductBasis o)).trans (ValuationMatrixBounds.A_iterate_le_iterate (i := 0) g R)) r2 r1) (st 7), hPowLe45⟩
  rw [Function.iterate_succ_apply']
  refine (partitionEntropy T m _ (s' 6) r).1 ξ ge (K.R.algebraic_over_mono (K.R.algebraic_of_local_factor_network (s' 4).1 (s' 4).2.1 ⟨q.scaleRoots P, (q.natDegree_scaleRoots P).trans_le
    (hqNetworkInput.trans (J.ground_iterate_mono_count g (by decide) R)), fun k => ?_, ?_, fun z => hqNetworkOutput (Polynomial.ext fun k => ?_)⟩) (ValuationMatrixBounds.A_iterate_le_iterate g R))
  · exact permutation_expansion_mono (q.coeff_scaleRoots P k ▸ c.mul (c.le (i := 0) (hqNetworkSpec k)) (c.pow (j := 0) (permutation_expansion_mono p1 (J.ground_iterate_mono_count g (a := 0) (by decide) R))
      ((Nat.sub_le _ _).trans hqNetworkInput))) (ValuationMatrixBounds.A_iterate_le_iterate g R)
  · rw [← val_mul52 (p.2 _) hPowLe45, mul_comm, ← w]
    exact Polynomial.scaleRoots_eval₂_eq_zero _ hDeltaLe
  · simpa [w, (coordinate_and_jacobian_ne_zero v).2] using congrArg (·.coeff k) z
section
variable {B σ : Type} [CommRing B] [Fintype σ] {q : Fin 2 → AlgNumbers}
theorem conv (g : ScaleAtLeast65536 R') (n : card (Fin 2 ⊕ σ) ≤ R') (l : A j b ≤ R') (h : ∀ z, flagWeightsSatisfy (A j b) z → SubmoduleReindexing R' q z) {c : AlgNumbers →+* B} {ρ : σ → B}
    {y : B} (p : polyQbar b c ρ j y) : SubmoduleReindexing (A 4 R') (Sum.elim (c ∘ q) ρ) y := by
  obtain ⟨P, p, rfl⟩ := p
  obtain ⟨Q, u, v⟩ := (evaluated_polynomial_bound_system (c := algebraMap ℤ B) (ρ := Sum.elim (c ∘ q) ρ) g n).ev (j := 0) (f := c) (g := ρ)
    ((Fintype.card_le_of_injective _ Sum.inr_injective).trans n) (p.1.trans l) (fun a =>
      let ⟨Q, u, v⟩ := h _ (p.2 a)
      (congrArg (polyQbar R' · (Sum.elim (c ∘ q) ρ) 0 _) (RingHom.ext_int _ _)).mp (poly_bound_map_of_injective_reindex (c := algebraMap ℤ AlgNumbers) (ρ := q) c Sum.inl_injective
        (fun _ => rfl) ⟨Q, (baseError.integer_poly_size_iff_coeff_bound g).1 u, v⟩))
    fun t => poly_bound_generator g (Sum.inr t)
  exact ⟨Q, (baseError.integer_poly_size_iff_coeff_bound (Setup6.hundred_le_lam g)).2 u, v⟩
omit [Fintype σ] in
theorem bounded_expression_in_subring {ρ : σ → B} {y : B} {S : Subring B} (s : ∀ i, ρ i ∈ S) (h : SubmoduleReindexing R ρ y) : ∃ v : y ∈ S, SubmoduleReindexing R (fun i => (⟨ρ i, s i⟩ : S)) ⟨y, v⟩ := by
  obtain ⟨P, p, rfl⟩ := h
  have e : aeval ρ P = (aeval (fun i => (⟨ρ i, s i⟩ : S)) P).1 := (comp_aeval_apply (f := fun i => (⟨ρ i, s i⟩ : S)) S.subtype.toIntAlgHom P).symm
  exact ⟨(congrArg (· ∈ S) e).mpr (Subtype.prop _), P, p, Subtype.ext e⟩
end
theorem hBoxOrth (pt : DomainPointsHaveHermitianLifts) (s : FrobeniusNorm m b) (a : SubringExtensionData m n) (a0 : T.ev x a.u ≠ 0) (unitaryLieAlgebra : SubFamily m (A 7 b) a.u) (l : A 10 b ≤ R') {q : Fin 2 → AlgNumbers}
    (k : card (Fin 2 ⊕ Option m.κ) ≤ b) (sq : ∀ i, flagWeightsSatisfy R' (q i)) {ρ : Fin 2 ⊕ Option m.κ → a.A}
    (r1 : ∀ i, T.φ (ρ (.inl i)) = T.ι (algebraMap AlgNumbers T.R (q i))) (r2 : ∀ i, T.φ (ρ (.inr (some i))) = T.ι (m.z i) / T.ι (m.z (a.I 0)))
    (hPowLe45 : T.φ (ρ (.inr none)) * T.ι a.u = T.ι (m.z (a.I 0) ^ a.e)) : coeffBound2 R' fun ξ : _ → ℂ => ∃ y : a.A →+* ℂ, ξ = y ∘ ρ := by
  rintro w _ w' ξ h ⟨y, rfl⟩
  obtain ⟨-, ex, al⟩ := (pt T m n).1 a
  obtain ⟨P, p, unitaryLieAlgebra⟩ := unitaryLieAlgebra
  have v : ∀ x ε, a.FieldInequalityAt x ε → hCrossIntegral m x (a.I 0) ≠ 0 ∧ (∀ i, ε (ρ (.inl i)) = q i) ∧ (∀ i, ε (ρ (.inr (some i))) * hCrossIntegral m x (a.I 0) = hCrossIntegral m x i) ∧
      ε (ρ (.inr none)) * T.ev x a.u = hCrossIntegral m x (a.I 0) ^ a.e := fun x ε t =>
    have z := (coordinate_and_jacobian_ne_zero (matrixSubring2.P.chart_defined_of_unit_ne_zero a t.1)).1
    ⟨z, fun i => by simpa using val_mul52 (u := 1) (t.2 _) ((congrArg _ T.ι.map_one).trans ((mul_one _).trans (r1 i))), fun i => val_mul52 (t.2 _)
      (by rw [r2, div_mul_cancel₀ _ (embed_ne_zero_of_eval_ne_zero z)]), (val_mul52 (t.2 _) hPowLe45).trans (map_pow _ _ _)⟩
  have hEvalEqAeval : ∀ x, T.ev x a.u = aeval (hCrossIntegral m x) P := fun x => by rw [unitaryLieAlgebra, ev_aeval_coords]; rfl
  obtain ⟨g, x₀, t⟩ := al (fun z => a0 (by rw [z, map_zero])) y
  obtain ⟨z, v1, v2, v3⟩ := v _ _ t
  have e0 : hCrossIntegral m ((Units.mk0 _ z)⁻¹ • x₀) = g ∘ (y ∘ ρ) ∘ .inr ∘ some := funext fun i => (m.hOneLeZ2 i _ _).trans (by
    rw [pow_one, Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_eq_iff_eq_mul₀ z, mul_comm]; exact (v2 i).symm)
  have hInrSomeInjective := Sum.inr_injective (α := Fin 2) |>.comp (Option.some_injective m.κ)
  obtain ⟨x₁, e1⟩ := s.2.2.2.2.2 _ _ _ _ (equiv_aut_comp_injective_reindex h g hInrSomeInjective ((Setup6.standardProductBasis le_rfl).trans l)) ⟨_, e0⟩
  have h' := equiv_aut_comp_injective_reindex h g Function.injective_id le_rfl
  have c := polynomial_bound_system (K := AlgNumbers) s.1 k
  have o : 1 ≤ A 7 b := Setup6.constantLift s.1 (by decide)
  have u0 : hCrossIntegral m x₁ (a.I 0) = 1 := (congrFun e1 _).trans (AlgebraicHeight.eqv_coord_eq_of_bounded_const h' (alg_bound_mono ((algebraic_bound_system s.1).mem_of_eq_zero_or_one_or_neg_one (.inr (.inl rfl))) l)
    (mul_right_cancel₀ z ((v2 _).trans (one_mul _).symm)))
  have u1 : g (ξ (.inr none)) * T.ev x₁ a.u = 1 := by
    have := aeval_eq_zero_of_equiv h' (permutation_expansion_mono (c.sub2 (c.mul (poly_bound_X o (.inr none)) (boundedPoly_rename hInrSomeInjective p)) (c.mem_of_eq_zero_or_one_or_neg_one (.inr (.inl rfl)))) l) (by
      rw [map_sub, map_mul, aeval_X, aeval_rename, map_one, sub_eq_zero]
      refine (congrArg _ ((congrArg (aeval · P) e0.symm).trans ((hEvalEqAeval _).symm.trans (a.hu.1 _ _)))).trans ((mul_left_comm _ _ _).trans
        ((congrArg _ v3).trans ?_))
      rw [← mul_pow, Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel₀ z, one_pow])
    rw [map_sub, map_mul, aeval_X, aeval_rename, map_one, sub_eq_zero] at this
    rwa [hEvalEqAeval, e1]
  obtain ⟨ε, t⟩ := ex x₁ (right_ne_zero_of_mul_eq_one u1)
  obtain ⟨-, hWidthBound, periodVector3, hRingMapSpec⟩ := v _ _ t
  refine ⟨g.symm.toRingHom.comp ε, funext fun i => g.eq_symm_apply.2 ?_⟩
  rcases i with i | _ | i
  · exact (AlgebraicHeight.eqv_coord_eq_of_bounded_const h' (K.EqualityExpansion.height_bound_map (algebraMap AlgNumbers ℂ) (sq i)) (v1 i)).trans (hWidthBound i).symm
  · exact mul_right_cancel₀ t.1 (u1.trans (hRingMapSpec.trans (by rw [u0, one_pow])).symm)
  · exact (congrFun e1 i).symm.trans ((periodVector3 i).symm.trans (by rw [u0, mul_one]))
theorem ring (pt : DomainPointsHaveHermitianLifts) (s : HasBoundedModelData m b) (a : complementDigitSum m n) (h : a.Support2 x) {c} (k : c ∈ m.χ) (hEvShear : T.ev x (m.generatorMonomial c) ≠ 0) (hEvU : T.ev x u ≠ 0) {E : ℕ}
    (isUnit_det2 : T.extendedDegree (E * (T.k * (T.n + 1) + 2)) u) (hKPow : E ≤ A 1 b) (unitaryLieAlgebra : SubFamily m (A 6 b) u) (l : A 30 b ≤ R') {q : Fin 2 → AlgNumbers}
    (cd : card (Fin 2 ⊕ Option m.κ) ≤ b) (sq : ∀ i, flagWeightsSatisfy R' (q i)) (intCast_mulVec_eq : ∀ z, flagWeightsSatisfy (A 30 b) z → SubmoduleReindexing R' q z)
    (du : ∀ i l, ∃ r, T.extendedDegree (T.k * (T.n + 1) + 1) r ∧ SubFamily m b r ∧ T.φ (a.d i (coordRatio m (a.I 0) l)) * T.ι (m.J a.I) = T.ι r) :
    ∃ (a' : SubringExtensionData m n) (ρ : Fin 2 ⊕ Option m.κ → a'.A) (υ : Option m.κ → T.F), a'.tocomplementDigitSum = a ∧ T.ev x a'.u ≠ 0 ∧ SubFamily m (A 7 b) a'.u ∧
      ↑a'.cs = Set.range q ∧ BoundedGeneratingFamily (A 4 R') ρ ∧ (∀ i, T.φ (ρ (.inl i)) = T.ι (algebraMap AlgNumbers T.R (q i))) ∧
      (∀ i, T.φ (ρ (.inr (some i))) = T.ι (m.z i) / T.ι (m.z (a.I 0))) ∧ ∀ S, S = polyQbar b (algebraicToField T) υ →
      (∀ f, S 30 f → ∃ v : f ∈ a'.A, SubmoduleReindexing (A 4 R') ρ ⟨f, v⟩) ∧ (∀ i, S 0 (a.t i) ∧ (∀ t, S 12 (a.d i (ρ t))) ∧ ∀ j f, 12 ≤ j → S j f → S (j + 3) (a.d i f)) ∧
      (∀ f, Corresponds b m a (SubFamily m b) f → S 9 f) ∧ ∀ f, T.φ f * T.ι u = T.ι (m.z (a.I 0) * m.J a.I) ^ E → S 3 f := by
  have B := s.1.1
  have B' : ScaleAtLeast65536 R' := (Setup6.hundred_le_lam B).trans l
  have z0 : T.ι (m.z (a.I 0)) ≠ 0 := embed_ne_zero_of_eval_ne_zero (coordinate_and_jacobian_ne_zero h).1
  have r := subfamily_bounds_of_model_bounds s.1
  have hHomogeneous : T.extendedDegree m.e (m.generatorMonomial c) := monomial_value_eq_aeval c ▸ isHomogeneous_aeval2 m (isHomogeneous_monomial _ (m.mapSub.2 c k))
  have hMonomialSpec : SubFamily m (A 0 b) (m.generatorMonomial c) := ⟨_, monomial_bound_of_mem_support s.1 k, monomial_value_eq_aeval c⟩
  have sU : SubFamily m (A 7 b) (m.z (a.I 0) * m.J a.I * m.generatorMonomial c * u) :=
    r.mul (r.le (r.mul (r.mul (j := 0) (poly_bound_generator (c := algebraMap AlgNumbers T.R) B (a.I 0)) (s.2 a.I)) (r.le hMonomialSpec))) unitaryLieAlgebra
  have hEvalProdNeZero : T.ev x (m.z (a.I 0) * m.J a.I * m.generatorMonomial c * u) ≠ 0 := by rw [map_mul, map_mul]; exact mul_ne_zero (mul_ne_zero h hEvShear) hEvU
  obtain ⟨J, hJDehomogenize, hJBound⟩ := exists_bounded_dehomogenization (j := 0) z0 (s.2 a.I) (jacobian_degree_of_supported a h)
  obtain ⟨y, hyDehomogenize, y2⟩ := exists_bounded_dehomogenization z0 hMonomialSpec hHomogeneous
  obtain ⟨w, hWidthBound, periodVector3⟩ := exists_bounded_dehomogenization z0 unitaryLieAlgebra isUnit_det2
  have hPhiProdEq : T.φ (J * y * w) * T.ι (m.z (a.I 0)) ^ (1 + (T.k * (T.n + 1) + 1) + m.e + E * (T.k * (T.n + 1) + 2)) =
      T.ι (m.z (a.I 0) * m.J a.I * m.generatorMonomial c * u) := by simp only [map_mul, ← hJDehomogenize, ← hyDehomogenize, ← hWidthBound]; ring
  have hProdNeZero : J * y * w ≠ 0 := fun z => embed_ne_zero_of_eval_ne_zero hEvalProdNeZero (by rw [← hPhiProdEq, z, map_zero, zero_mul])
  obtain ⟨v, hvMulEqOne⟩ : ∃ v, v * (J * y * w) = 1 := ⟨_, inv_mul_cancel₀ hProdNeZero⟩
  have hPhiVMulEq : T.φ v * T.ι (m.z (a.I 0) * m.J a.I * m.generatorMonomial c * u) =
      T.ι (m.z (a.I 0) ^ (1 + (T.k * (T.n + 1) + 1) + m.e + E * (T.k * (T.n + 1) + 2))) := by
    rw [← hPhiProdEq, ← mul_assoc, ← map_mul, hvMulEqOne, map_one, one_mul, map_pow]
  let υ : Option m.κ → T.F := fun t => t.elim v (coordRatio m (a.I 0))
  have n1 := (Fintype.card_le_of_injective _ Sum.inr_injective).trans cd
  have g := evaluated_polynomial_bound_system (c := algebraicToField T) (ρ := υ) B n1
  have hStepAux5 := evaluated_polynomial_bound_system (c := algebraicToField T) (ρ := coordRatio m (a.I 0)) B s.1.2.1
  have up : ∀ j f, polyQbar b (algebraicToField T) (coordRatio m (a.I 0)) j f → polyQbar b (algebraicToField T) υ j f := fun j f =>
    poly_bound_map_of_injective_reindex (.id _) (Option.some_injective _) fun _ => rfl
  have hvPoly : polyQbar b (algebraicToField T) υ 0 v := poly_bound_generator B none
  have hVywPoly := g.mul (g.le (g.mul hvPoly (up _ _ y2))) (up _ _ periodVector3)
  have hSolvePhiMulPow : ∀ {f y' : T.F} {e}, T.φ f * T.φ J ^ e = T.φ y' → f = y' * (v * y * w) ^ e := fun {f y' e} t => by
    rw [← T.φ.injective ((map_mul _ _ _).trans ((congrArg _ (map_pow _ _ _)).trans t)), mul_assoc, ← mul_pow,
      show J * (v * y * w) = 1 by rw [← hvMulEqOne]; ring, one_pow, mul_one]
  have hCoordPoly := fun i => derivation_algebraic_eq_zero3 (algebraicToField T) (a.d i)
  have d1 : ∀ i t, polyQbar b (algebraicToField T) υ 8 (a.d i (coordRatio m (a.I 0) t)) := fun i t => by
    obtain ⟨p, p1, p2, hStep16⟩ := du i t
    obtain ⟨y', transpose_mul_killingForm_comm, hAux12⟩ := exists_bounded_dehomogenization (j := 0) z0 p2 p1
    rw [hSolvePhiMulPow (f := a.d i (coordRatio m (a.I 0) t)) (y' := y') (e := 1) (mul_right_cancel₀ (pow_ne_zero _ z0) (by rw [pow_one, mul_assoc, hJDehomogenize, hStep16, transpose_mul_killingForm_comm])), pow_one]
    exact g.mul (g.le (up _ _ hAux12)) hVywPoly
  have d2 : ∀ i t, polyQbar b (algebraicToField T) υ 12 (a.d i (υ t)) := by
    rintro i (_ | t)
    · rw [show a.d i (υ none) = -1 * (v * v) * a.d i (J * y * w) from (a.d i).leibniz_of_mul_eq_one hvMulEqOne |>.trans (by
        rw [smul_eq_mul]; ring)]
      exact g.mul (g.le (g.mul (g.mem_of_eq_zero_or_one_or_neg_one (.inr (.inr rfl))) (g.mul hvPoly hvPoly))) (derivation_bound_of_poly_bound B s.1.2.1 g up _ (hCoordPoly i) (d1 i)
        (hStepAux5.le (hStepAux5.mul (hStepAux5.le (hStepAux5.mul hJBound y2)) periodVector3)))
    · exact g.le (d1 i t)
  have d3 : ∀ i t, polyQbar b (algebraicToField T) υ 12 (a.d i (Sum.elim (algebraicToField T ∘ q) υ t)) := fun i => Sum.rec (fun t => g.mem_of_eq_zero_or_one_or_neg_one (.inl (hCoordPoly i _))) (d2 i)
  have hDegreeLe := cd.trans ((Setup6.standardProductBasis le_rfl).trans l)
  have el := fun f (p : polyQbar b (algebraicToField T) υ 30 f) => bounded_expression_in_subring (fun i => Subring.subset_closure (Set.mem_range_self i)) (conv B' hDegreeLe l intCast_mulVec_eq p)
  have cs : ((Finset.univ.image q : Finset AlgNumbers) : Set AlgNumbers) = Set.range q := by simp
  have cl : ∀ p, SubFamily m (A 30 b) p → p ∈ Subring.closure (algebraMap AlgNumbers T.R '' (Finset.univ.image q : Finset AlgNumbers) ∪ Set.range m.z) := fun p t =>
    (bounded_expression_in_subring (Sum.rec (fun i => Subring.subset_closure (.inl ⟨_, cs.ge ⟨i, rfl⟩, rfl⟩)) fun i => Subring.subset_closure (.inr ⟨i, rfl⟩))
      (conv (c := algebraMap AlgNumbers T.R) (ρ := m.z) B' (le_trans (by simp) hDegreeLe) l intCast_mulVec_eq t)).1
  let a' : SubringExtensionData m n := ⟨a, _, _, Finset.univ.image q, .closure (Set.range (Sum.elim (algebraicToField T ∘ q) υ)),
    ⟨isHomogeneous_mul (isHomogeneous_mul (isHomogeneous_mul (m.hOneLeZ2 _) (jacobian_degree_of_supported a h)) hHomogeneous) isUnit_det2, c, k, u, rfl, Set.pair_subset (cl _ (r.le unitaryLieAlgebra))
      (cl _ (r.le (i := 0) (s.2 _)))⟩, by
      rw [RingHom.map_closure, cs, ← Set.range_comp, ← Set.range_comp, Sum.comp_elim, Set.Sum.elim_range, Option.range_eq, Set.union_insert]
      exact congrArg _ (congrArg₂ _ ((eq_div_iff (embed_ne_zero_of_eval_ne_zero hEvalProdNeZero)).2 (hPhiVMulEq.trans (map_pow _ _ _))) (congrArg₂ _
        (congrArg _ (funext fun i => phi_algebraicToField _)) (congrArg _ (funext (phi_coordRatio m _))))), fun i f p => by
      induction p using Subring.closure_induction with
      | mem f p => obtain ⟨t, rfl⟩ := p; exact (el _ (g.le (d3 i t))).1
      | zero => simp
      | one => simp
      | add f f' _ _ p p' => rw [map_add]; exact add_mem p p'
      | neg f _ p => rw [map_neg]; exact neg_mem p
      | mul f f' t t' p p' => rw [Derivation.leibniz]; exact add_mem (mul_mem t p') (mul_mem t' p)⟩
  refine ⟨a', fun i => ⟨_, Subring.subset_closure ⟨i, rfl⟩⟩, υ, rfl, hEvalProdNeZero, sU, cs, ⟨Setup6.standardProductBasis hDegreeLe, eq_top_iff.2 fun f _ =>
    (Subring.mem_map.1 (?_ : f.1 ∈ Subring.map a'.A.subtype _)).elim fun z t => (congrArg (· ∈ _) (Subtype.ext t.2)).mp t.1,
    hBoxOrth pt s.1 a' hEvalProdNeZero sU (Setup6.standardProductBasis ((Setup6.ack_iterate_mono_index (by decide)).trans l)) cd (fun i => alg_bound_mono (sq i) (Setup6.standardProductBasis le_rfl))
      (fun _ => phi_algebraicToField _) (phi_coordRatio m _) hPhiVMulEq⟩, fun _ => phi_algebraicToField _, phi_coordRatio m _, ?_⟩
  · rw [RingHom.map_closure, ← Set.range_comp]; exact f.2
  rintro _ rfl
  refine ⟨el, fun i => ⟨T.φ.injective ((a.ht i).1.trans (phi_coordRatio m _ _).symm) ▸ poly_bound_generator B (some _), d3 i, fun j f t =>
    derivation_bound_of_poly_bound B n1 g (fun _ _ => id) _ (hCoordPoly i) fun p => g.le (d2 i p)⟩, fun f ⟨e, e1, p, _, p2, p1, hStep16⟩ => ?_, fun f t => ?_⟩
  · obtain ⟨y', transpose_mul_killingForm_comm, hAux12⟩ := exists_bounded_dehomogenization (j := 0) z0 p2 p1
    rw [hSolvePhiMulPow (f := f) (y' := y') (e := e) (mul_right_cancel₀ (pow_ne_zero _ z0) (Eq.trans (by rw [← hStep16, map_mul, ← hJDehomogenize]; ring) transpose_mul_killingForm_comm.symm))]
    exact g.mul (g.le (up _ _ hAux12)) (g.pow hVywPoly (Setup6.standardProductBasis e1))
  · have : f * w = J ^ E := T.φ.injective (mul_right_cancel₀ (pow_ne_zero (E * (T.k * (T.n + 1) + 2)) z0) (by
      rw [map_mul, mul_assoc, hWidthBound, t, map_mul, ← hJDehomogenize, map_pow]; ring))
    rw [show f = J ^ E * (v * J * y) by linear_combination -f * hvMulEqOne + v * J * y * this]
    exact g.mul (g.pow (g.le (up _ _ hJBound)) hKPow) (g.mul (g.mul hvPoly (up _ _ hJBound)) (g.le (up _ _ y2)))

end PureShimuraBounds2.C.LocalCoordinateBounds
