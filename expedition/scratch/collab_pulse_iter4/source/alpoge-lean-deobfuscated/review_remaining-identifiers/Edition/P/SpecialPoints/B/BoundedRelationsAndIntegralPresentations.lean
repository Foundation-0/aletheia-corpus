/- Reading edition
Uses finite group orbits and bounded polynomial relations to obtain integral
presentations, homogeneous representatives for invariant elements, and bounds on joint
coordinate images.
-/

import P.SpecialPoints.B.BoundedInvariantAndVanishingStatements
import P.SpecialPoints.B.BoundedDependenceAndCoefficientDescent
import P.SpecialPoints.V.ValuationIntegralPolynomialMatrixLifting
import P.SpecialPoints.C.ComplexDefinabilityAndIdealBounds

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace PureShimuraBounds2.M.BoundedIntegralPresentations
open PureShimura2 PureShimura2.MatrixGroup.AuxiliaryBounds PureShimuraBounds2.K PureShimuraBounds2.K.R PureShimuraBounds2.K.P AlgebraicHeight MvPolynomial Function
open MatrixGroup (AuxiliaryBounds)
variable {T : AuxiliaryBounds} {m : T.termModel} {R n j : ℕ} {f : T.R} {F : ℕ → ℕ}
theorem defectIdeal : LatticeIndexBound := SupportingConsequences.defectIdeal everyAtom.polynomial_matrix_degree_bounds everyAtom.kerFixedField everyAtom.coordinate_height_transfer everyAtom.complex_equivalence_extension everyAtom.complex_fiber_witnesses
theorem A_le_iterated_bound (g : MonotoneWithAckermannLowerBound F) (R j : ℕ) (h : j ≤ 891 := by omega) : A j R ≤ hxPolar F R := aLeM g (n := 99) h R
theorem aeval_coordinates_eq_eval_aeval2 (x : T.X) (P : MvPolynomial m.κ AlgNumbers) : aeval (hCrossIntegral m x) P = T.ev x (aeval m.z P) := (comp_aeval_apply ..).symm
theorem bounded_representation_mono (h : SubFamily m n f) (l : n ≤ R) : SubFamily m R f := h.imp fun _ q => ⟨permutation_expansion_mono q.1 l, q.2⟩
theorem bounded_integrality_mono (h : IsBoundedIntegral m n f) (l : n ≤ R) : IsBoundedIntegral m R f := h.imp fun _ q => ⟨q.1, q.2.1.trans l, fun i => bounded_representation_mono (q.2.2.1 i) l, q.2.2.2⟩
theorem model_bound_mono3 (h : FrobeniusNorm m n) (l : n ≤ R) : FrobeniusNorm m R :=
  ⟨h.1.trans l, h.2.1.trans l, h.2.2.1.trans l, h.2.2.2.1.trans l, h.2.2.2.2.1.trans l, predicate_bound_mono h.2.2.2.2.2 l⟩
theorem model_bound_at_A (h : FrobeniusNorm m R) (j : ℕ) : FrobeniusNorm m (A j R) := model_bound_mono3 h (le_A_of_le j le_rfl)
theorem mem_iff_exists_aeval : f ∈ T.fixedPoints m.Γ ↔ ∃ P : MvPolynomial m.κ AlgNumbers, aeval m.z P = f := by rw [m.full, Algebra.adjoin_range_eq_range_aeval]; rfl
theorem ignoreExtra {Q : Polynomial T.R} {p : MvPolynomial m.κ AlgNumbers → Prop} (h : ∀ i, ∃ P, p P ∧ Q.coeff i = aeval m.z P) (z : p 0) :
    ∃ q : Polynomial (MvPolynomial m.κ AlgNumbers), q.natDegree ≤ Q.natDegree ∧ (∀ i, p (q.coeff i)) ∧ q.map (aeval m.z : _ →ₐ[AlgNumbers] T.R).toRingHom = Q := by
  choose P a e using h
  have : ∀ i, (∑ i ∈ Q.support, Polynomial.monomial i (P i)).coeff i = if i ∈ Q.support then P i else 0 := fun i => by
    simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq']
  refine ⟨_, Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i l => (this i).trans (if_neg fun o => (Polynomial.le_natDegree_of_mem_supp i o).not_gt l),
    fun i => ?_, Polynomial.ext fun i => ?_⟩
  · rw [this]; split_ifs; exacts [a i, z]
  · rw [Polynomial.coeff_map, this]; split_ifs with o; exacts [(e i).symm, (map_zero _).trans (Polynomial.notMem_support_iff.1 o).symm]
theorem bounded_polynomial_zero {σ : Type} (h : 1 ≤ n) : productCoeff n (0 : MvPolynomial σ AlgNumbers) := C_0 (σ := σ) (R := AlgNumbers) ▸ boundedPoly_C (bounded_zero3 h)
theorem bounded_relation_of_integral_map {L : Type} [CommRing L] [Nontrivial L] [Algebra AlgNumbers L] (h : IsBoundedIntegral m n f) (ψ : T.R →ₐ[AlgNumbers] L) : HasLocalFactorNetwork n (ψ ∘ m.z) (ψ f) := by
  obtain ⟨Q, a, d, c, e⟩ := h
  obtain ⟨q, d', c', rfl⟩ := ignoreExtra c (bounded_polynomial_zero ((c 0).elim fun _ u => one_le_of_bounded (u.1.2 0)))
  exact ⟨q, d'.trans d, c', ((eval_and_map_comp_alg_hom ..).1 f).trans ((congrArg ψ ((Polynomial.eval₂_eq_eval_map _).trans e)).trans (map_zero ψ)),
    (eval_and_map_comp_alg_hom ..).2.trans_ne (a.map _).ne_zero⟩
theorem exists_general_position_point (m : T.termModel) : ∃ ξ : T.X, GeneralPosition2 ξ := by
  have : Algebra.FiniteType AlgNumbers (aeval m.z : _ →ₐ[AlgNumbers] T.R).range := .of_surjective _ (AlgHom.rangeRestrict_surjective _)
  obtain ⟨φ, i⟩ := exists_injective_to_complex (k := AlgNumbers) (B := (aeval m.z : _ →ₐ[AlgNumbers] T.R).range)
  obtain ⟨w, e⟩ : ∃ w : m.κ → ℂ, ∀ P : MvPolynomial m.κ AlgNumbers, aeval w P = 0 ↔ aeval m.z P = 0 := ⟨_, fun P => by
    rw [← aeval_unique (φ.comp (aeval m.z).rangeRestrict)]; exact (map_eq_zero_iff φ i).trans Subtype.ext_iff⟩
  obtain ⟨x, -⟩ := not_forall.1 (mt eq_zero_of_ev T.hNeZeroUnit.1)
  obtain ⟨c, u, v⟩ := ((m.periodPoints2 _).1 ⟨x, rfl⟩).1
  obtain ⟨ξ, rfl⟩ := (m.periodPoints2 w).2 ⟨⟨c, u, fun l y o => v l y (by
    have := (e (X l)).1 (by rwa [aeval_X]); rw [aeval_X] at this; rw [this, map_zero])⟩, fun P => (e P).2⟩
  refine ⟨ξ, (injective_iff_map_eq_zero _).2 fun f z => ?_⟩
  obtain ⟨Q, a, b, c⟩ := m.exists_polynomial_simple_root f
  obtain ⟨q, -, -, rfl⟩ := ignoreExtra (p := fun _ => True) (fun i => (mem_iff_exists_aeval.1 (c i).1).imp fun _ y => ⟨trivial, y.symm⟩) trivial
  simpa using aeval_eq_zero_of_algebraic_lift (T.ev ξ) (θ := fun _ : Unit => f) (fun P => (e P).1) (fun _ => ⟨q, (Polynomial.eval₂_eq_eval_map _).trans b,
    (eval_and_map_comp_alg_hom ..).2.trans_ne (a.map _).ne_zero⟩) (X (.inr ())) (by simpa using z)
theorem degree_aeval_homogeneous {P : MvPolynomial m.κ AlgNumbers} (h : P.IsHomogeneous j) : T.extendedDegree j (aeval m.z P) := fun s x => by
  simp only [← aeval_coordinates_eq_eval_aeval2, show hCrossIntegral m (s • x) = s.1 • hCrossIntegral m x from funext fun i => (m.hOneLeZ2 i s x).trans (by rw [pow_one]; rfl)]
  rw [aeval_def, aeval_def, eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d y => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← h (mem_support_iff.1 y), Finsupp.weight_eq_sum,
    Pi.one_apply, mul_one, mul_left_comm]
theorem grading_coeff_eq_aeval_component (P : MvPolynomial m.κ AlgNumbers) (j : ℕ) : (T.indicatorWeight (aeval m.z P)).coeff j = aeval m.z (homogeneousComponent j P) := by
  conv_lhs => rw [← sum_homogeneousComponent P]
  simp only [map_sum, torusCoaction_homogeneous (degree_aeval_homogeneous (homogeneousComponent_isHomogeneous _ P)), Polynomial.finset_sum_coeff, Polynomial.coeff_monomial,
    Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with o
  exacts [rfl, by rw [homogeneousComponent_eq_zero _ _ (by omega), map_zero]]
theorem grading_degree_le_of_relation (h : HasLocalFactorNetwork n m.z f) : (T.indicatorWeight f).natDegree ≤ n := by
  obtain ⟨p, -, c, e, o⟩ := (polynomial_dependence_map_iff (ψ := T.indicatorWeight) (LeftInverse.injective torusCoaction_eval_one)).2 h
  refine nat_degree_root_le_coeff_bound o (fun i => Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun l y => ?_) ((Polynomial.eval₂_eq_eval_map _).symm.trans e)
  rw [Polynomial.coeff_map, show (aeval (T.indicatorWeight ∘ m.z) : _ →ₐ[AlgNumbers] _).toRingHom (p.coeff i) = _ from (comp_aeval_apply ..).symm, grading_coeff_eq_aeval_component,
    homogeneousComponent_eq_zero _ _ ((c i).1.trans_lt y), map_zero]
theorem mem_adjoin_of_bounded_representation (h : SubFamily m R f) : Ab R fun _ V => f ∈ m.A V ⊤ := fun p a b V v => by
  obtain ⟨P, s, rfl⟩ := h
  rw [aeval_def, eval₂_eq]
  exact sum_mem fun d _ => mul_mem (m.algebraMap_mem5 ((everyAtom.algebraic_height_properties R _ (height_bound_map (algebraMap AlgNumbers ℂ) (s.2 d))).2.2.2.2.2.1 p a b V v))
    (prod_mem fun i _ => pow_mem (m.z_mem2 V i) _)
theorem mem_integral_ring_of_bounded_integral (h : IsBoundedIntegral m R f) : Ab R fun _ V => f ∈ m.B V ⊥ := fun p a b V v => let ⟨_, q, _, c, e⟩ := h
  m.mem_integral_iff.2 ⟨fun g y => by rw [Subgroup.mem_bot.1 y, map_one]; rfl, AsympMonotone.T.isIntegral_of_monic_coeffs_mem2 _ q (fun i => mem_adjoin_of_bounded_representation (c i) p a b V v) e⟩
theorem exists_finite_fiber_values (h : HasLocalFactorNetwork n m.z f) : ∃ s : Finset T.R, f ∈ s ∧ s.card ≤ n ∧ (∀ r ∈ s, HasLocalFactorNetwork n m.z r) ∧ ∀ g ∈ m.Γ, ∀ r, T.ρ g r ∈ s ↔ r ∈ s := by
  classical
  obtain ⟨p, d, c, e, o⟩ := h
  have u : ∀ r, r ∈ (p.map (aeval m.z : _ →ₐ[AlgNumbers] T.R).toRingHom).roots.toFinset ↔ p.eval₂ (aeval m.z : _ →ₐ[AlgNumbers] T.R) r = 0 := fun r => by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots o, Polynomial.eval₂_eq_eval_map]; rfl
  refine ⟨_, (u f).2 e, (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (Polynomial.natDegree_map_le.trans d)),
    fun r y => ⟨p, d, c, (u r).1 y, o⟩, fun g y r => ?_⟩
  have := (eval_and_map_comp_alg_hom (T.ρ g).toAlgHom m.z p).1 r
  rw [show (T.ρ g).toAlgHom ∘ m.z = m.z from funext fun i => m.z_mem_invariants i g y] at this
  rw [u, u]
  exact (Eq.congr_left this).trans (map_eq_zero_iff _ (T.ρ g).injective)
theorem grading_rep (h : HasLocalFactorNetwork n m.z f) : ∃ A, Lattice3.logT m A ∧ f ∈ T.fixedPoints A ∧ A.relIndex m.Γ ∣ n.factorial := by
  classical
  obtain ⟨s, a, d, -, e⟩ := exists_finite_fiber_values h
  let φ : m.Γ →* Equiv.Perm s := MonoidHom.toHomPerm ⟨⟨fun g r => ⟨T.ρ g r, (e g g.2 r).2 r.2⟩, funext fun r => Subtype.ext (by simp; rfl)⟩,
    fun g g' => funext fun r => Subtype.ext (rho_mul_apply ..)⟩
  have k : (φ.ker.map m.Γ.subtype).subgroupOf m.Γ = φ.ker := Subgroup.comap_map_eq_self_of_injective m.Γ.subtype_injective _
  obtain ⟨B, l, fx⟩ := m.level_bound fun r : s => r.1
  refine ⟨φ.ker.map m.Γ.subtype, ⟨(T.up B l.op).1 _ fun g y => ⟨⟨g, l.le y⟩, Equiv.ext fun r => Subtype.ext (fx r g y), rfl⟩,
    Subgroup.map_subtype_le _, k.symm ▸ φ.normal_ker⟩, ?_, ?_⟩
  · rintro _ ⟨g, y, rfl⟩
    exact congrArg Subtype.val (Equiv.congr_fun y ⟨f, a⟩)
  · rw [Subgroup.relIndex, k, Subgroup.index_ker]
    exact (Subgroup.card_subgroup_dvd_card _).trans (by rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_coe]; exact Nat.factorial_dvd_factorial d)
theorem bounded_relation_signed_symm_sum {σ τ : Type} [Fintype σ] [Fintype τ] (b : ScaleAtLeast65536 R) (s : Fintype.card σ ≤ R) (t : Fintype.card τ ≤ R) {a : σ → ℂ} {c : τ → ℂ}
    (h : ∀ x, firstRadius ℂ R a (c x)) (k : ℕ) : HasLocalFactorNetwork (A 18 R) a (∑ t ∈ Finset.univ.powersetCard k, ∏ x ∈ t, -c x) := by
  have : levelPowerOperator (hcLe3 b) _ 0 := ⟨s⟩
  have : levelPowerOperator (hcLe3 b) _ 0 := ⟨t⟩
  have : levelPowerOperator (hcLe3 b) (Fintype.card (Finset τ)) 1 := ⟨Fintype.card_finset.trans_le (le_affineLineGrading_of_le (hcLe3 b) _ 1)⟩
  exact coordinate_polynomial_dependence (isAlgebraicOverCoords_apply b (funCoordCount s) (funCoordCount t) (le_affineLineGrading_of_le (hcLe3 b) _ 0) (f := fun w => ∑ t ∈ Finset.univ.powersetCard k, ∏ x ∈ t, -w.2 x) (bracket2 (hcLe3 b) 8)
    fun x => h x.1 ()) ()
variable (h : FrobeniusNorm m R)
include h
section
variable {ι : Type} [Fintype ι] {u : ι → T.R} (c : Fintype.card ι ≤ R) (r : ∀ i, HasLocalFactorNetwork R m.z (u i))
include c r
theorem rel (P : MvPolynomial (m.κ ⊕ ι) AlgNumbers) (z : aeval (Sum.elim m.z u) P = 0) :
    P ∈ Ideal.span {Q | productCoeff (A 21 R) Q ∧ aeval (Sum.elim m.z u) Q = 0} := by
  obtain ⟨ξ, g⟩ := exists_general_position_point m
  have e : ∀ P : MvPolynomial _ AlgNumbers, aeval (Sum.elim (hCrossIntegral m ξ) (T.ev ξ ∘ u)) P = 0 ↔ aeval (Sum.elim m.z u) P = 0 := fun P => by
    rw [← map_eq_zero_iff _ g, comp_aeval_apply]; exact Eq.congr_left (congrArg (aeval · P) (Sum.comp_elim ..).symm)
  have := mem_ideal_span_of_aeval_eq_zero h.1 h.2.1 defectIdeal c h.2.2.2.2.2 (a := hCrossIntegral m ξ) (c := T.ev ξ ∘ u) ⟨ξ, rfl⟩ (by
    rintro _ ⟨x, rfl⟩ P y; rw [aeval_coordinates_eq_eval_aeval2, map_eq_zero_iff _ g] at y; rw [aeval_coordinates_eq_eval_aeval2, y, map_zero]) (fun i => (polynomial_dependence_map_iff g).2 (r i)) P ((e P).2 z)
  exact Ideal.span_mono (fun Q q => And.intro q.1 ((e Q).1 q.2)) this
theorem bounded_joint_coordinate_range : coeffBound2 (A 25 R) (· ∈ Set.range fun x => (hCrossIntegral m x, fun i => T.ev x (u i))) := by
  have b := h.1
  have : levelPowerOperator (hcLe3 b) _ 0 := ⟨h.2.1⟩
  have : levelPowerOperator (hcLe3 b) _ 0 := ⟨c⟩
  have := (IsBoundedDefinable.of_dist_le2 (s := hcLe3 b) h.2.2.2.2.2).comp
  have := fun Q : {Q : MvPolynomial _ AlgNumbers // productCoeff (A 21 R) Q ∧ aeval (Sum.elim m.z u) Q = 0} => (Place2.of_dist_le2 (s := hcLe3 b) (poly_eval_bounded Q.2.1)).comp
  have : coeffBound2 (A 25 R) fun w : (m.κ → ℂ) × (ι → ℂ) => w.1 ∈ Set.range (hCrossIntegral m) ∧
    ∀ Q : {Q : MvPolynomial _ AlgNumbers // productCoeff (A 21 R) Q ∧ aeval (Sum.elim m.z u) Q = 0}, aeval (Sum.elim w.1 w.2) Q.1 = 0 := predicate_bound_at_level (hcLe3 b) 25
  refine (congrArg _ (funext fun w => propext ⟨?_, fun ⟨⟨x, y⟩, v⟩ => ?_⟩)).mpr this
  · rintro ⟨x, rfl⟩
    exact ⟨⟨x, rfl⟩, fun Q => (congrArg (aeval · Q.1) (Sum.comp_elim (T.ev x) ..).symm).trans ((comp_aeval_apply ..).symm.trans
      ((congrArg _ Q.2.2).trans (map_zero _)))⟩
  obtain ⟨B, l, fx⟩ := m.level_bound u
  obtain ⟨x', e⟩ := m.exists_point4 (aeval (Sum.elim m.z u)) (aeval (Sum.elim w.1 w.2)) l.op (fun P => (Algebra.adjoin_le (S := IsTrivialOn B) (by
    rintro _ ⟨i | i, rfl⟩; exacts [fun g a => m.z_mem_invariants i g (l.le a), fx i])) ((Algebra.adjoin_range_eq_range_aeval AlgNumbers (Sum.elim m.z u)).ge ⟨P, rfl⟩))
      (fun P z => (Ideal.span_le (I := RingHom.ker (aeval (Sum.elim w.1 w.2) : _ →ₐ[AlgNumbers] ℂ))).2 (fun Q q => v ⟨Q, q⟩) (rel h c r P z)) (X ∘ .inl)
      (fun k => aeval_X _ _) (by simpa using ((m.periodPoints2 _).1 ⟨x, y.symm⟩).1)
  exact ⟨x', Prod.ext (funext fun i => by simpa [hCrossIntegral] using (e (X (.inl i))).symm) (funext fun i => by simpa using (e (X (.inr i))).symm)⟩
end
theorem exists_bounded_invariant_polynomial (r : HasLocalFactorNetwork R m.z f) (a : f ∈ T.fixedPoints m.Γ) :
    ∃ P : MvPolynomial m.κ AlgNumbers, productCoeff (A 46 R) P ∧ f = aeval m.z P ∧ ∀ j, T.extendedDegree j f → P.IsHomogeneous j := by
  have b := h.1
  have : levelPowerOperator (hcLe3 b) _ 0 := ⟨h.2.1⟩
  obtain ⟨P, e⟩ := mem_iff_exists_aeval.1 a
  have e1 : f = aeval m.z (∑ j ∈ (T.indicatorWeight f).support, homogeneousComponent j P) := by
    refine (torusCoaction_eval_one f).symm.trans ?_
    rw [map_sum, Polynomial.eval_eq_sum]; simp only [one_pow, mul_one, ← grading_coeff_eq_aeval_component, e]; rfl
  have D := (IsBoundedDefinable.of_dist_le2 (s := hcLe3 b) (bounded_joint_coordinate_range h (u := fun _ : Unit => f) (le_affineLineGrading_of_le (hcLe3 b) _ 0) fun _ => r)).comp _
    (fun w : (m.κ → ℂ) × ℂ => (w.1, fun _ => w.2)) _ (h' := .mk' (h' := .stack))
  obtain ⟨Q, s, t, v⟩ := rep (containsSpecialLinear_A b 27) (le_A_of_le _ h.2.1) (predicate_bound_at_level (hcLe3 b) 27 (h := D)) (P := map (algebraMap AlgNumbers ℂ) _) (le_A_of_le _ ((Finset.sup_mono (support_map_subset ..)).trans
    ((totalDegree_finset_sum ..).trans (Finset.sup_le fun j y => (homogeneousComponent_isHomogeneous j P).totalDegree_le.trans
      ((Polynomial.le_natDegree_of_mem_supp j y).trans (grading_degree_le_of_relation r)))))) fun w ⟨x, y⟩ => by
        rw [← (Prod.ext_iff.1 y).1, eval_map, ← aeval_def, aeval_coordinates_eq_eval_aeval2, ← e1]; exact (congrFun (Prod.ext_iff.1 y).2 ()).symm
  refine ⟨Q, permutation_expansion_mono s (LevelVector 19 27 R).le, eq_of_agree_on_eigenvectors fun x => (v (_, _) ⟨x, rfl⟩).trans (aeval_coordinates_eq_eval_aeval2 ..), fun j d l y => IsHomogeneous.sum _ _ j (fun i o => ?_)
    (mem_support_iff.1 (support_map_subset _ _ (t (mem_support_iff.2 y))))⟩
  rw [torusCoaction_homogeneous d] at o
  exact Finset.mem_singleton.1 (Polynomial.support_monomial' _ _ o) ▸ homogeneousComponent_isHomogeneous _ P
theorem bounded_integral_of_bounded_relation (r : HasLocalFactorNetwork R m.z f) : IsBoundedIntegral m (A 75 R) f := by
  classical
  obtain ⟨s, a, d, q, e⟩ := exists_finite_fiber_values r
  obtain ⟨ξ, g⟩ := exists_general_position_point m
  replace d := (Fintype.card_coe s).trans_le d
  obtain ⟨Q, c⟩ : ∃ Q : Polynomial T.R, Q = ∏ x : s, (.X + .C (-x.1)) := ⟨_, rfl⟩
  have dg : Q.natDegree = Fintype.card s := by
    simp only [c, map_neg, ← sub_eq_add_neg]; exact Polynomial.natDegree_finset_prod_X_sub_C_eq_card ..
  have fx : ∀ γ ∈ m.Γ, Q.map (T.ρ γ : T.R →+* T.R) = Q := fun γ y => by
    rw [c, Polynomial.map_prod]
    exact Fintype.prod_equiv ((T.ρ γ).toEquiv.subtypeEquiv fun x => (e γ y x).symm) _ _ fun x => by simp
  refine ⟨Q, c ▸ Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_add_C _, dg.trans_le (le_A_of_le _ d),
    fun i => ?_, by rw [c, Polynomial.eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ ⟨f, a⟩) (by simp)⟩
  obtain l | l := lt_or_ge (Fintype.card s) i
  · exact ⟨0, bounded_polynomial_zero (eq_zero_of_zsmul_eq_zero (containsSpecialLinear_A h.1 75)), (Polynomial.coeff_eq_zero_of_natDegree_lt (dg.trans_lt l)).trans (map_zero _).symm⟩
  have k : HasLocalFactorNetwork (A 18 (A 11 R)) (T.ev ξ ∘ m.z) (T.ev ξ (Q.coeff i)) := by
    rw [c, Finset.prod_X_add_C_coeff _ _ l]
    simp only [map_sum, map_prod, map_neg]
    exact bounded_relation_signed_symm_sum (containsSpecialLinear_A h.1 11) (le_A_of_le 11 h.2.1) (le_A_of_le 11 d) (c := fun x : s => T.ev ξ x) (fun x => algebraic_of_local_factor_network h.1 h.2.1 ((polynomial_dependence_map_iff g).2 (q _ x.2))) _
  rw [polynomial_dependence_map_iff g, LevelVector] at k
  obtain ⟨P, u, v, -⟩ := exists_bounded_invariant_polynomial (model_bound_at_A h _) k fun γ y => (Polynomial.coeff_map (T.ρ γ : T.R →+* T.R) i).symm.trans (by rw [fx γ y])
  rw [LevelVector] at u
  exact ⟨P, u, v⟩
omit h
variable (g : MonotoneWithAckermannLowerBound F)
include g
theorem bounded_dependence_transitive : AlgRelTransitivity (hxPolar F) := fun _ _ _ _ R b p q _ _ _ u v => algebraic_over_mono (K.R.bounded_dependence_transitive b p q (le_affineLineGrading_of_le (hcLe3 b) _ 0) u v) (A_le_iterated_bound g R 18)
theorem exists_integral_lift2 : IntegralLinearSolvability F := fun _ _ _ _ _ R _ b s t h p a l V v L k => K.R.exists_integral_lift2 b s everyAtom.flat t h p a (((ackIter_mono (j := 9)).trans (g.le R)).trans_lt l) V v L
  fun _ z => k (IntermediateField.subset_adjoin _ _ z)
theorem boundedDenominator_holds2 : IntegralEvaluationRangeCoefficientBound (hxPolar F) := fun _ _ R h _ _ _ c r => predicate_bound_mono (bounded_joint_coordinate_range h c fun i => bounded_relation_of_integral_map (r i) (.id _ _)) (A_le_iterated_bound g R 25)
theorem partitionEntropy : BoundedIntegralProps (hxPolar F) := fun _ _ R h _ => ⟨fun _ a r => bounded_integrality_mono (bounded_integral_of_bounded_relation h ((polynomial_dependence_map_iff a).1 (coordinate_polynomial_dependence r ()))) (A_le_iterated_bound g R 75), fun s =>
  ⟨fun _ => algebraic_over_mono (algebraic_of_local_factor_network h.1 h.2.1 (bounded_relation_of_integral_map s _)) (A_le_iterated_bound g R 11), mem_integral_ring_of_bounded_integral s, fun _ _ _ a => (exists_bounded_invariant_polynomial h (bounded_relation_of_integral_map s (.id _ _)) a).imp fun _ u =>
    ⟨permutation_expansion_mono u.1 (A_le_iterated_bound g R 46), u.2.1⟩, grading_rep (bounded_relation_of_integral_map s (.id _ _))⟩⟩

end PureShimuraBounds2.M.BoundedIntegralPresentations
