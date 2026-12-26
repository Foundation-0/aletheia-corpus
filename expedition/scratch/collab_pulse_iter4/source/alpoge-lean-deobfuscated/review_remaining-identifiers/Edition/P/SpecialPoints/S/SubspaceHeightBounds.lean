/- Reading edition
Bounds rational subspaces cut out by bounded forms, then proves ideals, partners,
centralizers, derived subalgebras and torus elements are bounded, assembling the subspace
and torus bound statements.
-/

import P.SpecialPoints.A.AlgebraicHeightBoundsForLieOperations
import P.SpecialPoints.G.GrowthBoundInputConsequences
import P.SpecialPoints.R.RationalSubspaceLinearAlgebra

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.LatticeExpressionJoinBound.PeriodDomainPowers
open PureShimura2 PureShimura2.L PureShimura2.normProduct.RealRootApproximation Matrix Submodule Set PureShimuraBounds2.AlgebraicHeight
open PureShimura2.LT.A (ratVecToComplex)
open PureShimuraBounds2.K.everyAtom (algebraic_height_properties kerFixedField bounded_integral_kernel complex_equivalence_extension)
open PureShimuraBounds2.K (hcLe3 levelPowerOperator smallCols predicate_bound_of_prod_unit le_affineLineGrading_of_le aLeM)
variable {F G : Sc} {R n m : ℕ} {U V : RationalSubspace n}

theorem rat_cast_bounded {x : Vec2 n ℚ} (h : IsIrreducibleClosed R x) : IsIrreducibleClosed R (ratVecToComplex x) := fun i => height_bound_map (Rat.castHom ℂ) (h i)
theorem branchSelector {q : ℚ} (h : flagWeightsSatisfy R q) : ∃ a : ℤ, R.factorial * q = a ∧ |a| ≤ (R.factorial * R : ℕ) :=
  factorial_mul_rat_int ((algebraic_height_properties R q (height_bound_map (Rat.castHom ℂ) h)).2.2.2.2.2.2 q rfl)
theorem toc (h : hasBoundedSpanningSet R U) : degreeBlock U ≤ span ℂ {x ∈ degreeBlock U | IsIrreducibleClosed R x} :=
  (complexify_le_span h).trans (span_mono (by rintro _ ⟨x, p, rfl⟩; exact ⟨cast_mem_complexSpan_iff.2 p.1, rat_cast_bounded p.2⟩))
theorem row_spans_of_bounded_span (h : hasBoundedSpanningSet R U) : LinearGroup.SpannedByBounded U (R.factorial * R) := row_spans_of_bounded_denominators h R.factorial_pos fun _ p i => branchSelector (p i)
section
variable (g : MonotoneWithAckermannLowerBound F) (b : ScaleAtLeast65536 R)
include g b
theorem factorial_le2 : R.factorial ≤ F R := (le_affineLineGrading_of_le (hcLe3 b) _ 9).trans (g.le R)
theorem factorial_mul_le : R.factorial * R ≤ F R := (le_affineLineGrading_of_le (hcLe3 b) _ 9).trans (g.le R)
theorem hCombined3 : R * (R.factorial * R) ≤ F R := (le_affineLineGrading_of_le (hcLe3 b) _ 9).trans (g.le R)
variable (l : n ≤ R)
include l
theorem bounded_of_complex_forms {T : Set (Vec2 n ℂ)} (t : ∀ l ∈ T, IsIrreducibleClosed R l) (h : ∀ x, x ∈ U ↔ ∀ l ∈ T, l ⬝ᵥ ratVecToComplex x = 0) : hasBoundedSpanningSet (F R) U := by
  refine (le_span_of_integral_closure fun x p i => (bounded_integral_kernel (Fin n) R T b ((Fintype.card_fin n).trans_le l) fun l p => has_bounded_coords_iff.2 (t l p)).1 x ((h x).1 p) i).trans
    (span_mono fun x p => ⟨(h x).2 p.1, fun i => alg_bound_mono ?_ (ack_le_ground g R (k := 1))⟩)
  obtain ⟨u, v⟩ := p.2 i
  rw [← Rat.coe_int_num_of_den_eq_one u] at v ⊢
  exact of_int_cast_abs_le (by exact_mod_cast v) ((b2 b).trans (le_ack_iterate2 1 R))
theorem hasBoundedSpanningSet_of_bounded_equations {T : Set (Vec2 n ℚ)} (t : ∀ l ∈ T, IsIrreducibleClosed R l) (h : ∀ x, x ∈ U ↔ ∀ l ∈ T, l ⬝ᵥ x = 0) : hasBoundedSpanningSet (F R) U :=
  bounded_of_complex_forms g b l (T := ratVecToComplex '' T) (forall_mem_image.2 fun l p => rat_cast_bounded (t l p)) fun x => by
    simp only [h, forall_mem_image, dot_product_rat_cast, Rat.cast_eq_zero]
theorem cut2 (h : degreeBlock U ≤ span ℂ {x ∈ degreeBlock U | IsIrreducibleClosed R x}) : ∃ T : Set (Vec2 n ℂ), (∀ l ∈ T, IsIrreducibleClosed (F R) l) ∧ ∀ x, x ∈ U ↔ ∀ l ∈ T, l ⬝ᵥ ratVecToComplex x = 0 := by
  have := ((linear_systems_have_bounded_solutions g.le R (Fin n) {x ∈ degreeBlock U | IsIrreducibleClosed R x} (of fun x => x.1) 0 ⊤ b ((Fintype.card_fin n).trans_le l) (fun x => x.2.2)
    fun _ => bounded_zero3 (b2 b)).1 fun _ => ⟨trivial, fun _ => trivial⟩).1
  refine ⟨_, ?_, mem_iff_forall_dotProduct_eq_zero (fun _ => And.left) h ?_ fun l p => this l (funext fun s => p s.1 s.2)⟩
  exacts [fun _ p => p.2.1, fun l p s q => congrFun p.1 ⟨s, q⟩]
theorem bounded_of_complex_span (h : degreeBlock U ≤ span ℂ {x ∈ degreeBlock U | IsIrreducibleClosed R x}) : hasBoundedSpanningSet (F (F R)) U :=
  let ⟨_, t, k⟩ := cut2 g b l h; bounded_of_complex_forms g (exists_model_with_given_periods g b) (l.trans (self_le_ground g R)) t k
theorem hasBoundedSpanningSet_inf (h : hasBoundedSpanningSet R U) (h' : hasBoundedSpanningSet R V) : hasBoundedSpanningSet (F (F R)) (U ⊓ V) :=
  let ⟨T, t, k⟩ := cut2 g b l (toc h); let ⟨T', t', k'⟩ := cut2 g b l (toc h')
  bounded_of_complex_forms g (exists_model_with_given_periods g b) (l.trans (self_le_ground g R)) (T := T ∪ T') (fun l p => p.elim (t l) (t' l)) fun x => by rw [mem_inf, k, k', forall_mem_union]
variable {C : Fin n → Matrix (Fin n) (Fin n) ℂ} (c : ∀ i, Condition R (C i))
include c
set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 200000 in
theorem commutant_elt_bounded {a} (h : {a | a ^ 3 = -a ∧ ∀ x : Fin n → ℂ, a * ∑ i, x i • C i = (∑ i, x i • C i) * a}.Countable)
    (p : a ^ 3 = -a ∧ ∀ x : Fin n → ℂ, a * ∑ i, x i • C i = (∑ i, x i • C i) * a) : Condition (F^[5] R) a := by
  have := PureShimuraBounds2.K.equivalenceExtension.hcLe3 complex_equivalence_extension b
  have : levelPowerOperator (hcLe3 b) n 0 := ⟨l⟩
  have : smallCols ℂ (hcLe3 b) C 0 := ⟨fun y => c y.1 y.2.1 y.2.2.1⟩
  have d : coeffBound2 (A 40 R) fun a : Matrix (Fin n) (Fin n) ℂ => a ^ 3 = -a ∧ ∀ x : Fin n → ℂ, a * ∑ i, x i • C i = (∑ i, x i • C i) * a := predicate_bound_of_prod_unit (hcLe3 b) 40
  exact fun i j => alg_bound_mono (baseKernel.hasBoundedCoords_of_countable (b.trans (le_ack_iterate2 40 R)) (le_affineLineGrading_of_le (hcLe3 b) _ 40) d h p (i, j, ())) ((A_comp_eq_add 3 40 R).le.trans (aLeM g (by omega) R))
set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 200000 in
theorem countable_fibre_point_bounded (l' : m ≤ R) {u : Fin m → Fin n → ℂ} (k : ∀ i, IsIrreducibleClosed R (u i)) {x}
    (h : {x : Fin n → ℂ | (∃ s : Fin m → ℂ, ∑ k, s k • u k = x) ∧ (∑ i, x i • C i) ^ 3 = -∑ i, x i • C i}.Countable)
    (p : (∃ s : Fin m → ℂ, ∑ k, s k • u k = x) ∧ (∑ i, x i • C i) ^ 3 = -∑ i, x i • C i) : IsIrreducibleClosed (F^[5] R) x := by
  have := PureShimuraBounds2.K.equivalenceExtension.hcLe3 complex_equivalence_extension b
  have : levelPowerOperator (hcLe3 b) n 0 := ⟨l⟩
  have : levelPowerOperator (hcLe3 b) m 0 := ⟨l'⟩
  have : smallCols ℂ (hcLe3 b) C 0 := ⟨fun y => c y.1 y.2.1 y.2.2.1⟩
  have : smallCols ℂ (hcLe3 b) u 0 := ⟨fun y => k y.1 y.2.1⟩
  have d : coeffBound2 (A 40 R) fun x : Fin n → ℂ => (∃ s : Fin m → ℂ, ∑ k, s k • u k = x) ∧ (∑ i, x i • C i) ^ 3 = -∑ i, x i • C i := predicate_bound_of_prod_unit (hcLe3 b) 40
  exact fun i => alg_bound_mono (baseKernel.hasBoundedCoords_of_countable (b.trans (le_ack_iterate2 40 R)) (le_affineLineGrading_of_le (hcLe3 b) _ 40) d h p (i, ())) ((A_comp_eq_add 3 40 R).le.trans (aLeM g (by omega) R))
end
section
variable {D : Datum2} {U : RationalSubspace D.n} (g : MonotoneWithAckermannLowerBound F) (s : BoxRow R D.L)
include s
theorem bounded_polynomial_data {K : Type} [CommRing K] (i) : Condition R ((D.L.c i).map (Int.cast : ℤ → K)) := fun j k => of_int_cast_abs_le (s.2.2 i j k) (b2 s.1)
include g
theorem matrix_height_bound_killing {K : Type} [CommRing K] : Condition (F (F R)) (killingMatrix2 D.L K) := fun i j => height_bound_map (Int.castRingHom K)
  (height_bound_sum g (exists_model_with_given_periods g s.1) (((Finset.card_fin _).trans_le s.2.1).trans (self_le_ground g R)) fun k _ =>
    matrix_height_bound_mul g s.1 ((Fintype.card_fin _).trans_le s.2.1) (bounded_polynomial_data (K := ℤ) s i) (bounded_polynomial_data s j) k k)
theorem ideal_bounded (h : ∀ x, ∀ z ∈ U, ad D.L ℚ x *ᵥ z ∈ U) : hasBoundedSpanningSet (F^[7] R) U := by
  obtain ⟨a, p, q, r⟩ := defectIdeal h
  have := commutant_elt_bounded g s.1 s.2.1 (bounded_polynomial_data s) (countable_cubic_commutants D) p
  exact bounded_of_complex_span g (large_growth_iterate g s.1 5) (s.2.1.trans (up g R 0 5)) (r.trans (span_mono (forall_mem_range.2 fun j => ⟨q j, (this · j)⟩)))
theorem partner_bounded {y} (h : D.IsSpecialPoint y) (k : IsIrreducibleClosed R y) : hasBoundedSpanningSet (F (F R)) (D.partner y) := by
  obtain ⟨W, p, q⟩ := partner_cut_out_by_forms h
  have w : hasBoundedSpanningSet (F R) W := bounded_of_complex_forms g s.1 s.2.1 (T := {permutationTags y}) (forall_eq.2 fun i => height_bound_map Complex.ofRealHom (k i)) fun l => (p l).trans (by simp)
  exact hasBoundedSpanningSet_of_bounded_equations g (exists_model_with_given_periods g s.1) (s.2.1.trans (self_le_ground g R)) (T := {x ∈ W | IsIrreducibleClosed (F R) x}) (fun _ => And.right) fun x =>
    (q x).trans ⟨fun a l c => a l c.1, fun a l c => trace_zero_on_real_span a (w c)⟩
variable (h : hasBoundedSpanningSet R U)
include h
theorem torus_element_bounded (c : U ≤ D.lieCenter U) {x} (p : x ∈ degreeBlock U) (q : ad D.L ℂ x ^ 3 = -ad D.L ℂ x) : IsIrreducibleClosed (F^[5] R) x := by
  obtain ⟨m, l, u, k, e⟩ := exists_spanning_family (toc h)
  exact countable_fibre_point_bounded g s.1 s.2.1 (bounded_polynomial_data s) (l.trans s.2.1) k ((countable_torus_elements c).mono fun x a => And.intro ((e x).1 a.1) a.2) (And.intro ((e x).2 p) q)
theorem centralizer_bounded : hasBoundedSpanningSet (F (F R)) (D.lieCenter U) :=
  hasBoundedSpanningSet_of_bounded_equations g (exists_model_with_given_periods g s.1) (s.2.1.trans (self_le_ground g R)) (by rintro _ ⟨x, p, i, rfl⟩; exact matrix_height_bound_ad g s p.2 i) (mem_centralizer_iff_orthogonal (fun _ => And.left) h)
theorem derived_bounded : hasBoundedSpanningSet (F (F R)) (D.shiftDerivation U) := derived_le_of_brackets h fun x p z q => subset_span ⟨subset_span ⟨x, p.1, z, q.1, rfl⟩, vector_height_bound_lie_bracket g s p.2 q.2⟩
theorem denominator_bound_factorial {N} (d : D.PrimePowerOrbitLocalSpec U N) : D.PrimePowerOrbitLocalSpec U (F^[4] R).factorial := (denominator_bound_iff (Nat.factorial_pos _)).2 fun i => by
  obtain ⟨T, t, k⟩ := cut2 g s.1 s.2.1 (toc h)
  obtain ⟨z, p, -⟩ := (denominator_bound_iff d.1).1 d i
  have e := rankStructure k (fun _ => And.left) h i
  have c := (Fintype.card_fin _).trans_le s.2.1
  have v : ∀ x : {x ∈ U | IsIrreducibleClosed R x}, IsIrreducibleClosed (F^[3] R) (ratVecToComplex (killingMatrix2 D.L ℚ *ᵥ x)) := fun x =>
    rat_cast_bounded (vector_height_bound_mul_vec g (large_growth_iterate g s.1 2) (c.trans (up g R 0 2)) (matrix_height_bound_killing g s) (x.2.2.mono (up g R 0 2)))
  obtain ⟨w, a, o⟩ := (linear_systems_have_bounded_solutions g.le (F^[3] R) _ _ _ _ ⊤ (large_growth_iterate g s.1 3) (c.trans (up g R 0 3)) (by
    rintro (l | x); exacts [(t l l.2).mono (up g R 1 3), v x]) (by rintro (l | x); exacts [bounded_zero3 (b2 (large_growth_iterate g s.1 3)), v x i])).2 z ((e z).2 p)
  exact ⟨w, (e w).1 a, fun j => (branchSelector (o j)).imp fun _ => And.left⟩
end
variable (h : DominatesIterates F G)
include h
theorem hSignSq : tripleNormLimit G := fun D R U V s => have g := h.1
  ⟨fun a => (bounded_of_complex_span g s.1 s.2.1 a).mono (h.iterate_le_dominating_scale R 2), fun a => (ideal_bounded g s a).mono (h.iterate_le_dominating_scale R 7), fun _ a b => (partner_bounded g s a b).mono (h.iterate_le_dominating_scale R 2), fun a =>
    ⟨fun b => (hasBoundedSpanningSet_inf g s.1 s.2.1 a b).mono (h.iterate_le_dominating_scale R 2), (centralizer_bounded g s a).mono (h.iterate_le_dominating_scale R 2), (derived_bounded g s a).mono (h.iterate_le_dominating_scale R 2),
      fun _ d => ⟨_, (factorial_le2 g (large_growth_iterate g s.1 4)).trans (h.iterate_le_dominating_scale R 5), denominator_bound_factorial g s a d⟩, fun _ p c i => alg_bound_mono (bound_of_injective_map Complex.ofRealHom Complex.ofReal_injective
        (torus_element_bounded g s a c (PureShimura2.LT.A.ofReal_mem_rationalSpan_iff.2 p.2.2) (ResidueVector p.1) i)) (h.iterate_le_dominating_scale R 5), let ⟨m, φ, r, b, e⟩ := hom_isSaturated (row_spans_of_bounded_span a)
      ⟨m, φ, r, fun i j => of_int_cast_abs_le (K := ℤ) ((b i j).trans (Int.ofNat_le.2 (((Nat.mul_le_mul_right _ s.2.1).trans (hCombined3 g s.1)).trans (h.iterate_le_dominating_scale R 1))))
        ((b2 s.1).trans (h.iterate_le_dominating_scale R 0)), e⟩⟩⟩
theorem torus_elements_bounded : TorusElementsBounded G := fun _ R _ s a c _ p q => (torus_element_bounded h.1 s a c p q).mono (h.iterate_le_dominating_scale R 5)
theorem height_bound_of_growth_and_placement : BoundedSpanningSetComparison G := fun R _ _ b _ => ⟨fun a => (row_spans_of_bounded_span a).trans (span_mono fun _ ⟨p, z, e, k⟩ => ⟨p, z, e, fun i =>
    (k i).trans (Int.ofNat_le.2 ((factorial_mul_le h.1 b).trans (h.iterate_le_dominating_scale R 1)))⟩),
  fun a => le_trans a (span_mono (by rintro _ ⟨p, z, rfl, k⟩; exact ⟨p, fun i => of_int_cast_abs_le (k i) (b2 b)⟩))⟩
theorem right_independent_of_basis_change : RepresentationIdentities G := fun R σ _ S b c s => by
  have g := h.1
  obtain ⟨f, k, -⟩ := kerFixedField R {z | flagWeightsSatisfy R z} b fun _ => id
  obtain ⟨m, l, u, p, i, q⟩ := weightedColumnBlocks f s
  have : levelPowerOperator (hcLe3 b) {z : ℂ | flagWeightsSatisfy R z}.ncard 1 := ⟨k⟩
  have : levelPowerOperator (hcLe3 b) (Fintype.card σ) 0 := ⟨c⟩
  replace l : m ≤ F R := l.trans ((le_affineLineGrading_of_le (hcLe3 b) _ 9).trans (g.le R))
  obtain ⟨t, a, j, e⟩ := exists_bounded_basis_of_denominators (S := S) i (fun k => subset_span (p k)) (F (F R)).factorial_pos fun x o => by
    obtain ⟨z, r⟩ := q x o
    obtain ⟨w, r', v⟩ := (linear_systems_have_bounded_solutions g.le (F R) (Fin m) σ (of u)ᵀ x ⊤ (exists_model_with_given_periods g b) ((Fintype.card_fin m).trans_le l)
      (fun i k => alg_bound_mono (s _ (p k) i) (self_le_ground g R)) ((s x o).mono (self_le_ground g R))).2 z ((modularAction u z).trans r)
    exact ⟨w, (modularAction u w).symm.trans r', fun k => (branchSelector (v k)).imp fun _ => And.left⟩
  obtain ⟨β, w⟩ := basis_of_independent_span j e
  have d : ((F (F R)).factorial : ℤ) ≤ (F^[3] R : ℕ) := Int.ofNat_le.2 (factorial_le2 g (large_growth_iterate g b 2))
  refine ⟨m, l.trans (h.iterate_le_dominating_scale R 1), β, fun j => ?_⟩
  have hBaseBound := large_growth_iterate g b 3
  have v := fun k => height_bound_mul g hBaseBound (of_int_cast_abs_le (K := ℚ) ((a j k).trans d) (b2 hBaseBound))
    (bounded_inv (of_int_cast_abs_le (K := ℚ) (c := ((F (F R)).factorial : ℕ)) ((Nat.abs_cast _).trans_le d) (b2 hBaseBound)))
  simp only [Int.cast_natCast] at v
  have z := vector_height_bound_mul_vec g (exists_model_with_given_periods g hBaseBound) (M := (of u)ᵀ) (((Fintype.card_fin m).trans_le l).trans (up g R 1 4))
    (fun i k => alg_bound_mono (s _ (p k) i) (up g R 0 4)) (rat_cast_bounded v)
  rw [w, ← modularAction]
  exact z.mono (h.iterate_le_dominating_scale R 5)

end PureShimuraBounds2.LatticeExpressionJoinBound.PeriodDomainPowers
