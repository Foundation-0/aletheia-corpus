/- Reading edition
Transfers monomial covering identities to valuation subrings and bounds the reversed
relation between two coordinate models under the inverse group action.
-/

import P.SpecialPoints.U.UniformValuationComparisonTransfer

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.M.ValuationComparisonTransfer
open PureShimura2 PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.ModPFrobenius PureShimura2.Lattice3 Matrix MvPolynomial AlgebraicHeight
attribute [local irreducible] scale2
variable {F : ℕ → ℕ} (g : MonotoneWithAckermannLowerBound F) {T : AuxiliaryBounds} {m : T.termModel} {R : ℕ}
include g
theorem hCompact2 (fl : IntegralLinearSolvability F) (ne : PrimeAvoidanceFiniteness F) (h : FrobeniusNorm m R) (o : m.MonomialRadical ⊤) : Ab (F (F (F R))) fun _ V => m.MonomialRadical V := fun p a b V c i => by
  classical
  have l : R ≤ F R := A_le g 0 R
  have b1 : 65536 ≤ F R := le_trans h.1 l
  have hAevalMonomial : ∀ c, aeval m.z (monomial c (1 : AlgNumbers)) = m.generatorMonomial c := fun c => by rw [aeval_monomial, map_one, one_mul]; rfl
  obtain ⟨G, g1, g2⟩ : ∃ G : Finset (MvPolynomial m.κ AlgNumbers), G.card ≤ F (F R) ∧
      ∀ P, P ∈ G ↔ productCoeff (F R) P ∧ (aeval m.z P = 0 ∨ ∃ c ∈ m.χ, monomial c 1 = P) := by
    obtain ⟨f, n⟩ := FieldClosureComparison.finite_and_ncard_bounded_polynomials (σ := m.κ) (FieldClosureComparison.finite_bounded_algebraic (K := AlgNumbers) (F R)) (F R)
    exact ⟨f.toFinset.filter _, (Finset.card_filter_le _ _).trans ((Set.ncard_eq_toFinset_card _ f).ge.trans (n.trans ((twice_pow_le ((FieldClosureComparison.card_bounded_height_le _).trans
      (Nat.le_add_right _ 2)) ((twice_pow_le (x := F R) (by omega) (h.2.1.trans (by omega))).trans ((ground_le_iterated_scale 2 _).trans (Nat.le_add_right _ 2)))).trans
        ((iterate_le_A_one_of_large (k := 4) b1).trans (A_le g 1 _))))), fun P => Finset.mem_filter.trans (and_congr_left' f.mem_toFinset)⟩
  obtain ⟨N, u, e⟩ := o i
  choose P q using fun c => m.aLeM (S := (aeval m.z : _ →ₐ[AlgNumbers] T.R).range.toSubring) (fun c _ => Subalgebra.algebraMap_mem _ c)
    (fun i => ⟨X i, aeval_X _ i⟩) (u c).2
  replace q : ∀ c, aeval m.z (P c) = u c := q
  obtain ⟨x, hx⟩ := Ideal.mem_span_range_iff_exists_fun.1 (show X i ^ N ∈ Ideal.span (Set.range (Subtype.val : G → _)) by
    rw [← sub_add_cancel (X i ^ N) (∑ c ∈ m.χ, P c * monomial c 1)]
    refine add_mem (((ne T m R h).1.trans_le (Ideal.span_mono (t := .range (Subtype.val : G → _)) fun P k =>
      ⟨⟨P, (g2 P).2 ⟨k.1, .inl k.2⟩⟩, rfl⟩)) (RingHom.mem_ker.2 (by
      simp only [map_sub, map_pow, map_sum, map_mul, aeval_X, q, hAevalMonomial, e, sub_self]))) (sum_mem fun c k => Ideal.mul_mem_left _ _
        (Ideal.subset_span ⟨⟨_, (g2 _).2 ⟨⟨(totalDegree_monomial_le _ _).trans (((m.mapSub.2 c k).trans_le h.2.2.1).trans l), fun d => ?_⟩,
          .inr ⟨c, k, rfl⟩⟩⟩, rfl⟩))
    rw [coeff_monomial]
    split_ifs
    exacts [by simpa using of_int_cast_abs_le (K := AlgNumbers) (R := F R) (c := 1) (abs_le.2 ⟨by omega, by omega⟩) (by omega), bounded_zero3 (by omega)])
  replace hx : ∀ j, ((of fun (_ : Unit) (j : G) => j.1) *ᵥ x) j = X i ^ N := fun _ => (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans hx
  obtain ⟨y, hYMem, y2⟩ := fl m.κ Unit G _ (of fun _ j => j.1) (b1.trans (A_le g 0 _)) (h.2.1.trans (l.trans (A_le g 0 _)))
    ((Fintype.card_coe G).trans_le g1) (fun _ j => permutation_expansion_mono ((g2 _).1 j.2).1 (A_le g 0 _)) p a b V c ⊤ le_top x fun j d => ⟨by
      rw [hx, X_pow_eq_monomial, coeff_monomial]; split_ifs; exacts [one_mem _, zero_mem _], trivial⟩
  have : m.z i ^ N ∈ Submodule.span (m.A V ⊤) (m.generatorMonomial '' m.χ) := by
    rw [← aeval_X (R := AlgNumbers) m.z i, ← map_pow, ← hx (), ← hYMem, mulVec, dotProduct, map_sum]
    refine sum_mem fun j _ => ?_
    rw [map_mul, mul_comm]
    refine Submodule.smul_mem _ (⟨aeval m.z (y j), ?_⟩ : m.A V ⊤) (?_ : aeval m.z j.1 ∈ _)
    · rw [aeval_def, eval₂_eq]
      exact sum_mem fun d _ => mul_mem (m.algebraMap_mem5 (y2 j d).1) (m.monomial_mem2 V d)
    obtain k | ⟨c, k, k'⟩ := ((g2 _).1 j.2).2
    · rw [k]; exact zero_mem _
    · rw [← k', hAevalMonomial]; exact Submodule.subset_span ⟨c, k, rfl⟩
  exact ⟨N, ((Submodule.mem_span_image_finset_iff_exists_fun' _).1 this).imp fun _ => Eq.symm⟩
omit g in
theorem bounded_predicate_swap {α β : Type} [FiniteCoords ℂ α] [FiniteCoords ℂ β] {S : β × α → Prop} (h : coeffBound2 R S) : coeffBound2 R fun w : α × β => S w.swap := fun _ a _ a' e =>
  have k : ∀ (a : α × β) (P : MvPolynomial (FiniteCoords.ι ℂ (β × α)) ℂ), PureShimuraBounds2.ev a (rename Sum.swap P) = PureShimuraBounds2.ev a.swap P := fun a P =>
    (eval_rename _ _ P).trans (congrArg (eval · P) (funext fun i => by cases i <;> rfl))
  h () a.swap () a'.swap fun P Q p q => by
    rw [← k a P, ← k a Q, ← k a' P, ← k a' Q]
    exact e _ _ (boundedPoly_rename Sum.swap_leftInverse.injective p) (boundedPoly_rename Sum.swap_leftInverse.injective q)
theorem inverseTransformation (en : BoundedIntegralProps F) (compatibleVectors : IntegralEvaluationRangeCoefficientBound F) (h : FrobeniusNorm m R) {m' : T.termModel} (h' : FrobeniusNorm m' R) {γ : T.G} {ξ : T.X} (j : GeneralPosition2 ξ) (s : generators6 m R m' γ) :
    generators6 m' (F (F (F R))) m γ⁻¹ := fun i => by
  have l : R ≤ F R := A_le g 0 R
  have w := K.everyAtom.complex_fiber_witnesses (m'.κ → ℂ) (m.κ → ℂ) (F R) (le_trans h.1 l) (coordinate_count_function.trans_le (h'.2.1.trans l)) (coordinate_count_function.trans_le (h.2.1.trans l)) _
    (bounded_predicate_swap (compatibleVectors T m R h _ _ h'.2.1 s)) () (hCrossIntegral m' (γ • ξ)) (hCrossIntegral m ξ) ⟨ξ, Prod.ext rfl (funext fun i => eval_inverse_action γ ξ (m'.z i))⟩
  have hFinitePi := Set.Finite.pi' fun i => eval2 m' (T.ρ γ (m.z i)) (γ • ξ)
  replace w := isAlgebraicOverCoords_mono2 (w.2 (hFinitePi.countable.mono (by
    rintro b ⟨x, e⟩ i
    obtain ⟨rfl, e⟩ := Prod.mk.inj e
    exact ⟨γ • x, (funext fun i => (eval_inverse_action γ x (m'.z i)).symm).trans e, T.ev_smul_action γ (m.z i) x⟩))).1 (A_le g 2 (F R))
  refine (en T m' _ (frobeniusNorm_mono h' (l.trans (A_le g 0 (F R)))) _).1 (γ • ξ) (fun _ _ e => (T.ρ γ⁻¹).injective (j (by rw [eval_inverse_action, eval_inverse_action]; exact e))) ?_
  rw [eval_inverse_action, inv_smul_smul]
  exact fun _ => w (i, ())
theorem exists_bounded_algebraic_lift (hBranch8 : PureShimura2.isBoundedMeasurable2.ModelTransitionBounds) (r1 : AlgRelTransitivity F) (fl : IntegralLinearSolvability F) (ne : PrimeAvoidanceFiniteness F) (en : BoundedIntegralProps F) (compatibleVectors : IntegralEvaluationRangeCoefficientBound F) : M.ModelTransitionBounds (hxPolar F) := fun T m R h => by
  have x : ∀ j, j ≤ 99 → F^[j] R ≤ hxPolar F R := fun j h => smul_up_eq_self g j h
  refine ⟨fun m' γ h' s => ?_, fun x k p a b V c => model_condition_iff_unit_support.2 ⟨fun i => ?_, ((m.periodPoints2 _).1 ⟨x, rfl⟩).1.imp fun _ => .imp_right fun u i w => ?_⟩,
    fun o => prime_threshold_mono (hCompact2 g fl ne h o) (x 3 (by omega))⟩
  rotate_left
  · exact (CongruenceOrbitProjectors.valuation_bounded_algebraic_eq_one (z := hCrossIntegral m x i) K.everyAtom.algebraic_height_properties a b c (k (i, ()))).trans_le (by split_ifs <;> simp)
  · exact (map_one _).trans_le ((CongruenceOrbitProjectors.valuation_bounded_algebraic_eq_one (z := hCrossIntegral m x i) K.everyAtom.algebraic_height_properties a b c (k (i, ()))).trans (if_neg (u i w))).ge
  have l : R ≤ F R := A_le g 0 R
  have hRLeFF : R ≤ F (F R) := l.trans (A_le g 0 (F R))
  have hFFFLe : F (F (F R)) ≤ hxPolar F R := x 3 (by omega)
  have hFFLe : F (F R) ≤ hxPolar F R := x 2 (by omega)
  have b1 : ScaleAtLeast65536 (F R) := le_trans h.1 l
  have c := coordinate_count_function.trans_le (h.2.1.trans l)
  have c' := coordinate_count_function.trans_le (h'.2.1.trans l)
  obtain ⟨-, ⟨ξ, j⟩, -⟩ := ne T m R h
  have hClose : ∀ x, firstRadius ℂ (F R) (hCrossIntegral m x) (hCrossIntegral m' (γ • x)) := fun x i => by
    have := ((en T m R h _).2 (s i.1)).1 x
    rw [eval_inverse_action] at this
    exact this ()
  have s' := inverseTransformation g en compatibleVectors h h' j s
  refine ⟨fun i => isBoundedIntegral_mono (s' i) hFFFLe, fun f k => isBoundedIntegral_mono ((en T m _ (frobeniusNorm_mono h hRLeFF) _).1 ξ j ?_) hFFFLe, fun x k i => alg_bound_mono
    (K.everyAtom.coordinate_height_transfer.1 _ _ _ b1 c c' (hCrossIntegral m x) (hCrossIntegral m' (γ • x)) (fun i => alg_bound_mono (k i) l) (hClose x) i) ((A_le g 1 (F R)).trans hFFLe),
    fun p a b V d => ⟨fun f => ⟨fun k => ?_, fun k => ?_⟩, fun x => ?_⟩⟩
  · rw [eval_inverse_action]
    exact r1 _ _ _ b1 c c' _ _ _ (hClose ξ) (bounded_dependence_pair_left (((en T m' R h' f).2 k).1 (γ • ξ)))
  · rw [← taggedConsistencyRows γ⁻¹ f, inv_inv]
    exact map_mem_integral_ring (T.ρ γ⁻¹).toAlgHom (fun i => prime_threshold_mono ((en T m R h _).2 (s i)).2.1 (hRLeFF.trans hFFLe) p a b V d) k
  · rw [← inv_inv γ]
    exact map_mem_integral_ring (T.ρ γ⁻¹⁻¹).toAlgHom (fun i => prime_threshold_mono ((en T m' _ (frobeniusNorm_mono h' (hRLeFF.trans (A_le g 0 (F (F R))))) _).2 (s' i)).2.1 hFFFLe p a b V d) k
  have e : ∀ V x, (m'.CoordinateFamily V (γ • x) ↔ m.CoordinateFamily V x) ↔ (unitMonomialSupport m'.χ V (fun i => T.ev x (T.ρ γ⁻¹ (m'.z i))) ↔ unitMonomialSupport m.χ V (hCrossIntegral m x)) := fun V x => by
    simp only [eval_inverse_action, model_condition_iff_unit_support]; rfl
  exact (e V x).2 (prime_threshold_mono (inducedMap g compatibleVectors h _ h'.2.1 s (fun V w => unitMonomialSupport m'.χ V w.2 ↔ unitMonomialSupport m.χ V w.1) (fun _ _ _ _ k u =>
    (k.unitMonomialSupport_iff _ fun i => .inr (i, ())).symm.trans (u.trans (k.unitMonomialSupport_iff _ fun i => .inl (i, ())))) (SpanProof.mono22 ((hBranch8 T m m').1 γ)
      fun _ V k x => (e V x).1 (k.2 x))) hFFLe p a b V d x)
end PureShimuraBounds2.M.ValuationComparisonTransfer
