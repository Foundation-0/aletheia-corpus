/- Reading edition
Combines rational expression bounds for two covering four-canonical charts to construct a
basis of pluricanonical sections with controlled representations for weights at least two.
-/

module
public import P.Arithmetic.F.FourCanonicalDerivativeRatioBound
public import P.Arithmetic.P.PlaneModelRelationGenerators
public import P.Arithmetic.B.BoundedFamiliesOfPluricanonicalBases

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration
open ArithmeticCore.V.Vojta NumberField Polynomial coordinateData.V FunctionFields
open scoped Polynomial.Bivariate

private theorem chart_degree_product_bounds {G : ℕ → ℕ} (hG : Good G) {g k i b : ℕ} (hgb : g ≤ G^[i] b) (hk : k ≤ G^[i] b) :
    8 * g - 8 ≤ G^[i + 5] b ∧ k * (8 * g - 8) ≤ G^[i + 5] b ∧ k * (8 * g - 8) ^ 2 ≤ G^[i + 5] b ∧
      (k * (8 * g - 8) ^ 2 + 1) * (8 * g - 8) ≤ G^[i + 7] b := by
  have hEightLe8 : 8 * g ≤ G^[i + 3] b := hG.val_prod_le_add (hG.le_iterate_add_two_of_le_thousand2 (by norm_num)) (hG.up hgb (by omega))
  have hGenusLe : 8 * g - 8 ≤ G^[i + 3] b := hG.scheme_sub_le_sum_pair hEightLe8
  have hkBound12 : k * (8 * g - 8) ≤ G^[i + 4] b := hG.val_prod_le_add (hG.up hk (by omega)) hGenusLe
  have hsq : (8 * g - 8) ^ 2 ≤ G^[i + 4] b := hG.twice_pow_le hGenusLe (hG.le_iterate_add_two_of_le_thousand2 (i := i + 1) (by norm_num))
  have hkSqBound : k * (8 * g - 8) ^ 2 ≤ G^[i + 5] b := hG.val_prod_le_add (hG.up hk (by omega)) hsq
  have h1 : k * (8 * g - 8) ^ 2 + 1 ≤ G^[i + 6] b := hG.add_one_le_iterate_succ hkSqBound
  exact ⟨hG.up hGenusLe (by omega), hG.up hkBound12 (by omega), hkSqBound, hG.val_prod_le_add h1 (hG.up hGenusLe (by omega))⟩

private theorem bounded_rational_monomial {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [Algebra F K]
    {J : ℝ} {x y u v : K} {G : ℕ → ℕ} (hG : Good G) {m b D n : ℕ}
    (hu : HasBoundedRationalExpression2 F J x y (G^[m] b) u) (hWitness : HasBoundedRationalExpression2 F J x y (G^[m] b) v)
    (hD : D ≤ G^[m] b) (hn : n ≤ G^[m] b) (t : Fin (D + 1) × Fin n) :
    HasBoundedRationalExpression2 F J x y (G^[m + 2] b) (boundedMonomialValue D n u v t) := by
  unfold boundedMonomialValue
  split_ifs
  · exact HasBoundedRationalExpression2.mul hG (HasBoundedRationalExpression2.pow hG hu ((Nat.lt_succ_iff.1 t.1.isLt).trans hD))
      (HasBoundedRationalExpression2.pow hG hWitness (t.2.isLt.le.trans hn))
  · exact HasBoundedRationalExpression2.topPath

namespace Datum3

variable {g d c : ℕ} {X : Datum3 g d} {J : ℝ} {e : Fin (gridDimension g d) → X.K}
  {la : Fin 3 → Fin (gridDimension g d) → Fin (c + 1)} {E : X.F[X][Y]} {G : ℕ → ℕ} {i b : ℕ}

theorem BoundedSectionRepresentation.sum_smul4 (hG : Good G) {ι : Type*} [Fintype ι] {k : ℕ} {t : ι → X.F} {f : ι → X.K}
    (hι : Nat.card ι ≤ G^[i] b) (ht : ∀ a, (scaledHeightSize X.F J).size (t a) ≤ G^[i] b)
    (hf : ∀ a, X.BoundedSectionRepresentation J e la k (G^[i] b) (f a)) :
    X.BoundedSectionRepresentation J e la k (G^[i + 2] b) (∑ a, t a • f a) := by
  refine ⟨Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hf a).mem, ?_⟩
  rw [Finset.sum_div]
  simp only [smul_div_assoc]
  exact HasBoundedRationalExpression2.sum_smul4 hG hι ht fun a => (hf a).small

variable (hG : Good G) (hg : 2 ≤ g) (hgb : g ≤ G^[i] b) (hd : d ≤ G^[i] b) (hc : c ≤ G^[i] b) (he : X.IsHeightBoundedBasis J e)
  (hE : X.IsFourCanonicalChart e la E)
include hG hg hgb hd hc he hE

theorem IsFourCanonicalChart.bounded_chart_pair_expression {la' : Fin 3 → Fin (gridDimension g d) → Fin (c + 1)} {E' : X.F[X][Y]}
    (hRenamed : X.IsFourCanonicalChart e la' E') {k : ℕ} (hk : k ≤ G^[i] b) (t : ChartRelationIndex g k) :
    HasBoundedRationalExpression2 X.F J (chartX (evalLinearTriple e la)) (chartY (evalLinearTriple e la)) (G^[i + 106] b)
      (chartRelationTerm e la la' E E' k t) := by
  obtain ⟨hEightLe8, hkBound12, hkSqBound, -⟩ := chart_degree_product_bounds hG hgb hk
  rcases t with t | t
  · have hx : HasBoundedRationalExpression2 X.F J (chartX (evalLinearTriple e la)) (chartY (evalLinearTriple e la)) (G^[i + 5] b)
        (chartX (evalLinearTriple e la)) := HasBoundedRationalExpression2.left hG (i := i + 4)
    have hy : HasBoundedRationalExpression2 X.F J (chartX (evalLinearTriple e la)) (chartY (evalLinearTriple e la)) (G^[i + 5] b)
        (chartY (evalLinearTriple e la)) := HasBoundedRationalExpression2.right hG (i := i + 4)
    have hm := bounded_rational_monomial hG hx hy hkSqBound hEightLe8 t
    have hP : (scaledHeightSize X.F J).bivariatePolySize.size (derivative E) ≤ G^[i + 34] b :=
      (scaledHeightSize X.F J).doubleCoverPoly.size_derivative_le_iterate hG (IsFourCanonicalChart.lower_bound_projectiveStarNorm_hat_sq hG hg hgb hd hc he hE)
    have hq : HasBoundedRationalExpression2 X.F J (chartX (evalLinearTriple e la)) (chartY (evalLinearTriple e la)) (G^[i + 34] b)
        (aevalAeval (chartX (evalLinearTriple e la)) (chartY (evalLinearTriple e la)) (derivative E)) := HasBoundedRationalExpression2.eval hP
    have hq' := HasBoundedRationalExpression2.pow hG hq (hG.up hkBound12 (by omega))
    have hm' : HasBoundedRationalExpression2 X.F J (chartX (evalLinearTriple e la)) (chartY (evalLinearTriple e la)) (G^[i + 34 + 1] b)
        (boundedMonomialValue _ _ (chartX (evalLinearTriple e la)) (chartY (evalLinearTriple e la)) t) :=
      hm.mono (hG.iterate_growth_le_tower (by omega) le_rfl)
    have hBetween := HasBoundedRationalExpression2.isBetweenAt_of_affine hG hm' hq'
    simp only [chartRelationTerm, Sum.elim_inl]
    exact hBetween.mono (hG.iterate_growth_le_tower (by omega) le_rfl)
  · have hx := IsFourCanonicalChart.bounded_chart_x hG hg hgb hd hc he hE hc la'
    have hy := IsFourCanonicalChart.bounded_chart_y hG hg hgb hd hc he hE hc la'
    have hm := bounded_rational_monomial hG hx hy (hG.up hkSqBound (by omega)) (hG.up hEightLe8 (by omega)) t
    have hr := IsFourCanonicalChart.has_bounded_derivative_ratio hG hg hgb hd hc he hE hc la'
    have hr' := HasBoundedRationalExpression2.pow hG hr (hG.up hk (by omega))
    have hP : (scaledHeightSize X.F J).bivariatePolySize.size (derivative E') ≤ G^[i + 74] b :=
      hG.up ((scaledHeightSize X.F J).doubleCoverPoly.size_derivative_le_iterate hG (IsFourCanonicalChart.lower_bound_projectiveStarNorm_hat_sq hG hg hgb hd hc he hRenamed)) (by omega)
    have hq := HasBoundedRationalExpression2.aevalAeval2 hG hx hy hP
    have hq' := HasBoundedRationalExpression2.pow hG hq (hG.up hkBound12 (by omega))
    have hm' : HasBoundedRationalExpression2 X.F J (chartX (evalLinearTriple e la)) (chartY (evalLinearTriple e la)) (G^[i + 100 + 1] b)
        (boundedMonomialValue _ _ (chartX (evalLinearTriple e la')) (chartY (evalLinearTriple e la')) t) :=
      hm.mono (hG.iterate_growth_le_tower (by omega) le_rfl)
    have hMul := HasBoundedRationalExpression2.mul hG hm' hr'
    have hq'' : HasBoundedRationalExpression2 X.F J (chartX (evalLinearTriple e la)) (chartY (evalLinearTriple e la)) (G^[i + 101 + 1] b)
        ((Polynomial.aevalAeval (chartX (evalLinearTriple e la')) (chartY (evalLinearTriple e la')) (derivative E')) ^
          (k * (8 * g - 8))) := hq'.mono (hG.iterate_growth_le_tower (by omega) le_rfl)
    have hBetween := HasBoundedRationalExpression2.isBetweenAt_of_affine hG hMul hq''
    simp only [chartRelationTerm, Sum.elim_inr]
    exact (HasBoundedRationalExpression2.neg2 hBetween).mono (hG.iterate_growth_le_tower (by omega) le_rfl)

theorem IsFourCanonicalChart.exists_bounded_pluricanonical_basis {la' : Fin 3 → Fin (gridDimension g d) → Fin (c + 1)} {E' : X.F[X][Y]}
    (hRenamed : X.IsFourCanonicalChart e la' E') (hcov : X.IsChartPairCover e la la' E E') {k : ℕ} (hk₂ : 2 ≤ k) (hk : k ≤ G^[i] b) :
    ∃ f : Fin ((2 * k - 1) * (g - 1)) → X.K, (∀ a, X.BoundedSectionRepresentation J e la k (G^[i + 140] b) (f a)) ∧
      LinearIndependent X.F f ∧ Submodule.span X.F (Set.range f) = X.indexedComponent k := by
  obtain ⟨-, -, -, hcard⟩ := chart_degree_product_bounds hG hgb hk
  have hf := fun t => IsFourCanonicalChart.bounded_chart_pair_expression hG hg hgb hd hc he hE hRenamed hk t
  have hSizeLe : (scaledHeightSize X.F J).bivariatePolySize.size E ≤ G^[i + 106] b :=
    hG.up (IsFourCanonicalChart.lower_bound_projectiveStarNorm_hat_sq hG hg hgb hd hc he hE) (by omega)
  have hCardLe : Nat.card (ChartRelationIndex g k) ≤ G^[i + 106] b := by
    rw [Nat.card_eq_fintype_card]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact hG.up (hG.val_add_le hcard hcard) (by omega)
  obtain ⟨z, hz, hrel⟩ := IsPlaneModel.exists_bounded_relation_generators3 hG hE.plane_model hSizeLe
    (u := chartRelationTerm e la la' E E' k) hCardLe hf
  have hα : Nat.card (Fin (k * (8 * g - 8) ^ 2 + 1) × Fin (8 * g - 8)) ≤ G^[i + 106 + 22] b := by
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact hG.up hcard (by omega)
  have hw : ∀ a, HasBoundedRationalExpression2 X.F J (chartX (evalLinearTriple e la)) (chartY (evalLinearTriple e la)) (G^[i + 106 + 22 + 2] b)
      (∑ t, z a (Sum.inl t) • chartRelationTerm e la la' E E' k (Sum.inl t)) := fun a =>
    HasBoundedRationalExpression2.sum_smul4 hG hα (fun t => hz a (Sum.inl t))
      fun t => (hf (Sum.inl t)).mono (hG.iterate_growth_le_tower (by omega) le_rfl)
  set u : ChartRelationIndex g k → X.K := fun a => (∑ t, z a (Sum.inl t) • chartRelationTerm e la la' E E' k (Sum.inl t)) *
    derivativeWrt X.F X.x (chartX (evalLinearTriple e la)) ^ k with hu
  have hSpanEq : Submodule.span X.F (Set.range u) = X.indexedComponent k := span_sections_of_chart_relations hg hE hRenamed hcov (by omega) z hrel
  obtain ⟨subFamily, hli, hSpanSub⟩ := exists_subfamily_basis_of_finrank u (r := (2 * k - 1) * (g - 1)) (by
    rw [hSpanEq, finrank_regularFunctions_eq (hx := X.transcendental) (hn := hk₂) (hg := by rw [X.genusEq]; exact hg),
      X.genusEq])
  have hD : derivativeWrt X.F X.x (chartX (evalLinearTriple e la)) ^ k ≠ 0 := pow_ne_zero _ hE.ne_zero_of_ne_zero.2.2
  refine ⟨u ∘ subFamily, fun a => ⟨?_, ?_⟩, hli, hSpanSub.trans hSpanEq⟩
  · rw [← hSpanEq, ← hSpanSub]
    exact Submodule.subset_span ⟨a, rfl⟩
  · simp only [Function.comp_apply, hu, mul_div_cancel_right₀ _ hD]
    exact (hw (subFamily a)).mono (hG.iterate_growth_le_tower (by omega) le_rfl)

end Datum3

end ArithmeticCore.FrobeniusProjectiveFiltration
