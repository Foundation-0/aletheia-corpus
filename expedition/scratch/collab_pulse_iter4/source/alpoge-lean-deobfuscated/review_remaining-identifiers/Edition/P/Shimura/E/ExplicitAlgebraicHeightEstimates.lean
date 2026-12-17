/- Reading edition
Derives explicit height bounds for sums, monomials and polynomial roots, then combines
arithmetic and reduction hypotheses to obtain a secondary branch estimate.
-/

import P.SpecialSubvarieties.D.DiscriminantAndHeightComparisons
import P.Shimura.N.NormalizedHeightsAcrossThetaLevels
import P.SpecialPoints.T.ThetaGraphsToIntegralSizeBounds
import P.SpecialPoints.A.AlgebraicFramesAndSpecializationLifts
import P.SpecialPoints.A.AckermannIterationArithmetic
import P.SpecialPoints.P.PolynomialControlOfFieldClosures

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.RelationInput
open MvPolynomial Height PureShimura2 PureShimura2.Z.logT PureShimura2.Z.SizeAtMost2 IntermediateField
open Siegel2.F (embed2)
open MixedShimura2.Special2 (ComplexSubfield coordinateRatio ht isInertConjugate GlobalSections2 ht_nonneg)
open MixedShimura2.Special2.ResidueBox (boundedNormalizedHeight normHeight_nonneg normHeight_eq_of_cast_eq normHeight_le_tupleHeight)
open PureShimuraBounds2 (A flagWeightsSatisfy productCoeff firstRadius FiniteCoords ScaleAtLeast65536 MonotoneWithAckermannLowerBound hxPolar isBoundedDatum logT)
open PureShimuraBounds2.Setup6 (standardProductBasis constantLift ad segmentProfile scale2)
section
variable {k : ComplexSubfield} [NumberField k] {ι : Type} {s : Finset ι} {H : ℝ} {b : ℕ} {x : k}
theorem normalized_height_sum_le {f : ι → k} (h : ∀ i ∈ s, boundedNormalizedHeight (f i) ≤ H) : boundedNormalizedHeight (∑ i ∈ s, f i) ≤ s.card * (1 + H) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [boundedNormalizedHeight]
  | insert a s n ih =>
    rw [Finset.sum_insert n, Finset.card_insert_of_notMem n, Nat.cast_succ]
    linarith [normalized_height_add_le (f a) (∑ i ∈ s, f i), h a (Finset.mem_insert_self _ _), ih fun i m => h i (Finset.mem_insert_of_mem m),
      Real.log_two_lt_d9]
theorem normalized_height_prod_pow_le {w : ι → k} (e : ι → ℕ) (h : ∀ i, boundedNormalizedHeight (w i) ≤ H) : boundedNormalizedHeight (∏ i ∈ s, w i ^ e i) ≤ (∑ i ∈ s, e i : ℕ) * H := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [boundedNormalizedHeight]
  | insert a s n ih =>
    rw [Finset.prod_insert n, Finset.sum_insert n, Nat.cast_add, add_mul]
    refine (normalized_height_mul_le _ _).trans (add_le_add ?_ ih)
    rw [boundedNormalizedHeight, logHeight₁_pow, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (h a) (Nat.cast_nonneg _)
theorem height_root_le_of_coeff_bound {f : Polynomial k} (hAtZero3 : f ≠ 0) (e : f.eval x = 0) (d : f.natDegree ≤ b) (h : ∀ i, boundedNormalizedHeight (f.coeff i) ≤ H) :
    boundedNormalizedHeight x ≤ b * (1 + 2 * H) := by
  have H0 := (normHeight_nonneg _).trans (h 0)
  have a : f.coeff f.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hAtZero3
  rw [Polynomial.eval_eq_sum_range] at e
  generalize f.natDegree = n at a e d
  cases n with
  | zero => exact (a (by simpa using e)).elim
  | succ n =>
    have := div_le_div_of_nonneg_right (MixedShimura2.Special2.K.logHeight_monic_root_le (x := x) (n := n) (c := fun i => f.coeff i / f.coeff (n + 1)) (by
      rw [Finset.sum_range_succ] at e
      simp only [div_mul_eq_mul_div, ← Finset.sum_div]
      rw [eq_neg_of_add_eq_zero_left e, neg_div, mul_div_cancel_left₀ _ a, neg_add_cancel])) (cast_finrank_pos (k := k)).le
    rw [add_div, mul_div_cancel_right₀ _ cast_finrank_pos.ne', Finset.sum_div] at this
    refine (this.trans (add_le_add (mul_le_of_le_one_right n.cast_nonneg (by linarith [Real.log_two_lt_d9]))
      (Finset.sum_le_card_nsmul _ _ (H + H) fun i _ => (normalized_height_div_le _ _).trans (add_le_add (h _) (h _))))).trans
        (le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.2 d) (by linarith)))
    rw [Finset.card_range, nsmul_eq_mul, Nat.cast_succ]
    linarith
theorem height_int_cast_le {n : ℤ} (h : |n| ≤ b) : boundedNormalizedHeight (n : k) ≤ b := by
  have a : ∀ m : ℕ, boundedNormalizedHeight (m : k) ≤ m := fun m => by
    simpa using normalized_height_sum_le (k := k) (s := Finset.range m) (f := fun _ => 1) (H := 0) fun _ _ => by simp [boundedNormalizedHeight]
  refine le_trans ?_ ((a n.natAbs).trans (Nat.cast_le.2 (Nat.cast_le.1 ((Int.natCast_natAbs n).trans_le h))))
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg <;> simp [boundedNormalizedHeight, logHeight₁_neg]
theorem height_le_of_bounded_polynomial (h : flagWeightsSatisfy b (x : ℂ)) : boundedNormalizedHeight x ≤ b * (1 + 2 * b) := by
  obtain ⟨P, p, d, c, e⟩ := h
  exact height_root_le_of_coeff_bound ((Polynomial.map_ne_zero_iff (f := algebraMap ℤ k) Int.cast_injective).2 p) ((Polynomial.eval_map_algebraMap _ _).trans
    ((map_eq_zero (algebraMap k ℂ)).1 ((Polynomial.aeval_algebraMap_apply ℂ x P).symm.trans e))) (Polynomial.natDegree_map_le.trans d)
    fun i => by rw [Polynomial.coeff_map]; exact height_int_cast_le (c i)
theorem height_le_of_bounded_relation [Fintype ι] (scaleChain : ∀ z : ℂ, flagWeightsSatisfy b z → z ∈ k) {w : ι → k} (c : Fintype.card ι ≤ b) (H0 : 0 ≤ H) (hw : ∀ i, boundedNormalizedHeight (w i) ≤ H)
    (h : firstRadius ℂ b (fun i => (w i : ℂ)) (x : ℂ)) : boundedNormalizedHeight x ≤ (b * (1 + 2 * ((b + 1) ^ (b + 1) * (1 + (b * (1 + 2 * b) + b)))) : ℕ) * (H + 1) := by
  classical
  have q : ∀ t : ℂ, FiniteCoords.e (K := ℂ) ((fun i => (w i : ℂ)), t) = Sum.elim (fun i : ι × Unit => (w i.1 : ℂ)) fun _ : Unit => t := fun t =>
    funext (by rintro (i | ⟨⟩) <;> rfl)
  obtain ⟨P, ⟨d, p⟩, e, t, n⟩ : ∃ P : MvPolynomial (ι × Unit ⊕ Unit) ℂ, productCoeff b P ∧ eval (Sum.elim (fun i => (w i.1 : ℂ)) fun _ => x) P = 0 ∧
      ∃ t, eval (Sum.elim (fun i => (w i.1 : ℂ)) fun _ => t) P ≠ 0 := (h ()).imp fun P u =>
    ⟨u.1, (congrArg (eval · P) (q x)).symm.trans u.2.1, u.2.2.imp fun t v => (congrArg (eval · P) (q t)).symm.trans_ne v⟩
  have dg : ∀ m ∈ P.support, ∑ i, m (.inl i) + m (.inr ()) ≤ b := fun m u => by
    have := (le_totalDegree u).trans d
    rwa [Finsupp.sum_fintype _ _ fun _ => rfl, Fintype.sum_sum_type, Fintype.sum_unique fun a : Unit => m (.inr a)] at this
  obtain ⟨f, hf⟩ : ∃ f : Polynomial k, f = ∑ m ∈ P.support,
    Polynomial.monomial (m (.inr ())) (⟨P.coeff m, scaleChain _ (p m)⟩ * ∏ i, w i.1 ^ m (.inl i)) := ⟨_, rfl⟩
  have ev : ∀ t : ℂ, Polynomial.aeval t f = eval (Sum.elim (fun i => (w i.1 : ℂ)) fun _ => t) P := fun t => by
    rw [hf, map_sum, eval_eq']
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Polynomial.aeval_monomial, Fintype.prod_sum_type, Fintype.prod_unique, map_mul, map_prod, map_pow, mul_assoc]
    rfl
  have N : (P.support.card : ℝ) ≤ (b + 1) ^ (b + 1) := by
    exact_mod_cast (PureShimuraBounds2.FieldClosureComparison.support_card_le_degree_succ_pow d).trans (Nat.pow_le_pow_right b.succ_pos (by simpa using c))
  refine (height_root_le_of_coeff_bound (f := f) (b := b) (H := (b + 1) ^ (b + 1) * (1 + (b * (1 + 2 * b) + b * H))) (fun z => n (by rw [← ev, z, map_zero]))
    ((map_eq_zero (algebraMap k ℂ)).1 ((Polynomial.aeval_algebraMap_apply ℂ x f).symm.trans ((ev x).trans e)))
    (hf ▸ Polynomial.natDegree_sum_le_of_forall_le _ _ fun m u => (Polynomial.natDegree_monomial_le _).trans (le_add_self.trans (dg m u)))
    fun i => ?_).trans ?_
  · rw [hf, Polynomial.finset_sum_coeff]
    refine (normalized_height_sum_le fun m u => ?_).trans (mul_le_mul_of_nonneg_right N (by positivity))
    rw [Polynomial.coeff_monomial]
    split_ifs
    · exact (normalized_height_mul_le _ _).trans (add_le_add (height_le_of_bounded_polynomial (p m)) ((normalized_height_prod_pow_le _ fun i => hw _).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le_self_add.trans (dg m u))) H0)))
    · exact le_of_eq_of_le (by simp [boundedNormalizedHeight]) (by positivity : (0 : ℝ) ≤ _)
  push_cast
  have : (0 : ℝ) ≤ b * (H + 2 * ((b + 1) ^ (b + 1) * ((1 + b * (1 + 2 * b)) * H + b))) := by positivity
  generalize ((b : ℝ) + 1) ^ (b + 1) = N at this ⊢
  linarith
end
theorem val_one2 {O : ValuationSubring ℂ} (h : ¬ ∃ p : ℕ, p.Prime ∧ O.valuation (p : ℂ) < 1) {N : ℕ} (n : 0 < N) : O.valuation (N : ℂ) = 1 := by
  induction N using induction_on_primes with
  | zero => exact n.false.elim
  | one => rw [Nat.cast_one, map_one]
  | prime_mul p a q ih => rw [Nat.cast_mul, map_mul, ih (Nat.pos_of_mul_pos_left n), mul_one,
      ((O.valuation_le_one_iff _).2 (natCast_mem O p)).eq_of_not_lt fun u => h ⟨p, q, u⟩]
attribute [local irreducible] A
open PureShimuraBounds2.Z PureShimuraBounds2.Z.ThetaGraphInputTransfer in
theorem constant_one_bound_of_reduction {F : ℕ → ℕ} {S : Scheme2} (g : MonotoneWithAckermannLowerBound F) (nm : PureShimuraBounds2.ExplicitInequalities2 F S) (red : PureShimuraBounds2.AdaptedPolynomialBasis F) {D : Datum2} {M R : ℕ} (sd : isBoundedDatum D R) (l : logT M R) :
    AdmissibleLevelData (S.C D) (F (F R)) M fun _ : Fin (0 + 1) => 1 := by
  have le : ∀ R, R ≤ F R := fun R => (standardProductBasis le_rfl).trans (g.le R)
  have s2 := is_bounded_datum_mono2 sd (le R)
  have l' : logT M (F R) := ⟨l.1, l.2.1, l.2.2.trans (le _)⟩
  have hThreeDiv : logT 3 R := ⟨three_pos, dvd_rfl, PureShimuraBounds2.K.P.eq_zero_of_zsmul_eq_zero sd.1⟩
  have z0 : ∀ {R}, isBoundedDatum D R → PureShimuraBounds2.hasBoundedCoords ℝ R (0 : Vec2 D.n ℝ) := fun s _ => PureShimuraBounds2.AlgebraicHeight.bounded_zero3 (PureShimuraBounds2.K.P.eq_zero_of_zsmul_eq_zero s.1)
  have hNmM := nm.nm D M _ sd l
  have hNmThree := nm.nm D 3 _ sd hThreeDiv
  obtain ⟨k', -, -, -, hKPrime, -⟩ := hNmM.bs
  have dq : H.HasBoundedDenominator D 1 1 := ⟨basisChange_one, fun i j => by rw [Matrix.one_apply]; split_ifs <;> rfl⟩
  refine ⟨⟨⟨l.1, ⟨1, l.2.1, fun _ => ⟨dq, by rwa [inv_one]⟩⟩, fun _ γ u => ⟨γ, roundedWeight_le_scaled l.2.1 u, by rw [one_mul, mul_one]⟩⟩, rfl⟩,
    ⟨(PureShimuraBounds2.Setup6.up (ad (j := 2) s2.1 (ad (j := 1) s2.1 (ad (j := 0) s2.1 (standardProductBasis l'.2.2) (standardProductBasis hNmM.r)) (standardProductBasis hNmThree.r)) (standardProductBasis s2.2.1.1))).trans (g.le _),
      algebraic_bound_mono hNmM.ζ (le _), algebraic_bound_mono hNmThree.ζ (le _)⟩, fun i => ?_, fun γ hγ => ?_⟩
  · rw [theta_relation_eq_projective_graph]
    exact is_type_invariant_mono (nm.inducedMap D D _ 0 M 3 _ sd sd l hThreeDiv (fun i j => by
      rw [Matrix.one_apply]
      split_ifs
      exacts [PureShimuraBounds2.AlgebraicHeight.of_int_cast_abs_le (c := 1) (by exact_mod_cast l.1.trans_le l.2.2) (l.1.trans_le l.2.2), PureShimuraBounds2.AlgebraicHeight.bounded_zero3 (l.1.trans_le l.2.2)])
      (z0 sd) (squareZeroMap basisChange_one)) (le _)
  · obtain ⟨t, st, t1, hδ⟩ := ((red D _ sd).2.2 M l.1 l.2.2).2 γ (mem_congruence_of_congr hγ fun _ _ => one_dvd _)
    have e : IsThetaCorrespondencePair (S.C D) M M (castMap2 γ) = IsThetaCorrespondencePair (S.C D) M M (castMap2 t) := funext fun u => propext
      ⟨fun p => by simpa using shift2 hKPrime (inv_mem hδ) p, fun p => by simpa using shift2 hKPrime hδ p⟩
    rw [e, theta_relation_eq_projective_graph]
    exact nm.inducedMap D D _ 0 M M _ s2 s2 l' l' (fun i j => PureShimuraBounds2.AlgebraicHeight.of_int_cast_abs_le (st i j).1 (PureShimuraBounds2.K.P.eq_zero_of_zsmul_eq_zero s2.1)) (z0 s2) (squareZeroMap (basisChange_of_mem_congruence t1))
theorem assemble_secondary_height_bound (a : OptimalSubvarietyInputs) (theta_congruence_up_to_sign : Z.thetaRigidity) (r2 : Z.InertiaImpliesRamifiedDiscriminant) (fl : PureShimuraBounds2.K.boundedPrimitiveElementStatement) (normalized_theta_chart_bounds : PureShimuraBounds2.Z.BoundedPointsAndRepresentations) (theta_ratio_bound_of_congruence : PureShimuraBounds2.Z.ValuativeCongruenceLevel) {F : ℕ → ℕ} {S : Scheme2} (g : MonotoneWithAckermannLowerBound F)
    (nm : PureShimuraBounds2.ExplicitInequalities2 F S) (red : PureShimuraBounds2.AdaptedPolynomialBasis F) : ShimuraComponentBounds.LevelChangeComparison (hxPolar F) S := fun D M R sd l y m k _ η hEta hEtaAux hη => by
  have hBase := constant_one_bound_of_reduction g nm red sd l
  obtain ⟨M0, hMZero, -⟩ := l
  have B : ScaleAtLeast65536 (F (F R)) := le_trans sd.1 (PureShimuraBounds2.Z.iterate_mono_left g (j := 0) (k := 2) (by omega) R)
  have N : A 30 (F (F R)) ≤ hxPolar F R := (PureShimuraBounds2.Z.ack_iterate_le_growth_iterate g 4 2 R (by omega)).trans (PureShimuraBounds2.Z.iterate_mono_left g (by omega) R)
  generalize hxPolar F R = Z at N ⊢
  generalize F (F R) = b at hBase B N
  generalize S.C D = C at η hEta hEtaAux hη hBase ⊢
  have sz := hBase.sz.1
  obtain ⟨-, -, ζ, -, hZeta, e, -, W⟩ := fl (A 7 b) {z | flagWeightsSatisfy (A 7 b) z} (PureShimuraBounds2.Setup6.hundred_le_lam B) fun _ => id
  rw [← e] at W
  haveI := adjoin.finiteDimensional (hZeta.tower_top (A := ℚ))
  haveI : NumberField ℚ⟮ζ⟯ := {}
  replace e : ∀ z : ℂ, flagWeightsSatisfy (A 7 b) z → z ∈ ℚ⟮ζ⟯ := fun z h => e.ge (subset_adjoin _ _ h)
  refine ⟨?_, fun y' m' O v ⟨σ, s, hSigma⟩ => ?_⟩
  · have u : ∀ i, coordinateRatio (C.θ 3 y) i ∈ k := fun i => mem_field_of_fixed_by_aut a.G k fun σ s => (congrFun (dropUnit C M0 hMZero (s _ hEta) (s _ hEtaAux) m m
      (funext fun j => (s _ (hη j ▸ (η j).2)).symm)) i).symm
    obtain ⟨ξ, hξ⟩ : ∃ ξ : _ → k, ∀ i, (ξ i : ℂ) = coordinateRatio (C.θ 3 y) i := ⟨fun i => ⟨_, u i⟩, fun _ => rfl⟩
    refine ⟨ξ, ⟨⟨m, inferInstance, hEta, fun i j => u (i, j)⟩, hξ⟩, ?_⟩
    obtain ⟨c₁, n₁⟩ := Function.ne_iff.1 ((first_index_card_le_two_pow_T C).model.ne y m)
    obtain ⟨k', _, le, z⟩ : ∃ (k' : ComplexSubfield) (_ : NumberField k'), k ≤ k' ∧ ζ ∈ k' := ⟨_, MixedShimura2.Special2.numberField_sup_adjoin_range k (η := fun _ : Unit => ζ)
      fun _ => (hZeta.tower_top (A := ℚ)).isAlgebraic, le_sup_left, MixedShimura2.Special2.mem_sup_adjoin_range k (fun _ : Unit => ζ) ()⟩
    have h0 := ht_nonneg ξ
    have ValuationExtensionsAndNorms := PureShimuraBounds2.Setup6.hundred_le_lam (j := 7) B
    have o : ∀ {j}, 1 ≤ A j (A 7 b) := constantLift ValuationExtensionsAndNorms (by decide)
    have t : ∀ {j}, 2 ≤ A j (A 7 b) := constantLift ValuationExtensionsAndNorms (by decide)
    have i : ∀ {j}, A 7 b ≤ A j (A 7 b) := standardProductBasis le_rfl
    have r : ∀ {j}, C.r M ≤ A j (A 7 b) := standardProductBasis (standardProductBasis (by omega))
    have n := (segmentProfile (j := 9) ValuationExtensionsAndNorms (segmentProfile (j := 8) ValuationExtensionsAndNorms r r) (segmentProfile (j := 8) ValuationExtensionsAndNorms i (ad (j := 7) ValuationExtensionsAndNorms o (segmentProfile (j := 6) ValuationExtensionsAndNorms t (segmentProfile (j := 5) ValuationExtensionsAndNorms
      (scale2 (j := 4) ValuationExtensionsAndNorms (ad (j := 3) ValuationExtensionsAndNorms i o) (ad (j := 3) ValuationExtensionsAndNorms i o)) (ad (j := 4) ValuationExtensionsAndNorms o (ad (j := 3) ValuationExtensionsAndNorms (segmentProfile (j := 2) ValuationExtensionsAndNorms i (ad (j := 1) ValuationExtensionsAndNorms o
        (segmentProfile (j := 0) ValuationExtensionsAndNorms t i))) i))))))).trans (PureShimuraBounds2.Setup6.A_comp_eq_add.le.trans ((PureShimuraBounds2.Setup6.ack_iterate_mono_index (by decide)).trans N))
    have hw : ∀ i, boundedNormalizedHeight (⟨_, le (ξ (i, c₁)).2⟩ : k') ≤ ht ξ := fun i =>
      (normHeight_eq_of_cast_eq a.h0 (x := (⟨_, le (ξ (i, c₁)).2⟩ : k')) (x' := ξ (i, c₁)) rfl).trans_le (normHeight_le_tupleHeight ξ (i, c₁))
    have rr : ∀ j, firstRadius ℂ (A 7 b) (fun i => (ξ (i, c₁) : ℂ)) (η j : ℂ) := fun j => by
      simp only [hη, hξ]
      exact (normalized_theta_chart_bounds D C b M _ _ B hBase c₁).2 y m n₁ j.2 (.inl j.1)
    have := fun j => (normHeight_eq_of_cast_eq a.h0 (x := η j) (x' := (⟨_, le (η j).2⟩ : k')) rfl).trans_le (height_le_of_bounded_relation
      (fun t h => adjoin_simple_le_iff.2 z (e t h)) ((Fintype.card_fin _).trans_le (standardProductBasis (by omega))) h0 hw (rr j))
    refine (MixedShimura2.Special2.ResidueBox.ht_eq η).trans_le ((Finset.sum_le_card_nsmul _ _ _ fun j _ => this j).trans ?_)
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 n) (by linarith)
  have hundred_le_lam : ∀ p : ℕ, p.Prime → O.valuation (p : ℂ) < 1 → A 30 b < p := fun p q u =>
    not_le.1 fun l => u.ne (valuation_natCast_dvd O (Nat.dvd_factorial q.pos (l.trans N)) v)
  have fx : ∀ z ∈ ℚ⟮ζ⟯, σ z = z := by
    by_cases h : ∃ p : ℕ, p.Prime ∧ O.valuation (p : ℂ) < 1
    · obtain ⟨p, q, u⟩ := h
      exact fun z w => by_contra fun n => (hundred_le_lam p q u).not_ge ((Nat.cast_le.1 ((Int.le_of_dvd (abs_pos.2 (NumberField.discr_ne_zero _))
        ((dvd_abs _ _).2 (r2 _ p O σ q u s ⟨z, w, n⟩))).trans W.2)).trans (PureShimuraBounds2.Setup6.A_comp_eq_add.le.trans (PureShimuraBounds2.Setup6.ack_iterate_mono_index (by decide))))
    · obtain ⟨N', hNPos4, exists_unramified_level⟩ := MixedShimura2.Special2.IsUniformizerLike.exists_unramified_level ℚ⟮ζ⟯
      exact exists_unramified_level O σ (val_one2 h hNPos4) s
  refine ⟨⟨σ, s, dropUnit C M0 hMZero (fx _ (e _ (PureShimuraBounds2.Z.algebraic_bound_mono hBase.sz.2.2 (standardProductBasis le_rfl)))) (fx _ (e _ (PureShimuraBounds2.Z.algebraic_bound_mono hBase.sz.2.1 (standardProductBasis le_rfl)))) m m' hSigma⟩, ?_⟩
  rintro nb ⟨γ, hγ, x, rfl, rfl⟩
  obtain ⟨t, t1, t2⟩ := exists_maximizer O ((C.base M M0 hMZero).1.model.ne x m)
  have hThetaNe : C.θ M (act2 γ x) t ≠ 0 := fun u => by simpa [coordinateRatio, u, t1] using congrFun hSigma (t, t)
  have hProjMem : ∀ i, embed2 (C.θ M) t x i ∈ O ∧ O.valuation (embed2 (C.θ M) t (act2 γ x) i - embed2 (C.θ M) t x i) < 1 := fun i => ⟨t2 i, by
    rw [show embed2 (C.θ M) t (act2 γ x) i = _ from congrFun hSigma (i, t)]
    exact s _ (hη (i, t) ▸ isAlgebraic_iff.1 (IsAlgebraic.of_finite ℚ (η (i, t)))) (t2 i)⟩
  refine ⟨γ, ?_, x, rfl, rfl⟩
  by_cases h : ∃ p : ℕ, p.Prime ∧ O.valuation (p : ℂ) < 1
  · obtain ⟨p, q, u⟩ := h
    exact theta_ratio_bound_of_congruence D C b M _ _ B hBase p q (hundred_le_lam p q u) O u x m γ hγ t nb t1 hThetaNe hProjMem
  · obtain ⟨N', hNPos4, hN⟩ := theta_congruence_up_to_sign D C M M0 hMZero
    exact hN x m γ hγ O t (val_one2 h hNPos4) nb t1 hThetaNe hProjMem
end MixedShimura3.RelationInput
