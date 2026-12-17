/- Reading edition
Bounds support size and monomial degrees of integer polynomials of bounded total degree,
defines homogenization with an extra variable, and controls its coefficient bounds and
evaluation under scaling.
-/

import P.SpecialSubvarieties.D.DerivationDescentStatements

set_option autoImplicit false
noncomputable section
namespace ZilberPink3.matrixTracedHeight
open Siegel2.FrobeniusProjectiveFiltration MvPolynomial
open GrowthBounds (ScaleAtLeast65536 slotDegree Le)
variable {ι σ F : Type} [Fintype ι]

theorem support_card_le_of_total_degree_le3 {f : MvPolynomial ι ℤ} {D : ℕ} (h : f.totalDegree ≤ D) : f.support.card ≤ (D + 1) ^ Fintype.card ι := by
  classical
  refine (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ => Finset.range (D + 1)) (fun μ : ι →₀ ℕ => ⇑μ)
    (fun μ hμ => Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.lt_succ_of_le
      (((monomial_le_degreeOf i hμ).trans (degreeOf_le_totalDegree f i)).trans h))))
    fun _ _ _ _ e => DFunLike.coe_injective e).trans_eq (by simp)
theorem degree_sum_le_of_mem_support2 {f : MvPolynomial ι ℤ} {D : ℕ} (h : f.totalDegree ≤ D) {μ} (hμ : μ ∈ f.support) : ∑ i, μ i ≤ D :=
  ((Finsupp.sum_fintype μ (fun _ e => e) fun _ => rfl).ge.trans (le_totalDegree hμ)).trans h
def hom (D : ℕ) (f : MvPolynomial ι ℤ) : MvPolynomial (Option ι) ℤ :=
  ∑ μ ∈ f.support, C (f.coeff μ) * (X none ^ (D - ∑ i, μ i) * ∏ i, X (some i) ^ μ i)
theorem aeval_hom_scaled [Field F] (l : F) (x : ι → F) {f : MvPolynomial ι ℤ} {D : ℕ} (h : f.totalDegree ≤ D) :
    aeval (fun o : Option ι => o.elim l fun i => l * x i) (hom D f) = l ^ D * aeval x f := by
  conv_rhs => rw [f.as_sum]
  rw [hom, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (degree_sum_le_of_mem_support2 h hμ)
  simp only [aeval_monomial_eq, map_mul, map_pow, map_prod, aeval_C, aeval_X, Option.elim, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Nat.add_sub_cancel_left]
  ring
theorem hom_bounded {f : MvPolynomial ι ℤ} {D : ℕ} {B : ℝ} (h : HasPermutationExpansion f D B) :
    HasPermutationExpansion (hom D f) D (((D + 1) ^ Fintype.card ι : ℕ) * B) := by
  obtain ⟨h1, h2⟩ := PolynomialCoefficientEstimates.weight_polynomial_matrix_bound _ f D B h
  refine (HasPermutationExpansion.sum2 _ (B := B) fun μ hμ t ρ r1 r2 => ?_).mono le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (support_card_le_of_total_degree_le3 h1)) h.bound_nonneg6)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (degree_sum_le_of_mem_support2 h1 hμ)
  simp only [map_mul, map_pow, map_prod, aeval_X, norm_mul, norm_pow, norm_prod, Nat.add_sub_cancel_left, eq_intCast,
    map_intCast, Complex.norm_intCast]
  rw [add_comm, pow_add, ← Finset.prod_pow_eq_pow_sum]
  have := h.bound_nonneg6
  gcongr
  exacts [h2 μ, r2 _, r2 _]

omit [Fintype ι] in
theorem finrank_adjoin_image_le_pow_card {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] (a : ι → L) {n : ℕ}
    (h : ∀ j, ∃ p : Polynomial L, p ≠ 0 ∧ p.natDegree ≤ n ∧ (∀ k, p.coeff k ∈ Set.range (algebraMap K L)) ∧ p.eval (a j) = 0)
    (s : Finset ι) : Module.finrank K (IntermediateField.adjoin K (a '' s)) ≤ n ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.coe_empty, Set.image_empty, IntermediateField.adjoin_empty]; simp
  | insert j s hj ih =>
    obtain ⟨p, p0, d, c, e⟩ := h j
    obtain ⟨q, rfl⟩ := (Polynomial.mem_lifts p).1 ((Polynomial.lifts_iff_coeff_lifts p).2 c)
    rw [Polynomial.eval_map_algebraMap] at e
    rw [Polynomial.natDegree_map] at d
    rw [Finset.coe_insert, Set.image_insert_eq, Set.insert_eq, IntermediateField.adjoin_union,
      Finset.card_insert_of_notMem hj, pow_succ']
    refine (IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul ?_ ih)
    rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral _)]
    exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd _ _ e) (by rintro rfl; simp at p0)).trans d

variable [Fintype σ] [Field F] [CharZero F] {Y Z : ℕ} {z : ι → F} {I : σ → ι} {P : ι → MvPolynomial (Option σ) ℤ}

theorem exists_generic_point_of_local_chart [IsAlgClosed F] (h : LocalAlgebraicChart Y Z z I P) (hY : ScaleAtLeast65536 Y) (m : Fintype.card ι ≤ Y) (hDataZ : slotDegree 20 Y ≤ Z) :
    ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (ζ : ι → L), IsTranscendenceBasis ℚ (ζ ∘ I) ∧
      (∀ f : MvPolynomial ι ℤ, aeval ζ f = 0 → aeval z f = 0) ∧ ∀ f, Condition Y f → aeval z f = 0 → aeval ζ f = 0 := by
  classical
  obtain ⟨L, _, _, _, T, hT⟩ : ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (T : σ → L),
      IsTranscendenceBasis ℚ T := by
    obtain ⟨L, _, _, i, T, h⟩ := Height3.exists_isAlgClosed_transcendenceBasis ℚ (Fintype.card σ)
    exact ⟨L, _, algebraRat.charZero L, i, _, by convert h.comp_equiv (Fintype.equivFin σ); exact Subsingleton.elim _ _⟩
  obtain ⟨ev, hEv⟩ := (BoxAuxIndex.projective_height_properties _ L T hT F).1 (z ∘ I)
  have vj : ∀ f, val ev (intPolyEval T f) = intPolyEval (z ∘ I) f := fun f => by
    rw [eval_hom_apply, val_aeval6 ev (var_mem_rational_hull T), funext hEv]; rfl
  have d1 : ∀ j, 1 ≤ (U (P j)).natDegree := fun j => Nat.pos_of_ne_zero fun e => h.sep j (by
    rw [aeval_eq_eval_option, pderiv_none_eq_derivative2, Polynomial.derivative_of_natDegree_zero e, Polynomial.eval₂_zero])
  have hUNe : ∀ j, U (P j) ≠ 0 := fun j e => by have := d1 j; simp [e] at this
  let l : ι → MvPolynomial σ ℤ := fun j => (U (P j)).leadingCoeff
  have sl : ∀ j, Condition Y (l j) := fun j => coeff_bound_option (h.sz j) _
  have hEvalNe : ∀ j, intPolyEval (z ∘ I) (l j) ≠ 0 := fun j e => Polynomial.leadingCoeff_ne_zero.2 (hUNe j)
    (h.ind _ ((sl j).mono ((GrowthBounds.exponent_le_slotDegree 20 Y).trans hDataZ)) e)
  have hEvalTNe : ∀ j, intPolyEval T (l j) ≠ 0 := fun j e => hEvalNe j (by rw [← vj, e, val_zero2])
  have hMonic := fun j => Polynomial.monic_integralNormalization (hUNe j)
  have hDegEq : ∀ j, ((U (P j)).integralNormalization.map (intPolyEval T)).natDegree = (U (P j)).natDegree := fun j =>
    ((hMonic j).natDegree_map _).trans Polynomial.natDegree_integralNormalization
  choose a ack_iterate_mono_index3 a1 a2 using fun j => (BoxAuxIndex.projective_height_properties _ L T hT F).2 ev _ (intPolyEval (z ∘ I) (l j) * z j) ((hMonic j).map (intPolyEval T))
    (fun k => Height3.coeff_map_mem_of_forall_mem _ (var_mem_rational_hull T) _ k) (by
      simp only [Polynomial.coeff_map, vj, (hMonic j).natDegree_map]
      rw [← Polynomial.eval₂_eq_sum_range, Polynomial.integralNormalization_eval₂_leadingCoeff_mul (d1 j)]
      exact mul_eq_zero_of_right _ ((aeval_eq_eval_option (z ∘ extendIndex I j) _).symm.trans (h.root j)))
  have ha : ∀ j, diagonalEqualizer T (a j) Y (2 ^ (Y + Y * Y)) := fun j => (bounded_of_monic_root_bounded (one_le_two_pow2 (Y * Y)) ((hMonic j).map (intPolyEval T)) (a1 j) fun k hk => by
    rw [hDegEq] at hk ⊢
    have := pi_mul_U (h.sz j)
    obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_lt hk
    rw [Polynomial.coeff_map, Polynomial.integralNormalization_coeff_ne_natDegree hk.ne,
      show (U (P j)).natDegree - 1 - k = i by omega, show (U (P j)).natDegree - k = i + 1 by omega]
    exact diagonalEqualizer.doubleCoverPoly (((coeff_bound_option (h.sz j) k).mul ((sl j).pow i)).mono (le_of_eq (by ring)) (by
      rw [← pow_succ']; exact ((Control.htPos2 Y).pow (by omega)).2))).mono le_rfl
    ((Control.exists_aux_bound_of_ack_estimates ((hDegEq j).trans_le (pi_mul_U (h.sz j)))).mul (Control.htPos2 _)).2
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ι → L, ∀ j, a j = intPolyEval T (l j) * ζ j := ⟨fun j => a j / intPolyEval T (l j), fun j =>
    (mul_div_cancel₀ _ (hEvalTNe j)).symm⟩
  have eT : ζ ∘ I = T := funext fun s => by
    have := a1 (I s)
    rw [Polynomial.eval_map, hζ, Polynomial.integralNormalization_eval₂_leadingCoeff_mul (d1 _)] at this
    have := (aeval_eq_eval_option (fun o => o.elim (ζ (I s)) T) _).trans ((mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (hEvalTNe _)))
    rw [h.free, map_sub, aeval_X, aeval_X] at this
    exact sub_eq_zero.1 this
  have hMulEq : ∀ j, intPolyEval T (∏ i, l i) * ζ j = intPolyEval T (∏ i ∈ Finset.univ.erase j, l i) * a j := fun j => by
    rw [hζ, ← mul_assoc, ← map_mul, Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  have hl : ∀ s : Finset ι, diagonalEqualizer T (intPolyEval T (∏ i ∈ s, l i)) (Y * Y) (2 ^ (Y * Y)) := fun s => by
    rw [map_prod]
    exact (diagonalEqualizer.abelianProd s fun i _ => diagonalEqualizer.doubleCoverPoly (sl i)).mono (Nat.mul_le_mul_right Y (s.card_le_univ.trans m))
      ((Control.htPos2 Y).pow (s.card_le_univ.trans m)).2
  let b : Option ι → L := fun o => o.elim (intPolyEval T (∏ i, l i)) fun j => intPolyEval T (∏ i, l i) * ζ j
  have hb : ∀ o, diagonalEqualizer T (b o) (Y * Y + Y) (2 ^ (Y * Y + (Y + Y * Y))) := Option.rec ((hl _).mono (by omega)
    ((Control.htPos2 _).le (by omega))) fun j => (show b (some j) = _ from hMulEq j) ▸ ((hl _).mul (ha j)).mono le_rfl (pow_add _ _ _).ge
  have key : ∀ (f : MvPolynomial ι ℤ) D, f.totalDegree ≤ D →
      val ev (aeval b (hom D f)) = intPolyEval (z ∘ I) (∏ i, l i) ^ D * aeval z f := fun f D d => by
    rw [val_aeval6 ev fun o => (hb o).mem_adjoin, ← aeval_hom_scaled _ _ d]
    congr 2
    refine funext (Option.rec (vj _) fun j => (congrArg _ (hMulEq j)).trans ?_)
    rw [val_mul52 ev (hl _).mem_adjoin (ack_iterate_mono_index3 j), vj, a2, ← mul_assoc, ← map_mul, Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
    rfl
  refine ⟨L, _, ‹_›, ‹_›, ζ, eT ▸ hT, fun f e => ?_, fun f s e => ?_⟩
  · have := key f _ le_rfl
    rw [aeval_hom_scaled _ _ le_rfl, e, mul_zero, val_zero2, map_prod] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => hEvalNe i))
  have d := (PolynomialCoefficientEstimates.weight_polynomial_matrix_bound _ _ _ _ s).1
  have := hT.isAlgebraic_field
  have : FiniteDimensional (baseKernel T) (IntermediateField.adjoin (baseKernel T) (a '' (Finset.univ : Finset ι))) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have hAdjoinMem : ∀ f, intPolyEval T f ∈ IntermediateField.adjoin (baseKernel T) (a '' (Finset.univ : Finset ι)) := fun f =>
    IntermediateField.algebraMap_mem _ (⟨_, aeval_mem _ (var_mem_adjoin T) f⟩ : baseKernel T)
  have hLe : Le 20 Y (Y ^ Fintype.card ι * ((Y * Y + Y) * Y)) := by with_reducible_and_instances repeat' first | exact .pairSub le_rfl | exact .pairSub ‹_› | apply Le.add | apply Le.mul | apply Le.pow | exact .lit (by omega)
  have hLeAux : Le 20 Y (Y ^ Fintype.card ι * ((Y + 1) * Y + Y + (Y * Y + (Y + Y * Y)) * Y + 1)) := by with_reducible_and_instances repeat' first | exact .pairSub le_rfl | exact .pairSub ‹_› | apply Le.add | apply Le.mul | apply Le.pow | exact .of_nat2 (by omega)
  have := everyAtom.star _ L T hT F ev _ _ ((Y + 1) * Y + Y + (Y * Y + (Y + Y * Y)) * Y) (Y ^ Fintype.card ι) Z
    (indep_congr h.ind hEv) ((diagonalEqualizer.comp (hom_bounded s) (one_le_two_pow2 _) hb).mono le_rfl (by
      rw [Nat.cast_pow]; exact ((((Control.exists_aux_bound_of_ack_estimates le_rfl).pow m).mul (Control.htPos2 Y)).mul ((Control.htPos2 _).pow le_rfl)).2))
    ((minpoly_natDegree_le_finrank2 (aeval_mem _ (Option.rec (hAdjoinMem _) fun j => (show b (some j) = _ from hMulEq j) ▸ mul_mem (hAdjoinMem _)
      (IntermediateField.subset_adjoin _ _ (Set.mem_image_of_mem a (Finset.mem_univ j)))) _)).trans
      (finrank_adjoin_image_le_pow_card a (fun j => ⟨_, ((hMonic j).map (intPolyEval T)).ne_zero, (hDegEq j).trans_le (pi_mul_U (h.sz j)),
        fun k => ⟨⟨_, Height3.coeff_map_mem_of_forall_mem (baseKernel T) (var_mem_adjoin T) _ k⟩, rfl⟩, a1 j⟩) _))
    ((hLe hY).trans hDataZ) ((hLeAux hY).trans hDataZ) (by rw [key f Y d, e, mul_zero])
  rw [aeval_hom_scaled _ _ d, map_prod] at this
  exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => hEvalTNe i))

end ZilberPink3.matrixTracedHeight
