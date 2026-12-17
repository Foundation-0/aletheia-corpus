/- Reading edition
Shows that elements of polynomially bounded height form a closed subfield of the
ultraproduct, and proves that specializing limit polynomials to each coordinate respects
ring operations, homogeneity, derivatives and evaluation eventually.
-/

import P.AdditionalResults.U.UltraproductCurveChainReduction
import P.AdditionalResults.P.PositiveParametrizationDegree
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace SupplementaryConditions.TraceForms
open MvPolynomial Module
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open ArithmeticBackground (Qbar ArithmeticCompatibleForms CoordDual)
open BoundContext (algebraicTupleLogHeight HeightElimination maxValuation2 Over)
open SupplementaryConditions.ThetaHeights (Support2 IsRelAlgClosed2)
noncomputable section
variable {ι ι' τ τ' : Type}

section
variable [Fintype ι] [Fintype ι'] {D : ℕ → ℕ} {w : ℕ → ℝ}
def uniformHeightOrSubspace (D : ℕ → ℕ) (w : ℕ → ℝ) (x : ι → Q) : Prop := ∃ c : ℕ, ∀ᶠ n in hyperfilterNat, algebraicTupleLogHeight (germFamilyRep n x) ≤ c * (D n : ℝ) ^ c * w n
def SlotIndex (D : ℕ → ℕ) (w : ℕ → ℝ) : Prop := ∀ᶠ n in hyperfilterNat, 1 ≤ D n ∧ 1 ≤ w n
theorem sum_power_bound_le {D w : ℝ} (h : 1 ≤ D) (h' : 0 ≤ w) (a b : ℕ) :
    a * D ^ a * w + b * D ^ b * w ≤ (a + b : ℕ) * D ^ (a + b) * w := by
  rw [Nat.cast_add, add_mul, add_mul]
  gcongr <;> omega
theorem bounded_iff_pair_bounded {a : Q} : EventuallyHeightBounded D w a ↔ uniformHeightOrSubspace D w ![1, a] := exists_congr fun _ => eventually_congr
  ((eventually_out_one (K := Qbar)).mono fun n h => by rw [show germFamilyRep n ![1, a] = ![1, germRep a n] by ext i; fin_cases i; exacts [h, rfl]])
theorem uniformHeightOrSubspace.of_valuation_bound (p : SlotIndex D w) {x : ι → Q} {z : ι' → Q} (h : uniformHeightOrSubspace D w x) {g : Q} (hStepAux5 : g ≠ 0)
    (v : ∀ O : ValuationSubring Q, Over Qbar O → ∀ i, O.valuation (g * z i) ≤ maxValuation2 O x) : uniformHeightOrSubspace D w z := by
  rcases eq_or_ne z 0 with rfl | z0
  · exact ⟨0, .of_forall fun n => (BoundContext.affineHeight_const (germRep 0 n)).trans_le (by simp)⟩
  obtain ⟨c, h⟩ := h
  obtain ⟨C, e⟩ := degree_scaleCols_le.eventually_height_le_of_valuations z x z0 1 1 hStepAux5 fun O o => by
    rw [pow_one, pow_one, ← BoundContext.InfiniteDepthScaling.sup_valuation_smul]
    exact Finset.sup_le fun i _ => v O o i
  obtain ⟨b, hb⟩ := exists_nat_ge C
  refine ⟨c + b, ?_⟩
  filter_upwards [h, e, p] with n h e p
  have d1 : (1 : ℝ) ≤ D n := Nat.one_le_cast.2 p.1
  have := sum_power_bound_le d1 (zero_le_one.trans p.2) c b
  have : (b : ℝ) * 1 * 1 ≤ b * D n ^ b * w n := by gcongr; exacts [one_le_pow₀ d1, p.2]
  rw [Nat.cast_one, one_mul, one_mul] at e
  exact le_trans e (by change algebraicTupleLogHeight (germFamilyRep n x) + C ≤ _; linarith)
theorem uniformHeightOrSubspace.mul (p : SlotIndex D w) {x : ι → Q} {y : ι' → Q} (h : uniformHeightOrSubspace D w x) (h' : uniformHeightOrSubspace D w y) (x0 : x ≠ 0) (hyPos : y ≠ 0) :
    uniformHeightOrSubspace D w fun i : ι × ι' => x i.1 * y i.2 := by
  obtain ⟨a, h⟩ := h
  obtain ⟨b, h'⟩ := h'
  refine ⟨a + b, ?_⟩
  filter_upwards [h, h', p, eventually_component_ne_zero x0, eventually_component_ne_zero hyPos, eventually_all.2 fun i : ι × ι' => eventually_out_mul (x i.1) (y i.2)] with n h h' p u v e
  exact ((congrArg algebraicTupleLogHeight (_root_.funext e)).trans (BoundContext.affineHeight_mul_outer u v)).trans_le
    ((add_le_add h h').trans (sum_power_bound_le (Nat.one_le_cast.2 p.1) (zero_le_one.trans p.2) a b))
theorem valuation_le_maxValuation_of_mem3 (O : ValuationSubring Q) {x : ι → Q} {a : Q} (h : ∃ i, x i = a) : O.valuation a ≤ maxValuation2 O x :=
  h.elim fun i e => e ▸ Finset.le_sup (f := fun i => O.valuation (x i)) (Finset.mem_univ i)
theorem uniformHeightOrSubspace.isBetweenAt_of_affine (p : SlotIndex D w) {x : ι → Q} (h : uniformHeightOrSubspace D w x) (i j : ι) : EventuallyHeightBounded D w (x i / x j) := by
  rcases eq_or_ne (x j) 0 with e | e
  · exact bounded_iff_pair_bounded.2 (uniformHeightOrSubspace.of_valuation_bound p (x := fun _ : Unit => 1) ⟨0, .of_forall fun n => (BoundContext.affineHeight_const (germRep 1 n)).trans_le (by simp)⟩
      one_ne_zero fun O _ l => by fin_cases l <;> simp [e, maxValuation2])
  · exact bounded_iff_pair_bounded.2 (h.of_valuation_bound p e fun O _ l => by
      fin_cases l
      exacts [valuation_le_maxValuation_of_mem3 O ⟨j, (mul_one _).symm⟩, valuation_le_maxValuation_of_mem3 O ⟨i, (mul_div_cancel₀ _ e).symm⟩])
theorem exists_tuple_containing (p : SlotIndex D w) (s : Finset Q) (h : ∀ a ∈ s, EventuallyHeightBounded D w a) : ∃ (ι : Type) (_ : Fintype ι) (x : ι → Q),
    uniformHeightOrSubspace D w x ∧ (∃ i, x i = 1) ∧ ∀ a ∈ s, ∃ i, x i = a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨Unit, inferInstance, fun _ => 1, ⟨0, .of_forall fun n => (BoundContext.affineHeight_const (germRep 1 n)).trans_le (by simp)⟩,
      ⟨(), rfl⟩, by simp⟩
  | insert a s _ ih =>
    obtain ⟨ι, _, x, a1, ⟨i, a2⟩, a3⟩ := ih fun b e => h b (Finset.mem_insert_of_mem e)
    exact ⟨_, inferInstance, _, a1.mul p (bounded_iff_pair_bounded.1 (h a (Finset.mem_insert_self _ _)))
      (Function.ne_iff.2 ⟨i, a2.trans_ne one_ne_zero⟩) (Function.ne_iff.2 ⟨0, one_ne_zero⟩), ⟨(i, 0), by simp [a2]⟩,
      Finset.forall_mem_insert _ _ _ |>.2 ⟨⟨(i, 1), by simp [a2]⟩, fun b e => (a3 b e).elim fun l q => ⟨(l, 0), by simp [q]⟩⟩⟩
theorem mem_boundedField_iff (p : SlotIndex D w) {a : Q} : a ∈ basisThreePointLimit D w ↔ EventuallyHeightBounded D w a := by
  refine ⟨fun h => ?_, fun h => Subfield.subset_closure h⟩
  have n0 : ∀ a : Q, ![1, a] ≠ 0 := fun a => Function.ne_iff.2 ⟨0, one_ne_zero⟩
  induction h using Subfield.closure_induction with
  | mem _ h => exact h
  | one => simpa using (uniformHeightOrSubspace.isBetweenAt_of_affine p (x := fun _ : Unit => 1) ⟨0, .of_forall fun n =>
      (BoundContext.affineHeight_const (germRep 1 n)).trans_le (by simp)⟩ () ())
  | add a b _ _ h h' => exact bounded_iff_pair_bounded.2 (((bounded_iff_pair_bounded.1 h).mul p (bounded_iff_pair_bounded.1 h') (n0 _) (n0 _)).of_valuation_bound p one_ne_zero fun O _ l => by
      fin_cases l
      exacts [valuation_le_maxValuation_of_mem3 O ⟨(0, 0), rfl⟩, (congrArg _ (one_mul _)).trans_le
        (O.valuation.map_add_le (valuation_le_maxValuation_of_mem3 O ⟨(1, 0), mul_one _⟩) (valuation_le_maxValuation_of_mem3 O ⟨(0, 1), one_mul _⟩))])
  | neg a _ h => exact bounded_iff_pair_bounded.2 ((bounded_iff_pair_bounded.1 h).of_valuation_bound p one_ne_zero fun O _ l => by
      fin_cases l
      exacts [valuation_le_maxValuation_of_mem3 O ⟨0, (one_mul _).symm⟩, ((congrArg _ (one_mul _)).trans (O.valuation.map_neg a)).trans_le
        (valuation_le_maxValuation_of_mem3 O ⟨1, rfl⟩)])
  | inv a _ h => simpa using (bounded_iff_pair_bounded.1 h).isBetweenAt_of_affine p 0 1
  | mul a b _ _ h h' => simpa using ((bounded_iff_pair_bounded.1 h).mul p (bounded_iff_pair_bounded.1 h') (n0 _) (n0 _)).isBetweenAt_of_affine p (1, 1) (0, 0)
theorem uniform_of_mem_boundedField (p : SlotIndex D w) {z : ι → Q} (h : ∀ i, z i ∈ basisThreePointLimit D w) : uniformHeightOrSubspace D w z := by
  classical
  obtain ⟨_, _, x, a1, -, a3⟩ := exists_tuple_containing p (Finset.univ.image z) (Finset.forall_mem_image.2 fun i _ => (mem_boundedField_iff p).1 (h i))
  exact a1.of_valuation_bound p one_ne_zero fun O _ i => by rw [one_mul]; exact valuation_le_maxValuation_of_mem3 O (a3 _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
theorem boundedField_integrally_closed (p : SlotIndex D w) : IsRelAlgClosed2 (basisThreePointLimit D w) := fun a h => by
  classical
  obtain ⟨χ, m, e⟩ := h.isIntegral
  obtain ⟨_, _, x, a1, a2, a3⟩ := exists_tuple_containing p ((Finset.range χ.natDegree).image fun i => (χ.coeff i : Q))
    (Finset.forall_mem_image.2 fun i _ => (mem_boundedField_iff p).1 (χ.coeff i).2)
  refine (mem_boundedField_iff p).2 (bounded_iff_pair_bounded.2 (a1.of_valuation_bound p one_ne_zero fun O _ l => ?_))
  rw [one_mul]
  fin_cases l
  · exact valuation_le_maxValuation_of_mem3 O a2
  refine not_lt.1 fun q : _ < O.valuation a => ?_
  have hValGtOne : 1 < O.valuation a := ((map_one _).ge.trans (valuation_le_maxValuation_of_mem3 O a2)).trans_lt q
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, m.coeff_natDegree, map_one, one_mul] at e
  refine (O.valuation.map_sum_lt (g := O.valuation a ^ χ.natDegree) (pow_ne_zero _ (zero_lt_one.trans hValGtOne).ne')
    fun i hi => ?_).ne (by rw [eq_neg_of_add_eq_zero_left e, Valuation.map_neg, map_pow])
  rw [map_mul, map_pow]
  exact (mul_lt_mul_of_pos_right ((valuation_le_maxValuation_of_mem3 O (a3 _ (Finset.mem_image_of_mem _ hi))).trans_lt q)
    (pow_pos (zero_lt_one.trans hValGtOne) i)).trans_le ((pow_succ' _ _).ge.trans (pow_le_pow_right₀ hValGtOne.le (Finset.mem_range.1 hi)))
end

theorem ParametrizedPlaneCurve.prob {K : Type} [Field K] {σ : K →+* Qbar} {m : ℕ} (C : ParametrizedPlaneCurve σ m) : pairConsistencyIndicator m (fun i => map σ (C.ι i)) (map σ C.q) :=
  ⟨⟨fun i => (C.hom.1 i).map σ, C.hom.2.map σ⟩, fun t h => C.hTrivialZero t fun i => (eval_map σ t _).symm.trans (h i), C.prime,
    by rw [← map_bind₁, C.on, map_zero]⟩
theorem HeightDescentDatum.one_le_degree2 {δ n : ℕ} (d : HeightDescentDatum δ n) : 1 ≤ d.D := (ParametrizedPlaneCurve.prob (d.C.C 0)).scaled_adjoint_product_nonneg.trans_le (d.C.le 0 (Nat.zero_le _))

namespace DescentSequence
variable {δ : ℕ} (S : DescentSequence δ)
theorem prob (n : ℕ) (j : ℤ) : pairConsistencyIndicator (S.m n j) (S.ι n j) (map (S.d n).σ ((S.d n).C.C (S.level2 n j)).q) := ParametrizedPlaneCurve.prob _
theorem pointToModel_eq_curve (n : ℕ) (j : ℤ) (t : Fin 2 → Qbar) : point2 (S.ι n j) t = ((S.d n).C.C (S.level2 n j)).point2 t :=
  _root_.funext fun _ => eval_map _ _ _
theorem eventually_index_shift (j : ℤ) (i : ℕ) : ∀ᶠ n in hyperfilterNat, (S.level2 n j : ℤ) = S.j₀ n + j ∧ S.level2 n (j + i) = S.level2 n j + i ∧
    S.level2 n j + i ≤ 2 * (S.d n).J := (S.joinShiftedUnit (j.natAbs + i)).mono fun n h => by simp only [level2]; omega
theorem limit_weights_ge_one : SlotIndex (fun n => (S.d n).D) fun n => (S.d n).τ + (S.d n).U / (δ : ℝ) ^ (S.d n).J := .of_forall fun n =>
  ⟨(S.d n).one_le_degree2, (S.d n).one.1.trans (le_add_of_nonneg_right (div_nonneg (zero_le_one.trans (S.d n).one.2) (by positivity)))⟩
theorem mem_specField_iff {a : Q} : a ∈ S.hK6 ↔ ∀ᶠ n in hyperfilterNat, germRep a n ∈ (S.d n).σ.range :=
  ⟨fun h => (Subfield.closure_le (t := germSubfield fun n => (S.d n).σ.fieldRange)).2 (fun _ h => h) h,
    fun h => Subfield.subset_closure h⟩
theorem mem_algClosure_of_eventually_range {a : Q} (h : ∀ᶠ n in hyperfilterNat, germRep a n ∈ (S.d n).σ.range) : a ∈ algebraicClosure S.hK6 Q :=
  (algebraicClosure S.hK6 Q).algebraMap_mem ⟨a, S.mem_specField_iff.2 h⟩
theorem limitHeightField_closed : IsRelAlgClosed2 S.boundedLimitSubfield := fun a h => boundedField_integrally_closed S.limit_weights_ge_one _ (h.ringHom_of_comp_eq
  ((algebraMap S.LimitAlgebraicClosure Q).restrict S.boundedLimitSubfield _ fun _ h => h) (algebraMap S.LimitAlgebraicClosure Q) (RingHom.injective _) rfl)
def Ext (b : ℕ) (E : ℕ → HeightElimination) : Prop :=
  ∀ᶠ n in hyperfilterNat, (∀ x, (S.d n).σ x ∈ (E n).F) ∧ finrank ℚ (E n).F ≤ b * finrank ℚ (S.d n).K
theorem fin (s : Finset S.LimitAlgebraicClosure) : ∃ b E, S.Ext b E ∧ ∀ᶠ n in hyperfilterNat, ∀ a ∈ s, germRep (a : Q) n ∈ (E n).F := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, fun n => ⟨(S.d n).σ.toRatAlgHom.fieldRange,
      (AlgEquiv.ofInjectiveField (S.d n).σ.toRatAlgHom).toLinearEquiv.finiteDimensional⟩, .of_forall fun n => ⟨fun x => ⟨x, rfl⟩,
        (AlgEquiv.ofInjectiveField (S.d n).σ.toRatAlgHom).toLinearEquiv.finrank_eq.ge.trans_eq (one_mul _).symm⟩, by simp⟩
  | insert a s _ ih =>
    obtain ⟨b, E, h1, h2⟩ := ih
    obtain ⟨χ, c0, e⟩ := mem_algebraicClosure_iff.1 a.2
    obtain ⟨P, p1, p2⟩ := degree_scaleCols_le.exists_polynomial_rep (χ.map (algebraMap S.hK6 Q))
    have fd : ∀ n, FiniteDimensional (E n).F (IntermediateField.adjoin (E n).F {germRep (a : Q) n}) := fun n =>
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
    refine ⟨b * χ.natDegree, fun n => ⟨(IntermediateField.adjoin (E n).F {germRep (a : Q) n}).restrictScalars ℚ,
      Module.Finite.trans (R := ℚ) (E n).F (IntermediateField.adjoin (E n).F {germRep (a : Q) n})⟩, ?_, h2.mono fun n h =>
        Finset.forall_mem_insert _ _ _ |>.2 ⟨IntermediateField.mem_adjoin_simple_self (E n).F _, fun c q =>
          (IntermediateField.adjoin (E n).F {germRep (a : Q) n}).algebraMap_mem ⟨_, h c q⟩⟩⟩
    have c1 := (Polynomial.map_ne_zero_iff (algebraMap S.hK6 Q).injective).2 c0
    filter_upwards [h1, p1, p2 a, eventually_rep_zero (K := Qbar), eventually_out_ne_zero (Polynomial.leadingCoeff_ne_zero.2 c1), (eventually_all_finset
      (χ.map (algebraMap S.hK6 Q)).support).2 fun i _ => S.mem_specField_iff.1 (χ.coeff i).2] with n h1 p1 p2 z hLPos17 hc
    refine ⟨fun x => (IntermediateField.adjoin (E n).F {germRep (a : Q) n}).algebraMap_mem ⟨_, h1.1 x⟩,
      (finrank_mul_finrank ℚ (E n).F (IntermediateField.adjoin (E n).F {germRep (a : Q) n})).symm.trans_le
        ((Nat.mul_le_mul h1.2 ?_).trans_eq (mul_right_comm _ _ _))⟩
    obtain ⟨R, r⟩ : P n ∈ Polynomial.lifts (algebraMap (E n).F Qbar) := (Polynomial.lifts_iff_coeff_lifts _).2 fun i =>
      (p1.2 i).elim (fun q => ⟨0, q.1.symm⟩) fun q => (hc i q.1).elim fun x y =>
        ⟨⟨_, h1.1 x⟩, y.trans (by rw [q.2, Polynomial.coeff_map]; rfl)⟩
    have r : R.map (algebraMap (E n).F Qbar) = P n := r
    have hRNeZero : R ≠ 0 := fun q => (p1.2 _).elim (fun u => Polynomial.leadingCoeff_ne_zero.2 c1 u.2) fun u =>
      hLPos17 (u.2.symm.trans (by rw [← r, q, Polynomial.map_zero, Polynomial.coeff_zero]))
    rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral _), ← Polynomial.natDegree_map (algebraMap S.hK6 Q),
      ← p1.1, ← r, Polynomial.natDegree_map]
    refine Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero _ _ hRNeZero ?_)
    rw [← Polynomial.eval_map_algebraMap, r]
    exact p2.1.symm.trans (by rw [Polynomial.eval_map_algebraMap, e]; exact z)
theorem intervalModel {b : ℕ} {E : ℕ → HeightElimination} (h : S.Ext b E) {a : Q} (ha : ∀ᶠ n in hyperfilterNat, germRep a n ∈ (E n).F) :
    a ∈ algebraicClosure S.hK6 Q := by
  have : ∀ᶠ n in hyperfilterNat, ∃ c : Fin (b + 1) → Qbar, c ≠ 0 ∧ (∀ i, c i ∈ (S.d n).σ.range) ∧ ∑ i, c i * germRep a n ^ (i : ℕ) = 0 := by
    filter_upwards [h, ha] with n h ha
    letI := ((S.d n).σ.codRestrict (E n).F h.1).toAlgebra
    have := Module.Finite.of_restrictScalars_finite ℚ (S.d n).K (E n).F
    have q := (finrank_mul_finrank ℚ (S.d n).K (E n).F).trans_le (h.2.trans_eq (mul_comm _ _))
    obtain ⟨c, c1, i, c0⟩ := Fintype.not_linearIndependent_iff.1 fun l : LinearIndependent (S.d n).K
      fun i : Fin (b + 1) => (⟨_, ha⟩ : (E n).F) ^ (i : ℕ) => by
        have := l.fintype_card_le_finrank.trans (Nat.le_of_mul_le_mul_left q finrank_pos)
        simp at this
    refine ⟨(S.d n).σ ∘ c, Function.ne_iff.2 ⟨i, (map_ne_zero _).2 c0⟩, fun i => ⟨_, rfl⟩, ?_⟩
    have := congrArg (E n).F.val c1
    rw [map_sum, map_zero] at this
    exact this
  obtain ⟨c, hc⟩ := this.choice
  obtain ⟨y, e⟩ := exists_germ_vector c
  have m : ∀ i, y i ∈ S.hK6 := fun i => S.mem_specField_iff.2 ((e.and hc).mono fun n q => (show germRep (y i) n = c n i from congrFun q.1 i).symm ▸ q.2.2.1 i)
  obtain ⟨i, hyPos⟩ : ∃ i, y i ≠ 0 := Function.ne_iff.1 fun z : y = 0 => ((e.and hc).and eventually_rep_zero).exists.elim fun n q =>
    q.1.2.1 (q.1.1.symm.trans (z ▸ _root_.funext fun _ => q.2))
  refine mem_algebraicClosure_iff.2 ⟨∑ i : Fin (b + 1), Polynomial.monomial i ⟨y i, m i⟩, fun z => hyPos ?_, ?_⟩
  · simpa [Polynomial.coeff_monomial, Fin.val_inj, Subtype.ext_iff] using congrArg (Polynomial.coeff · i) z
  · have : ∑ i, y i * a ^ (i : ℕ) = germRingHom4 Qbar (∑ i, germRep (y i) * germRep a ^ (i : ℕ)) := by
      simp only [map_sum, map_mul, map_pow, show ∀ a : Q, germRingHom4 Qbar (germRep a) = a from out_coe_eq]
    simp only [map_sum, Polynomial.aeval_monomial]
    exact this.trans (Germ.coe_eq.2 ((e.and hc).mono fun n q => by simpa [← q.1, germFamilyRep] using q.2.2.2))

variable {A B : MvPolynomial τ S.LimitAlgebraicClosure}
theorem specialize_isHomogeneous {e : ℕ} (h : A.IsHomogeneous e) (n : ℕ) : (S.specializePoly n A).IsHomogeneous e := slice_isHomogeneous2 (h.map _) n
theorem eq_iff_eventually_specialize : A = B ↔ ∀ᶠ n in hyperfilterNat, S.specializePoly n A = S.specializePoly n B :=
  (map_injective _ (algebraMap S.LimitAlgebraicClosure Q).injective).eq_iff.symm.trans eq_iff_eventually_slice
theorem specialize_ne_zero2 (h : A ≠ 0) : ∀ᶠ n in hyperfilterNat, S.specializePoly n A ≠ 0 :=
  eventually_slice_ne_zero ((map_ne_zero_iff _ (map_injective _ (algebraMap S.LimitAlgebraicClosure Q).injective)).2 h)
theorem specialize_add2 (A B : MvPolynomial τ S.LimitAlgebraicClosure) : ∀ᶠ n in hyperfilterNat, S.specializePoly n (A + B) = S.specializePoly n A + S.specializePoly n B := by
  simpa only [specializePoly, map_add] using eventually_component_add _ _
theorem eventually_specialize_mul (A B : MvPolynomial τ S.LimitAlgebraicClosure) : ∀ᶠ n in hyperfilterNat, S.specializePoly n (A * B) = S.specializePoly n A * S.specializePoly n B := by
  simpa only [specializePoly, map_mul] using slice_mul _ _
theorem specialize_C2 (c : S.LimitAlgebraicClosure) : ∀ᶠ n in hyperfilterNat, S.specializePoly n (C c : MvPolynomial τ _) = C (germRep (c : Q) n) := by
  simp only [specializePoly, map_C]
  exact slice_C _
theorem specialize_X (i : τ) : ∀ᶠ n in hyperfilterNat, S.specializePoly n (X i) = X i := by simpa only [specializePoly, map_X] using slice_X i
theorem specialize_pderiv2 (i : τ) (A : MvPolynomial τ S.LimitAlgebraicClosure) : ∀ᶠ n in hyperfilterNat, S.specializePoly n (pderiv i A) = pderiv i (S.specializePoly n A) := by
  simpa only [specializePoly, ← pderiv_map] using slice_pderiv i _
theorem specialize_bind [Finite τ] (F : τ → MvPolynomial τ' S.LimitAlgebraicClosure) (A : MvPolynomial τ S.LimitAlgebraicClosure) :
    ∀ᶠ n in hyperfilterNat, S.specializePoly n (bind₁ F A) = bind₁ (fun i => S.specializePoly n (F i)) (S.specializePoly n A) := by
  simpa only [specializePoly, map_bind₁] using slice_bind _ _
theorem specialize_aeval (y : τ → Q) (A : MvPolynomial τ S.LimitAlgebraicClosure) : ∀ᶠ n in hyperfilterNat, germRep (aeval y A) n = eval (germFamilyRep n y) (S.specializePoly n A) := by
  rw [aeval_def, ← eval_map]; exact slice_eval y _
theorem aeval_eq_zero_iff_eventually_specialize {y : τ → Q} : aeval y A = 0 ↔ ∀ᶠ n in hyperfilterNat, eval (germFamilyRep n y) (S.specializePoly n A) = 0 := by
  rw [aeval_def, ← eval_map]; exact eval_eq_zero_iff_eventually2
theorem coe_eval_eq_aeval2 (y : τ → S.LimitAlgebraicClosure) (A : MvPolynomial τ S.LimitAlgebraicClosure) : ((eval y A : S.LimitAlgebraicClosure) : Q) = aeval (fun i => (y i : Q)) A :=
  eval₂_comp (algebraMap S.LimitAlgebraicClosure Q) y A
theorem dropUnit [Finite τ] {Z : Finset (MvPolynomial τ S.LimitAlgebraicClosure)} (h : ∀ y, (∀ G ∈ Z, eval y G = 0) → eval y A = 0) :
    ∀ᶠ n in hyperfilterNat, ∀ y, (∀ G ∈ Z, eval y (S.specializePoly n G) = 0) → eval y (S.specializePoly n A) = 0 := eventually_forall_of_germ fun y => by
  by_cases e : ∀ G ∈ Z, aeval y G = 0
  · exact (S.aeval_eq_zero_iff_eventually_specialize.1 (transfer (Z := Z) h y e)).mono fun _ a _ => a
  · push Not at e
    obtain ⟨G, a, b⟩ := e
    exact (eventually_not_of_not (mt S.aeval_eq_zero_iff_eventually_specialize.2 b)).mono fun _ c q => (c (q G a)).elim
theorem exists_specialize_eq_of_bounded [Finite τ] (P : ℕ → MvPolynomial τ Qbar) {b c : ℕ} {E : ℕ → HeightElimination} (h : S.Ext c E)
    (hP : ∀ᶠ n in hyperfilterNat, (P n).totalDegree ≤ b ∧ ∀ α, (P n).coeff α ∈ (E n).F) : ∃ A, ∀ᶠ n in hyperfilterNat, S.specializePoly n A = P n := by
  obtain ⟨A, e⟩ := exists_slice_eq P (hP.mono fun _ a => a.1)
  obtain ⟨A, rfl⟩ := (mem_range_map_iff_coeffs_subset (f := algebraMap S.LimitAlgebraicClosure Q) (x := A)).2 fun a q => by
    obtain ⟨α, -, rfl⟩ := mem_coeffs_iff.1 q
    exact ⟨⟨_, S.intervalModel h (by filter_upwards [e, hP, eventually_slice_coeff (τ := τ) (K := Qbar)] with n x y z using
        (by have w : (composeLeft n A).coeff α ∈ (E n).F := x ▸ y.2 α; rw [z] at w; exact w))⟩, rfl⟩
  exact ⟨A, e⟩
theorem exists_specialize_eq_map [Finite τ] (P : ∀ n, MvPolynomial τ (S.d n).K) {b : ℕ} (hP : ∀ᶠ n in hyperfilterNat, (P n).totalDegree ≤ b) :
    ∃ A, ∀ᶠ n in hyperfilterNat, S.specializePoly n A = map (S.d n).σ (P n) := by
  obtain ⟨c, E, h, -⟩ := S.fin ∅
  exact S.exists_specialize_eq_of_bounded _ h ((h.and hP).mono fun n a => ⟨(Finset.sup_mono (support_map_subset _ _)).trans a.2,
    fun α => by rw [coeff_map]; exact a.1.1 _⟩)
theorem isHomogeneous_of_specialize {e : ℕ} (h : ∀ᶠ n in hyperfilterNat, (S.specializePoly n A).IsHomogeneous e) : A.IsHomogeneous e :=
  (isHomogeneous_of_slice h).of_map (algebraMap S.LimitAlgebraicClosure Q).injective
theorem exists_limit_selfMap {N e : ℕ} {e' : ℕ → ℕ} (e0 : 0 < e) (he : ∀ᶠ n in hyperfilterNat, e' n = e) (F : ∀ n, HomogeneousSelfMap (S.d n).K N (e' n)) :
    ∃ f : ArithmeticBackground.HomogeneousSelfMap S.LimitAlgebraicClosure N, f.d = e ∧ ∀ᶠ n in hyperfilterNat, ∀ i, S.specializePoly n (f.F i) = map (S.d n).σ ((F n).F i) := by
  choose G h using fun i => S.exists_specialize_eq_map (fun n => (F n).F i) (he.mono fun n a => ((F n).hom i).totalDegree_le.trans_eq a)
  refine ⟨⟨G, e, e0, fun i => S.isHomogeneous_of_specialize (((h i).and he).mono fun n a => by rw [a.1, ← a.2]; exact ((F n).hom i).map _),
    fun y z => by_contra fun hyPos => ?_⟩, rfl, eventually_all.2 h⟩
  obtain ⟨n, a, b, c⟩ := ((eventually_component_ne_zero (y := fun i => (y i : Q)) fun q => hyPos (_root_.funext fun i => Subtype.ext (congrFun q i))).and
    ((eventually_all.2 h).and (eventually_all.2 fun i => S.aeval_eq_zero_iff_eventually_specialize.1
      ((S.coe_eval_eq_aeval2 y (G i)).symm.trans (congrArg _ (z i)))))).exists
  exact ((F n).map (S.d n).σ).arithmeticAction_ne_zero a (_root_.funext fun i => (congrArg _ (b i)).symm.trans (c i))
theorem isLimitMap.pow {S : DescentSequence δ} {f : ArithmeticBackground.HomogeneousSelfMap S.LimitAlgebraicClosure 2} (h : S.isLimitMap f) (l : ℕ) : ∀ᶠ n in hyperfilterNat, ∀ y,
    (fun i => eval y (S.specializePoly n ((f.pow l).F i))) = ((S.d n).f.up (S.d n).σ)^[l] y := by
  induction l with
  | zero => exact (eventually_all.2 fun i : Fin 3 => S.specialize_X i).mono fun n a y =>
      _root_.funext fun i => (congrArg _ (a i)).trans (eval_X i)
  | succ l ih =>
    filter_upwards [ih, h.2, eventually_all.2 fun i => S.specialize_bind (f.pow l).F (f.F i)] with n a b c y
    rw [Function.iterate_succ_apply', ← a]
    exact _root_.funext fun i => (congrArg _ (c i)).trans ((eval_compose _ _ _).trans (by rw [b, eval_map]; rfl))
theorem isLimitMap.pull {S : DescentSequence δ} {f : ArithmeticBackground.HomogeneousSelfMap S.LimitAlgebraicClosure 2} (h : S.isLimitMap f) (l : ℕ) (A : ArithmeticCompatibleForms S.LimitAlgebraicClosure 2) : ∀ᶠ n in hyperfilterNat, ∀ y,
    eval y (S.specializePoly n ((f.pow l).pull A)) = eval (((S.d n).f.up (S.d n).σ)^[l] y) (S.specializePoly n A) := by
  filter_upwards [h.pow l, S.specialize_bind (f.pow l).F A] with n a b y
  rw [← a]
  exact (congrArg _ b).trans (eval_compose _ _ _)
end DescentSequence

end
end SupplementaryConditions.TraceForms
