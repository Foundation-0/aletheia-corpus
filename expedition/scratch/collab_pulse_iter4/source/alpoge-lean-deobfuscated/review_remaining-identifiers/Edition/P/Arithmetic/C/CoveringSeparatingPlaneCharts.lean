/- Reading edition
Constructs two separating plane charts from bounded linear combinations of Riemann–Roch
generators so that every place has integral first coordinate and unit derivative in some
chart.
-/

module
public import P.Arithmetic.S.SeparatingChartGoodReductionAtPlaces
public import P.Arithmetic.D.DerivativeResultantGoodReduction
public import P.Arithmetic.U.UniformizersAtSmoothPlanePoints

@[expose] public section

noncomputable section

open coordinateData.V FunctionFields Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [hasGraphSizeBound k L]
variable {io : Type} [Fintype io] {A : Divisor3 k L} {n c : ℕ} {e : io → L}

omit [IsAlgClosed k] [hasGraphSizeBound k L] in
private theorem coeff_nat_degree_le_total_degree {G : k[X][Y]} {d : ℕ} (h : TotalDegreeLE d G) (j : ℕ) :
    (G.coeff j).natDegree ≤ d :=
  natDegree_le_iff_coeff_eq_zero.2 fun i hi => by
    by_contra hNonzero
    have := h i j hNonzero
    omega

private theorem aeval_integral_and_residue (P : Place2 k L) {x : L} (hx : P.1 x ≤ 1) (N : k[X]) :
    P.1 (aeval x N) ≤ 1 ∧ P.ev (aeval x N) = N.eval (P.ev x) := by
  induction N using Polynomial.induction_on with
  | C a =>
    rw [aeval_C, eval_C]
    exact ⟨valuation_constant_le_one P a, P.ev_eq_of_residue (by simp)⟩
  | add p q hp hq =>
    rw [map_add, eval_add]
    exact ⟨P.1.map_add_le hp.1 hq.1, by rw [P.ev_add hp.1 hq.1, hp.2, hq.2]⟩
  | monomial m a h =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X, eval_mul, eval_X]
    exact ⟨(map_mul P.1 _ _).trans_le (mul_le_one' h.1 hx), by rw [P.ev_mul h.1 hx, h.2]⟩

private theorem stage_not_le_sub_point (hA : A.degree = n) (hg : 2 * genus2 k L + 1 ≤ n)
    (P : Place2 k L) : ¬riemannRochSpace A ≤ riemannRochSpace (A - point2 P) := by
  intro h
  have h₁ := riemann_roch_eq_of_degree_ge (D := A) (by omega)
  have h₂ := riemann_roch_eq_of_degree_ge (D := A - point2 P) (by rw [map_sub, Finsupp.degree_single]; omega)
  have hle : A - point2 P ≤ A := sub_le_self _ (Finsupp.single_nonneg.2 zero_le_one)
  rw [divisorSpaceDimension, le_antisymm (divisor_space_mono hle) h, ← divisorSpaceDimension, map_sub, Finsupp.degree_single] at h₂
  omega

private theorem exists_linear_form_attaining_bounds (hA : A.degree = n) (hg : 2 * genus2 k L + 1 ≤ n)
    (hc : NonzeroNatCastsThrough k c) (he : Submodule.span k (Set.range e) = riemannRochSpace A) (T : Finset (Place2 k L))
    (hT : T.card ≤ c) : ∃ la : io → Fin (c + 1), ∀ P ∈ T, AttainsDivisorBound A (evalLinearForm e la) P := by
  obtain ⟨la, hla⟩ := exists_evalLinearForm_avoiding hc e T hT (fun P => riemannRochSpace (A - point2 P)) fun P _ => by
    rw [he]
    exact stage_not_le_sub_point hA hg P
  exact ⟨la, fun P hP => (nonvanishing_iff_not_mem_sub_point (he ▸ evalLinearForm_mem_span e la)).2 (hla P hP)⟩

omit [IsAlgClosed k] [hasGraphSizeBound k L] in
private theorem eval_linear_triple_mk (weights20 la₁ la₂ : io → Fin (c + 1)) :
    evalLinearTriple e ![weights20, la₁, la₂] = ![evalLinearForm e weights20, evalLinearForm e la₁, evalLinearForm e la₂] := by
  funext i
  fin_cases i <;> rfl

theorem exists_separating_chart_on_finset {n₀ : ℕ} (hA : A.degree = n) (hg : 2 * genus2 k L + 1 ≤ n)
    (hc : NonzeroNatCastsThrough k c) (hn₀ : 1 ≤ n₀) (hSizeLe27 : n₀ * n + n ≤ c)
    (he : Submodule.span k (Set.range e) = riemannRochSpace A) (T : Finset (Place2 k L)) (hcard : T.card ≤ n₀) :
    ∃ (la : Fin 3 → io → Fin (c + 1)) (G : k[X][Y]), IsSeparatingPlaneChart A (evalLinearTriple e la) G ∧
      ∀ P ∈ T, IsRegularChartAt (chartX (evalLinearTriple e la)) (chartY (evalLinearTriple e la)) G P := by
  classical
  obtain ⟨T', hT', hCardLe, hsub⟩ :
      ∃ T' : Finset (Place2 k L), T'.Nonempty ∧ T'.card ≤ n₀ ∧ T ⊆ T' := by
    rcases T.eq_empty_or_nonempty with rfl | hT
    · obtain ⟨P⟩ := (infinitePlaces (k := k) (F := L)).nonempty
      exact ⟨{P}, Finset.singleton_nonempty P, by simpa using hn₀, Finset.empty_subset _⟩
    · exact ⟨T, hT, hcard, subset_rfl⟩
  have hn0Le : n₀ ≤ c := by nlinarith
  obtain ⟨weights20, hIndexMapSpec⟩ := exists_linear_form_attaining_bounds hA hg hc he T' (hCardLe.trans hn0Le)
  obtain ⟨la₁, la₂, G, hG, hCard27⟩ := exists_separating_chart_good_at_places hA hg hc hSizeLe27 he T' hT' hCardLe
    (he ▸ evalLinearForm_mem_span e weights20) hIndexMapSpec
  refine ⟨![weights20, la₁, la₂], G, by rw [eval_linear_triple_mk]; exact hG, fun P hP => ?_⟩
  rw [eval_linear_triple_mk]
  exact hCard27 P (hsub hP)

theorem exists_chart_simple_zero_divisor (hA : A.degree = n) (hg : 2 * genus2 k L + 1 ≤ n)
    (hc : NonzeroNatCastsThrough k c) (hSizeLe27 : 8 * n ^ 4 ≤ c) (he : Submodule.span k (Set.range e) = riemannRochSpace A) :
    ∃ (la : Fin 3 → io → Fin (c + 1)) (G : k[X][Y]), IsSeparatingPlaneChart A (evalLinearTriple e la) G ∧
      ∀ P, P.ord2 (evalLinearTriple e la 0) + A P ≤ 1 := by
  classical
  have hn : 1 ≤ n := by omega
  have hCubeLeQuart : n ^ 3 ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
  have hSqLeFourth3 : n ^ 2 ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
  have hnLeFourth : n ≤ n ^ 4 := by simpa using Nat.pow_le_pow_right hn (by norm_num : 1 ≤ 4)
  obtain ⟨la, G, hG, -⟩ := exists_separating_chart_on_finset (c := 2 * n) (n₀ := 1) (T := ∅) hA hg
    (hc.mono (by omega)) le_rfl (by omega) he (by simp)
  have hDegEq28 : G.natDegree = n := by have := hG.natDegree_eq3; omega
  have hResultantNeZero := hG.isPlaneModel.derivative_resultant_ne_zero2 hG.is_separating_parameter2
  have hDegLe96 : (derivativeResultant2 G.natDegree G).natDegree ≤ 2 * n ^ 2 := by
    rw [← hDegEq28]
    exact derivative_resultant_nat_degree_le (coeff_nat_degree_le_total_degree hG.isDeg)
  obtain ⟨a, ha⟩ : ∃ a : Fin (2 * n ^ 2 + 1), (derivativeResultant2 G.natDegree G).eval (-((a : ℕ) : k)) ≠ 0 := by
    by_contra! H
    have hinj := (hc.mono (by omega : 2 * n ^ 2 ≤ c)).nat_cast_injective_on_fin
    have hsub : (Finset.univ.image fun a : Fin (2 * n ^ 2 + 1) => -((a : ℕ) : k)) ⊆
        (derivativeResultant2 G.natDegree G).roots.toFinset := fun r hr => by
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hr
      exact Multiset.mem_toFinset.2 ((mem_roots hResultantNeZero).2 (H a))
    have h₁ := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ fun a b h => hinj (neg_injective h), Finset.card_univ,
      Fintype.card_fin] at h₁
    have h₂ := (Multiset.toFinset_card_le _).trans (card_roots' (derivativeResultant2 G.natDegree G))
    omega
  set s := evalLinearTriple e la with hs
  set b : k := ((a : ℕ) : k) with hb
  obtain ⟨hs0, -⟩ := hG.ne_zero_of_ne_zero
  have hLaBound : ∀ i, (la 1 i : ℕ) + a * la 0 i < c + 1 := fun i => by
    have h₁ := (la 1 i).isLt
    have h₀ := (la 0 i).isLt
    have hlt := a.isLt
    calc (la 1 i : ℕ) + a * la 0 i ≤ 2 * n + 2 * n ^ 2 * (2 * n) := by gcongr <;> omega
      _ < c + 1 := by nlinarith
  let weights20 : io → Fin (c + 1) := fun i => ⟨la 1 i + a * la 0 i, hLaBound i⟩
  have hs₀ : evalLinearForm e weights20 = (chartX s + algebraMap k L b) * s 0 := by
    rw [add_mul, chartX, div_mul_cancel₀ _ hs0]
    simp only [evalLinearForm, weights20, hs, evalLinearTriple, hb, map_natCast, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    ring
  have hxb : chartX s + algebraMap k L b ≠ 0 := fun h =>
    transcendental_iff_not_constant.1 hG.transcendental ⟨-b, by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left h).symm⟩
  have hNonzero : evalLinearForm e weights20 ≠ 0 := by rw [hs₀]; exact mul_ne_zero hxb hs0
  have hbound : ∀ P : Place2 k L, P.ord2 (evalLinearForm e weights20) + A P ≤ 1 := by
    intro P
    by_cases h0 : AttainsDivisorBound A (s 0) P
    · have hx : P.1 (chartX s) ≤ 1 := (hG.valuation_le_one_iff_nonvanishing P).2 h0
      have hxa : P.ord2 (chartX s + algebraMap k L b) ≤ 1 := by
        by_cases hlt : P.1 (chartX s + algebraMap k L b) < 1
        · have homogeneousEvaluation : P.ev (chartX s) = -b := P.ev_eq_of_residue (by rwa [map_neg, sub_neg_eq_add])
          have hResultant := aeval_integral_and_residue P hx (derivativeResultant2 G.natDegree G)
          have hResOne : P.1 (aeval (chartX s) (derivativeResultant2 G.natDegree G)) = 1 := by
            refine le_antisymm hResultant.1 (not_lt.1 fun hlt' => ha ?_)
            rw [← homogeneousEvaluation, ← hResultant.2]
            exact (P.ev_eq_zero_iff_lt_one hResultant.1).2 hlt'
          have h1 := (hG.isPlaneModel.good_reduction_of_resultant_unit hx hResOne).ord_sub_ev_eq_one hG.isPlaneModel.monic
            hG.isPlaneModel.aeval_eq_zero hG.isPlaneModel.heightBound22
          rw [homogeneousEvaluation, map_neg, sub_neg_eq_add] at h1
          exact h1.le
        · have h₁ : 0 ≤ P.ord2 (chartX s + algebraMap k L b) :=
            (P.order_nonneg_iff_valuation_le_one2 _).2 (P.1.map_add_le hx (valuation_constant_le_one P b))
          have h₂ : ¬0 < P.ord2 (chartX s + algebraMap k L b) := fun h => hlt ((P.order_pos_iff_valuation_lt_one hxb).1 h)
          omega
      rw [hs₀, P.order_mul3 hxb hs0, (nonvanishing_iff_order_eq hs0).1 h0]
      omega
    · have h1 : AttainsDivisorBound A (s 1) P := (hG.free P).resolve_left h0
      have hlt : P.1 (algebraMap k L b * s 0) < P.1 (s 1) := by
        rw [map_mul, h1]
        exact (mul_le_of_le_one_left' (valuation_constant_le_one P b)).trans_lt
          (lt_of_le_of_ne (mem_riemann_roch_iff_valuation_le.1 (hG.mem 0) P) h0)
      have hex : AttainsDivisorBound A (evalLinearForm e weights20) P := by
        rw [hs₀, add_mul, chartX, div_mul_cancel₀ _ hs0, AttainsDivisorBound,
          P.1.map_add_eq_of_lt_left hlt]
        exact h1
      rw [(nonvanishing_iff_order_eq hNonzero).1 hex]
      omega
  obtain ⟨Z, -, hDataZ⟩ := exists_zero_set_card_le_degree (he ▸ evalLinearForm_mem_span e weights20) hNonzero
  obtain ⟨P₀, hP₀⟩ := Infinite.exists_notMem_finset Z
  obtain ⟨la₁, la₂, G', hG', -⟩ := exists_separating_chart_good_at_places (n₀ := 1) hA hg hc (by omega) he {P₀}
    (Finset.singleton_nonempty _) (by simp) (he ▸ evalLinearForm_mem_span e weights20) fun P hP => by
      rw [Finset.mem_singleton.1 hP]
      by_contra h
      exact hP₀ ((hDataZ P₀).2 h)
  exact ⟨![weights20, la₁, la₂], G', by rw [eval_linear_triple_mk]; exact hG', hbound⟩

theorem IsSeparatingPlaneChart.exists_chart_covering_resultant_locus {s : Fin 3 → L} {G : k[X][Y]} (h : IsSeparatingPlaneChart A s G)
    (hA : A.degree = n) (hg : 2 * genus2 k L + 1 ≤ n) (hc : NonzeroNatCastsThrough k c) (hSizeLe27 : 8 * n ^ 4 ≤ c)
    (he : Submodule.span k (Set.range e) = riemannRochSpace A) :
    ∃ (la : Fin 3 → io → Fin (c + 1)) (G' : k[X][Y]), IsSeparatingPlaneChart A (evalLinearTriple e la) G' ∧
      ∀ P : Place2 k L, (P.1 (chartX s) ≤ 1 ∧ P.1 (aeval (chartX s) (derivativeResultant2 n G)) = 1) ∨
        IsRegularChartAt (chartX (evalLinearTriple e la)) (chartY (evalLinearTriple e la)) G' P := by
  classical
  have hn : 1 ≤ n := by omega
  have hSqLeFourth3 : n ^ 2 ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
  have hnLeFourth : n ≤ n ^ 4 := by simpa using Nat.pow_le_pow_right hn (by norm_num : 1 ≤ 4)
  have hDegEq28 : G.natDegree = n := by have := h.natDegree_eq3; omega
  have hResultantNeZero : derivativeResultant2 n G ≠ 0 := hDegEq28 ▸ h.isPlaneModel.derivative_resultant_ne_zero2 h.is_separating_parameter2
  have hDegLe96 : (derivativeResultant2 n G).natDegree ≤ 2 * n ^ 2 :=
    derivative_resultant_nat_degree_le (hDegEq28 ▸ coeff_nat_degree_le_total_degree h.isDeg)
  obtain ⟨hs0, -⟩ := h.ne_zero_of_ne_zero
  obtain ⟨Z₀, hZ0Card, hZeroSpec5⟩ := exists_zero_set_card_le_degree (h.mem 0) hs0
  have hExistsZ : ∀ r : k, ∃ Z : Finset (Place2 k L), Z.card ≤ n ∧
      ∀ P, P.1 (chartX s) ≤ 1 → P.1 (chartX s - algebraMap k L r) < 1 → P ∈ Z := by
    intro r
    have hfac : s 1 - algebraMap k L r * s 0 = (chartX s - algebraMap k L r) * s 0 := by
      rw [sub_mul, chartX, div_mul_cancel₀ _ hs0]
    have hmem : s 1 - algebraMap k L r * s 0 ∈ riemannRochSpace A := by
      rw [← Algebra.smul_def]
      exact sub_mem (h.mem 1) (Submodule.smul_mem _ r (h.mem 0))
    have hxr : chartX s - algebraMap k L r ≠ 0 := fun h' =>
      transcendental_iff_not_constant.1 h.transcendental ⟨r, (sub_eq_zero.1 h').symm⟩
    obtain ⟨Z, hDataZ, hZ'⟩ := exists_zero_set_card_le_degree hmem (by rw [hfac]; exact mul_ne_zero hxr hs0)
    refine ⟨Z, by omega, fun P hx hlt => (hZ' P).2 fun hex => hlt.ne ?_⟩
    rw [AttainsDivisorBound, hfac, map_mul, (h.valuation_le_one_iff_nonvanishing P).1 hx] at hex
    exact mul_right_cancel₀ WithZero.exp_ne_zero (hex.trans (one_mul _).symm)
  choose roots2 hExistsZ using hExistsZ
  let T := Z₀ ∪ (derivativeResultant2 n G).roots.toFinset.biUnion roots2
  have hT : T.card ≤ 2 * n ^ 3 + n :=
    calc T.card ≤ Z₀.card + ((derivativeResultant2 n G).roots.toFinset.biUnion roots2).card :=
          Finset.card_union_le _ _
      _ ≤ n + (derivativeResultant2 n G).roots.toFinset.card * n :=
          add_le_add (by omega) (Finset.card_biUnion_le_card_mul _ _ _ fun r _ => (hExistsZ r).1)
      _ ≤ n + 2 * n ^ 2 * n := by
          gcongr
          exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans hDegLe96)
      _ = 2 * n ^ 3 + n := by ring
  obtain ⟨la, G', hG', hCard27⟩ := exists_separating_chart_on_finset (n₀ := 2 * n ^ 3 + n) hA hg hc (by omega)
    (by nlinarith) he T hT
  refine ⟨la, G', hG', fun P => ?_⟩
  by_cases hP : P ∈ T
  · exact Or.inr (hCard27 P hP)
  · have h0 : AttainsDivisorBound A (s 0) P := by
      by_contra h0
      exact hP (Finset.mem_union_left _ ((hZeroSpec5 P).2 h0))
    have hx := (h.valuation_le_one_iff_nonvanishing P).2 h0
    have homogeneousEvaluation := aeval_integral_and_residue P hx (derivativeResultant2 n G)
    refine Or.inl ⟨hx, le_antisymm homogeneousEvaluation.1 (not_lt.1 fun hlt => hP ?_)⟩
    have hr : (derivativeResultant2 n G).eval (P.ev (chartX s)) = 0 := homogeneousEvaluation.2 ▸ (P.ev_eq_zero_iff_lt_one homogeneousEvaluation.1).2 hlt
    exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨_,
      Multiset.mem_toFinset.2 ((mem_roots hResultantNeZero).2 hr), (hExistsZ _).2 P hx (P.valuation_sub_ev_lt_one hx)⟩)

theorem exists_covering_separating_charts (hA : A.degree = n) (hg : 2 * genus2 k L + 1 ≤ n) (hc : NonzeroNatCastsThrough k c)
    (hSizeLe27 : 8 * n ^ 4 ≤ c) (he : Submodule.span k (Set.range e) = riemannRochSpace A) :
    ∃ (la la' : Fin 3 → io → Fin (c + 1)) (G G' : k[X][Y]), IsSeparatingPlaneChart A (evalLinearTriple e la) G ∧
      IsSeparatingPlaneChart A (evalLinearTriple e la') G' ∧ (∀ P, P.ord2 (evalLinearTriple e la 0) + A P ≤ 1) ∧
      (∀ P : Place2 k L, (P.1 (chartX (evalLinearTriple e la)) ≤ 1 ∧
          P.1 (aeval (chartX (evalLinearTriple e la)) (derivativeResultant2 n G)) = 1) ∨
        IsRegularChartAt (chartX (evalLinearTriple e la')) (chartY (evalLinearTriple e la')) G' P) ∧
      ∀ P, IsRegularChartAt (chartX (evalLinearTriple e la)) (chartY (evalLinearTriple e la)) G P ∨
        IsRegularChartAt (chartX (evalLinearTriple e la')) (chartY (evalLinearTriple e la')) G' P := by
  obtain ⟨la, G, hG, hGSpec⟩ := exists_chart_simple_zero_divisor hA hg hc hSizeLe27 he
  obtain ⟨la', G', hG', hGPrimeSpec⟩ := hG.exists_chart_covering_resultant_locus hA hg hc hSizeLe27 he
  have hDegEq28 : G.natDegree = n := by have := hG.natDegree_eq3; omega
  refine ⟨la, la', G, G', hG, hG', hGSpec, hGPrimeSpec, fun P => (hGPrimeSpec P).imp_left fun hP => ?_⟩
  exact hG.isPlaneModel.good_reduction_of_resultant_unit hP.1 (by rw [hDegEq28]; exact hP.2)

end ArithmeticCore.FrobeniusProjectiveFiltration
