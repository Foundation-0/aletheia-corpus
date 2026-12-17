/- Reading edition
Studies places of a rational function field, showing pole degree one forces a unique pole,
describes positive orders, computes orders of polynomial values as root multiplicities,
and deduces a pole degree statement.
-/

import P.Arithmetic.F.FiniteSumAndChartLemmas
import P.Arithmetic.F.FrameDerivationAtUniformizer

namespace ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound

open Module Polynomial IntermediateField
open scoped NNReal Classical

section IsGenericCurve

variable {k E : Type} [Field k] [Field E] [Algebra k E] [IsCurveFunctionField k E]

private theorem unique_pole_of_pole_degree_one {α : Type} (D : α →₀ ℤ)
    (h : (D.sum fun _ n => max 0 (-n)) = 1) :
    ∃ P, max 0 (-D P) = 1 ∧ ∀ Q, Q ≠ P → max 0 (-D Q) = 0 := by
  unfold Finsupp.sum at h
  have hnn : ∀ x, 0 ≤ max 0 (-D x) := fun x => le_max_left _ _
  obtain ⟨P, hP, hP0⟩ : ∃ P ∈ D.support, max 0 (-D P) ≠ 0 := by
    by_contra hc
    push Not at hc
    rw [Finset.sum_eq_zero hc] at h
    exact zero_ne_one h
  have hle : max 0 (-D P) ≤ 1 := h ▸ Finset.single_le_sum (fun x _ => hnn x) hP
  refine ⟨P, le_antisymm hle (by have := hnn P; omega), fun Q hQ => ?_⟩
  by_cases hQs : Q ∈ D.support
  · have hsub : ({Q, P} : Finset α) ⊆ D.support := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hnn x)
    rw [Finset.sum_pair hQ, h] at h2
    have := hnn Q
    have := hnn P
    omega
  · rw [Finsupp.notMem_support_iff.1 hQs]
    simp

private theorem unique_zero_place_of_generator (hC : FunctionFieldInputs) {t : E} (ht : ∀ c : k, t⁻¹ ≠ algebraMap k E c)
    (hgen : k⟮t⁻¹⟯ = ⊤) : ∃ P : Place5 k E, P.order3 t = 1 ∧ ∀ Q : Place5 k E, 0 < Q.order3 t → Q = P := by
  have htNe12 : t ≠ 0 := by
    intro h
    apply ht 0
    simp [h]
  obtain ⟨_, hFinrank⟩ := hC.poleDegree k E t⁻¹ ht
  rw [hgen, IntermediateField.finrank_top, Nat.cast_one] at hFinrank
  obtain ⟨P, hP, hQ⟩ := unique_pole_of_pole_degree_one _ hFinrank
  have hValInv : ∀ Q : Place5 k E, ValuedFunctionFields.principalDivisor k t⁻¹ Q = -Q.order3 t := fun Q => by
    rw [ArithmeticCore.ValuedFunctionFields.principal_divisor_apply2 hC.finiteSupport2 (inv_ne_zero htNe12), Q.valuation_order_inv hC.existence3 htNe12]
  refine ⟨P, ?_, fun Q hQMem => ?_⟩
  · rw [hValInv, neg_neg] at hP
    omega
  · by_contra hNonzero
    have := hQ Q hNonzero
    rw [hValInv, neg_neg] at this
    omega

private theorem order_pos_iff_mem_inv_not_mem (hC : FunctionFieldInputs) (P : Place5 k E) {y : E} (hy : y ≠ 0) :
    0 < P.order3 y ↔ y ∈ P.R ∧ y⁻¹ ∉ P.R := by
  rw [hC.hMemIff k E P, hC.hMemIff k E P, P.upperTail_iff_of_ne_zero hy, P.upperTail_iff_of_ne_zero (inv_ne_zero hy),
    P.valuation_order_inv hC.existence3 hy]
  omega

omit [IsCurveFunctionField k E] in
private theorem aeval_mem_valuation_ring (P : Place5 k E) {g : E} (hg : g ∈ P.R) (r : k[X]) :
    aeval g r ∈ P.R := by
  induction r using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  | monomial n a =>
    rw [aeval_monomial]
    exact mul_mem (P.algebraMapMem a) (pow_mem hg n)

private theorem order_aeval_eq_root_multiplicity (hC : FunctionFieldInputs) (P : Place5 k E) {g : E} {c : k}
    (hg : P.order3 (g - algebraMap k E c) = 1) {r : k[X]} (hr : aeval g r ≠ 0) :
    P.order3 (aeval g r) = r.rootMultiplicity c := by
  have hr0 : r ≠ 0 := by
    rintro rfl
    simp at hr
  obtain ⟨s, hs, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd r hr0 c
  have hGSubNeZero : g - algebraMap k E c ≠ 0 := by
    intro h
    rw [h, Place5.valuation_order_zero] at hg
    exact zero_ne_one hg
  have hEvalNeZero : s.eval c ≠ 0 := fun h => hnd (dvd_iff_isRoot.2 h)
  obtain ⟨u, hu⟩ := X_sub_C_dvd_sub_C_eval (p := s) (a := c)
  have hGMem : g ∈ P.R := by
    have h1 : g - algebraMap k E c ∈ P.R := (hC.hMemIff k E P _).2 (Or.inr (by rw [hg]; norm_num))
    simpa using add_mem h1 (P.algebraMapMem c)
  have hsplit : aeval g s = algebraMap k E (s.eval c) + (g - algebraMap k E c) * aeval g u := by
    have := congrArg (aeval g) hu
    simp only [map_sub, aeval_C, map_mul, aeval_X] at this
    rw [← this]
    ring
  have haevalEq : aeval g r = (g - algebraMap k E c) ^ r.rootMultiplicity c * aeval g s := by
    conv_lhs => rw [hs]
    simp only [map_mul, map_pow, map_sub, aeval_X, aeval_C]
  have hs0 : aeval g s ≠ 0 := by
    intro h
    apply hr
    rw [haevalEq, h, mul_zero]
  have haevalZero : P.order3 (aeval g s) = 0 := by
    have hy : P.OrderAtLeast3 1 ((g - algebraMap k E c) * aeval g u) := by
      have := P.bounded_mul67 hC.existence3 (Or.inr hg.ge : P.OrderAtLeast3 1 (g - algebraMap k E c))
        ((hC.hMemIff k E P _).1 (aeval_mem_valuation_ring P hGMem u))
      simpa using this
    have h0 : P.OrderAtLeast3 0 (aeval g s) := by
      rw [hsplit]
      exact hC.dualSpan k E P 0 _ _ (P.ordGe_zero_algebraMap hC.valZero _) (P.bounded_mono232 (by norm_num) hy)
    rw [P.upperTail_iff_of_ne_zero hs0] at h0
    by_contra hNonzero
    have h1 : P.OrderAtLeast3 1 (aeval g s) := (P.upperTail_iff_of_ne_zero hs0).2 (by omega)
    have h2 := P.bounded_sub8 hC.existence3 hC.dualSpan h1 hy
    rw [hsplit, add_sub_cancel_right] at h2
    exact hEvalNeZero (P.eq_zero_of_const_upperTail_one hC.valZero h2)
  rw [haevalEq, hC.existence3 k E P _ _ (pow_ne_zero _ hGSubNeZero) hs0, P.order_pow18 hC.existence3 hGSubNeZero, hg, haevalZero]
  ring

private theorem value_eq_iff_order_pos (hC : FunctionFieldInputs) {f : E} (c : k) (x : Place5 k E)
    (hfc : f - algebraMap k E c ≠ 0) :
    (x.OrderAtLeast3 0 f ∧ x.val f = c) ↔ 0 < x.order3 (f - algebraMap k E c) := by
  constructor
  · rintro ⟨h0, rfl⟩
    have := x.sub_val_upperTail hC.valMul h0
    rw [x.upperTail_iff_of_ne_zero hfc] at this
    omega
  · intro h
    have h1 : x.OrderAtLeast3 1 (f - algebraMap k E c) := Or.inr (by omega)
    refine ⟨?_, x.val_eq_measure hC.existence3 hC.dualSpan hC.valZero hC.valMul h1⟩
    have := hC.dualSpan k E x 0 _ _ (x.bounded_mono232 (by norm_num) h1) (x.ordGe_zero_algebraMap hC.valZero c)
    simpa using this

omit [IsCurveFunctionField k E] in
private theorem adjoin_gen_eq_top5 (f : E) : k⟮AdjoinSimple.gen k f⟯ = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have h := IntermediateField.adjoin_map k {AdjoinSimple.gen k f} (k⟮f⟯).val
  have hGenEq : (k⟮f⟯).val (AdjoinSimple.gen k f) = f := AdjoinSimple.coe_gen k f
  rw [Set.image_singleton, hGenEq] at h
  have hx : (x : E) ∈ IntermediateField.map (k⟮f⟯).val k⟮AdjoinSimple.gen k f⟯ := by
    rw [h]
    exact x.2
  obtain ⟨y, hy, hyx⟩ := (IntermediateField.mem_map _).1 hx
  rwa [show y = x from Subtype.ext hyx] at hy

end IsGenericCurve

theorem pole_degree_of_transcendental : NormDivisorStep := by
  intro hC k F _ _ _ _ f a p q hf ha hq hpq
  have hTrans : Transcendental k f := transcendental_of_ne_const2 hf
  have hbot : k⟮f⟯ ≠ ⊥ := by
    intro h
    rw [adjoin_simple_eq_bot_iff, IntermediateField.mem_bot] at h
    obtain ⟨c, hc⟩ := h
    exact hf c hc.symm
  obtain ⟨hKc, hfin⟩ := hC.auxB2 k F k⟮f⟯ hbot
  have := hKc
  have := hfin
  set g := AdjoinSimple.gen k f with hgDef2
  have hgf : algebraMap k⟮f⟯ F g = f := AdjoinSimple.algebraMap_gen k f
  have hAevalMap : ∀ r : k[X], algebraMap k⟮f⟯ F (aeval g r) = aeval f r := fun r => by
    rw [← aeval_algebraMap_apply, hgf]
  have haevalEq : ∀ r : k[X], r ≠ 0 → aeval g r ≠ 0 := fun r hr h =>
    hTrans ⟨r, hr, by rw [← hAevalMap, h, map_zero]⟩
  set N := Algebra.norm k⟮f⟯ a with hNDef5
  have hNormNeZero : N ≠ 0 := Algebra.norm_ne_zero_iff.2 ha
  have hK : N * aeval g q = aeval g p := by
    apply (algebraMap k⟮f⟯ F).injective
    rw [map_mul, hAevalMap, hAevalMap]
    exact hpq
  have hp : p ≠ 0 := by
    rintro rfl
    rw [map_zero] at hK
    exact mul_ne_zero hNormNeZero (haevalEq q hq) hK
  refine ⟨hp, fun c => ?_⟩
  set t : k⟮f⟯ := g - algebraMap k k⟮f⟯ c with htDef
  have htF : algebraMap k⟮f⟯ F t = f - algebraMap k F c := by
    rw [htDef, map_sub, hgf, ← IsScalarTower.algebraMap_apply]
  have htNe12 : t ≠ 0 := by
    intro h
    apply hf c
    have := congrArg (algebraMap k⟮f⟯ F) h
    rw [htF, map_zero] at this
    exact sub_eq_zero.1 this
  have hNotConst : ∀ e : k, t⁻¹ ≠ algebraMap k k⟮f⟯ e := by
    intro e he
    apply hf (e⁻¹ + c)
    have h1 : t = algebraMap k k⟮f⟯ e⁻¹ := by rw [map_inv₀, ← he, inv_inv]
    have := congrArg (algebraMap k⟮f⟯ F) h1
    rw [htF, ← IsScalarTower.algebraMap_apply] at this
    rw [map_add, ← this]
    ring
  have hgen : k⟮t⁻¹⟯ = ⊤ := by
    rw [eq_top_iff, ← adjoin_gen_eq_top5 f, adjoin_simple_le_iff]
    have hg' : AdjoinSimple.gen k f = (t⁻¹)⁻¹ + algebraMap k k⟮f⟯ c := by
      rw [inv_inv, htDef, sub_add_cancel]
    rw [hg']
    exact add_mem (inv_mem (mem_adjoin_simple_self k _)) (IntermediateField.algebraMap_mem _ c)
  obtain ⟨P, hP1, hPSpec⟩ := unique_zero_place_of_generator hC hNotConst hgen
  have hfc : f - algebraMap k F c ≠ 0 := by
    rw [← htF]
    exact (_root_.map_ne_zero _).2 htNe12
  have hPlaceIff : ∀ x : Place5 k F, (x.OrderAtLeast3 0 f ∧ x.val f = c) ↔ x.le_ack_five_factorial_add k⟮f⟯ = P := by
    intro x
    rw [value_eq_iff_order_pos hC c x hfc, order_pos_iff_mem_inv_not_mem hC x hfc, ← htF, ← map_inv₀]
    have hiff : 0 < (x.le_ack_five_factorial_add k⟮f⟯).order3 t ↔ x.le_ack_five_factorial_add k⟮f⟯ = P :=
      ⟨hPSpec _, fun h => by rw [h, hP1]; norm_num⟩
    rw [← hiff, order_pos_iff_mem_inv_not_mem hC _ htNe12]
    exact Iff.rfl
  obtain ⟨S, hS, hSumS⟩ := hC.regularMatrix k k⟮f⟯ F P a ha
  have hsum :=
    finsum_cond_eq_finset_sum_filter (fun x : Place5 k F => x.OrderAtLeast3 0 f ∧ x.val f = c) (fun x => x.order3 a) S
      (fun x hx _ => (hS x).1 ((hPlaceIff x).1 hx))
  have hSumFilter : ∑ x ∈ S with (x.OrderAtLeast3 0 f ∧ x.val f = c), x.order3 a = ∑ Q ∈ S, Q.order3 a :=
    Finset.sum_filter_of_ne fun x hx _ => (hPlaceIff x).2 ((hS x).2 hx)
  rw [hsum]
  refine (?_ : _ = ∑ Q ∈ S, Q.order3 a).trans ?_
  · convert hSumFilter using 2
    ext x
    simp only [Finset.mem_filter]
  rw [← hSumS, ← hNDef5]
  have hValOne : P.order3 (g - algebraMap k k⟮f⟯ c) = 1 := hP1
  have h1 := hC.existence3 k k⟮f⟯ P N (aeval g q) hNormNeZero (haevalEq q hq)
  rw [hK, order_aeval_eq_root_multiplicity hC P hValOne (haevalEq p hp), order_aeval_eq_root_multiplicity hC P hValOne (haevalEq q hq)] at h1
  omega

end ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound
