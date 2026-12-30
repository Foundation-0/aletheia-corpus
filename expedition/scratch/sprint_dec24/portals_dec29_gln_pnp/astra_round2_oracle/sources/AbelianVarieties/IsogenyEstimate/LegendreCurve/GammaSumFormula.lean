import Mathlib
import AbelianVarieties.IsogenyEstimate.Defs
import AbelianVarieties.IsogenyEstimate.Velu.Statements
import AbelianVarieties.IsogenyEstimate.Velu.RationalFunctionValues
import AbelianVarieties.IsogenyEstimate.LegendreCurve.Statements
import AbelianVarieties.IsogenyEstimate.LegendreCurve.AdditionFormulas
import AbelianVarieties.IsogenyEstimate.LegendreCurve.GammaFieldValuation

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace IsogenyEstimate.C.PairConditionAndIsogenyProducts

open Polynomial WeierstrassCurve.Affine IsogenyEstimate.V.VeluTranslates

noncomputable section

variable {Om : Type} [Field Om] [CharZero Om] [DecidableEq Om]

def d1 (l : Om) (C : AddSubgroup (Leg l).toAffine.Point) [Finite C] (T : (Leg l).toAffine.Point) :
    Om[X] :=
  ∏ T' ∈ (cstar_finite l C).toFinset.erase T, (X - Polynomial.C (xc T'))

def d2 (l : Om) (C : AddSubgroup (Leg l).toAffine.Point) [Finite C] (T : (Leg l).toAffine.Point) :
    Om[X] :=
  ∏ T' ∈ ((cstar_finite l C).toFinset.erase T).erase (-T), (X - Polynomial.C (xc T'))

def vv (l : Om) (C : AddSubgroup (Leg l).toAffine.Point) [Finite C] (a : Om) : Om :=
  a + ∑ T ∈ (cstar_finite l C).toFinset,
    ((derivative (f l)).eval (xc T) / (a - xc T) + 2 * (f l).eval (xc T) / (a - xc T) ^ 2)

def ww (l : Om) (C : AddSubgroup (Leg l).toAffine.Point) [Finite C] (a : Om) : Om :=
  1 + ∑ T ∈ (cstar_finite l C).toFinset,
    (-((derivative (f l)).eval (xc T) / (a - xc T) ^ 2) - 4 * (f l).eval (xc T) / (a - xc T) ^ 3)

def pn (l : Om) (C : AddSubgroup (Leg l).toAffine.Point) [Finite C] : Om[X] :=
  (X - Polynomial.C (vv l C 0)) * KernelXPolynomial l C +
    ∑ T ∈ (cstar_finite l C).toFinset,
      (Polynomial.C ((derivative (f l)).eval (xc T)) * d1 l C T +
        Polynomial.C (2 * (f l).eval (xc T)) * d2 l C T)

theorem f_of_neg (l : Om) (T : (Leg l).toAffine.Point) (h : -T = T) : (f l).eval (xc T) = 0 := by
  rcases T with _ | ⟨x, y, hxy⟩
  · simp [xc, eval_f]
  · rw [Point.neg_some, Point.some.injEq, LegendreAdditionFormulas.negY_leg] at h
    have hy : y = 0 := by linear_combination -h.2 / 2
    have he := LegendreAdditionFormulas.eqn l hxy
    rw [hy] at he
    simp only [xc, eval_f, a2] at he ⊢
    linear_combination -he

theorem d1_mul (l : Om) (C : AddSubgroup (Leg l).toAffine.Point) [Finite C]
    (T : (Leg l).toAffine.Point) (hT : T ∈ (cstar_finite l C).toFinset) :
    (X - Polynomial.C (xc T)) * d1 l C T = KernelXPolynomial l C := by
  rw [d1, Finset.mul_prod_erase _ (fun T' => X - Polynomial.C (xc T')) hT, PairConditionAndIsogenyProducts.dn_eq]

theorem d2_mul (l : Om) (C : AddSubgroup (Leg l).toAffine.Point) [Finite C]
    (T : (Leg l).toAffine.Point) (hT : T ∈ (cstar_finite l C).toFinset) (hn : -T ≠ T) :
    (X - Polynomial.C (xc T)) ^ 2 * d2 l C T = KernelXPolynomial l C := by
  have hm : -T ∈ (cstar_finite l C).toFinset.erase T := by
    rw [Finset.mem_erase]
    refine ⟨hn, ?_⟩
    rw [mem_cstar_fin] at hT ⊢
    exact ⟨C.neg_mem hT.1, neg_ne_zero.mpr hT.2⟩
  have e := Finset.mul_prod_erase _ (fun T' => (X - Polynomial.C (xc T'))) hm
  rw [← d1_mul l C T hT, d1, ← e, d2, abscissa_neg]
  ring

theorem alg_term (D D' u p1 q1 p2 q2 d e : Om) (hu : u ≠ 0) (h1 : u * p1 = D) (h2 : p1 + u * q1 = D')
    (h34 : (u ^ 2 * p2 = D ∧ 2 * u * p2 + u ^ 2 * q2 = D') ∨ e = 0) :
    d * p1 + 2 * e * p2 = D * (d / u + 2 * e / u ^ 2) ∧
      d * q1 + 2 * e * q2 = D' * (d / u + 2 * e / u ^ 2) + D * (-(d / u ^ 2) - 4 * e / u ^ 3) := by
  subst h1 h2
  have hq1 : q1 * u = u * q1 := by ring
  rcases h34 with ⟨h3, h4⟩ | rfl
  · have hp2 : p2 * u = p1 := by
      apply mul_left_cancel₀ hu
      linear_combination h3
    have hq2 : q2 * u ^ 2 = u * q1 - p1 := by linear_combination h4 - 2 * hp2
    have ep2 : p2 = p1 / u := by rw [eq_div_iff hu]; exact hp2
    have eq2 : q2 = (u * q1 - p1) / u ^ 2 := by rw [eq_div_iff (pow_ne_zero 2 hu)]; exact hq2
    rw [ep2, eq2]
    constructor <;> (field_simp; try ring)
  · constructor <;> (field_simp; try ring)

theorem dn_monic (l : Om) (C : AddSubgroup (Leg l).toAffine.Point) [Finite C] :
    (KernelXPolynomial l C).Monic ∧ (KernelXPolynomial l C).natDegree = (cstar_finite l C).toFinset.card := by
  rw [PairConditionAndIsogenyProducts.dn_eq]
  refine ⟨monic_prod_of_monic _ _ fun T _ => monic_X_sub_C _, ?_⟩
  rw [natDegree_prod_of_monic _ _ fun T _ => monic_X_sub_C _]
  simp

theorem natDegree_d1_d2_le_card (l : Om) (C : AddSubgroup (Leg l).toAffine.Point) [Finite C]
    (T : (Leg l).toAffine.Point) :
    (d1 l C T).natDegree ≤ (cstar_finite l C).toFinset.card ∧
      (d2 l C T).natDegree ≤ (cstar_finite l C).toFinset.card := by
  constructor
  · rw [d1, natDegree_prod_of_monic _ _ fun T _ => monic_X_sub_C _]
    simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
    exact Finset.card_erase_le
  · rw [d2, natDegree_prod_of_monic _ _ fun T _ => monic_X_sub_C _]
    simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
    exact (Finset.card_erase_le).trans Finset.card_erase_le

theorem pn_monic_and_natDegree_eq (l : Om) (C : AddSubgroup (Leg l).toAffine.Point) [Finite C] :
    (pn l C).Monic ∧ (pn l C).natDegree = (cstar_finite l C).toFinset.card + 1 := by
  obtain ⟨hm, hd⟩ := dn_monic l C
  have hlead : ((X - Polynomial.C (vv l C 0)) * KernelXPolynomial l C).Monic := (monic_X_sub_C _).mul hm
  have hld : ((X - Polynomial.C (vv l C 0)) * KernelXPolynomial l C).natDegree =
      (cstar_finite l C).toFinset.card + 1 := by
    rw [(monic_X_sub_C _).natDegree_mul hm, natDegree_X_sub_C, hd, add_comm]
  have hs : (∑ T ∈ (cstar_finite l C).toFinset,
      (Polynomial.C ((derivative (f l)).eval (xc T)) * d1 l C T +
        Polynomial.C (2 * (f l).eval (xc T)) * d2 l C T)).natDegree ≤
        (cstar_finite l C).toFinset.card := by
    apply natDegree_sum_le_of_forall_le
    intro T _
    obtain ⟨h1, h2⟩ := natDegree_d1_d2_le_card l C T
    exact natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans h1)
      ((natDegree_C_mul_le _ _).trans h2)
  have hlt : (∑ T ∈ (cstar_finite l C).toFinset,
      (Polynomial.C ((derivative (f l)).eval (xc T)) * d1 l C T +
        Polynomial.C (2 * (f l).eval (xc T)) * d2 l C T)).degree <
        ((X - Polynomial.C (vv l C 0)) * KernelXPolynomial l C).degree := by
    apply degree_lt_degree
    rw [hld]; omega
  refine ⟨hlead.add_of_left hlt, ?_⟩
  rw [pn, natDegree_add_eq_left_of_degree_lt hlt, hld]

theorem dn_eval (l : Om) (C : AddSubgroup (Leg l).toAffine.Point) [Finite C] (a : Om) :
    (KernelXPolynomial l C).eval a = ∏ T ∈ (cstar_finite l C).toFinset, (a - xc T) := by
  rw [PairConditionAndIsogenyProducts.dn_eq, eval_prod]
  simp

theorem term_eval (l : Om) (C : AddSubgroup (Leg l).toAffine.Point) [Finite C] (a : Om)
    (T : (Leg l).toAffine.Point) (hT : T ∈ (cstar_finite l C).toFinset) (hu : a - xc T ≠ 0) :
    (Polynomial.C ((derivative (f l)).eval (xc T)) * d1 l C T +
        Polynomial.C (2 * (f l).eval (xc T)) * d2 l C T).eval a =
      (KernelXPolynomial l C).eval a * ((derivative (f l)).eval (xc T) / (a - xc T) +
        2 * (f l).eval (xc T) / (a - xc T) ^ 2) ∧
    (derivative (Polynomial.C ((derivative (f l)).eval (xc T)) * d1 l C T +
        Polynomial.C (2 * (f l).eval (xc T)) * d2 l C T)).eval a =
      (derivative (KernelXPolynomial l C)).eval a * ((derivative (f l)).eval (xc T) / (a - xc T) +
        2 * (f l).eval (xc T) / (a - xc T) ^ 2) +
      (KernelXPolynomial l C).eval a * (-((derivative (f l)).eval (xc T) / (a - xc T) ^ 2) -
        4 * (f l).eval (xc T) / (a - xc T) ^ 3) := by
  have e1 := d1_mul l C T hT
  have h1 := congrArg (eval a) e1
  have h2 := congrArg (fun p => (derivative p).eval a) e1
  simp only [eval_mul, eval_sub, eval_X, eval_C, derivative_mul, derivative_sub, derivative_X,
    derivative_C, eval_add, sub_zero, one_mul] at h1 h2
  have h34 : ((a - xc T) ^ 2 * (d2 l C T).eval a = (KernelXPolynomial l C).eval a ∧
      2 * (a - xc T) * (d2 l C T).eval a + (a - xc T) ^ 2 * (derivative (d2 l C T)).eval a =
        (derivative (KernelXPolynomial l C)).eval a) ∨ (f l).eval (xc T) = 0 := by
    by_cases hn : -T = T
    · exact Or.inr (f_of_neg l T hn)
    · left
      have e2 := d2_mul l C T hT hn
      have h3 := congrArg (eval a) e2
      have h4 := congrArg (fun p => (derivative p).eval a) e2
      simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C] at h3
      simp only [derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C,
        eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_zero, mul_one,
        Nat.cast_ofNat] at h4
      refine ⟨h3, ?_⟩
      linear_combination h4
  obtain ⟨r1, r2⟩ := alg_term _ _ _ _ _ _ _ ((derivative (f l)).eval (xc T)) ((f l).eval (xc T)) hu
    h1 h2 h34
  refine ⟨?_, ?_⟩
  · simp only [eval_add, eval_mul, eval_C]
    linear_combination r1
  · simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add, eval_add, eval_mul,
      eval_C]
    linear_combination r2

theorem gamma_sum_numerator_eval (l : Om) (C : AddSubgroup (Leg l).toAffine.Point) [Finite C] (a : Om)
    (ha : ∀ T ∈ (cstar_finite l C).toFinset, a - xc T ≠ 0) :
    (pn l C).eval a = (KernelXPolynomial l C).eval a * (vv l C a - vv l C 0) ∧
      (derivative (pn l C)).eval a =
        (derivative (KernelXPolynomial l C)).eval a * (vv l C a - vv l C 0) + (KernelXPolynomial l C).eval a * ww l C a := by
  have key := fun T hT => term_eval l C a T hT (ha T hT)
  constructor
  · rw [pn, eval_add, eval_finsetSum, Finset.sum_congr rfl (fun T hT => (key T hT).1),
      ← Finset.mul_sum]
    simp only [eval_mul, eval_sub, eval_X, eval_C, vv]
    ring
  · rw [pn, derivative_add, derivative_sum, eval_add, eval_finsetSum,
      Finset.sum_congr rfl (fun T hT => (key T hT).2), Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]
    simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, eval_add, eval_mul,
      eval_sub, eval_X, eval_C, vv, ww, sub_zero, one_mul]
    ring

theorem neg_e0 (l : Om) (hl : l ≠ 0) : -e0 l hl = e0 l hl := by
  rw [e0, Point.neg_some, Point.some.injEq, LegendreAdditionFormulas.negY_leg]
  simp

theorem yc_neg_legendre (l : Om) (P : (Leg l).toAffine.Point) : V.yc (-P) = -V.yc P := by
  rcases P with _ | ⟨x, y, h⟩
  · show V.yc (-(0 : (Leg l).toAffine.Point)) = -V.yc (0 : (Leg l).toAffine.Point)
    rw [neg_zero]
    show (0 : Om) = -0
    simp
  · rw [Point.neg_some]
    simp [V.yc, Leg]

theorem neg_eq_self_of_yc_eq_zero (l : Om) (P : (Leg l).toAffine.Point) (h : V.yc P = 0) : -P = P := by
  rcases P with _ | ⟨x, y, hh⟩
  · rfl
  · simp only [V.yc] at h
    subst h
    rw [Point.neg_some, Point.some.injEq, LegendreAdditionFormulas.negY_leg]
    simp

theorem same_x (l : Om) (P Q : (Leg l).toAffine.Point) (hP : P ≠ 0) (hQ : Q ≠ 0)
    (h : xc P = xc Q) : P = Q ∨ P = -Q := by
  rcases P with _ | ⟨x1, y1, h1⟩
  · exact absurd rfl hP
  rcases Q with _ | ⟨x2, y2, h2⟩
  · exact absurd rfl hQ
  simp only [xc] at h
  subst h
  rcases Y_eq_of_X_eq h1.1 h2.1 rfl with rfl | rfl
  · left; rfl
  · right; rw [Point.neg_some]

theorem xCoord_baseChange (l : Om) (P : (Leg l).toAffine.Point) : xc (V.bc l Om P) = xc P := by
  rcases P with _ | ⟨x, y, h⟩ <;> rfl

theorem yc_bc_self (l : Om) (P : (Leg l).toAffine.Point) : V.yc (V.bc l Om P) = V.yc P := by
  rcases P with _ | ⟨x, y, h⟩ <;> rfl

theorem bc_injective (l : Om) : Function.Injective (V.bc l Om) := Point.map_injective _

theorem finsum_yc_e0_add_eq_zero (l : Om) (hl : l ≠ 0) (C : AddSubgroup (Leg l).toAffine.Point) [Finite C] :
    ∑ᶠ T ∈ (C : Set (Leg l).toAffine.Point), V.yc (e0 l hl + T) = 0 := by
  have hb : Set.BijOn (fun T : (Leg l).toAffine.Point => -T) (C : Set _) (C : Set _) :=
    ⟨fun T hT => C.neg_mem hT, fun a _ b _ h => neg_injective h,
      fun T hT => ⟨-T, C.neg_mem hT, neg_neg T⟩⟩
  have e := finsum_mem_eq_of_bijOn (f := fun T => V.yc (e0 l hl + -T))
    (g := fun T => V.yc (e0 l hl + T)) _ hb (fun T _ => rfl)
  have h2 : ∀ T, V.yc (e0 l hl + -T) = -V.yc (e0 l hl + T) := fun T => by
    rw [← yc_neg_legendre, neg_add, neg_e0]
  simp only [h2] at e
  rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _),
    finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _), Finset.sum_neg_distrib] at e
  rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)]
  have e' : (2 : Om) * ∑ T ∈ (Set.toFinite (C : Set (Leg l).toAffine.Point)).toFinset,
      V.yc (e0 l hl + T) = 0 := by linear_combination -e
  exact (mul_eq_zero.mp e').resolve_left two_ne_zero

theorem am_self (x : Om) : algebraMap Om Om x = x := rfl

theorem V1_at (l : Om) (hl : l ≠ 0) (h1 : l ≠ 1) (C : AddSubgroup (Leg l).toAffine.Point) [Finite C]
    (he : e0 l hl ∉ C) (U : (Leg l).toAffine.Point) (hU : U ∈ C) :
    (∀ T ∈ (cstar_finite l C).toFinset, xc (e0 l hl + U) - xc T ≠ 0) ∧
      vv l C (xc (e0 l hl + U)) =
        ∑ᶠ T ∈ (C : Set (Leg l).toAffine.Point), xc (e0 l hl + T) -
          ∑ T ∈ (cstar_finite l C).toFinset, xc T ∧
      (-U ≠ U → ww l C (xc (e0 l hl + U)) = 0) := by
  have hSC : ∀ T ∈ C, V.bc l Om (e0 l hl + U) ≠ V.bc l Om T := by
    intro T hT h
    apply he
    have h' := bc_injective l h
    have : e0 l hl = T - U := by rw [← h']; abel
    rw [this]
    exact C.sub_mem hT hU
  obtain ⟨-, key⟩ := setting l C _ hSC
  have ha : ∀ T ∈ (cstar_finite l C).toFinset, xc (e0 l hl + U) - xc T ≠ 0 := by
    intro T hT
    have := (key T hT).1
    simpa only [xCoord_baseChange, am_self] using this
  have hrep := repAt_veluX l C (xc (V.bc l Om (e0 l hl + U))) (fun T hT => (key T hT).1)
  have ev := hrep.eval_eq
  have hx := X_at_eq l hl h1 C _ hSC
  have hy := V.V1c_holds Om l hl h1 C Om _ hSC
  have tr : ∀ {M : Type} [AddCommMonoid M] (g : (Leg l).toAffine.Point → M),
      ∑ᶠ T ∈ (C : Set (Leg l).toAffine.Point), g (e0 l hl + U + T) =
        ∑ᶠ T ∈ (C : Set (Leg l).toAffine.Point), g (e0 l hl + T) := by
    intro M _ g
    have := finsum_C_translate l C U hU (fun P => g (e0 l hl + P))
    simpa [add_assoc] using this
  have hSb : ∀ T, V.bc l Om (e0 l hl + U) + V.bc l Om T = V.bc l Om (e0 l hl + U + T) :=
    fun T => (map_add _ _ _).symm
  simp only [hSb, xCoord_baseChange, yc_bc_self, am_self] at ev hx hy
  rw [tr (fun P => xc P)] at hx
  rw [tr (fun P => V.yc P), finsum_yc_e0_add_eq_zero] at hy
  refine ⟨ha, ?_, ?_⟩
  · rw [← hx, ev.1, vv]
  · intro hn
    have hy0 : V.yc (e0 l hl + U) ≠ 0 := by
      intro h0
      apply hn
      have := neg_eq_self_of_yc_eq_zero l _ h0
      rw [neg_add, neg_e0] at this
      exact add_left_cancel this
    rw [ev.2] at hy
    have := (mul_eq_zero.mp hy).resolve_left hy0
    rw [← this, ww]

theorem main_prod (l : Om) (hl : l ≠ 0) (h1 : l ≠ 1) (C : AddSubgroup (Leg l).toAffine.Point)
    [Finite C] (he : e0 l hl ∉ C) :
    (∀ T ∈ (cstar_finite l C).toFinset, 0 - xc T ≠ 0) ∧
    ww l C 0 * ∏ T ∈ (cstar_finite l C).toFinset, (0 - xc T) =
      ∏ T ∈ (cstar_finite l C).toFinset, (0 - xc (e0 l hl + T)) := by
  set Cf := (Set.toFinite (C : Set (Leg l).toAffine.Point)).toFinset with hCfdef
  have hCf : ∀ U, U ∈ Cf ↔ U ∈ C := by simp [Cf]
  have hCs : Cf.erase 0 = (cstar_finite l C).toFinset := by
    ext T
    rw [Finset.mem_erase, hCf, mem_cstar_fin, and_comm]
  have hx0 : xc (e0 l hl + 0) = 0 := by rw [add_zero]; rfl
  obtain ⟨ha0, hv0, -⟩ := V1_at l hl h1 C he 0 C.zero_mem
  rw [hx0] at ha0 hv0
  obtain ⟨hmon, hdeg⟩ := pn_monic_and_natDegree_eq l C
  have hpn0 : pn l C ≠ 0 := hmon.ne_zero
  set g : (Leg l).toAffine.Point → Om := fun U => xc (e0 l hl + U) with hg
  have hne0 : ∀ U ∈ C, e0 l hl + U ≠ 0 := by
    intro U hU h
    apply he
    rw [eq_neg_of_add_eq_zero_left h]
    exact C.neg_mem hU
  have hle : Cf.val.map g ≤ (pn l C).roots := by
    rw [Multiset.le_iff_count]
    intro a
    rw [count_roots, Multiset.count_map]
    by_cases hex : ∃ U0 ∈ C, a = g U0
    · obtain ⟨U0, hU0, rfl⟩ := hex
      obtain ⟨haU, hvU, hwU⟩ := V1_at l hl h1 C he U0 hU0
      have hpe := gamma_sum_numerator_eval l C (g U0) haU
      have hroot : (pn l C).IsRoot (g U0) := by
        rw [IsRoot, hpe.1, hg]
        simp only
        rw [hvU, ← hv0, sub_self, mul_zero]
      have hsub : Cf.filter (fun U => g U0 = g U) ⊆ {U0, -U0} := by
        intro U hU
        rw [Finset.mem_filter, hCf] at hU
        rw [Finset.mem_insert, Finset.mem_singleton]
        rcases same_x l _ _ (hne0 U hU.1) (hne0 U0 hU0) hU.2.symm with h | h
        · exact Or.inl (add_left_cancel h)
        · rw [neg_add, neg_e0] at h
          exact Or.inr (add_left_cancel h)
      have hc : (Multiset.filter (fun U => g U0 = g U) Cf.val).card ≤ ({U0, -U0} : Finset _).card :=
        Finset.card_le_card hsub
      by_cases hn : -U0 = U0
      · rw [hn, Finset.insert_eq_of_mem (Finset.mem_singleton_self _), Finset.card_singleton] at hc
        exact hc.trans ((rootMultiplicity_pos hpn0).mpr hroot)
      · rw [Finset.card_pair (fun h => hn h.symm)] at hc
        have hder : (derivative (pn l C)).IsRoot (g U0) := by
          rw [IsRoot, hpe.2, hg]
          simp only
          rw [hvU, ← hv0, sub_self, mul_zero, hwU hn, mul_zero, add_zero]
        exact hc.trans ((one_lt_rootMultiplicity_iff_isRoot hpn0).mpr ⟨hroot, hder⟩)
    · have : Multiset.filter (fun U => a = g U) Cf.val = 0 := by
        rw [Multiset.filter_eq_nil]
        intro U hU h
        exact hex ⟨U, (hCf U).mp hU, h⟩
      rw [this]
      exact Nat.zero_le _
  have h0Cf : (0 : (Leg l).toAffine.Point) ∈ Cf := (hCf 0).mpr C.zero_mem
  have hcardCf : Cf.card = (cstar_finite l C).toFinset.card + 1 := by
    rw [← hCs, Finset.card_erase_of_mem h0Cf]
    have := Finset.card_pos.mpr ⟨0, h0Cf⟩
    omega
  have hroots : Cf.val.map g = (pn l C).roots :=
    Multiset.eq_of_le_of_card_le hle
      (by rw [Multiset.card_map, Finset.card_val, hcardCf, ← hdeg]; exact card_roots' _)
  have hfac := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon
    (by rw [← hroots, Multiset.card_map, Finset.card_val, hcardCf, hdeg])
  rw [← hroots, Multiset.map_map] at hfac
  have hprod : (Multiset.map ((fun a => X - Polynomial.C a) ∘ g) Cf.val).prod =
      X * ∏ T ∈ (cstar_finite l C).toFinset, (X - Polynomial.C (g T)) := by
    change ∏ U ∈ Cf, (X - Polynomial.C (g U)) = _
    rw [← Finset.mul_prod_erase Cf (fun U => X - Polynomial.C (g U)) h0Cf, hCs]
    simp only [hg, hx0, map_zero, sub_zero]
  refine ⟨ha0, ?_⟩
  have hd := (gamma_sum_numerator_eval l C 0 ha0).2
  rw [← hfac, hprod, sub_self, mul_zero, zero_add, dn_eval] at hd
  simp only [derivative_mul, derivative_X, one_mul, eval_add, eval_mul, eval_X, zero_mul, add_zero,
    eval_prod, eval_sub, eval_C] at hd
  rw [mul_comm, ← hd]

end

end IsogenyEstimate.C.PairConditionAndIsogenyProducts

namespace IsogenyEstimate.C

open Polynomial IsogenyEstimate.V.VeluTranslates IsogenyEstimate.C.PairConditionAndIsogenyProducts

theorem gamma_sum_formula : C6a := by
  intro Om _ _ _ l hl h1 C _ he
  obtain ⟨ha0, hm⟩ := main_prod l hl h1 C he
  have hne : ∀ T ∈ (cstar_finite l C).toFinset, xc T ≠ 0 := fun T hT h =>
    ha0 T hT (by rw [h, sub_zero])
  have hstar : ∀ T ∈ (cstar_finite l C).toFinset, xc (T + e0 l hl) = l / xc T := by
    intro T hT
    rw [mem_cstar_fin] at hT
    exact legendreTwoTorsionTranslate_holds Om l hl h1 T hT.2 (fun h => he (h ▸ hT.1))
  have hD : ∏ T ∈ (cstar_finite l C).toFinset, (0 - xc T) ≠ 0 := Finset.prod_ne_zero_iff.mpr ha0
  have hw : ww l C 0 = ∏ T ∈ (cstar_finite l C).toFinset, (l / xc T ^ 2) := by
    rw [eq_div_of_mul_eq hD hm, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun T hT => ?_
    rw [add_comm, hstar T hT]
    have := hne T hT
    field_simp
    ring
  rw [PairConditionAndIsogenyProducts.gam_eq, ← hw, ww, finsum_mem_eq_finite_toFinset_sum _ (cstar_finite l C), ord_eq]
  have key : ∀ T ∈ (cstar_finite l C).toFinset,
      l * (-((derivative (f l)).eval (xc T) / (0 - xc T) ^ 2) - 4 * (f l).eval (xc T) / (0 - xc T) ^ 3) =
        l + (2 * a2 l * xc (T + e0 l hl) + 3 * xc (T + e0 l hl) ^ 2) := by
    intro T hT
    rw [hstar T hT, eval_f, eval_df, a2]
    have := hne T hT
    field_simp
    ring
  rw [mul_add, Finset.mul_sum, Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul]
  push_cast
  ring

end IsogenyEstimate.C
