import Mathlib
import AbelianVarieties.IsogenyEstimate.Defs
import AbelianVarieties.IsogenyEstimate.Velu.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace IsogenyEstimate.V.VeluTranslates

open Polynomial

noncomputable section

section Alg

universe u

variable {Om : Type u} [Field Om]

theorem am_inj : Function.Injective (algebraMap Om[X] (RatFunc Om)) :=
  IsFractionRing.injective Om[X] (RatFunc Om)

theorem am_ne {q : Om[X]} (hq : q ≠ 0) : algebraMap Om[X] (RatFunc Om) q ≠ 0 :=
  RatFunc.algebraMap_ne_zero hq

theorem num_mul_eq (p q : Om[X]) (hq : q ≠ 0) :
    p * (algebraMap Om[X] (RatFunc Om) p / algebraMap Om[X] (RatFunc Om) q).denom =
      (algebraMap Om[X] (RatFunc Om) p / algebraMap Om[X] (RatFunc Om) q).num * q := by
  set z := algebraMap Om[X] (RatFunc Om) p / algebraMap Om[X] (RatFunc Om) q with hz
  have hd : z.denom ≠ 0 := RatFunc.denom_ne_zero z
  have e : algebraMap Om[X] (RatFunc Om) z.num / algebraMap Om[X] (RatFunc Om) z.denom = z :=
    RatFunc.num_div_denom z
  rw [hz, div_eq_div_iff (am_ne hd) (am_ne hq)] at e
  apply am_inj
  simp only [map_mul]
  linear_combination -e

theorem ratFuncDeriv_div (p q : Om[X]) (hq : q ≠ 0) :
    ratFuncDeriv (algebraMap Om[X] (RatFunc Om) p / algebraMap Om[X] (RatFunc Om) q) =
      algebraMap Om[X] (RatFunc Om) (derivative p * q - p * derivative q) /
        algebraMap Om[X] (RatFunc Om) q ^ 2 := by
  have h1 := num_mul_eq p q hq
  set z := algebraMap Om[X] (RatFunc Om) p / algebraMap Om[X] (RatFunc Om) q with hz
  have hd : z.denom ≠ 0 := RatFunc.denom_ne_zero z
  have h2 := congrArg derivative h1
  simp only [derivative_mul] at h2
  have H1 := congrArg (algebraMap Om[X] (RatFunc Om)) h1
  have H2 := congrArg (algebraMap Om[X] (RatFunc Om)) h2
  simp only [map_mul, map_add] at H1 H2
  unfold ratFuncDeriv
  rw [div_eq_div_iff (pow_ne_zero 2 (am_ne hd)) (pow_ne_zero 2 (am_ne hq))]
  simp only [map_sub, map_mul]
  linear_combination (-(algebraMap Om[X] (RatFunc Om) z.denom * algebraMap Om[X] (RatFunc Om) q)) * H2 +
    (algebraMap Om[X] (RatFunc Om) (derivative z.denom) * algebraMap Om[X] (RatFunc Om) q +
      algebraMap Om[X] (RatFunc Om) (derivative q) * algebraMap Om[X] (RatFunc Om) z.denom) * H1

theorem eval_div_of_ne {L : Type u} [Field L] (φ : Om →+* L) (a : L) (p q : Om[X])
    (hq : q.eval₂ φ a ≠ 0) :
    RatFunc.eval φ a (algebraMap Om[X] (RatFunc Om) p / algebraMap Om[X] (RatFunc Om) q) =
      p.eval₂ φ a / q.eval₂ φ a := by
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq
  have h1 := num_mul_eq p q hq0
  set z := algebraMap Om[X] (RatFunc Om) p / algebraMap Om[X] (RatFunc Om) q with hz
  have e := congrArg (eval₂ φ a) h1
  simp only [eval₂_mul] at e
  have hden : z.denom.eval₂ φ a ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at e
    have hn : z.num.eval₂ φ a = 0 := by
      rcases mul_eq_zero.mp e.symm with h | h
      · exact h
      · exact absurd h hq
    obtain ⟨u, v, huv⟩ := RatFunc.isCoprime_num_denom z
    have := congrArg (eval₂ φ a) huv
    simp [eval₂_mul, eval₂_add, h0, hn] at this
  unfold RatFunc.eval
  rw [div_eq_div_iff hden hq]
  linear_combination -e

def RepAt {L : Type u} [Field L] (φ : Om →+* L) (a : L) (z : RatFunc Om) (v w : L) : Prop :=
  ∃ p q : Om[X], q.eval₂ φ a ≠ 0 ∧
    z = algebraMap Om[X] (RatFunc Om) p / algebraMap Om[X] (RatFunc Om) q ∧
    v = p.eval₂ φ a / q.eval₂ φ a ∧
    w = (derivative p * q - p * derivative q).eval₂ φ a / q.eval₂ φ a ^ 2

theorem RepAt.eval_eq {L : Type u} [Field L] {φ : Om →+* L} {a : L} {z : RatFunc Om} {v w : L}
    (h : RepAt φ a z v w) : RatFunc.eval φ a z = v ∧ RatFunc.eval φ a (ratFuncDeriv z) = w := by
  obtain ⟨p, q, hq, rfl, rfl, rfl⟩ := h
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq
  refine ⟨eval_div_of_ne φ a p q hq, ?_⟩
  rw [ratFuncDeriv_div p q hq0, ← map_pow, eval_div_of_ne φ a _ _ (by rw [eval₂_pow]; exact pow_ne_zero 2 hq),
    eval₂_pow]

theorem RepAt.add {L : Type u} [Field L] {φ : Om →+* L} {a : L} {z1 z2 : RatFunc Om} {v1 w1 v2 w2 : L}
    (h1 : RepAt φ a z1 v1 w1) (h2 : RepAt φ a z2 v2 w2) : RepAt φ a (z1 + z2) (v1 + v2) (w1 + w2) := by
  obtain ⟨p1, q1, hq1, rfl, rfl, rfl⟩ := h1
  obtain ⟨p2, q2, hq2, rfl, rfl, rfl⟩ := h2
  have hq10 : q1 ≠ 0 := by rintro rfl; simp at hq1
  have hq20 : q2 ≠ 0 := by rintro rfl; simp at hq2
  refine ⟨p1 * q2 + p2 * q1, q1 * q2, by rw [eval₂_mul]; exact mul_ne_zero hq1 hq2, ?_, ?_, ?_⟩
  · rw [div_add_div _ _ (am_ne hq10) (am_ne hq20)]
    simp only [map_add, map_mul]
    ring
  · simp only [eval₂_mul, eval₂_add]
    field_simp
  · simp only [derivative_mul, derivative_add, eval₂_mul, eval₂_add, eval₂_sub]
    field_simp
    ring

theorem RepAt.zero {L : Type u} [Field L] (φ : Om →+* L) (a : L) : RepAt φ a 0 0 0 :=
  ⟨0, 1, by simp, by simp, by simp, by simp⟩

theorem RepAt.sum {L : Type u} [Field L] {φ : Om →+* L} {a : L} {ι : Type*} (s : Finset ι)
    (z : ι → RatFunc Om) (v w : ι → L) (h : ∀ i ∈ s, RepAt φ a (z i) (v i) (w i)) :
    RepAt φ a (∑ i ∈ s, z i) (∑ i ∈ s, v i) (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using RepAt.zero φ a
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Alg

end

end IsogenyEstimate.V.VeluTranslates

namespace IsogenyEstimate.V.VeluTranslates

open Polynomial

noncomputable section

section LogDeriv

universe u

variable {Om : Type u} [Field Om]

theorem X_sub_C_ne (c : Om) : (RatFunc.X - algebraMap Om (RatFunc Om) c) ≠ 0 := by
  have : RatFunc.X - algebraMap Om (RatFunc Om) c = algebraMap Om[X] (RatFunc Om) (X - Polynomial.C c) := by
    simp [RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  rw [this]; exact am_ne (X_sub_C_ne_zero c)

theorem logDeriv_step (c : Om) (E : Om[X]) (S1 S2 : RatFunc Om) (hE : E ≠ 0)
    (h1 : algebraMap Om[X] (RatFunc Om) (derivative E) / algebraMap Om[X] (RatFunc Om) E = S1)
    (h2 : algebraMap Om[X] (RatFunc Om) (derivative (derivative E) * E - derivative E ^ 2) /
        algebraMap Om[X] (RatFunc Om) E ^ 2 = -S2) :
    (X - Polynomial.C c) * E ≠ 0 ∧
    algebraMap Om[X] (RatFunc Om) (derivative ((X - Polynomial.C c) * E)) /
        algebraMap Om[X] (RatFunc Om) ((X - Polynomial.C c) * E) =
      1 / (RatFunc.X - algebraMap Om (RatFunc Om) c) + S1 ∧
    algebraMap Om[X] (RatFunc Om) (derivative (derivative ((X - Polynomial.C c) * E)) *
          ((X - Polynomial.C c) * E) - derivative ((X - Polynomial.C c) * E) ^ 2) /
        algebraMap Om[X] (RatFunc Om) ((X - Polynomial.C c) * E) ^ 2 =
      -(1 / (RatFunc.X - algebraMap Om (RatFunc Om) c) ^ 2 + S2) := by
  have hu := X_sub_C_ne c
  have hEr := am_ne hE
  have hxu : algebraMap Om[X] (RatFunc Om) (X - Polynomial.C c) =
      RatFunc.X - algebraMap Om (RatFunc Om) c := by
    simp [RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  refine ⟨mul_ne_zero (X_sub_C_ne_zero _) hE, ?_, ?_⟩
  · rw [← h1]
    simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
      map_add, map_mul, hxu]
    field_simp
  · rw [neg_add, ← h2]
    simp only [derivative_mul, derivative_X, derivative_C, sub_zero, one_mul,
      map_add, map_mul, map_sub, map_pow, hxu]
    field_simp
    ring

theorem logDeriv_prod {ι : Type*} (s : Finset ι) (c : ι → Om) :
    (∏ i ∈ s, (X - Polynomial.C (c i))) ≠ 0 ∧
    algebraMap Om[X] (RatFunc Om) (derivative (∏ i ∈ s, (X - Polynomial.C (c i)))) /
        algebraMap Om[X] (RatFunc Om) (∏ i ∈ s, (X - Polynomial.C (c i))) =
      ∑ i ∈ s, 1 / (RatFunc.X - algebraMap Om (RatFunc Om) (c i)) ∧
    algebraMap Om[X] (RatFunc Om) (derivative (derivative (∏ i ∈ s, (X - Polynomial.C (c i)))) *
          (∏ i ∈ s, (X - Polynomial.C (c i))) - derivative (∏ i ∈ s, (X - Polynomial.C (c i))) ^ 2) /
        algebraMap Om[X] (RatFunc Om) (∏ i ∈ s, (X - Polynomial.C (c i))) ^ 2 =
      -∑ i ∈ s, 1 / (RatFunc.X - algebraMap Om (RatFunc Om) (c i)) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    obtain ⟨hE, h1, h2⟩ := ih
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
    exact logDeriv_step (c i) _ _ _ hE h1 h2

end LogDeriv

end

end IsogenyEstimate.V.VeluTranslates

namespace IsogenyEstimate.V.VeluTranslates

open Polynomial

noncomputable section

section VeluTranslatesFirst

variable {Om : Type} [Field Om] [DecidableEq Om]

theorem cstar_finite (l : Om) (C : AddSubgroup (Leg l).toAffine.Point) [Finite C] :
    (Cstar l C).Finite :=
  (Set.toFinite (C : Set (Leg l).toAffine.Point)).sdiff

theorem ord_eq (l : Om) (C : AddSubgroup (Leg l).toAffine.Point) [Finite C] :
    ord l C = (cstar_finite l C).toFinset.card + 1 := by
  unfold ord
  rw [← Set.ncard_eq_toFinset_card _ (cstar_finite l C),
    Set.ncard_sdiff_singleton_add_one C.zero_mem (Set.toFinite _)]
  exact Nat.card_coe_set_eq _

theorem am_f (l : Om) : algebraMap Om[X] (RatFunc Om) (f l) =
    RatFunc.X * (RatFunc.X - 1) * (RatFunc.X - algebraMap Om (RatFunc Om) l) := by
  simp [f, RatFunc.algebraMap_X, RatFunc.algebraMap_C]

theorem am_df (l : Om) : algebraMap Om[X] (RatFunc Om) (derivative (f l)) =
    3 * RatFunc.X ^ 2 - 2 * (1 + algebraMap Om (RatFunc Om) l) * RatFunc.X +
      algebraMap Om (RatFunc Om) l := by
  simp [f, derivative_mul, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  ring

theorem eval_f (l c : Om) : (f l).eval c = c * (c - 1) * (c - l) := by simp [f]

theorem eval_df (l c : Om) : (derivative (f l)).eval c = 3 * c ^ 2 - 2 * (1 + l) * c + l := by
  simp [f, derivative_mul]; ring

theorem term_a (l c : Om) :
    algebraMap Om (RatFunc Om) ((derivative (f l)).eval c) /
        (RatFunc.X - algebraMap Om (RatFunc Om) c) +
      2 * algebraMap Om (RatFunc Om) ((f l).eval c) /
        (RatFunc.X - algebraMap Om (RatFunc Om) c) ^ 2 =
    RatFunc.X - algebraMap Om (RatFunc Om) c -
      algebraMap Om[X] (RatFunc Om) (derivative (f l)) *
        (1 / (RatFunc.X - algebraMap Om (RatFunc Om) c)) +
      2 * algebraMap Om[X] (RatFunc Om) (f l) *
        (1 / (RatFunc.X - algebraMap Om (RatFunc Om) c) ^ 2) := by
  have hu := X_sub_C_ne c
  rw [am_f, am_df, eval_f, eval_df]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]
  field_simp
  ring

end VeluTranslatesFirst

end

end IsogenyEstimate.V.VeluTranslates

namespace IsogenyEstimate.V.VeluTranslates

open Polynomial

noncomputable section

theorem order_ratFunc_ne_zero {Om : Type} [Field Om] [CharZero Om] [DecidableEq Om] (l : Om)
    (C : AddSubgroup (Leg l).toAffine.Point) [Finite C] : (ord l C : RatFunc Om) ≠ 0 := by
  rw [← map_natCast (algebraMap Om (RatFunc Om))]
  refine (_root_.map_ne_zero _).mpr (Nat.cast_ne_zero.mpr ?_)
  rw [ord_eq l C]; exact Nat.succ_ne_zero _

end

end IsogenyEstimate.V.VeluTranslates

namespace IsogenyEstimate.V

open Polynomial IsogenyEstimate.V.VeluTranslates

theorem V1a_holds : V1a := by
  intro Om _ _ _ l C _
  have hfin := cstar_finite l C
  have hn := order_ratFunc_ne_zero l C
  obtain ⟨hD, hD1, hD2⟩ := logDeriv_prod hfin.toFinset (fun T => xc T)
  have hDn : KernelXPolynomial l C = ∏ T ∈ hfin.toFinset, (X - Polynomial.C (xc T)) :=
    finprod_mem_eq_finite_toFinset_prod _ hfin
  have hLam : Lam l C = (1 / (ord l C : RatFunc Om)) *
      ∑ T ∈ hfin.toFinset, 1 / (RatFunc.X - algebraMap Om (RatFunc Om) (xc T)) := by
    rw [← hD1, Lam, hDn]
    field_simp
  have hLam' : ratFuncDeriv (Lam l C) = (1 / (ord l C : RatFunc Om)) *
      -∑ T ∈ hfin.toFinset, 1 / (RatFunc.X - algebraMap Om (RatFunc Om) (xc T)) ^ 2 := by
    rw [← hD2]
    have e : Lam l C = algebraMap Om[X] (RatFunc Om)
        (Polynomial.C (1 / (ord l C : Om)) * derivative (∏ T ∈ hfin.toFinset, (X - Polynomial.C (xc T)))) /
        algebraMap Om[X] (RatFunc Om) (∏ T ∈ hfin.toFinset, (X - Polynomial.C (xc T))) := by
      rw [Lam, hDn, map_mul, RatFunc.algebraMap_C, map_div₀, map_one, map_natCast]
      field_simp
    rw [e, ratFuncDeriv_div _ _ hD]
    simp only [derivative_mul, derivative_C, zero_mul, zero_add, map_mul, map_sub, map_pow,
      RatFunc.algebraMap_C, map_div₀, map_one, map_natCast]
    field_simp
  have hsum : ∑ᶠ T ∈ Cstar l C,
      (algebraMap Om (RatFunc Om) ((derivative (f l)).eval (xc T)) /
          (RatFunc.X - algebraMap Om (RatFunc Om) (xc T)) +
        2 * algebraMap Om (RatFunc Om) ((f l).eval (xc T)) /
          (RatFunc.X - algebraMap Om (RatFunc Om) (xc T)) ^ 2) =
      (hfin.toFinset.card : RatFunc Om) * RatFunc.X -
        algebraMap Om (RatFunc Om) (∑ T ∈ hfin.toFinset, xc T) -
        algebraMap Om[X] (RatFunc Om) (derivative (f l)) *
          ∑ T ∈ hfin.toFinset, 1 / (RatFunc.X - algebraMap Om (RatFunc Om) (xc T)) +
        2 * algebraMap Om[X] (RatFunc Om) (f l) *
          ∑ T ∈ hfin.toFinset, 1 / (RatFunc.X - algebraMap Om (RatFunc Om) (xc T)) ^ 2 := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
    simp only [term_a, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, map_sum,
      Finset.sum_const, nsmul_eq_mul]
  have hsx : sx l C = ∑ T ∈ hfin.toFinset, xc T := finsum_mem_eq_finite_toFinset_sum _ hfin
  unfold VeluXNormalised VeluX₂ M p
  rw [hsum, hLam', hLam, hsx]
  have hcard : (ord l C : RatFunc Om) = (hfin.toFinset.card : RatFunc Om) + 1 := by
    rw [ord_eq l C]; push_cast; ring
  generalize ∑ T ∈ hfin.toFinset, 1 / (RatFunc.X - algebraMap Om (RatFunc Om) (xc T)) = A
  generalize ∑ T ∈ hfin.toFinset, 1 / (RatFunc.X - algebraMap Om (RatFunc Om) (xc T)) ^ 2 = B
  simp only [map_div₀, map_sub, map_natCast]
  rw [hcard] at hn ⊢
  field_simp
  ring

end IsogenyEstimate.V

namespace IsogenyEstimate.V.VeluTranslates

open Polynomial WeierstrassCurve.Affine

noncomputable section

section Geom

variable {Om : Type} [Field Om] [DecidableEq Om] {L : Type} [Field L] [Algebra Om L] [DecidableEq L]

theorem legendre_equation_of_nonsingular (l : Om) {x y : Om} (h : (Leg l).toAffine.Nonsingular x y) :
    y ^ 2 = x ^ 3 + a2 l * x ^ 2 + l * x := by
  have e := h.1
  rw [equation_iff] at e
  simp [Leg] at e
  linear_combination e

theorem eqn_L (l : Om) {x y : L} (h : ((Leg l).toAffine⁄L).Nonsingular x y) :
    y ^ 2 = x ^ 3 + algebraMap Om L (a2 l) * x ^ 2 + algebraMap Om L l * x := by
  have e := h.1
  rw [equation_iff] at e
  simp [Leg] at e
  linear_combination e

theorem term_geom (l : Om) (S : ((Leg l).toAffine⁄L).Point) (T : (Leg l).toAffine.Point)
    (hS0 : S ≠ 0) (hT0 : T ≠ 0) (h1 : S ≠ bc l L T) (h2 : S ≠ bc l L (-T)) :
    xc S - algebraMap Om L (xc T) ≠ 0 ∧
    xc (S + bc l L T) + xc (S + bc l L (-T)) =
      2 * algebraMap Om L (xc T) +
        2 * algebraMap Om L ((derivative (f l)).eval (xc T)) / (xc S - algebraMap Om L (xc T)) +
        4 * algebraMap Om L ((f l).eval (xc T)) / (xc S - algebraMap Om L (xc T)) ^ 2 ∧
    yc (S + bc l L T) + yc (S + bc l L (-T)) =
      2 * yc S * (-(algebraMap Om L ((derivative (f l)).eval (xc T)) /
          (xc S - algebraMap Om L (xc T)) ^ 2) -
        4 * algebraMap Om L ((f l).eval (xc T)) / (xc S - algebraMap Om L (xc T)) ^ 3) := by
  rcases S with _ | ⟨xS, yS, hS⟩
  · exact absurd rfl hS0
  rcases T with _ | ⟨xT, yT, hT⟩
  · exact absurd rfl hT0
  obtain ⟨hT', hbc⟩ : ∃ h', bc l L (.some xT yT hT) =
      .some (W' := (Leg l).toAffine⁄L) (algebraMap Om L xT) (algebraMap Om L yT) h' := ⟨_, rfl⟩
  have hx : xS ≠ algebraMap Om L xT := by
    intro hx
    rcases (Point.X_eq_iff (h₁ := hS) (h₂ := hT')).mp hx with h | h
    · exact h1 (h.trans hbc.symm)
    · exact h2 (by rw [map_neg, hbc]; exact h)
  have hs : xS - algebraMap Om L xT ≠ 0 := sub_ne_zero.mpr hx
  obtain ⟨hT'', hbcn⟩ : ∃ h', bc l L (-(.some xT yT hT)) =
      .some (W' := (Leg l).toAffine⁄L) (algebraMap Om L xT)
        (algebraMap Om L ((Leg l).toAffine.negY xT yT)) h' := ⟨_, rfl⟩
  rw [hbc, hbcn, Point.add_some (fun h => hx h.1), Point.add_some (fun h => hx h.1)]
  have eS := eqn_L l hS
  have eT := congrArg (algebraMap Om L) (legendre_equation_of_nonsingular l hT)
  simp only [map_add, map_mul, map_pow] at eT
  have hneg : algebraMap Om L ((Leg l).toAffine.negY xT yT) = -algebraMap Om L yT := by simp [Leg]
  simp only [xc, yc, addY, negAddY, addX, negY, slope_of_X_ne hx, hneg, eval_f, eval_df]
  simp only [Leg, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
    WeierstrassCurve.baseChange, map_zero, zero_mul, add_zero, sub_zero, neg_sub, neg_zero]
  have hA : algebraMap Om L (a2 l) = -(1 + algebraMap Om L l) := by simp [a2]
  rw [hA] at eS eT
  simp only [hA, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, map_neg]
  refine ⟨hs, ?_, ?_⟩
  · field_simp
    linear_combination 2 * eS + 2 * eT
  · field_simp
    linear_combination (-2 * yS) * eS + (-6 * yS) * eT

end Geom

end

end IsogenyEstimate.V.VeluTranslates

namespace IsogenyEstimate.V.VeluTranslates

open Polynomial WeierstrassCurve.Affine

noncomputable section

section Assemble

variable {Om : Type} [Field Om] [DecidableEq Om]

theorem repAt_X {L : Type} [Field L] (φ : Om →+* L) (a : L) :
    RepAt φ a (RatFunc.X : RatFunc Om) a 1 :=
  ⟨X, 1, by simp, by simp [RatFunc.algebraMap_X], by simp, by simp⟩

theorem repAt_term {L : Type} [Field L] (φ : Om →+* L) (a : L) (c d e : Om) (h : a - φ c ≠ 0) :
    RepAt φ a
      (algebraMap Om (RatFunc Om) d / (RatFunc.X - algebraMap Om (RatFunc Om) c) +
        2 * algebraMap Om (RatFunc Om) e / (RatFunc.X - algebraMap Om (RatFunc Om) c) ^ 2)
      (φ d / (a - φ c) + 2 * φ e / (a - φ c) ^ 2)
      (-(φ d / (a - φ c) ^ 2) - 4 * φ e / (a - φ c) ^ 3) := by
  have hu := X_sub_C_ne c
  refine ⟨Polynomial.C d * (X - Polynomial.C c) + Polynomial.C e + Polynomial.C e,
    (X - Polynomial.C c) ^ 2, by rw [eval₂_pow]; simpa using pow_ne_zero 2 h, ?_, ?_, ?_⟩
  · have e1 : algebraMap Om[X] (RatFunc Om) (X - Polynomial.C c) =
        RatFunc.X - algebraMap Om (RatFunc Om) c := by
      simp [RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    have e2 : ∀ t : Om, algebraMap Om[X] (RatFunc Om) (Polynomial.C t) = algebraMap Om (RatFunc Om) t := by
      intro t; simp [RatFunc.algebraMap_C]
    simp only [map_add, map_mul, map_pow, e1, e2]
    field_simp
    ring
  · simp only [eval₂_add, eval₂_mul, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
    field_simp
    ring
  · simp only [derivative_add, derivative_mul, derivative_sub, derivative_pow, derivative_X,
      derivative_C, eval₂_add, eval₂_mul, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, eval₂_one,
      eval₂_zero, eval₂_natCast, zero_mul, zero_add, add_zero, sub_zero, mul_one, map_ofNat, map_natCast, Nat.cast_ofNat, eval₂_ofNat]
    field_simp
    ring

theorem mem_cstar_fin (l : Om) (C : AddSubgroup (Leg l).toAffine.Point) [Finite C]
    (T : (Leg l).toAffine.Point) : T ∈ (cstar_finite l C).toFinset ↔ T ∈ C ∧ T ≠ 0 := by
  simp [Cstar]

theorem sum_neg_reindex {M : Type*} [AddCommMonoid M] (l : Om)
    (C : AddSubgroup (Leg l).toAffine.Point) [Finite C] (g : (Leg l).toAffine.Point → M) :
    ∑ T ∈ (cstar_finite l C).toFinset, g (-T) = ∑ T ∈ (cstar_finite l C).toFinset, g T := by
  apply Finset.sum_nbij' (fun T => -T) (fun T => -T)
  · intro T hT
    rw [mem_cstar_fin] at hT ⊢
    exact ⟨C.neg_mem hT.1, neg_ne_zero.mpr hT.2⟩
  · intro T hT
    rw [mem_cstar_fin] at hT ⊢
    exact ⟨C.neg_mem hT.1, neg_ne_zero.mpr hT.2⟩
  · intro T _; simp
  · intro T _; simp
  · intro T _; rfl

theorem abscissa_neg (l : Om) (T : (Leg l).toAffine.Point) : xc (-T) = xc T := by
  rcases T with _ | ⟨x, y, h⟩ <;> rfl

theorem C_insert (l : Om) (C : AddSubgroup (Leg l).toAffine.Point) :
    (C : Set (Leg l).toAffine.Point) = insert 0 (Cstar l C) := by
  rw [Cstar, Set.insert_sdiff_singleton, Set.insert_eq_of_mem C.zero_mem]

theorem finsum_C_split {M : Type*} [AddCommMonoid M] (l : Om)
    (C : AddSubgroup (Leg l).toAffine.Point) [Finite C] (g : (Leg l).toAffine.Point → M) :
    ∑ᶠ T ∈ (C : Set (Leg l).toAffine.Point), g T =
      g 0 + ∑ T ∈ (cstar_finite l C).toFinset, g T := by
  rw [C_insert, finsum_mem_insert _ (by simp [Cstar]) (cstar_finite l C),
    finsum_mem_eq_finite_toFinset_sum _ (cstar_finite l C)]

theorem finsum_C_translate {M : Type*} [AddCommMonoid M] (l : Om)
    (C : AddSubgroup (Leg l).toAffine.Point) (U : (Leg l).toAffine.Point) (hU : U ∈ C)
    (g : (Leg l).toAffine.Point → M) :
    ∑ᶠ T ∈ (C : Set (Leg l).toAffine.Point), g (U + T) =
      ∑ᶠ T ∈ (C : Set (Leg l).toAffine.Point), g T := by
  apply finsum_mem_eq_of_bijOn (fun T => U + T)
  · refine ⟨fun T hT => C.add_mem hU hT, fun T _ T' _ h => add_left_cancel h, fun T hT => ?_⟩
    exact ⟨-U + T, C.add_mem (C.neg_mem hU) hT, by simp⟩
  · intro T _; rfl

variable [CharZero Om] {L : Type} [Field L] [Algebra Om L] [DecidableEq L]

omit [DecidableEq L] in
theorem two_ne_L (Om : Type) [Field Om] [CharZero Om] [Algebra Om L] : (2 : L) ≠ 0 := by
  rw [← map_ofNat (algebraMap Om L) 2]
  exact (_root_.map_ne_zero _).mpr two_ne_zero

theorem repAt_veluX (l : Om) (C : AddSubgroup (Leg l).toAffine.Point) [Finite C] (a : L)
    (h : ∀ T ∈ (cstar_finite l C).toFinset, a - algebraMap Om L (xc T) ≠ 0) :
    RepAt (algebraMap Om L) a (VeluX₂ l C)
      (a + ∑ T ∈ (cstar_finite l C).toFinset,
        (algebraMap Om L ((derivative (f l)).eval (xc T)) / (a - algebraMap Om L (xc T)) +
          2 * algebraMap Om L ((f l).eval (xc T)) / (a - algebraMap Om L (xc T)) ^ 2))
      (1 + ∑ T ∈ (cstar_finite l C).toFinset,
        (-(algebraMap Om L ((derivative (f l)).eval (xc T)) / (a - algebraMap Om L (xc T)) ^ 2) -
          4 * algebraMap Om L ((f l).eval (xc T)) / (a - algebraMap Om L (xc T)) ^ 3)) := by
  unfold VeluX₂
  rw [finsum_mem_eq_finite_toFinset_sum _ (cstar_finite l C)]
  exact (repAt_X _ a).add (RepAt.sum _ _ _ _ fun T hT => repAt_term _ a _ _ _ (h T hT))

theorem setting (l : Om) (C : AddSubgroup (Leg l).toAffine.Point) [Finite C]
    (S : ((Leg l).toAffine⁄L).Point) (hSC : ∀ T ∈ C, S ≠ bc l L T) :
    S ≠ 0 ∧ ∀ T ∈ (cstar_finite l C).toFinset,
      xc S - algebraMap Om L (xc T) ≠ 0 ∧
      xc (S + bc l L T) + xc (S + bc l L (-T)) =
        2 * algebraMap Om L (xc T) +
          2 * algebraMap Om L ((derivative (f l)).eval (xc T)) / (xc S - algebraMap Om L (xc T)) +
          4 * algebraMap Om L ((f l).eval (xc T)) / (xc S - algebraMap Om L (xc T)) ^ 2 ∧
      yc (S + bc l L T) + yc (S + bc l L (-T)) =
        2 * yc S * (-(algebraMap Om L ((derivative (f l)).eval (xc T)) /
            (xc S - algebraMap Om L (xc T)) ^ 2) -
          4 * algebraMap Om L ((f l).eval (xc T)) / (xc S - algebraMap Om L (xc T)) ^ 3) := by
  have hS0 : S ≠ 0 := by simpa using hSC 0 C.zero_mem
  refine ⟨hS0, fun T hT => ?_⟩
  rw [mem_cstar_fin] at hT
  exact term_geom l S T hS0 hT.2 (hSC T hT.1) (hSC (-T) (C.neg_mem hT.1))

end Assemble

end

end IsogenyEstimate.V.VeluTranslates

namespace IsogenyEstimate.V

open Polynomial WeierstrassCurve.Affine IsogenyEstimate.V.VeluTranslates

theorem V1b_holds : V1b := by
  intro Om _ _ _ l _ _ C _ L _ _ _ S hSC
  obtain ⟨hS0, key⟩ := setting l C S hSC
  have hrep := repAt_veluX l C (xc S) (fun T hT => (key T hT).1)
  rw [hrep.eval_eq.1, finsum_mem_eq_finite_toFinset_sum _ (cstar_finite l C)]
  congr 1
  have hr := sum_neg_reindex l C (fun T => xc (S + bc l L T) - algebraMap Om L (xc T))
  simp only [abscissa_neg] at hr
  have h2 : (2 : L) * ∑ T ∈ (cstar_finite l C).toFinset,
        (xc (S + bc l L T) - algebraMap Om L (xc T)) =
      2 * ∑ T ∈ (cstar_finite l C).toFinset,
        (algebraMap Om L ((derivative (f l)).eval (xc T)) / (xc S - algebraMap Om L (xc T)) +
          2 * algebraMap Om L ((f l).eval (xc T)) / (xc S - algebraMap Om L (xc T)) ^ 2) := by
    rw [two_mul]
    nth_rewrite 1 [← hr]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    obtain ⟨-, hx, -⟩ := key T hT
    linear_combination hx
  exact (mul_left_cancel₀ (two_ne_L Om) h2).symm

theorem V1c_holds : V1c := by
  intro Om _ _ _ l _ _ C _ L _ _ _ S hSC
  obtain ⟨hS0, key⟩ := setting l C S hSC
  have hrep := repAt_veluX l C (xc S) (fun T hT => (key T hT).1)
  rw [hrep.eval_eq.2, finsum_C_split l C (fun T => yc (S + bc l L T))]
  simp only [map_zero, add_zero]
  rw [mul_add, mul_one]
  congr 1
  have hr := sum_neg_reindex l C (fun T => yc (S + bc l L T))
  have h2 : (2 : L) * ∑ T ∈ (cstar_finite l C).toFinset, yc (S + bc l L T) =
      2 * (yc S * ∑ T ∈ (cstar_finite l C).toFinset,
        (-(algebraMap Om L ((derivative (f l)).eval (xc T)) / (xc S - algebraMap Om L (xc T)) ^ 2) -
          4 * algebraMap Om L ((f l).eval (xc T)) / (xc S - algebraMap Om L (xc T)) ^ 3)) := by
    rw [two_mul]
    nth_rewrite 1 [← hr]
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    obtain ⟨-, -, hy⟩ := key T hT
    linear_combination hy
  exact (mul_left_cancel₀ (two_ne_L Om) h2).symm

end IsogenyEstimate.V

namespace IsogenyEstimate.V.VeluTranslates

open Polynomial WeierstrassCurve.Affine

noncomputable section

variable {Om : Type} [Field Om] [CharZero Om] [DecidableEq Om] {L : Type} [Field L] [Algebra Om L]
  [DecidableEq L]

theorem notin_translate (l : Om) (C : AddSubgroup (Leg l).toAffine.Point)
    (S : ((Leg l).toAffine⁄L).Point) (hSC : ∀ T ∈ C, S ≠ bc l L T) (U : (Leg l).toAffine.Point)
    (hU : U ∈ C) : ∀ T ∈ C, S + bc l L U ≠ bc l L T := by
  intro T hT h
  apply hSC (T - U) (C.sub_mem hT hU)
  rw [map_sub, ← h, add_sub_cancel_right]

theorem X_at_eq (l : Om) (h0 : l ≠ 0) (h1 : l ≠ 1)
    (C : AddSubgroup (Leg l).toAffine.Point) [Finite C]
    (S : ((Leg l).toAffine⁄L).Point) (hSC : ∀ T ∈ C, S ≠ bc l L T) :
    RatFunc.eval (algebraMap Om L) (xc S) (VeluX₂ l C) =
      ∑ᶠ T ∈ (C : Set (Leg l).toAffine.Point), xc (S + bc l L T) -
        ∑ T ∈ (cstar_finite l C).toFinset, algebraMap Om L (xc T) := by
  rw [IsogenyEstimate.V.V1b_holds Om l h0 h1 C L S hSC, finsum_C_split l C (fun T => xc (S + bc l L T)),
    finsum_mem_eq_finite_toFinset_sum _ (cstar_finite l C), Finset.sum_sub_distrib]
  simp only [map_zero, add_zero]
  ring

end

end IsogenyEstimate.V.VeluTranslates

namespace IsogenyEstimate.V

open Polynomial WeierstrassCurve.Affine IsogenyEstimate.V.VeluTranslates

theorem V1d_holds : V1d := by
  intro Om _ _ _ l h0 h1 C _ L _ _ _ S hSC U hU
  have hS'C := notin_translate l C S hSC U hU
  have htr : ∀ {M : Type} [AddCommMonoid M] (g : ((Leg l).toAffine⁄L).Point → M),
      ∑ᶠ T ∈ (C : Set (Leg l).toAffine.Point), g (S + bc l L U + bc l L T) =
        ∑ᶠ T ∈ (C : Set (Leg l).toAffine.Point), g (S + bc l L T) := by
    intro M _ g
    have := finsum_C_translate l C U hU (fun T => g (S + bc l L T))
    simp only [map_add, ← add_assoc] at this
    exact this
  refine ⟨?_, ?_⟩
  · rw [X_at_eq l h0 h1 C _ hS'C, X_at_eq l h0 h1 C _ hSC,
      htr (fun P => xc P)]
  · rw [V1c_holds Om l h0 h1 C L _ hS'C, V1c_holds Om l h0 h1 C L _ hSC, htr (fun P => yc P)]

end IsogenyEstimate.V
