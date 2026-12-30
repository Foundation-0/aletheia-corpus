import Mathlib
import AbelianVarieties.IsogenyEstimate.Velu.Statements
import AbelianVarieties.IsogenyEstimate.Velu.RationalFunctionValues

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.V.VeluQuotientEquation

open Polynomial

noncomputable section

section Alg

variable {Om : Type} [Field Om]

local notation "alg" => algebraMap Om[X] (RatFunc Om)

theorem num_mul_eq (p q : Om[X]) (hq : q ≠ 0) :
    (alg p / alg q).num * q = p * (alg p / alg q).denom := by
  have h := RatFunc.num_div_denom (alg p / alg q)
  rw [div_eq_div_iff (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero _))
    (RatFunc.algebraMap_ne_zero hq)] at h
  rw [← map_mul, ← map_mul] at h
  exact IsFractionRing.injective Om[X] (RatFunc Om) h

theorem ratFunc_deriv_div_quotient_rule (p q : Om[X]) (hq : q ≠ 0) :
    IsogenyEstimate.ratFuncDeriv (alg p / alg q) = alg (derivative p * q - p * derivative q) / (alg q) ^ 2 := by
  set z := alg p / alg q
  have h1 := num_mul_eq p q hq
  have h2 := congrArg derivative h1
  simp only [derivative_mul] at h2
  have hd : z.denom ≠ 0 := RatFunc.denom_ne_zero _
  unfold IsogenyEstimate.ratFuncDeriv
  rw [div_eq_div_iff (pow_ne_zero _ (RatFunc.algebraMap_ne_zero hd))
    (pow_ne_zero _ (RatFunc.algebraMap_ne_zero hq))]
  simp only [← map_pow, ← map_mul]
  congr 1
  linear_combination (z.denom * q) * h2 - (derivative z.denom * q + z.denom * derivative q) * h1

theorem rep (z : RatFunc Om) : z = alg z.num / alg z.denom := (RatFunc.num_div_denom z).symm

theorem ratFuncDeriv_add' (x y : RatFunc Om) :
    IsogenyEstimate.ratFuncDeriv (x + y) = IsogenyEstimate.ratFuncDeriv x + IsogenyEstimate.ratFuncDeriv y := by
  have hx := RatFunc.denom_ne_zero x
  have hy := RatFunc.denom_ne_zero y
  have e : x + y = alg (x.num * y.denom + y.num * x.denom) / alg (x.denom * y.denom) := by
    conv_lhs => rw [rep x, rep y]
    rw [div_add_div _ _ (RatFunc.algebraMap_ne_zero hx) (RatFunc.algebraMap_ne_zero hy)]
    simp only [map_add, map_mul]
    ring
  have ex : IsogenyEstimate.ratFuncDeriv x = IsogenyEstimate.ratFuncDeriv (alg x.num / alg x.denom) := by rw [← rep x]
  have ey : IsogenyEstimate.ratFuncDeriv y = IsogenyEstimate.ratFuncDeriv (alg y.num / alg y.denom) := by rw [← rep y]
  rw [e, ex, ey, ratFunc_deriv_div_quotient_rule _ _ hx, ratFunc_deriv_div_quotient_rule _ _ hy, ratFunc_deriv_div_quotient_rule _ _ (mul_ne_zero hx hy)]
  have hx' := RatFunc.algebraMap_ne_zero hx
  have hy' := RatFunc.algebraMap_ne_zero hy
  simp only [derivative_mul, derivative_add, map_add, map_mul, map_sub]
  field_simp
  ring

theorem ratFuncDeriv_zero' : IsogenyEstimate.ratFuncDeriv (0 : RatFunc Om) = 0 := by
  simp [IsogenyEstimate.ratFuncDeriv]

def ratFuncDerivAddHom : RatFunc Om →+ RatFunc Om where
  toFun := IsogenyEstimate.ratFuncDeriv
  map_zero' := ratFuncDeriv_zero'
  map_add' := ratFuncDeriv_add'

theorem eval_rep {L : Type} [Field L] (φ : Om →+* L) (s : L) (r : RatFunc Om) (p q : Om[X])
    (hr : r * alg q = alg p) (hs : q.eval₂ φ s ≠ 0) :
    RatFunc.eval φ s r = p.eval₂ φ s / q.eval₂ φ s := by
  have hq : q ≠ 0 := by rintro rfl; simp at hs
  have hr' : r = alg p / alg q := by
    rw [eq_div_iff (RatFunc.algebraMap_ne_zero hq)]; exact hr
  have hdvd : r.denom ∣ q := (RatFunc.denom_dvd hq).mpr ⟨p, hr'⟩
  have hds : r.denom.eval₂ φ s ≠ 0 := fun h0 =>
    hs (Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero φ s hdvd h0)
  have h1 : r.num * q = p * r.denom := by rw [hr']; exact num_mul_eq p q hq
  unfold RatFunc.eval
  rw [div_eq_div_iff hds hs, ← eval₂_mul, ← eval₂_mul, h1]

end Alg

section Isog

variable {Om : Type} [Field Om] [CharZero Om] [DecidableEq Om]

local notation "alg" => algebraMap Om[X] (RatFunc Om)
local notation "algc" => algebraMap Om (RatFunc Om)

variable (l : Om) (C : AddSubgroup (IsogenyEstimate.Leg l).toAffine.Point) [Finite C]

theorem finite_nonzero_points_subgroup : (IsogenyEstimate.Cstar l C).Finite := (Set.toFinite (C : Set (IsogenyEstimate.Leg l).toAffine.Point)).sdiff

def NonzeroPointsFinset : Finset (IsogenyEstimate.Leg l).toAffine.Point := (finite_nonzero_points_subgroup l C).toFinset

theorem mem_FS {T : (IsogenyEstimate.Leg l).toAffine.Point} : T ∈ NonzeroPointsFinset l C ↔ T ∈ IsogenyEstimate.Cstar l C := by
  simp [NonzeroPointsFinset]

theorem Dn_eq : IsogenyEstimate.KernelXPolynomial l C = ∏ T ∈ NonzeroPointsFinset l C, (X - Polynomial.C (IsogenyEstimate.xc T)) := by
  unfold IsogenyEstimate.KernelXPolynomial NonzeroPointsFinset
  exact finprod_mem_eq_finite_toFinset_prod _ (finite_nonzero_points_subgroup l C)

theorem Dn_ne_zero : IsogenyEstimate.KernelXPolynomial l C ≠ 0 := by
  rw [Dn_eq]
  exact Finset.prod_ne_zero_iff.mpr fun T _ => X_sub_C_ne_zero _

theorem Dn_eval₂ {L : Type} [Field L] (φ : Om →+* L) (s : L) :
    (IsogenyEstimate.KernelXPolynomial l C).eval₂ φ s = ∏ T ∈ NonzeroPointsFinset l C, (s - φ (IsogenyEstimate.xc T)) := by
  rw [Dn_eq, eval₂_finsetProd]
  simp

def term (T : (IsogenyEstimate.Leg l).toAffine.Point) : RatFunc Om :=
  algc ((derivative (IsogenyEstimate.f l)).eval (IsogenyEstimate.xc T)) / (RatFunc.X - algc (IsogenyEstimate.xc T)) +
    2 * algc ((IsogenyEstimate.f l).eval (IsogenyEstimate.xc T)) / (RatFunc.X - algc (IsogenyEstimate.xc T)) ^ 2

theorem veluX_eq_X_add_sum : IsogenyEstimate.V.VeluX₂ l C = RatFunc.X + ∑ T ∈ NonzeroPointsFinset l C, term l T := by
  unfold IsogenyEstimate.V.VeluX₂ NonzeroPointsFinset
  rw [finsum_mem_eq_finite_toFinset_sum _ (finite_nonzero_points_subgroup l C)]
  rfl

theorem ratFunc_X_sub_C_eq_algebraMap (c : Om) : RatFunc.X - algc c = alg (X - Polynomial.C c) := by
  simp [RatFunc.algebraMap_X, RatFunc.algebraMap_C]

theorem X_sub_C_ne (c : Om) : RatFunc.X - algc c ≠ 0 := by
  rw [ratFunc_X_sub_C_eq_algebraMap]; exact RatFunc.algebraMap_ne_zero (X_sub_C_ne_zero c)

theorem term_deriv (a b c : Om) :
    IsogenyEstimate.ratFuncDeriv (algc a / (RatFunc.X - algc c) + 2 * algc b / (RatFunc.X - algc c) ^ 2) =
      -(algc a / (RatFunc.X - algc c) ^ 2 + 4 * algc b / (RatFunc.X - algc c) ^ 3) := by
  have hq : (X - Polynomial.C c) ^ 2 ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero c)
  have h0 : RatFunc.X - RatFunc.C c ≠ 0 := by
    have := X_sub_C_ne (Om := Om) c; simpa using this
  have e : algc a / (RatFunc.X - algc c) + 2 * algc b / (RatFunc.X - algc c) ^ 2 =
      alg (Polynomial.C a * (X - Polynomial.C c) + 2 * Polynomial.C b) /
        alg ((X - Polynomial.C c) ^ 2) := by
    simp only [map_add, map_mul, map_pow, map_sub, map_ofNat, RatFunc.algebraMap_C,
      RatFunc.algebraMap_X, RatFunc.algebraMap_eq_C]
    field_simp
  rw [e, ratFunc_deriv_div_quotient_rule _ _ hq]
  simp only [derivative_add, derivative_mul, derivative_C, derivative_sub, derivative_X,
    derivative_pow, derivative_ofNat, map_zero, map_one, map_add, map_mul, map_sub, map_pow, map_natCast, map_ofNat,
    RatFunc.algebraMap_C, RatFunc.algebraMap_X, RatFunc.algebraMap_eq_C]
  field_simp
  ring

theorem deriv_veluX_eq_sum : IsogenyEstimate.ratFuncDeriv (IsogenyEstimate.V.VeluX₂ l C) = 1 - ∑ T ∈ NonzeroPointsFinset l C,
    (algc ((derivative (IsogenyEstimate.f l)).eval (IsogenyEstimate.xc T)) / (RatFunc.X - algc (IsogenyEstimate.xc T)) ^ 2 +
      4 * algc ((IsogenyEstimate.f l).eval (IsogenyEstimate.xc T)) / (RatFunc.X - algc (IsogenyEstimate.xc T)) ^ 3) := by
  have h := map_sum (ratFuncDerivAddHom (Om := Om)) (term l) (NonzeroPointsFinset l C)
  have hX : IsogenyEstimate.ratFuncDeriv (RatFunc.X : RatFunc Om) = 1 := by
    rw [← RatFunc.algebraMap_X, IsogenyEstimate.ratFuncDeriv_algebraMap]; simp
  rw [veluX_eq_X_add_sum, ratFuncDeriv_add', hX]
  change 1 + ratFuncDerivAddHom (∑ T ∈ NonzeroPointsFinset l C, term l T) = _
  rw [h, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun T _ => ?_
  exact term_deriv _ _ _

theorem exists_Xv_mul_Dn_sq_eq_poly : ∃ N : Om[X], IsogenyEstimate.V.VeluX₂ l C * alg (IsogenyEstimate.KernelXPolynomial l C ^ 2) = alg N := by
  rw [veluX_eq_X_add_sum, add_mul]
  have hsum : ∃ p : Om[X], (∑ T ∈ NonzeroPointsFinset l C, term l T) * alg (IsogenyEstimate.KernelXPolynomial l C ^ 2) = alg p := by
    refine Finset.sum_induction _ (fun r => ∃ p : Om[X], r * alg (IsogenyEstimate.KernelXPolynomial l C ^ 2) = alg p)
      ?_ ?_ ?_
    · rintro r1 r2 ⟨p1, h1⟩ ⟨p2, h2⟩
      exact ⟨p1 + p2, by rw [add_mul, h1, h2, map_add]⟩
    · exact ⟨0, by simp⟩
    · intro T hT
      obtain ⟨q, hq⟩ : (X - Polynomial.C (IsogenyEstimate.xc T)) ∣ IsogenyEstimate.KernelXPolynomial l C := by
        rw [Dn_eq]; exact Finset.dvd_prod_of_mem _ hT
      refine ⟨Polynomial.C ((derivative (IsogenyEstimate.f l)).eval (IsogenyEstimate.xc T)) * (X - Polynomial.C (IsogenyEstimate.xc T)) * q ^ 2
        + 2 * Polynomial.C ((IsogenyEstimate.f l).eval (IsogenyEstimate.xc T)) * q ^ 2, ?_⟩
      have h0 : RatFunc.X - RatFunc.C (IsogenyEstimate.xc T) ≠ 0 := by
        have := X_sub_C_ne (Om := Om) (IsogenyEstimate.xc T); simpa using this
      rw [hq, term]
      simp only [map_add, map_mul, map_pow, map_sub, map_ofNat, RatFunc.algebraMap_C,
        RatFunc.algebraMap_X, RatFunc.algebraMap_eq_C]
      field_simp
  obtain ⟨p, hp⟩ := hsum
  refine ⟨X * IsogenyEstimate.KernelXPolynomial l C ^ 2 + p, ?_⟩
  rw [hp, map_add, map_mul, RatFunc.algebraMap_X]

def VeluEquationDefect : RatFunc Om :=
  alg (IsogenyEstimate.f l) * IsogenyEstimate.ratFuncDeriv (IsogenyEstimate.V.VeluX₂ l C) ^ 2 - aeval (IsogenyEstimate.V.VeluX₂ l C) (IsogenyEstimate.g l C)

theorem g_eval₂ {L : Type} [Field L] (φ : Om →+* L) (z : L) :
    (IsogenyEstimate.g l C).eval₂ φ z = z ^ 3 + φ (IsogenyEstimate.a2 l) * z ^ 2 + φ (l - 5 * IsogenyEstimate.t1 l C) * z +
      φ (-4 * IsogenyEstimate.a2 l * IsogenyEstimate.t1 l C - 7 * IsogenyEstimate.t2 l C) := by
  simp [IsogenyEstimate.g]

theorem g_aeval (z : RatFunc Om) :
    aeval z (IsogenyEstimate.g l C) = z ^ 3 + algc (IsogenyEstimate.a2 l) * z ^ 2 + algc (l - 5 * IsogenyEstimate.t1 l C) * z +
      algc (-4 * IsogenyEstimate.a2 l * IsogenyEstimate.t1 l C - 7 * IsogenyEstimate.t2 l C) := by
  simp [IsogenyEstimate.g]

def QuotientRuleNumerator (N E : Om[X]) : Om[X] := derivative N * E - N * derivative E

def Aof (N E : Om[X]) : Om[X] :=
  IsogenyEstimate.f l * QuotientRuleNumerator N E ^ 2 -
    (N ^ 3 + Polynomial.C (IsogenyEstimate.a2 l) * N ^ 2 * E + Polynomial.C (l - 5 * IsogenyEstimate.t1 l C) * N * E ^ 2 +
      Polynomial.C (-4 * IsogenyEstimate.a2 l * IsogenyEstimate.t1 l C - 7 * IsogenyEstimate.t2 l C) * E ^ 3) * E

theorem reps : ∃ N : Om[X],
    IsogenyEstimate.V.VeluX₂ l C * alg (IsogenyEstimate.KernelXPolynomial l C ^ 2) = alg N ∧
    IsogenyEstimate.ratFuncDeriv (IsogenyEstimate.V.VeluX₂ l C) * alg ((IsogenyEstimate.KernelXPolynomial l C ^ 2) ^ 2) = alg (QuotientRuleNumerator N (IsogenyEstimate.KernelXPolynomial l C ^ 2)) ∧
    VeluEquationDefect l C * alg ((IsogenyEstimate.KernelXPolynomial l C ^ 2) ^ 4) = alg (Aof l C N (IsogenyEstimate.KernelXPolynomial l C ^ 2)) := by
  obtain ⟨N, hN⟩ := exists_Xv_mul_Dn_sq_eq_poly l C
  have hE0 : IsogenyEstimate.KernelXPolynomial l C ^ 2 ≠ 0 := pow_ne_zero _ (Dn_ne_zero l C)
  generalize IsogenyEstimate.KernelXPolynomial l C ^ 2 = E at hN hE0 ⊢
  have hE0' : alg E ≠ 0 := RatFunc.algebraMap_ne_zero hE0
  have hX : IsogenyEstimate.V.VeluX₂ l C = alg N / alg E := by rw [eq_div_iff hE0']; exact hN
  have hXd : IsogenyEstimate.ratFuncDeriv (IsogenyEstimate.V.VeluX₂ l C) = alg (QuotientRuleNumerator N E) / (alg E) ^ 2 := by
    rw [hX, ratFunc_deriv_div_quotient_rule _ _ hE0]; rfl
  refine ⟨N, hN, ?_, ?_⟩
  · rw [hXd, (algebraMap Om[X] (RatFunc Om)).map_pow]; field_simp
  · rw [VeluEquationDefect, g_aeval, hXd, hX, Aof]
    simp only [RingHom.map_pow, RingHom.map_mul, RingHom.map_add, RingHom.map_sub, RatFunc.algebraMap_C,
      RatFunc.algebraMap_eq_C]
    field_simp

theorem eval_velu_equation_defect {L : Type} [Field L] (φ : Om →+* L) (s : L) (hs : (IsogenyEstimate.KernelXPolynomial l C).eval₂ φ s ≠ 0) :
    RatFunc.eval φ s (VeluEquationDefect l C) = (IsogenyEstimate.f l).eval₂ φ s * (RatFunc.eval φ s (IsogenyEstimate.ratFuncDeriv (IsogenyEstimate.V.VeluX₂ l C))) ^ 2 -
      (IsogenyEstimate.g l C).eval₂ φ (RatFunc.eval φ s (IsogenyEstimate.V.VeluX₂ l C)) := by
  obtain ⟨N, hN, hN2, hA⟩ := reps l C
  have hE : (IsogenyEstimate.KernelXPolynomial l C ^ 2).eval₂ φ s ≠ 0 := by rw [eval₂_pow]; exact pow_ne_zero _ hs
  have hE2 : ((IsogenyEstimate.KernelXPolynomial l C ^ 2) ^ 2).eval₂ φ s ≠ 0 := by rw [eval₂_pow]; exact pow_ne_zero _ hE
  have hE4 : ((IsogenyEstimate.KernelXPolynomial l C ^ 2) ^ 4).eval₂ φ s ≠ 0 := by rw [eval₂_pow]; exact pow_ne_zero _ hE
  rw [eval_rep φ s _ _ _ hN hE, eval_rep φ s _ _ _ hN2 hE2, eval_rep φ s _ _ _ hA hE4, g_eval₂]
  generalize IsogenyEstimate.KernelXPolynomial l C ^ 2 = E at hE hE2 hE4 ⊢
  simp only [Aof, eval₂_sub, eval₂_mul, eval₂_add, eval₂_pow, eval₂_C] at hE2 hE4 ⊢
  field_simp

end Isog


section Val

variable {Om : Type} [Field Om] {L : Type} [Field L] [Algebra Om L]
  {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (w : Valuation L Γ)

local notation "am" => algebraMap Om L

theorem valuation_const_le_one₄ (hw : ∀ c : Om, c ≠ 0 → w (am c) = 1) (c : Om) : w (am c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (hw c hc).le

theorem mul_lt_one' {x y : Γ} (hx : x ≤ 1) (hy : y < 1) : x * y < 1 :=
  lt_of_le_of_lt (mul_le_of_le_one_left' hx) hy

theorem valuation_eval_le_one₂ (hw : ∀ c : Om, c ≠ 0 → w (am c) = 1) (p : Om[X]) {a : L} (ha : w a ≤ 1) :
    w (p.eval₂ am a) ≤ 1 := by
  rw [eval₂_eq_sum_range]
  refine Valuation.map_sum_le w fun i _ => ?_
  rw [map_mul, map_pow]
  exact mul_le_one' (valuation_const_le_one₄ w hw _) (pow_le_one' ha i)

theorem dif (hw : ∀ c : Om, c ≠ 0 → w (am c) = 1) (p : Om[X]) {a b : L} (ha : w a ≤ 1)
    (hb : w b ≤ 1) (hab : w (a - b) < 1) : w (p.eval₂ am a - p.eval₂ am b) < 1 := by
  rw [eval₂_eq_sum_range, eval₂_eq_sum_range, ← Finset.sum_sub_distrib]
  refine Valuation.map_sum_lt w one_ne_zero fun i _ => ?_
  rw [← mul_sub, ← geom_sum₂_mul, map_mul, map_mul]
  refine mul_lt_one' (valuation_const_le_one₄ w hw _) (mul_lt_one' ?_ hab)
  refine Valuation.map_sum_le w fun j _ => ?_
  rw [map_mul, map_pow, map_pow]
  exact mul_le_one' (pow_le_one' ha _) (pow_le_one' hb _)

theorem big_of_small {ε : L} (hε : w ε < 1) (hε0 : ε ≠ 0) : 1 < w ε⁻¹ := by
  by_contra h
  rw [not_lt] at h
  have : w ε⁻¹ * w ε < 1 := mul_lt_one' h hε
  rw [← map_mul, inv_mul_cancel₀ hε0, map_one] at this
  exact lt_irrefl _ this

theorem growth (hw : ∀ c : Om, c ≠ 0 → w (am c) = 1) {ε : L} (hε : w ε < 1) (hε0 : ε ≠ 0)
    (p : Om[X]) (hp : p ≠ 0) : 1 ≤ w (p.eval₂ am ε⁻¹) := by
  let _ : Invertible ε⁻¹ := invertibleOfNonzero (inv_ne_zero hε0)
  have h1 := eval₂_reverse_mul_pow am ε⁻¹ p
  rw [invOf_eq_inv, inv_inv] at h1
  have hlc : w (am p.leadingCoeff) = 1 := hw _ (leadingCoeff_ne_zero.mpr hp)
  have h2 : w (p.reverse.eval₂ am ε) = 1 := by
    have hd := dif w hw p.reverse (a := ε) (b := 0) hε.le (by simp) (by simpa using hε)
    rw [eval₂_at_zero, coeff_zero_reverse] at hd
    rw [Valuation.map_eq_of_sub_lt w (by rw [hlc]; exact hd), hlc]
  rw [← h1, map_mul, h2, one_mul, map_pow]
  exact one_le_pow₀ (big_of_small w hε hε0).le

theorem exists_val {M : Type} [Field M] (ι : RatFunc Om →+* M) :
    ∃ V : ValuationSubring M, (∀ c : Om, c ≠ 0 → V.valuation (ι (algebraMap Om (RatFunc Om) c)) = 1) ∧
      V.valuation (ι RatFunc.X) < 1 := by
  classical
  set v0 := (Polynomial.idealX Om).valuation (RatFunc Om) with hv0
  set R0 := v0.valuationSubring
  have hmem : ∀ p : Om[X], algebraMap Om[X] (RatFunc Om) p ∈ R0 := fun p => by
    rw [Valuation.mem_valuationSubring_iff]
    exact (Polynomial.idealX Om).valuation_le_one p
  have hX : v0 RatFunc.X < 1 := by
    rw [← RatFunc.algebraMap_X, IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem]
    exact Ideal.mem_span_singleton_self _
  let fR : R0 →+* M := ι.comp R0.subtype
  obtain ⟨V, hV, hloc⟩ := IsLocalRing.exists_factor_valuationRing fR
  refine ⟨V, fun c hc => ?_, ?_⟩
  · have h1 : ∀ c : Om, V.valuation (ι (algebraMap Om (RatFunc Om) c)) ≤ 1 := fun c => by
      rw [ValuationSubring.valuation_le_one_iff]
      have := hV ⟨_, hmem (Polynomial.C c)⟩
      simpa [fR, RatFunc.algebraMap_C] using this
    have h2 := h1 c⁻¹
    have h3 : V.valuation (ι (algebraMap Om (RatFunc Om) c)) *
        V.valuation (ι (algebraMap Om (RatFunc Om) c⁻¹)) = 1 := by
      rw [← map_mul, ← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one, map_one]
    by_contra hne
    have : V.valuation (ι (algebraMap Om (RatFunc Om) c)) < 1 := lt_of_le_of_ne (h1 c) hne
    have h4 := mul_lt_one' h2 this
    rw [mul_comm, h3] at h4
    exact lt_irrefl _ h4
  · have hXm : algebraMap Om[X] (RatFunc Om) Polynomial.X ∈ R0 := hmem _
    set x0 : R0 := ⟨_, hXm⟩
    have hnu : ¬ IsUnit x0 := by
      intro hu
      obtain ⟨b, hb⟩ := hu.exists_right_inv
      have hb' : (RatFunc.X : RatFunc Om) * (b : RatFunc Om) = 1 := by
        have := congrArg Subtype.val hb; simpa [x0, RatFunc.algebraMap_X] using this
      have hbv : v0 b ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).mp b.2
      have h5 := mul_lt_one' hbv hX
      rw [mul_comm, ← map_mul, hb', map_one] at h5
      exact lt_irrefl _ h5
    have hnu' : ¬ IsUnit (fR.codRestrict V.toSubring hV x0) := fun h => hnu (hloc.map_nonunit _ h)
    have h6 := (V.valuation_lt_one_iff (fR.codRestrict V.toSubring hV x0)).mp hnu'
    simpa [fR, x0, RatFunc.algebraMap_X] using h6

end Val

section Est

variable {Om : Type} [Field Om] [CharZero Om] [DecidableEq Om] {L : Type} [Field L] [Algebra Om L]
  {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (w : Valuation L Γ)

local notation "am" => algebraMap Om L

theorem mem_I (hw : ∀ c : Om, c ≠ 0 → w (am c) = 1) (c : Om) : am c ∈ w.integer :=
  valuation_const_le_one₄ w hw c

theorem inv_sub_eq {ε c : L} (hε0 : ε ≠ 0) (hc : 1 - c * ε ≠ 0) :
    (ε⁻¹ - c)⁻¹ = ε * (1 - c * ε)⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  rw [mul_comm c ε] at hc
  field_simp

theorem u_val {ε c : L} (hε : w ε < 1) (hc : w c ≤ 1) : w (1 - c * ε) = 1 :=
  Valuation.map_one_sub_of_lt w (by rw [map_mul]; exact mul_lt_one' hc hε)

theorem valuation_sum_abscissa_sub_lt_one (hw : ∀ c : Om, c ≠ 0 → w (am c) = 1) (l : Om) {ε : L} (hε : w ε < 1)
    (hε0 : ε ≠ 0) {c d η xp : L} (hc : w c ≤ 1) (hd : w d ≤ 1)
    (hη : η ^ 2 = ε⁻¹ * (ε⁻¹ - 1) * (ε⁻¹ - am l)) (hd2 : d ^ 2 = c * (c - 1) * (c - am l))
    (hxp : xp = ((η - d) / (ε⁻¹ - c)) ^ 2 - am (IsogenyEstimate.a2 l) - ε⁻¹ - c) : w (xp - c) < 1 := by
  have hu1 := u_val w hε hc
  have hu0 : 1 - c * ε ≠ 0 := fun h => by rw [h, map_zero] at hu1; exact zero_ne_one hu1
  set t := (ε⁻¹ - c)⁻¹ with ht
  have hs0 : ε⁻¹ - c ≠ 0 := by
    intro h; apply hu0
    have h' : c = ε⁻¹ := by linear_combination -h
    rw [h', inv_mul_cancel₀ hε0, sub_self]
  have hts : (ε⁻¹ - c) * t = 1 := mul_inv_cancel₀ hs0
  have htv : w t < 1 := by
    rw [ht, inv_sub_eq hε0 hu0, map_mul, map_inv₀, hu1, inv_one, mul_one]; exact hε
  have hl : w (am l) ≤ 1 := valuation_const_le_one₄ w hw l
  have ha2 : am (IsogenyEstimate.a2 l) = -(1 + am l) := by simp [IsogenyEstimate.a2]
  set A' := 3 * c ^ 2 - 2 * (1 + am l) * c + am l
  set B' := c * (c - 1) * (c - am l)
  have hA' : w A' ≤ 1 := by
    have : A' ∈ w.integer := by
      apply_rules [Subring.add_mem, Subring.sub_mem, Subring.mul_mem, Subring.pow_mem,
        Subring.one_mem, ofNat_mem]
    exact this
  have hB' : w B' ≤ 1 := by
    have : B' ∈ w.integer := by
      apply_rules [Subring.add_mem, Subring.sub_mem, Subring.mul_mem, Subring.pow_mem,
        Subring.one_mem, ofNat_mem]
    exact this
  have key : xp - c = A' * t + 2 * B' * t ^ 2 - 2 * d * (η * t ^ 2) := by
    rw [hxp, div_eq_mul_inv, ← ht, ha2]
    linear_combination t ^ 2 * hη + t ^ 2 * hd2 +
      ((ε⁻¹ - c) * ((ε⁻¹ - c) * t + 1) + (3 * c - (1 + am l)) * ((ε⁻¹ - c) * t + 1) + A' * t) * hts
  have hsq : (η * t ^ 2) ^ 2 = t + (3 * c - (1 + am l)) * t ^ 2 + A' * t ^ 3 + B' * t ^ 4 := by
    rw [mul_pow, hη]
    linear_combination (t * (((ε⁻¹ - c) * t) ^ 2 + (ε⁻¹ - c) * t + 1) +
      (3 * c - (1 + am l)) * t ^ 2 * ((ε⁻¹ - c) * t + 1) + A' * t ^ 3) * hts
  have ht2 : w (t ^ 2) < 1 := by rw [pow_two, map_mul]; exact mul_lt_one' htv.le htv
  have ht3 : w (t ^ 3) < 1 := by rw [pow_succ, map_mul]; exact mul_lt_one' ht2.le htv
  have ht4 : w (t ^ 4) < 1 := by rw [pow_succ, map_mul]; exact mul_lt_one' ht3.le htv
  have hηt : w (η * t ^ 2) < 1 := by
    by_contra h
    rw [not_lt] at h
    have h1 : 1 ≤ w ((η * t ^ 2) ^ 2) := by rw [map_pow]; exact one_le_pow₀ h
    have h2 : w ((η * t ^ 2) ^ 2) < 1 := by
      rw [hsq]
      refine Valuation.map_add_lt w (Valuation.map_add_lt w (Valuation.map_add_lt w htv ?_) ?_) ?_
      · rw [map_mul]; exact mul_lt_one' (by
          have : 3 * c - (1 + am l) ∈ w.integer := by
            apply_rules [Subring.add_mem, Subring.sub_mem, Subring.mul_mem, Subring.one_mem, ofNat_mem]
          exact this) ht2
      · rw [map_mul]; exact mul_lt_one' hA' ht3
      · rw [map_mul]; exact mul_lt_one' hB' ht4
    exact absurd h1 (not_le.mpr h2)
  have h2B : w (2 * B') ≤ 1 := by
    have : 2 * B' ∈ w.integer := Subring.mul_mem _ (ofNat_mem _ 2) hB'
    exact this
  have h2d : w (2 * d) ≤ 1 := by
    have : 2 * d ∈ w.integer := Subring.mul_mem _ (ofNat_mem _ 2) hd
    exact this
  rw [key]
  refine lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt (Valuation.map_add_lt w ?_ ?_) ?_)
  · rw [map_mul]; exact mul_lt_one' hA' htv
  · rw [map_mul]; exact mul_lt_one' h2B ht2
  · rw [map_mul]; exact mul_lt_one' h2d hηt

end Est

theorem poly_id {L : Type} [Field L] (e T1 T2 r1 r2 lL : L) (he : e ≠ 0) :
    e⁻¹ * (e⁻¹ - 1) * (e⁻¹ - lL) * (1 - (T1 * e ^ 2 + 2 * T2 * e ^ 3 + e ^ 4 * r2)) ^ 2 -
      ((e⁻¹ * (1 + T1 * e ^ 2 + T2 * e ^ 3 + e ^ 4 * r1)) ^ 3 +
        -(1 + lL) * (e⁻¹ * (1 + T1 * e ^ 2 + T2 * e ^ 3 + e ^ 4 * r1)) ^ 2 +
        (lL - 5 * T1) * (e⁻¹ * (1 + T1 * e ^ 2 + T2 * e ^ 3 + e ^ 4 * r1)) +
        (-4 * -(1 + lL) * T1 - 7 * T2)) = e * (-2 * r2 - 3 * r1 + 2 * (1 + lL) * (2 * T2 + r2 * e) + 2 * (1 + lL) * (T2 + r1 * e) -
        2 * lL * (T1 + 2 * T2 * e + r2 * e ^ 2) +
        (T1 + 2 * T2 * e + r2 * e ^ 2) ^ 2 * (1 - (1 + lL) * e + lL * e ^ 2) -
        3 * (T1 + T2 * e + r1 * e ^ 2) ^ 2 - e ^ 2 * (T1 + T2 * e + r1 * e ^ 2) ^ 3 +
        (1 + lL) * e * (T1 + T2 * e + r1 * e ^ 2) ^ 2 - (lL - 5 * T1) * (T1 + T2 * e + r1 * e ^ 2)) := by
  field_simp
  ring

theorem velu_cubic_expression_mem_subring {L : Type} [Field L] (S : Subring L) {e T1 T2 r1 r2 lL : L} (he : e ∈ S) (h1 : T1 ∈ S)
    (h2 : T2 ∈ S) (hr1 : r1 ∈ S) (hr2 : r2 ∈ S) (hl : lL ∈ S) : (-2 * r2 - 3 * r1 + 2 * (1 + lL) * (2 * T2 + r2 * e) + 2 * (1 + lL) * (T2 + r1 * e) -
        2 * lL * (T1 + 2 * T2 * e + r2 * e ^ 2) +
        (T1 + 2 * T2 * e + r2 * e ^ 2) ^ 2 * (1 - (1 + lL) * e + lL * e ^ 2) -
        3 * (T1 + T2 * e + r1 * e ^ 2) ^ 2 - e ^ 2 * (T1 + T2 * e + r1 * e ^ 2) ^ 3 +
        (1 + lL) * e * (T1 + T2 * e + r1 * e ^ 2) ^ 2 - (lL - 5 * T1) * (T1 + T2 * e + r1 * e ^ 2)) ∈ S := by
  have n2 : (2 : L) ∈ S := ofNat_mem S 2
  have n3 : (3 : L) ∈ S := ofNat_mem S 3
  have n5 : (5 : L) ∈ S := ofNat_mem S 5
  have hp : T1 + T2 * e + r1 * e ^ 2 ∈ S := by
    refine S.add_mem (S.add_mem h1 (S.mul_mem h2 he)) (S.mul_mem hr1 (S.pow_mem he 2))
  have hq : T1 + 2 * T2 * e + r2 * e ^ 2 ∈ S := by
    refine S.add_mem (S.add_mem h1 (S.mul_mem (S.mul_mem n2 h2) he)) (S.mul_mem hr2 (S.pow_mem he 2))
  have hl1 : 1 + lL ∈ S := S.add_mem S.one_mem hl
  generalize T1 + T2 * e + r1 * e ^ 2 = p at hp ⊢
  generalize T1 + 2 * T2 * e + r2 * e ^ 2 = q at hq ⊢
  generalize 1 + lL = m at hl1 ⊢
  apply_rules (maxDepth := 100) [Subring.add_mem, Subring.sub_mem, Subring.mul_mem, Subring.pow_mem,
    Subring.one_mem, Subring.neg_mem]

section Est2

variable {Om : Type} [Field Om] [CharZero Om] [DecidableEq Om] {L : Type} [Field L] [Algebra Om L]
  {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (w : Valuation L Γ)

local notation "am" => algebraMap Om L

variable (l : Om) (C : AddSubgroup (IsogenyEstimate.Leg l).toAffine.Point) [Finite C]

theorem sum_derivative_eval_eq_t1 : ∑ T ∈ NonzeroPointsFinset l C, am ((derivative (IsogenyEstimate.f l)).eval (IsogenyEstimate.xc T)) = am (IsogenyEstimate.t1 l C) := by
  rw [IsogenyEstimate.t1, finsum_mem_eq_finite_toFinset_sum _ (finite_nonzero_points_subgroup l C), map_sum]; rfl

theorem sum_velu_terms_eq_t2 : ∑ T ∈ NonzeroPointsFinset l C, (am (IsogenyEstimate.xc T) * am ((derivative (IsogenyEstimate.f l)).eval (IsogenyEstimate.xc T)) +
    2 * am ((IsogenyEstimate.f l).eval (IsogenyEstimate.xc T))) = am (IsogenyEstimate.t2 l C) := by
  rw [IsogenyEstimate.t2, finsum_mem_eq_finite_toFinset_sum _ (finite_nonzero_points_subgroup l C), map_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  simp only [map_add, map_mul, map_ofNat]
  ring

theorem valuation_velu_equation_defect_lt_one (hw : ∀ c : Om, c ≠ 0 → w (am c) = 1) {ε : L} (hε : w ε < 1) (hε0 : ε ≠ 0)
    {Xval Xdval : L}
    (hX : Xval = ε⁻¹ + ∑ T ∈ NonzeroPointsFinset l C, (am ((derivative (IsogenyEstimate.f l)).eval (IsogenyEstimate.xc T)) / (ε⁻¹ - am (IsogenyEstimate.xc T)) +
      2 * am ((IsogenyEstimate.f l).eval (IsogenyEstimate.xc T)) / (ε⁻¹ - am (IsogenyEstimate.xc T)) ^ 2))
    (hXd : Xdval = 1 - ∑ T ∈ NonzeroPointsFinset l C, (am ((derivative (IsogenyEstimate.f l)).eval (IsogenyEstimate.xc T)) / (ε⁻¹ - am (IsogenyEstimate.xc T)) ^ 2 +
      4 * am ((IsogenyEstimate.f l).eval (IsogenyEstimate.xc T)) / (ε⁻¹ - am (IsogenyEstimate.xc T)) ^ 3)) :
    w ((IsogenyEstimate.f l).eval₂ am ε⁻¹ * Xdval ^ 2 - (IsogenyEstimate.g l C).eval₂ am Xval) < 1 := by
  set A : (IsogenyEstimate.Leg l).toAffine.Point → L := fun T => am ((derivative (IsogenyEstimate.f l)).eval (IsogenyEstimate.xc T)) with hA
  set B : (IsogenyEstimate.Leg l).toAffine.Point → L := fun T => am ((IsogenyEstimate.f l).eval (IsogenyEstimate.xc T)) with hB
  set c : (IsogenyEstimate.Leg l).toAffine.Point → L := fun T => am (IsogenyEstimate.xc T) with hc
  set u : (IsogenyEstimate.Leg l).toAffine.Point → L := fun T => (1 - c T * ε)⁻¹ with hu
  have hcI : ∀ T, c T ∈ w.integer := fun T => mem_I w hw _
  have hAI : ∀ T, A T ∈ w.integer := fun T => mem_I w hw _
  have hBI : ∀ T, B T ∈ w.integer := fun T => mem_I w hw _
  have hu1 : ∀ T, w (1 - c T * ε) = 1 := fun T => u_val w hε (hcI T)
  have hu0 : ∀ T, 1 - c T * ε ≠ 0 := fun T h => by
    have := hu1 T; rw [h, map_zero] at this; exact zero_ne_one this
  have huu : ∀ T, u T * (1 - c T * ε) = 1 := fun T => inv_mul_cancel₀ (hu0 T)
  have huI : ∀ T, u T ∈ w.integer := fun T => by
    show w (u T) ≤ 1
    rw [hu, map_inv₀, hu1, inv_one]
  have hinv : ∀ T, (ε⁻¹ - c T)⁻¹ = ε * u T := fun T => inv_sub_eq hε0 (hu0 T)
  set r : (IsogenyEstimate.Leg l).toAffine.Point → L :=
    fun T => A T * c T ^ 2 * u T + 2 * B T * c T * u T * (1 + u T) with hr
  set q : (IsogenyEstimate.Leg l).toAffine.Point → L :=
    fun T => A T * c T ^ 2 * u T * (u T + 2) + 4 * B T * c T * u T * (u T ^ 2 + u T + 1) with hq
  have pt1 : ∀ T, ε * (A T / (ε⁻¹ - c T) + 2 * B T / (ε⁻¹ - c T) ^ 2) =
      A T * ε ^ 2 + (c T * A T + 2 * B T) * ε ^ 3 + ε ^ 4 * r T := fun T => by
    rw [div_eq_mul_inv, div_eq_mul_inv, ← inv_pow, hinv]
    linear_combination (A T * ε ^ 2 * (1 + c T * ε) + 2 * B T * ε ^ 3 * (u T + 1)) * huu T
  have pt2 : ∀ T, A T / (ε⁻¹ - c T) ^ 2 + 4 * B T / (ε⁻¹ - c T) ^ 3 =
      A T * ε ^ 2 + (2 * (c T * A T + 2 * B T)) * ε ^ 3 + ε ^ 4 * q T := fun T => by
    rw [div_eq_mul_inv, div_eq_mul_inv, ← inv_pow, ← inv_pow, hinv]
    linear_combination (A T * ε ^ 2 * (u T * (1 + c T * ε) + 1 + 2 * c T * ε) +
      4 * B T * ε ^ 3 * (u T ^ 2 + u T + 1)) * huu T
  set ρ1 := ∑ T ∈ NonzeroPointsFinset l C, r T
  set ρ2 := ∑ T ∈ NonzeroPointsFinset l C, q T
  have hρ1 : ρ1 ∈ w.integer := Subring.sum_mem _ fun T _ => by
    show r T ∈ w.integer
    apply_rules [Subring.add_mem, Subring.sub_mem, Subring.mul_mem, Subring.pow_mem,
      Subring.one_mem, ofNat_mem, hAI, hBI, hcI, huI]
  have hρ2 : ρ2 ∈ w.integer := Subring.sum_mem _ fun T _ => by
    show q T ∈ w.integer
    apply_rules [Subring.add_mem, Subring.sub_mem, Subring.mul_mem, Subring.pow_mem,
      Subring.one_mem, ofNat_mem, hAI, hBI, hcI, huI]
  have e1 : ∑ T ∈ NonzeroPointsFinset l C, A T = am (IsogenyEstimate.t1 l C) := sum_derivative_eval_eq_t1 l C
  have e2 : ∑ T ∈ NonzeroPointsFinset l C, (c T * A T + 2 * B T) = am (IsogenyEstimate.t2 l C) := sum_velu_terms_eq_t2 l C
  have hXa : Xval = ε⁻¹ * (1 + am (IsogenyEstimate.t1 l C) * ε ^ 2 + am (IsogenyEstimate.t2 l C) * ε ^ 3 + ε ^ 4 * ρ1) := by
    have h1 : ε * Xval = 1 + am (IsogenyEstimate.t1 l C) * ε ^ 2 + am (IsogenyEstimate.t2 l C) * ε ^ 3 + ε ^ 4 * ρ1 := by
      rw [hX, mul_add, mul_inv_cancel₀ hε0, Finset.mul_sum]
      rw [Finset.sum_congr rfl fun T _ => pt1 T, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, e1, e2]
      ring
    rw [← h1]; field_simp
  have hXda : Xdval = 1 - (am (IsogenyEstimate.t1 l C) * ε ^ 2 + 2 * am (IsogenyEstimate.t2 l C) * ε ^ 3 + ε ^ 4 * ρ2) := by
    rw [hXd, Finset.sum_congr rfl fun T _ => pt2 T, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum, e1, e2]
  have hf : (IsogenyEstimate.f l).eval₂ am ε⁻¹ = ε⁻¹ * (ε⁻¹ - 1) * (ε⁻¹ - am l) := by simp [IsogenyEstimate.f]
  have h2 : am (IsogenyEstimate.a2 l) = -(1 + am l) := by simp [IsogenyEstimate.a2]
  have h3 : am (l - 5 * IsogenyEstimate.t1 l C) = am l - 5 * am (IsogenyEstimate.t1 l C) := by
    simp only [map_sub, map_mul, map_ofNat]
  have h4 : am (-4 * IsogenyEstimate.a2 l * IsogenyEstimate.t1 l C - 7 * IsogenyEstimate.t2 l C) =
      -4 * -(1 + am l) * am (IsogenyEstimate.t1 l C) - 7 * am (IsogenyEstimate.t2 l C) := by
    simp only [map_sub, map_mul, map_neg, map_add, map_one, map_ofNat, IsogenyEstimate.a2]
  rw [g_eval₂, hf, h2, h3, h4, hXa, hXda, poly_id _ _ _ _ _ _ hε0, map_mul, mul_comm]
  refine mul_lt_one' ?_ hε
  have hT1 : am (IsogenyEstimate.t1 l C) ∈ w.integer := mem_I w hw _
  have hT2 : am (IsogenyEstimate.t2 l C) ∈ w.integer := mem_I w hw _
  have hlL : am l ∈ w.integer := mem_I w hw _
  have hεI : ε ∈ w.integer := hε.le
  generalize am (IsogenyEstimate.t1 l C) = T1 at hT1 ⊢
  generalize am (IsogenyEstimate.t2 l C) = T2 at hT2 ⊢
  generalize am l = lL at hlL ⊢
  generalize ρ1 = r1 at hρ1 ⊢
  generalize ρ2 = r2 at hρ2 ⊢
  generalize ε = e at hεI ⊢
  exact velu_cubic_expression_mem_subring w.integer hεI hT1 hT2 hρ1 hρ2 hlL

end Est2


section Main

variable {Om : Type} [Field Om] [CharZero Om] [DecidableEq Om]

open WeierstrassCurve WeierstrassCurve.Affine

theorem bc_some_eq_some_algebraMap (l : Om) (L : Type) [Field L] [Algebra Om L] [DecidableEq L] {x y : Om}
    (h : (IsogenyEstimate.Leg l).toAffine.Nonsingular x y) :
    ∃ h', IsogenyEstimate.V.bc l L (Point.some x y h) = Point.some (algebraMap Om L x) (algebraMap Om L y) h' :=
  ⟨_, rfl⟩

theorem leg_equation_iff (l : Om) {L : Type} [Field L] [Algebra Om L] (x y : L) :
    ((IsogenyEstimate.Leg l).toAffine⁄L).Equation x y ↔ y ^ 2 = (IsogenyEstimate.f l).eval₂ (algebraMap Om L) x := by
  rw [equation_iff]
  simp only [IsogenyEstimate.Leg, IsogenyEstimate.a2, IsogenyEstimate.f, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁,
    WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆,
    eval₂_mul, eval₂_sub, eval₂_X, eval₂_C, eval₂_one, map_zero, map_neg, map_add, map_one]
  constructor <;> intro h <;> linear_combination h

theorem Rm_eq_zero_of_finite (hV1d : IsogenyEstimate.V.V1d) (l : Om) (hl0 : l ≠ 0) (hl1 : l ≠ 1)
    (C : AddSubgroup (IsogenyEstimate.Leg l).toAffine.Point) [Finite C] : VeluEquationDefect l C = 0 := by
  classical
  let L := AlgebraicClosure (RatFunc Om)
  obtain ⟨V, hVc, hVX⟩ := exists_val (algebraMap (RatFunc Om) L)
  set w := V.valuation
  have hw : ∀ c : Om, c ≠ 0 → w (algebraMap Om L c) = 1 := fun c hc => by
    rw [IsScalarTower.algebraMap_apply Om (RatFunc Om) L]; exact hVc c hc
  set ε : L := algebraMap (RatFunc Om) L RatFunc.X with hεdef
  have hε : w ε < 1 := hVX
  have hε0 : ε ≠ 0 := by
    rw [hεdef]; exact (_root_.map_ne_zero _).mpr RatFunc.X_ne_zero
  have hξbig : 1 < w ε⁻¹ := big_of_small w hε hε0
  have hξc : ∀ c : Om, ε⁻¹ ≠ algebraMap Om L c := fun c h => by
    have := valuation_const_le_one₄ w hw c; rw [← h] at this; exact absurd hξbig (not_lt.mpr this)
  have hinj : ∀ p : Om[X], p ≠ 0 → p.eval₂ (algebraMap Om L) ε⁻¹ ≠ 0 := fun p hp h => by
    have := growth w hw hε hε0 p hp
    rw [h, map_zero] at this
    exact absurd this (not_le.mpr zero_lt_one)
  have hφ : nonZeroDivisors Om[X] ≤ (nonZeroDivisors L).comap (Polynomial.aeval ε⁻¹ : Om[X] →ₐ[Om] L) := fun p hp => by
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero, aeval_def]
    exact hinj p (nonZeroDivisors.ne_zero hp)
  set φ := RatFunc.liftAlgHom (Polynomial.aeval ε⁻¹ : Om[X] →ₐ[Om] L) hφ
  have hev : ∀ r, RatFunc.eval (algebraMap Om L) ε⁻¹ r = φ r := fun r => by
    rw [RatFunc.liftAlgHom_apply, RatFunc.eval, aeval_def, aeval_def]
  have hφX : φ RatFunc.X = ε⁻¹ := by rw [← hev, RatFunc.eval_X]
  have hφc : ∀ c, φ (algebraMap Om (RatFunc Om) c) = algebraMap Om L c := fun c => φ.commutes c
  have hXval : RatFunc.eval (algebraMap Om L) ε⁻¹ (IsogenyEstimate.V.VeluX₂ l C) = ε⁻¹ + ∑ T ∈ NonzeroPointsFinset l C,
      (algebraMap Om L ((derivative (IsogenyEstimate.f l)).eval (IsogenyEstimate.xc T)) / (ε⁻¹ - algebraMap Om L (IsogenyEstimate.xc T)) +
        2 * algebraMap Om L ((IsogenyEstimate.f l).eval (IsogenyEstimate.xc T)) / (ε⁻¹ - algebraMap Om L (IsogenyEstimate.xc T)) ^ 2) := by
    rw [hev, veluX_eq_X_add_sum, map_add, map_sum, hφX]
    congr 1
    refine Finset.sum_congr rfl fun T _ => ?_
    simp only [term, map_add, map_div₀, map_mul, map_sub, map_pow, map_ofNat, hφX, hφc]
  have hXdval : RatFunc.eval (algebraMap Om L) ε⁻¹ (IsogenyEstimate.ratFuncDeriv (IsogenyEstimate.V.VeluX₂ l C)) = 1 - ∑ T ∈ NonzeroPointsFinset l C,
      (algebraMap Om L ((derivative (IsogenyEstimate.f l)).eval (IsogenyEstimate.xc T)) / (ε⁻¹ - algebraMap Om L (IsogenyEstimate.xc T)) ^ 2 +
        4 * algebraMap Om L ((IsogenyEstimate.f l).eval (IsogenyEstimate.xc T)) / (ε⁻¹ - algebraMap Om L (IsogenyEstimate.xc T)) ^ 3) := by
    rw [hev, deriv_veluX_eq_sum, map_sub, map_one, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun T _ => ?_
    simp only [map_add, map_div₀, map_mul, map_sub, map_pow, map_ofNat, hφX, hφc]
  have hDξ : (IsogenyEstimate.KernelXPolynomial l C).eval₂ (algebraMap Om L) ε⁻¹ ≠ 0 := hinj _ (Dn_ne_zero l C)
  have hR : w (RatFunc.eval (algebraMap Om L) ε⁻¹ (VeluEquationDefect l C)) < 1 := by
    rw [eval_velu_equation_defect l C _ _ hDξ]; exact valuation_velu_equation_defect_lt_one w l C hw hε hε0 hXval hXdval
  have h2L : (2 : L) ≠ 0 := by
    have := (algebraMap Om L).injective.ne (two_ne_zero (α := Om)); simpa using this
  have hfξ : (IsogenyEstimate.f l).eval₂ (algebraMap Om L) ε⁻¹ =
      ε⁻¹ * (ε⁻¹ - 1) * (ε⁻¹ - algebraMap Om L l) := by simp [IsogenyEstimate.f]
  obtain ⟨η, hη⟩ := IsAlgClosed.exists_pow_nat_eq ((IsogenyEstimate.f l).eval₂ (algebraMap Om L) ε⁻¹) two_pos
  rw [hfξ] at hη
  have hη0 : η ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero] at hη
    rcases mul_eq_zero.mp hη.symm with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact hξc 0 (by rw [map_zero]; exact h)
      · exact hξc 1 (by rw [map_one]; exact sub_eq_zero.mp h)
    · exact hξc l (sub_eq_zero.mp h)
  have hS : ((IsogenyEstimate.Leg l).toAffine⁄L).Nonsingular ε⁻¹ η := by
    rw [nonsingular_iff']
    refine ⟨?_, Or.inr ?_⟩
    · rw [leg_equation_iff, hη, hfξ]
    · simp [IsogenyEstimate.Leg]
      intro h; apply hη0
      first
        | exact h
        | exact (mul_eq_zero.mp (show (2 : L) * η = 0 by linear_combination h)).resolve_left h2L
  let S : ((IsogenyEstimate.Leg l).toAffine⁄L).Point := .some _ _ hS
  have hSC : ∀ T ∈ C, S ≠ IsogenyEstimate.V.bc l L T := by
    intro T _ h
    cases T with
    | zero =>
      have h0 : IsogenyEstimate.V.bc l L Point.zero = 0 := map_zero _
      rw [h0] at h
      have hS0 : (Point.some _ _ hS : ((IsogenyEstimate.Leg l).toAffine⁄L).Point) ≠ 0 := fun h' => by cases h'
      exact hS0 h
    | some x y hT =>
      obtain ⟨h', e⟩ := bc_some_eq_some_algebraMap l L hT
      rw [e] at h
      simp only [S, Point.some.injEq] at h
      exact hξc x h.1
  have hE4 : (IsogenyEstimate.KernelXPolynomial l C ^ 2) ^ 4 ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (Dn_ne_zero l C))
  have hB0dvd : (VeluEquationDefect l C).denom ∣ (IsogenyEstimate.KernelXPolynomial l C ^ 2) ^ 4 := by
    obtain ⟨N, -, -, hA⟩ := reps l C
    refine (RatFunc.denom_dvd hE4).mpr ⟨Aof l C N (IsogenyEstimate.KernelXPolynomial l C ^ 2), ?_⟩
    rw [eq_div_iff (RatFunc.algebraMap_ne_zero hE4)]; exact hA
  have hroots : ∀ T ∈ NonzeroPointsFinset l C, (VeluEquationDefect l C).num.eval (IsogenyEstimate.xc T) = 0 := by
    intro T hT
    obtain ⟨hTC, hT0⟩ := (mem_FS l C).mp hT
    cases T with
    | zero => exact (hT0 rfl).elim
    | some x y hTn =>
      show (VeluEquationDefect l C).num.eval x = 0
      obtain ⟨hT'', ebc⟩ := bc_some_eq_some_algebraMap l L hTn
      have hne : ε⁻¹ ≠ algebraMap Om L x := hξc x
      have hadd : S + IsogenyEstimate.V.bc l L (.some x y hTn) =
          .some _ _ (nonsingular_add hS hT'' (fun h => hne h.1)) := by
        rw [ebc]; exact Point.add_of_X_ne hne
      have hPeq0 := (leg_equation_iff l _ _).mp (nonsingular_add hS hT'' (fun h => hne h.1)).1
      have hxp0 : ((IsogenyEstimate.Leg l).toAffine⁄L).addX ε⁻¹ (algebraMap Om L x)
          (((IsogenyEstimate.Leg l).toAffine⁄L).slope ε⁻¹ (algebraMap Om L x) η (algebraMap Om L y)) =
          ((η - algebraMap Om L y) / (ε⁻¹ - algebraMap Om L x)) ^ 2 -
          algebraMap Om L (IsogenyEstimate.a2 l) - ε⁻¹ - algebraMap Om L x := by
        rw [slope_of_X_ne hne]
        simp [IsogenyEstimate.Leg, WeierstrassCurve.baseChange]
      have hd2 : algebraMap Om L y ^ 2 = algebraMap Om L x * (algebraMap Om L x - 1) *
          (algebraMap Om L x - algebraMap Om L l) := by
        rw [(leg_equation_iff l _ _).mp hT''.1]; simp [IsogenyEstimate.f]
      have hxP : IsogenyEstimate.xc (S + IsogenyEstimate.V.bc l L (.some x y hTn)) = ((IsogenyEstimate.Leg l).toAffine⁄L).addX ε⁻¹
          (algebraMap Om L x)
          (((IsogenyEstimate.Leg l).toAffine⁄L).slope ε⁻¹ (algebraMap Om L x) η (algebraMap Om L y)) := by
        rw [hadd]; rfl
      have hyP : IsogenyEstimate.V.yc (S + IsogenyEstimate.V.bc l L (.some x y hTn)) = ((IsogenyEstimate.Leg l).toAffine⁄L).addY ε⁻¹
          (algebraMap Om L x) η
          (((IsogenyEstimate.Leg l).toAffine⁄L).slope ε⁻¹ (algebraMap Om L x) η (algebraMap Om L y)) := by
        rw [hadd]; rfl
      set xp := ((IsogenyEstimate.Leg l).toAffine⁄L).addX ε⁻¹ (algebraMap Om L x)
          (((IsogenyEstimate.Leg l).toAffine⁄L).slope ε⁻¹ (algebraMap Om L x) η (algebraMap Om L y)) with hxpdef
      set yp := ((IsogenyEstimate.Leg l).toAffine⁄L).addY ε⁻¹ (algebraMap Om L x) η
          (((IsogenyEstimate.Leg l).toAffine⁄L).slope ε⁻¹ (algebraMap Om L x) η (algebraMap Om L y)) with hypdef
      have hPeq := hPeq0
      have hxp := hxp0
      have hsmall := valuation_sum_abscissa_sub_lt_one w hw l hε hε0 (valuation_const_le_one₄ w hw x) (valuation_const_le_one₄ w hw y) hη hd2 hxp
      have hxpI : w xp ≤ 1 := by
        have : xp = algebraMap Om L x + (xp - algebraMap Om L x) := by ring
        rw [this]
        exact le_trans (Valuation.map_add w _ _) (max_le (valuation_const_le_one₄ w hw x) hsmall.le)
      have hDxp : (IsogenyEstimate.KernelXPolynomial l C).eval₂ (algebraMap Om L) xp ≠ 0 := by
        rw [Dn_eval₂, Finset.prod_ne_zero_iff]
        intro T' hT' h0
        obtain ⟨hT'C, hT'0⟩ := (mem_FS l C).mp hT'
        cases T' with
        | zero => exact hT'0 rfl
        | some x' y' h' =>
          obtain ⟨h'', ebc'⟩ := bc_some_eq_some_algebraMap l L h'
          have hx' : xp = algebraMap Om L x' := sub_eq_zero.mp h0
          have hor := (Point.X_eq_iff (h₁ := nonsingular_add hS hT'' (fun h => hne h.1)) (h₂ := h'')).mp hx'
          rw [← hadd, ← ebc'] at hor
          rcases hor with h1 | h1
          · apply hSC (Point.some x' y' h' - Point.some x y hTn) (C.sub_mem hT'C hTC)
            rw [map_sub, ← h1]; abel
          · apply hSC (-(Point.some x' y' h') - Point.some x y hTn) (C.sub_mem (C.neg_mem hT'C) hTC)
            rw [map_sub, map_neg, ← h1]; abel
      obtain ⟨hv1, hv2⟩ := hV1d Om l hl0 hl1 C L S hSC _ hTC
      have hxS : IsogenyEstimate.xc S = ε⁻¹ := rfl
      have hyS : IsogenyEstimate.V.yc S = η := rfl
      rw [hxP, hxS] at hv1
      rw [hxP, hyP, hxS, hyS] at hv2
      have hf2 : (IsogenyEstimate.f l).eval₂ (algebraMap Om L) xp *
          (RatFunc.eval (algebraMap Om L) xp (IsogenyEstimate.ratFuncDeriv (IsogenyEstimate.V.VeluX₂ l C))) ^ 2 =
          (IsogenyEstimate.f l).eval₂ (algebraMap Om L) ε⁻¹ *
          (RatFunc.eval (algebraMap Om L) ε⁻¹ (IsogenyEstimate.ratFuncDeriv (IsogenyEstimate.V.VeluX₂ l C))) ^ 2 := by
        rw [← hPeq, hfξ, ← hη, ← mul_pow, ← mul_pow, hv2]
      have hevp : RatFunc.eval (algebraMap Om L) xp (VeluEquationDefect l C) =
          RatFunc.eval (algebraMap Om L) ε⁻¹ (VeluEquationDefect l C) := by
        rw [eval_velu_equation_defect l C _ _ hDxp, eval_velu_equation_defect l C _ _ hDξ, hv1, hf2]
      have hB0xp : (VeluEquationDefect l C).denom.eval₂ (algebraMap Om L) xp ≠ 0 := by
        intro h
        have := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ hB0dvd h
        rw [eval₂_pow, eval₂_pow] at this
        exact hDxp (pow_eq_zero_iff (by norm_num) |>.mp (pow_eq_zero_iff (by norm_num) |>.mp this))
      have hA0xp : (VeluEquationDefect l C).num.eval₂ (algebraMap Om L) xp =
          RatFunc.eval (algebraMap Om L) xp (VeluEquationDefect l C) * (VeluEquationDefect l C).denom.eval₂ (algebraMap Om L) xp := by
        unfold RatFunc.eval; rw [div_mul_cancel₀ _ hB0xp]
      have hwA : w ((VeluEquationDefect l C).num.eval₂ (algebraMap Om L) xp) < 1 := by
        rw [hA0xp, map_mul, hevp, mul_comm]
        exact mul_lt_one' (valuation_eval_le_one₂ w hw _ hxpI) hR
      have hdiff := dif w hw (VeluEquationDefect l C).num hxpI (valuation_const_le_one₄ w hw x) hsmall
      have hwc : w ((VeluEquationDefect l C).num.eval₂ (algebraMap Om L) (algebraMap Om L x)) < 1 := by
        have e : (VeluEquationDefect l C).num.eval₂ (algebraMap Om L) (algebraMap Om L x) =
            (VeluEquationDefect l C).num.eval₂ (algebraMap Om L) xp -
              ((VeluEquationDefect l C).num.eval₂ (algebraMap Om L) xp -
                (VeluEquationDefect l C).num.eval₂ (algebraMap Om L) (algebraMap Om L x)) := by ring
        rw [e]; exact lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt hwA hdiff)
      rw [eval₂_at_apply] at hwc
      by_contra hne0
      rw [hw _ hne0] at hwc
      exact lt_irrefl _ hwc
  have hB0 : (VeluEquationDefect l C).denom = 1 := by
    by_contra hne
    have hmon := RatFunc.monic_denom (VeluEquationDefect l C)
    have hnu : ¬ IsUnit (VeluEquationDefect l C).denom := fun hu => hne (hmon.isUnit_iff.mp hu)
    obtain ⟨q, hqi, hqd⟩ := WfDvdMonoid.exists_irreducible_factor hnu (RatFunc.denom_ne_zero _)
    have hdvd2 : q ∣ ∏ T ∈ NonzeroPointsFinset l C, (X - Polynomial.C (IsogenyEstimate.xc T)) := by
      have h1 := hqd.trans hB0dvd
      rw [← pow_mul] at h1
      have h2 := hqi.prime.dvd_of_dvd_pow h1
      rwa [Dn_eq] at h2
    obtain ⟨T, hT, hqT⟩ := (hqi.prime.dvd_finsetProd_iff _).mp hdvd2
    have hassoc := hqi.associated_of_dvd (irreducible_X_sub_C _) hqT
    have hrt : (X - Polynomial.C (IsogenyEstimate.xc T)) ∣ (VeluEquationDefect l C).denom := hassoc.symm.dvd.trans hqd
    rw [dvd_iff_isRoot] at hrt
    obtain ⟨u, v, huv⟩ := RatFunc.isCoprime_num_denom (VeluEquationDefect l C)
    have h3 := congrArg (Polynomial.eval (IsogenyEstimate.xc T)) huv
    have hrt' : ((VeluEquationDefect l C).denom).eval (IsogenyEstimate.xc T) = 0 := hrt
    rw [eval_add, eval_mul, eval_mul, hroots T hT, hrt', eval_one] at h3
    simp at h3
  have hRm : VeluEquationDefect l C = algebraMap Om[X] (RatFunc Om) (VeluEquationDefect l C).num := by
    conv_lhs => rw [← RatFunc.num_div_denom (VeluEquationDefect l C)]
    rw [hB0, map_one, div_one]
  rw [hRm] at hR ⊢
  rw [RatFunc.eval_algebraMap] at hR
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at hR
  by_contra hne
  have := growth w hw hε hε0 (VeluEquationDefect l C).num (fun h => hne (by rw [h, map_zero]))
  exact absurd hR (not_lt.mpr this)

end Main

end

end IsogenyEstimate.V.VeluQuotientEquation

namespace IsogenyEstimate.V

open Polynomial IsogenyEstimate.V.VeluQuotientEquation

theorem velu_equation₂ : IsogenyEstimate.V.V2a := by
  intro Om _ _ _ l hl0 hl1 C _
  exact sub_eq_zero.mp (Rm_eq_zero_of_finite IsogenyEstimate.V.V1d_holds l hl0 hl1 C)

theorem normalized_velu_equation : IsogenyEstimate.V.V2b := by
  intro Om _ _ _ l hl0 hl1 C _
  have hcard : 0 < IsogenyEstimate.ord l C := Nat.card_pos
  have hn : (IsogenyEstimate.ord l C : Om) ≠ 0 := Nat.cast_ne_zero.mpr hcard.ne'
  have hnR : (IsogenyEstimate.ord l C : RatFunc Om) ≠ 0 := Nat.cast_ne_zero.mpr hcard.ne'
  have h2a := velu_equation₂ Om l hl0 hl1 C
  obtain ⟨N, hN⟩ := exists_Xv_mul_Dn_sq_eq_poly l C
  have hE0 : IsogenyEstimate.KernelXPolynomial l C ^ 2 ≠ 0 := pow_ne_zero _ (Dn_ne_zero l C)
  generalize IsogenyEstimate.KernelXPolynomial l C ^ 2 = E at hN hE0
  have hE0' : algebraMap Om[X] (RatFunc Om) E ≠ 0 := RatFunc.algebraMap_ne_zero hE0
  have hX : IsogenyEstimate.V.VeluX₂ l C = algebraMap Om[X] (RatFunc Om) N / algebraMap Om[X] (RatFunc Om) E := by
    rw [eq_div_iff hE0']; exact hN
  have hCE : Polynomial.C (IsogenyEstimate.ord l C : Om) * E ≠ 0 := mul_ne_zero (C_ne_zero.mpr hn) hE0
  have hXh : IsogenyEstimate.V.VeluXNormalised l C = algebraMap Om[X] (RatFunc Om) (N + Polynomial.C (IsogenyEstimate.a2 l / 3) * E) /
      algebraMap Om[X] (RatFunc Om) (Polynomial.C (IsogenyEstimate.ord l C : Om) * E) := by
    rw [IsogenyEstimate.V.VeluXNormalised, hX]
    simp only [map_add, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C, map_natCast]
    field_simp
  have hd : IsogenyEstimate.ratFuncDeriv (IsogenyEstimate.V.VeluXNormalised l C) = IsogenyEstimate.ratFuncDeriv (IsogenyEstimate.V.VeluX₂ l C) / (IsogenyEstimate.ord l C : RatFunc Om) := by
    rw [hXh, ratFunc_deriv_div_quotient_rule _ _ hCE, hX, ratFunc_deriv_div_quotient_rule _ _ hE0]
    simp only [derivative_add, derivative_mul, derivative_C, derivative_natCast, zero_mul, zero_add,
      mul_zero, add_zero, map_add, map_mul, map_sub, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C,
      map_natCast, map_zero]
    field_simp
    ring
  have hgh : aeval (IsogenyEstimate.V.VeluXNormalised l C) (IsogenyEstimate.gh l C) = aeval (IsogenyEstimate.V.VeluX₂ l C) (IsogenyEstimate.g l C) /
      (IsogenyEstimate.ord l C : RatFunc Om) ^ 3 := by
    have hlin : (algebraMap Om (RatFunc Om) (IsogenyEstimate.ord l C : Om)) * IsogenyEstimate.V.VeluXNormalised l C -
        algebraMap Om (RatFunc Om) (IsogenyEstimate.a2 l / 3) = IsogenyEstimate.V.VeluX₂ l C := by
      rw [IsogenyEstimate.V.VeluXNormalised, map_natCast]; field_simp; ring
    rw [IsogenyEstimate.gh, aeval_mul, aeval_comp, aeval_C]
    simp only [map_sub, map_mul, aeval_C, aeval_X]
    rw [hlin]
    simp only [one_div, map_inv₀, map_pow, map_natCast]
    field_simp
  rw [hd, hgh, div_pow, mul_div_assoc', ← h2a]
  field_simp

end IsogenyEstimate.V
