import Mathlib
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.AuxiliaryFunction.Statements
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.AuxiliaryFunction.Count

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace IsogenyEstimate.TranscendenceArgument.AuxiliaryPolyPigeonhole

open IsogenyEstimate.TranscendenceArgument

def exponentVector₂ {D : ℕ} (e : Fin 4 → Fin D) : Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (e i : ℕ)

theorem expVec_apply {D : ℕ} (e : Fin 4 → Fin D) (i : Fin 4) : exponentVector₂ e i = e i := by
  simp [exponentVector₂]

theorem expVec_inj {D : ℕ} {e e' : Fin 4 → Fin D} (h : exponentVector₂ e = exponentVector₂ e') : e = e' := by
  funext i
  apply Fin.ext
  rw [← expVec_apply e i, ← expVec_apply e' i, h]

def polyOf {D B : ℕ} (c : (Fin 4 → Fin D) → Fin B) : MvPolynomial (Fin 4) ℤ :=
  ∑ e : Fin 4 → Fin D, MvPolynomial.monomial (exponentVector₂ e) (((c e : ℕ) : ℤ))

theorem coeff_polyOf_expVec {D B : ℕ} (c : (Fin 4 → Fin D) → Fin B) (e : Fin 4 → Fin D) :
    (polyOf c).coeff (exponentVector₂ e) = ((c e : ℕ) : ℤ) := by
  rw [polyOf, MvPolynomial.coeff_sum, Finset.sum_eq_single e]
  · simp
  · intro b _ hb
    rw [MvPolynomial.coeff_monomial, if_neg (fun h => hb (expVec_inj h))]
  · intro h
    exact absurd (Finset.mem_univ e) h

theorem coeff_polyOf_none {D B : ℕ} (c : (Fin 4 → Fin D) → Fin B) (m : Fin 4 →₀ ℕ)
    (hm : ∀ e : Fin 4 → Fin D, exponentVector₂ e ≠ m) : (polyOf c).coeff m = 0 := by
  rw [polyOf, MvPolynomial.coeff_sum]
  exact Finset.sum_eq_zero fun e _ => by rw [MvPolynomial.coeff_monomial, if_neg (hm e)]

theorem exists_exv_eq_of_coeff_sub_ne_zero {D B : ℕ} (c c' : (Fin 4 → Fin D) → Fin B) (m : Fin 4 →₀ ℕ)
    (h : (polyOf c - polyOf c').coeff m ≠ 0) : ∃ e : Fin 4 → Fin D, exponentVector₂ e = m := by
  by_contra hn
  push_neg at hn
  apply h
  rw [MvPolynomial.coeff_sub, coeff_polyOf_none c m hn, coeff_polyOf_none c' m hn, sub_zero]

theorem degreeOf_polyOf_sub {D B : ℕ} (hD : 0 < D) (c c' : (Fin 4 → Fin D) → Fin B) (i : Fin 4) :
    (polyOf c - polyOf c').degreeOf i < D := by
  rw [MvPolynomial.degreeOf_lt_iff hD]
  intro m hm
  obtain ⟨e, rfl⟩ := exists_exv_eq_of_coeff_sub_ne_zero c c' m (MvPolynomial.mem_support_iff.mp hm)
  rw [expVec_apply]
  exact (e i).isLt

theorem degreeOf_polyOf {D B : ℕ} (hD : 0 < D) (c : (Fin 4 → Fin D) → Fin B) (i : Fin 4) :
    (polyOf c).degreeOf i < D := by
  rw [MvPolynomial.degreeOf_lt_iff hD]
  intro m hm
  by_cases hx : ∃ e : Fin 4 → Fin D, exponentVector₂ e = m
  · obtain ⟨e, rfl⟩ := hx
    rw [expVec_apply]
    exact (e i).isLt
  · push_neg at hx
    exact absurd (coeff_polyOf_none c m hx) (MvPolynomial.mem_support_iff.mp hm)

theorem coeff_polyOf_le {D T : ℕ} (c : (Fin 4 → Fin D) → Fin (2 ^ T + 1)) (m : Fin 4 →₀ ℕ) :
    |(polyOf c).coeff m| ≤ 2 ^ T := by
  by_cases hx : ∃ e : Fin 4 → Fin D, exponentVector₂ e = m
  · obtain ⟨e, rfl⟩ := hx
    rw [coeff_polyOf_expVec]
    have h1 : ((c e : ℕ) : ℤ) ≤ 2 ^ T := by
      have := (c e).isLt
      exact_mod_cast (by omega : (c e : ℕ) ≤ 2 ^ T)
    rw [abs_of_nonneg (by positivity)]
    exact h1
  · push_neg at hx
    rw [coeff_polyOf_none c m hx]
    simp

theorem coeff_polyOf_sub_le {D T : ℕ} (c c' : (Fin 4 → Fin D) → Fin (2 ^ T + 1))
    (m : Fin 4 →₀ ℕ) : |(polyOf c - polyOf c').coeff m| ≤ 2 ^ T := by
  by_cases hx : ∃ e : Fin 4 → Fin D, exponentVector₂ e = m
  · obtain ⟨e, rfl⟩ := hx
    rw [MvPolynomial.coeff_sub, coeff_polyOf_expVec, coeff_polyOf_expVec]
    have h1 : (c e : ℕ) ≤ 2 ^ T := by have := (c e).isLt; omega
    have h2 : (c' e : ℕ) ≤ 2 ^ T := by have := (c' e).isLt; omega
    rw [abs_le]
    constructor
    · have : ((c' e : ℕ) : ℤ) ≤ 2 ^ T := by exact_mod_cast h2
      have : (0 : ℤ) ≤ ((c e : ℕ) : ℤ) := by positivity
      linarith
    · have : ((c e : ℕ) : ℤ) ≤ 2 ^ T := by exact_mod_cast h1
      have : (0 : ℤ) ≤ ((c' e : ℕ) : ℤ) := by positivity
      linarith
  · push_neg at hx
    rw [MvPolynomial.coeff_sub, coeff_polyOf_none c m hx, coeff_polyOf_none c' m hx]
    simp

theorem auxiliaryFunction_eq_sum {l : ℂ} (Λ : Lat l) (ℓ : ℕ) (F : MvPolynomial (Fin 4) ℤ) (t s : ℂ)
    (S : Finset (Fin 4 →₀ ℕ)) (hS : F.support ⊆ S) :
    A.auxiliaryFunction₂ Λ ℓ F t s = ∑ m ∈ S, ((F.coeff m : ℤ) : ℂ) *
      ∏ i, A.SineProduct Λ ℓ i (A.zt Λ ℓ i t s) ^ (2 * (DegreeParameter ℓ - m i)) *
        A.SineProductSqMulCoordinate Λ ℓ i (A.zt Λ ℓ i t s) ^ (m i) := by
  rw [A.auxiliaryFunction₂]
  apply Finset.sum_subset hS
  intro m _ hm
  rw [MvPolynomial.notMem_support_iff.mp hm]
  simp

theorem auxiliaryFunction_sub {l : ℂ} (Λ : Lat l) (ℓ : ℕ) (F G : MvPolynomial (Fin 4) ℤ) (t s : ℂ) :
    A.auxiliaryFunction₂ Λ ℓ (F - G) t s = A.auxiliaryFunction₂ Λ ℓ F t s - A.auxiliaryFunction₂ Λ ℓ G t s := by
  classical
  have h1 : F.support ⊆ F.support ∪ G.support := Finset.subset_union_left
  have h2 : G.support ⊆ F.support ∪ G.support := Finset.subset_union_right
  have h3 : (F - G).support ⊆ F.support ∪ G.support := MvPolynomial.support_sub _ F G
  rw [auxiliaryFunction_eq_sum Λ ℓ F t s _ h1, auxiliaryFunction_eq_sum Λ ℓ G t s _ h2, auxiliaryFunction_eq_sum Λ ℓ (F - G) t s _ h3,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.coeff_sub]
  push_cast
  ring

theorem cell_close (M δ x y : ℝ) (hδ : 0 < δ) (hx : |x| ≤ M) (hy : |y| ≤ M)
    (h : min ⌊(x + M) / δ⌋₊ ⌊2 * M / δ⌋₊ = min ⌊(y + M) / δ⌋₊ ⌊2 * M / δ⌋₊) : |x - y| < δ := by
  have hx0 : 0 ≤ (x + M) / δ := div_nonneg (by linarith [neg_abs_le x]) hδ.le
  have hy0 : 0 ≤ (y + M) / δ := div_nonneg (by linarith [neg_abs_le y]) hδ.le
  have hx1 : ⌊(x + M) / δ⌋₊ ≤ ⌊2 * M / δ⌋₊ :=
    Nat.floor_le_floor (div_le_div_of_nonneg_right (by linarith [le_abs_self x]) hδ.le)
  have hy1 : ⌊(y + M) / δ⌋₊ ≤ ⌊2 * M / δ⌋₊ :=
    Nat.floor_le_floor (div_le_div_of_nonneg_right (by linarith [le_abs_self y]) hδ.le)
  rw [min_eq_left hx1, min_eq_left hy1] at h
  have a1 := Nat.floor_le hx0
  have a2 := Nat.lt_floor_add_one ((x + M) / δ)
  have b1 := Nat.floor_le hy0
  have b2 := Nat.lt_floor_add_one ((y + M) / δ)
  rw [h] at a1 a2
  have e : x - y = ((x + M) / δ - (y + M) / δ) * δ := by field_simp; ring
  rw [e, abs_mul, abs_of_pos hδ]
  have : |(x + M) / δ - (y + M) / δ| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  nlinarith

theorem norm_grid_s (ℓ T k : ℕ) :
    ‖(A.rr ℓ : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / ((T : ℕ) : ℂ))‖ ≤ 1 := by
  have e : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / ((T : ℕ) : ℂ) =
      ((2 * Real.pi * k / T : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    A.rr, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, A.rho]
  have := sq_nonneg (ℓ : ℝ)
  linarith

theorem im_grid_t (j n : ℕ) : ((j : ℂ) / (n : ℂ)).im = 0 := by
  rw [show (j : ℂ) / (n : ℂ) = ((j / n : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_im]

theorem pigeonhole_of_auxiliaryFunction_bound (h3f : A.A3f) : A.A4 := by
  intro l Λ ℓ K1 _ _ ι l1 r H n1 hodd hlo hhi
  have hℓ := H.h46
  have hℓ1 : 1 ≤ ℓ := by omega
  have hD : 0 < DegreeParameter ℓ := by unfold DegreeParameter; positivity
  set M := A.M1 ℓ with hM
  set ε := A.eps ℓ with hε
  have hε0 : 0 < ε := Real.exp_pos _
  have hρT : 0 ≤ A.rho ℓ * (VanishingOrderParameter ℓ : ℝ) := by unfold A.rho; positivity
  have hM1 : 1 ≤ M := by rw [hM, A.M1]; exact Real.one_le_exp (by linarith)
  have hε1 : ε ≤ 1 := by rw [hε, A.eps, Real.exp_le_one_iff]; linarith
  set δ := 2 * ε / 3 with hδ
  have hδ0 : 0 < δ := by positivity
  set K := ⌊2 * M / δ⌋₊ with hK
  let tp : Fin n1 → ℂ := fun j => ((j : ℕ) : ℂ) / (n1 : ℂ)
  let sp : Fin (2 * VanishingOrderParameter ℓ) → ℂ := fun k => (A.rr ℓ : ℂ) *
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((k : ℕ) : ℂ) / ((2 * VanishingOrderParameter ℓ : ℕ) : ℂ))
  let cell : ℝ → Fin (K + 1) := fun x => ⟨min ⌊(x + M) / δ⌋₊ K, by omega⟩
  let val : ((Fin 4 → Fin (DegreeParameter ℓ)) → Fin (2 ^ VanishingOrderParameter ℓ + 1)) → (Fin n1 × Fin (2 * VanishingOrderParameter ℓ) × Fin 2 → Fin (K + 1)) :=
    fun c p => cell (if p.2.2 = 0 then (A.auxiliaryFunction₂ Λ ℓ (polyOf c) (tp p.1) (sp p.2.1)).re
      else (A.auxiliaryFunction₂ Λ ℓ (polyOf c) (tp p.1) (sp p.2.1)).im)
  have hcount := A4count_holds ℓ n1 hℓ hhi
  have hcard : Fintype.card (Fin n1 × Fin (2 * VanishingOrderParameter ℓ) × Fin 2 → Fin (K + 1)) <
      Fintype.card ((Fin 4 → Fin (DegreeParameter ℓ)) → Fin (2 ^ VanishingOrderParameter ℓ + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
    have hK1 : ((K + 1 : ℕ) : ℝ) ≤ 4 * M / ε := by
      push_cast
      have := Nat.floor_le (show 0 ≤ 2 * M / δ by positivity)
      have e : 2 * M / δ = 3 * M / ε := by rw [hδ]; field_simp
      rw [← hK, e] at this
      have h3 : 3 * M / ε + 1 ≤ 4 * M / ε := by
        rw [div_add_one hε0.ne', div_le_div_iff_of_pos_right hε0]
        linarith
      linarith
    have hlt : (((K + 1) ^ (n1 * (2 * VanishingOrderParameter ℓ * 2)) : ℕ) : ℝ) <
        (((2 ^ VanishingOrderParameter ℓ + 1) ^ (DegreeParameter ℓ ^ 4) : ℕ) : ℝ) := by
      push_cast
      calc ((K : ℝ) + 1) ^ (n1 * (2 * VanishingOrderParameter ℓ * 2)) ≤ (4 * M / ε) ^ (n1 * (2 * VanishingOrderParameter ℓ * 2)) := by
            apply pow_le_pow_left₀ (by positivity)
            exact_mod_cast hK1
        _ = (4 * M / ε) ^ (4 * VanishingOrderParameter ℓ * n1) := by ring_nf
        _ < (2 : ℝ) ^ (VanishingOrderParameter ℓ * DegreeParameter ℓ ^ 4) := hcount
        _ = ((2 : ℝ) ^ VanishingOrderParameter ℓ) ^ (DegreeParameter ℓ ^ 4) := pow_mul _ _ _
        _ ≤ ((2 : ℝ) ^ VanishingOrderParameter ℓ + 1) ^ (DegreeParameter ℓ ^ 4) :=
            pow_le_pow_left₀ (by positivity) (by linarith) _
    exact_mod_cast hlt
  obtain ⟨c, c', hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt val hcard
  have hbd : ∀ (c0 : (Fin 4 → Fin (DegreeParameter ℓ)) → Fin (2 ^ VanishingOrderParameter ℓ + 1)) (j : Fin n1) (k : Fin (2 * VanishingOrderParameter ℓ)),
      ‖A.auxiliaryFunction₂ Λ ℓ (polyOf c0) (tp j) (sp k)‖ ≤ M := by
    intro c0 j k
    refine (h3f l Λ ℓ K1 ι l1 r H (polyOf c0) (degreeOf_polyOf hD c0) (coeff_polyOf_le c0)).2.2.2
      (tp j) (sp k) ?_ (norm_grid_s ℓ (2 * VanishingOrderParameter ℓ) k)
    rw [im_grid_t, abs_zero, A.StripHeight]
    positivity
  refine ⟨polyOf c - polyOf c', ?_, degreeOf_polyOf_sub hD c c', coeff_polyOf_sub_le c c', ?_⟩
  · obtain ⟨e, he⟩ := Function.ne_iff.mp hne
    intro h0
    have := congrArg (fun F : MvPolynomial (Fin 4) ℤ => F.coeff (exponentVector₂ e)) h0
    simp only [MvPolynomial.coeff_sub, coeff_polyOf_expVec, MvPolynomial.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, sub_eq_zero] at this
    exact he (Fin.ext (by exact_mod_cast this))
  · intro j hj k hk
    have hre := congrFun heq (⟨j, hj⟩, ⟨k, hk⟩, 0)
    have him := congrFun heq (⟨j, hj⟩, ⟨k, hk⟩, 1)
    simp only [val, cell, if_pos rfl, Fin.mk.injEq] at hre
    simp only [val, cell, show (1 : Fin 2) ≠ 0 by decide, if_false, Fin.mk.injEq] at him
    set z := A.auxiliaryFunction₂ Λ ℓ (polyOf c) (tp ⟨j, hj⟩) (sp ⟨k, hk⟩)
    set w := A.auxiliaryFunction₂ Λ ℓ (polyOf c') (tp ⟨j, hj⟩) (sp ⟨k, hk⟩)
    have hz := hbd c ⟨j, hj⟩ ⟨k, hk⟩
    have hw := hbd c' ⟨j, hj⟩ ⟨k, hk⟩
    have h1 := cell_close M δ z.re w.re hδ0 ((Complex.abs_re_le_norm z).trans hz)
      ((Complex.abs_re_le_norm w).trans hw) hre
    have h2 := cell_close M δ z.im w.im hδ0 ((Complex.abs_im_le_norm z).trans hz)
      ((Complex.abs_im_le_norm w).trans hw) him
    have e : A.auxiliaryFunction₂ Λ ℓ (polyOf c - polyOf c') ((j : ℂ) / (n1 : ℂ))
        ((A.rr ℓ : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) /
          ((2 * VanishingOrderParameter ℓ : ℕ) : ℂ))) = z - w := auxiliaryFunction_sub Λ ℓ _ _ _ _
    rw [e]
    have hsq : ‖z - w‖ ^ 2 < ε ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
      have u1 : (z.re - w.re) * (z.re - w.re) < δ ^ 2 := by
        have := sq_lt_sq' (abs_lt.mp h1).1 (abs_lt.mp h1).2
        nlinarith
      have u2 : (z.im - w.im) * (z.im - w.im) < δ ^ 2 := by
        have := sq_lt_sq' (abs_lt.mp h2).1 (abs_lt.mp h2).2
        nlinarith
      have : 2 * δ ^ 2 ≤ ε ^ 2 := by rw [hδ]; nlinarith
      linarith
    exact (lt_of_pow_lt_pow_left₀ 2 hε0.le hsq).le

end IsogenyEstimate.TranscendenceArgument.AuxiliaryPolyPigeonhole
