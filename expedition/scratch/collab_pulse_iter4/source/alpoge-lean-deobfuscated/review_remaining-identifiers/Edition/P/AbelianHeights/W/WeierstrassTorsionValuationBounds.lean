/- Reading edition
Proves valuation bounds for torsion points using polynomial root bounds and a
discriminant identity. After translating a point on the curve to the origin, the
discriminant is the sum of shiftedA3 times pp and shiftedA4 times discriminantSecondFactor.
-/

import P.AbelianHeights.E.ExplicitFamilyHeightIngredients

noncomputable section

namespace ArithmeticCore.AbelianHeights2.Semiabelian2

open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory NumberField IsDedekindDomain MeasureTheory Module
open WeierstrassCurve KaehlerDifferential
open scoped ENNReal NNReal

namespace torsion_integrality_and_reduction

open Polynomial

variable {F : Type} [Field F]

lemma valuation_mul_lt_one_of_le_lt {v : Valuation F ℝ≥0} {a b : F} (ha : v a ≤ 1) (hb : v b < 1) :
    v (a * b) < 1 := by
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le ha) hb

lemma valuation_add_lt_one {v : Valuation F ℝ≥0} {a b : F} (ha : v a < 1) (hb : v b < 1) :
    v (a + b) < 1 :=
  v.map_add_lt ha hb

lemma valuation_sub_lt_one {v : Valuation F ℝ≥0} {a b : F} (ha : v a < 1) (hb : v b < 1) :
    v (a - b) < 1 := by
  rw [sub_eq_add_neg]
  exact valuation_add_lt_one ha (by rwa [Valuation.map_neg])

lemma valuation_add_le_one {v : Valuation F ℝ≥0} {a b : F} (ha : v a ≤ 1) (hb : v b ≤ 1) :
    v (a + b) ≤ 1 :=
  (v.map_add a b).trans (max_le ha hb)

lemma valuation_sub_le_one {v : Valuation F ℝ≥0} {a b : F} (ha : v a ≤ 1) (hb : v b ≤ 1) :
    v (a - b) ≤ 1 := by
  rw [sub_eq_add_neg]
  exact valuation_add_le_one ha (by rwa [Valuation.map_neg])

lemma valuation_pow_le_one {v : Valuation F ℝ≥0} {a : F} (ha : v a ≤ 1) (k : ℕ) : v (a ^ k) ≤ 1 := by
  rw [map_pow]
  exact pow_le_one₀ zero_le ha

lemma valuation_mul_le_one {v : Valuation F ℝ≥0} {a b : F} (ha : v a ≤ 1) (hb : v b ≤ 1) :
    v (a * b) ≤ 1 := by
  rw [map_mul]
  exact mul_le_one' ha hb

lemma valuation_root_le_one_of_unit_coeff {v : Valuation F ℝ≥0} (q : F[X]) (d : ℕ) (hDegLe104 : q.natDegree ≤ d)
    (hc : ∀ i, v (q.coeff i) ≤ 1) (hd : v (q.coeff d) = 1) {z : F} (hz : q.eval z = 0) :
    v z ≤ 1 := by
  by_contra hlt
  push Not at hlt
  have hpos : v z ^ d ≠ 0 := pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hlt))
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hDegLe104), Finset.sum_range_succ] at hz
  have htop : v (q.coeff d * z ^ d) = v z ^ d := by rw [map_mul, hd, one_mul, map_pow]
  have hLowerLt : v (∑ i ∈ Finset.range d, q.coeff i * z ^ i) < v (q.coeff d * z ^ d) := by
    rw [htop]
    refine Valuation.map_sum_lt v hpos fun i hi => ?_
    rw [map_mul, map_pow]
    calc v (q.coeff i) * v z ^ i ≤ 1 * v z ^ i := mul_le_mul_of_nonneg_right (hc i) zero_le
      _ = v z ^ i := one_mul _
      _ < v z ^ d := pow_lt_pow_right₀ hlt (Finset.mem_range.mp hi)
  have := Valuation.map_add_eq_of_lt_right v hLowerLt
  rw [hz, map_zero, htop] at this
  exact hpos this.symm

lemma valuation_monic_quadratic_root_le_one {v : Valuation F ℝ≥0} {z b c : F} (hb : v b ≤ 1) (hc : v c ≤ 1)
    (h : z ^ 2 + b * z + c = 0) : v z ≤ 1 := by
  by_contra hlt
  push Not at hlt
  have h1 : v (b * z + c) ≤ v z := by
    refine (v.map_add _ _).trans (max_le ?_ (hc.trans hlt.le))
    rw [map_mul]
    exact mul_le_of_le_one_left zero_le hb
  have h2 : v (z ^ 2) = v (b * z + c) := by
    rw [show z ^ 2 = -(b * z + c) by linear_combination h, Valuation.map_neg]
  rw [map_pow] at h2
  have h3 : v z < v z ^ 2 := by
    rw [sq]
    exact lt_mul_of_one_lt_right (lt_trans zero_lt_one hlt) hlt
  exact absurd (h2 ▸ h1) (not_le.mpr h3)

def pp {R : Type*} [CommRing R] (a1 A2 shiftedA3 shiftedA4 : R) : R :=
  (a1 ^ 2 + 4 * A2) ^ 2 * a1 * shiftedA4 - (a1 ^ 2 + 4 * A2) ^ 2 * A2 * shiftedA3
    - 8 * a1 * (2 * shiftedA4 + a1 * shiftedA3) ^ 2 - 27 * shiftedA3 ^ 3
    + 9 * (a1 ^ 2 + 4 * A2) * (2 * shiftedA4 + a1 * shiftedA3) * shiftedA3

def discriminantSecondFactor {R : Type*} [CommRing R] (a1 A2 shiftedA3 shiftedA4 : R) : R :=
  (a1 ^ 2 + 4 * A2) ^ 2 * shiftedA4 - 16 * (2 * shiftedA4 + a1 * shiftedA3) ^ 2

lemma discriminant_derivative_identity {R : Type*} [CommRing R] (W : WeierstrassCurve R) (x y : R)
    (h : y ^ 2 + W.a₁ * x * y + W.a₃ * y = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) :
    W.Δ = (2 * y + W.a₁ * x + W.a₃) *
        pp W.a₁ (W.a₂ + 3 * x) (2 * y + W.a₁ * x + W.a₃)
          (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) +
      (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) *
        discriminantSecondFactor W.a₁ (W.a₂ + 3 * x) (2 * y + W.a₁ * x + W.a₃)
          (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, pp, discriminantSecondFactor]
  linear_combination (-(-(W.a₁ ^ 2 + 4 * (W.a₂ + 3 * x)) ^ 3
    - 216 * (2 * y + W.a₁ * x + W.a₃) ^ 2
    - 432 * (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ - y ^ 2 - W.a₁ * x * y - W.a₃ * y)
    + 36 * (W.a₁ ^ 2 + 4 * (W.a₂ + 3 * x))
      * (2 * (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y)
        + W.a₁ * (2 * y + W.a₁ * x + W.a₃)))) * h

lemma valuation_pp_le_one {v : Valuation F ℝ≥0} {a b c d : F} (ha : v a ≤ 1) (hb : v b ≤ 1)
    (hc : v c ≤ 1) (hd : v d ≤ 1) : v (pp a b c d) ≤ 1 := by
  have e : v.integer.subtype (pp (⟨a, ha⟩ : v.integer) ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩) =
      pp a b c d := by
    simp only [pp, map_add, map_sub, map_mul, map_pow, map_ofNat]
    rfl
  rw [← e]
  exact (pp (⟨a, ha⟩ : v.integer) ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩).2

lemma valuation_second_factor_le_one {v : Valuation F ℝ≥0} {a b c d : F} (ha : v a ≤ 1) (hb : v b ≤ 1)
    (hc : v c ≤ 1) (hd : v d ≤ 1) : v (discriminantSecondFactor a b c d) ≤ 1 := by
  have e : v.integer.subtype (discriminantSecondFactor (⟨a, ha⟩ : v.integer) ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩) =
      discriminantSecondFactor a b c d := by
    simp only [discriminantSecondFactor, map_add, map_sub, map_mul, map_pow, map_ofNat]
    rfl
  rw [← e]
  exact (discriminantSecondFactor (⟨a, ha⟩ : v.integer) ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩).2

lemma valuation_map_int_le_one (v : Valuation F ℝ≥0) (k : ℤ) : v (algebraMap ℤ F k) ≤ 1 := by
  rw [eq_intCast]
  exact intCast_mem v.integer k

lemma torsion_coordinates_integral [DecidableEq F] (hN : ArithmeticResults.DivisionPolynomialMultiplication) {v : Valuation F ℝ≥0}
    (W : WeierstrassCurve ℤ) (n : ℕ) (hn : v (n : F) = 1) {x y : F}
    (h : (W.baseChange F).toAffine.Nonsingular x y) (hP : n • Affine.Point.some x y h = 0) :
    v x ≤ 1 ∧ v y ≤ 1 := by
  have hP' : (n : ℤ) • Affine.Point.some x y h = 0 := by rw [natCast_zsmul]; exact hP
  have h0 := ((hN F (W.baseChange F) x y h n).1).1 (by convert hP')
  rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_ΨSq] at h0
  have hx : v x ≤ 1 := by
    refine valuation_root_le_one_of_unit_coeff (((W.ΨSq n).map (algebraMap ℤ F))) ((n : ℤ).natAbs ^ 2 - 1)
      ((Polynomial.natDegree_map_le).trans (W.natDegree_ΨSq_le n)) (fun i => ?_) ?_ ?_
    · rw [Polynomial.coeff_map]; exact valuation_map_int_le_one v _
    · rw [Polynomial.coeff_map, WeierstrassCurve.coeff_ΨSq]
      simp [hn]
    · exact h0
  refine ⟨hx, ?_⟩
  have heq := (WeierstrassCurve.Affine.equation_iff x y).mp h.1
  have ha : ∀ k : ℤ, v (algebraMap ℤ F k) ≤ 1 := valuation_map_int_le_one v
  refine valuation_monic_quadratic_root_le_one (b := (W.baseChange F).a₁ * x + (W.baseChange F).a₃)
    (c := -(x ^ 3 + (W.baseChange F).a₂ * x ^ 2 + (W.baseChange F).a₄ * x
      + (W.baseChange F).a₆)) (valuation_add_le_one (valuation_mul_le_one (ha _) hx) (ha _)) ?_ (by linear_combination heq)
  rw [Valuation.map_neg]
  exact valuation_add_le_one (valuation_add_le_one (valuation_add_le_one (valuation_pow_le_one hx 3) (valuation_mul_le_one (ha _) (valuation_pow_le_one hx 2)))
    (valuation_mul_le_one (ha _) hx)) (ha _)

end torsion_integrality_and_reduction

theorem torsion_integrality_and_reduction : TorsionSeparationReduction2 := by
  intro hN F _ _ v W n x y x' y' h h' hΔ hn hP
  refine ⟨torsion_integrality_and_reduction.torsion_coordinates_integral hN W n hn h hP, fun hP' hdx hdy => ?_⟩
  obtain ⟨hx, hy⟩ := torsion_integrality_and_reduction.torsion_coordinates_integral hN W n hn h hP
  obtain ⟨hx', hy'⟩ := torsion_integrality_and_reduction.torsion_coordinates_integral hN W n hn h' hP'
  have ha : ∀ k : ℤ, v (algebraMap ℤ F k) ≤ 1 := torsion_integrality_and_reduction.valuation_map_int_le_one v
  have h1 : v (W.baseChange F).a₁ ≤ 1 := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁]; exact ha _
  have h2 : v (W.baseChange F).a₂ ≤ 1 := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₂]; exact ha _
  have h3 : v (W.baseChange F).a₃ ≤ 1 := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₃]; exact ha _
  have h4 : v (W.baseChange F).a₄ ≤ 1 := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₄]; exact ha _
  by_contra hNonzero
  have hxy : ¬(x = x' ∧
      y = (W.baseChange F).toAffine.negY x' ((W.baseChange F).toAffine.negY x' y')) := by
    rw [WeierstrassCurve.Affine.negY_negY]
    exact fun e => hNonzero ⟨e.1.symm, e.2.symm⟩
  have hsum : n • Affine.Point.some _ _ (WeierstrassCurve.Affine.nonsingular_add h
      ((WeierstrassCurve.Affine.nonsingular_neg x' y').mpr h') hxy) = 0 := by
    rw [← Affine.Point.add_some hxy (h₁ := h)
        (h₂ := (WeierstrassCurve.Affine.nonsingular_neg x' y').mpr h'),
      ← Affine.Point.neg_some h', smul_add, smul_neg, hP, hP',
      neg_zero, add_zero]
  have hx3 := (torsion_integrality_and_reduction.torsion_coordinates_integral hN W n hn _ hsum).1
  set ℓ := (W.baseChange F).toAffine.slope x x' y ((W.baseChange F).toAffine.negY x' y') with hEllDef
  have hℓ : v ℓ ≤ 1 := by
    refine torsion_integrality_and_reduction.valuation_monic_quadratic_root_le_one (b := (W.baseChange F).a₁)
      (c := -((W.baseChange F).toAffine.addX x x' ℓ + (W.baseChange F).a₂ + x + x')) h1 ?_ ?_
    · rw [Valuation.map_neg]
      exact torsion_integrality_and_reduction.valuation_add_le_one (torsion_integrality_and_reduction.valuation_add_le_one
        (torsion_integrality_and_reduction.valuation_add_le_one hx3 h2) hx) hx'
    · simp only [WeierstrassCurve.Affine.addX]
      ring
  have heq := (WeierstrassCurve.Affine.equation_iff x y).mp h.1
  have heq' := (WeierstrassCurve.Affine.equation_iff x' y').mp h'.1
  have hValSmall : v (2 * y + (W.baseChange F).a₁ * x + (W.baseChange F).a₃) < 1 ∧
      v (3 * x ^ 2 + 2 * (W.baseChange F).a₂ * x + (W.baseChange F).a₄
        - (W.baseChange F).a₁ * y) < 1 := by
    have hValSub : v (x - x') < 1 := by rwa [Valuation.map_sub_swap]
    by_cases hX : x = x'
    · have hyNe : y ≠ y' := fun e => hNonzero ⟨hX.symm, e.symm⟩
      have hNegY2 : y = (W.baseChange F).toAffine.negY x' y' :=
        (WeierstrassCurve.Affine.Y_eq_of_X_eq h.1 h'.1 hX).resolve_left hyNe
      have hNegYEq : 2 * y + (W.baseChange F).a₁ * x + (W.baseChange F).a₃ = -(y' - y) := by
        simp only [WeierstrassCurve.Affine.negY] at hNegY2
        linear_combination hNegY2 + (W.baseChange F).a₁ * hX
      have hValLtOne25 : v (2 * y + (W.baseChange F).a₁ * x + (W.baseChange F).a₃) < 1 := by
        rwa [hNegYEq, Valuation.map_neg]
      have hDenomNe : 2 * y + (W.baseChange F).a₁ * x + (W.baseChange F).a₃ ≠ 0 := by
        rw [hNegYEq, neg_ne_zero, sub_ne_zero]
        exact fun e => hyNe e.symm
      have hyNeNegY : y ≠ (W.baseChange F).toAffine.negY x' ((W.baseChange F).toAffine.negY x' y') := by
        rw [WeierstrassCurve.Affine.negY_negY]; exact hyNe
      have hSlope3 := WeierstrassCurve.Affine.slope_of_Y_ne hX hyNeNegY
      rw [← hEllDef] at hSlope3
      have hden : y - (W.baseChange F).toAffine.negY x y =
          2 * y + (W.baseChange F).a₁ * x + (W.baseChange F).a₃ := by
        simp only [WeierstrassCurve.Affine.negY]; ring
      rw [hden] at hSlope3
      have hTangent11 : 3 * x ^ 2 + 2 * (W.baseChange F).a₂ * x + (W.baseChange F).a₄
          - (W.baseChange F).a₁ * y =
            ℓ * (2 * y + (W.baseChange F).a₁ * x + (W.baseChange F).a₃) := by
        rw [hSlope3, div_mul_cancel₀ _ hDenomNe]
      exact ⟨hValLtOne25, by rw [hTangent11]; exact torsion_integrality_and_reduction.valuation_mul_lt_one_of_le_lt hℓ hValLtOne25⟩
    · have hd : x - x' ≠ 0 := sub_ne_zero.mpr hX
      have hSlope3 := WeierstrassCurve.Affine.slope_of_X_ne (W := (W.baseChange F).toAffine)
        (y₁ := y) (y₂ := (W.baseChange F).toAffine.negY x' y') hX
      rw [← hEllDef] at hSlope3
      have hl : ℓ * (x - x') = y - (W.baseChange F).toAffine.negY x' y' := by
        rw [hSlope3, div_mul_cancel₀ _ hd]
      have hNegYEq2 : (W.baseChange F).toAffine.negY x' y' = y + ℓ * (x' - x) := by
        linear_combination hl
      have hEqn := (WeierstrassCurve.Affine.equation_iff _ _).mp
        ((WeierstrassCurve.Affine.nonsingular_neg x' y').mpr h').1
      rw [hNegYEq2] at hEqn
      simp only [WeierstrassCurve.Affine.negY] at hl
      have hNegYEq : 2 * y + (W.baseChange F).a₁ * x + (W.baseChange F).a₃ =
          ℓ * (x - x') - (y' - y) - (W.baseChange F).a₁ * (x' - x) := by
        linear_combination -hl
      have hValLtOne25 : v (2 * y + (W.baseChange F).a₁ * x + (W.baseChange F).a₃) < 1 := by
        rw [hNegYEq]
        exact torsion_integrality_and_reduction.valuation_sub_lt_one (torsion_integrality_and_reduction.valuation_sub_lt_one
          (torsion_integrality_and_reduction.valuation_mul_lt_one_of_le_lt hℓ hValSub) hdy) (torsion_integrality_and_reduction.valuation_mul_lt_one_of_le_lt h1 hdx)
      have hSlopeEq : (x' - x) * (3 * x ^ 2 + 2 * (W.baseChange F).a₂ * x + (W.baseChange F).a₄
          - (W.baseChange F).a₁ * y - ℓ * (2 * y + (W.baseChange F).a₁ * x + (W.baseChange F).a₃)
          - (x' - x) * (ℓ ^ 2 + (W.baseChange F).a₁ * ℓ - 3 * x - (x' - x) - (W.baseChange F).a₂))
          = 0 := by
        linear_combination heq - hEqn
      have hTangent11 := (mul_eq_zero.mp hSlopeEq).resolve_left (sub_ne_zero.mpr (Ne.symm hX))
      have hShiftedA4Eq : 3 * x ^ 2 + 2 * (W.baseChange F).a₂ * x + (W.baseChange F).a₄
          - (W.baseChange F).a₁ * y = ℓ * (2 * y + (W.baseChange F).a₁ * x + (W.baseChange F).a₃)
          + (ℓ ^ 2 + (W.baseChange F).a₁ * ℓ - 3 * x - (x' - x) - (W.baseChange F).a₂)
            * (x' - x) := by
        linear_combination hTangent11
      refine ⟨hValLtOne25, ?_⟩
      rw [hShiftedA4Eq]
      refine torsion_integrality_and_reduction.valuation_add_lt_one (torsion_integrality_and_reduction.valuation_mul_lt_one_of_le_lt hℓ hValLtOne25)
        (torsion_integrality_and_reduction.valuation_mul_lt_one_of_le_lt ?_ hdx)
      have hValThreeX : v (3 * x) ≤ 1 :=
        torsion_integrality_and_reduction.valuation_mul_le_one (by simpa using torsion_integrality_and_reduction.valuation_map_int_le_one v 3) hx
      exact torsion_integrality_and_reduction.valuation_sub_le_one (torsion_integrality_and_reduction.valuation_sub_le_one (torsion_integrality_and_reduction.valuation_sub_le_one
        (torsion_integrality_and_reduction.valuation_add_le_one (torsion_integrality_and_reduction.valuation_pow_le_one hℓ 2)
          (torsion_integrality_and_reduction.valuation_mul_le_one h1 hℓ)) hValThreeX) (torsion_integrality_and_reduction.valuation_sub_le_one hx' hx)) h2
  have hD := torsion_integrality_and_reduction.discriminant_derivative_identity (W.baseChange F) x y heq
  have hDiscEq : (W.baseChange F).Δ = algebraMap ℤ F W.Δ := WeierstrassCurve.map_Δ _ _
  rw [hDiscEq, eq_intCast] at hD
  have hA2 : v ((W.baseChange F).a₂ + 3 * x) ≤ 1 := torsion_integrality_and_reduction.valuation_add_le_one h2
    (torsion_integrality_and_reduction.valuation_mul_le_one (by simpa using torsion_integrality_and_reduction.valuation_map_int_le_one v 3) hx)
  have hpp := torsion_integrality_and_reduction.valuation_pp_le_one h1 hA2 hValSmall.1.le hValSmall.2.le
  have hSecondFactorLeOne := torsion_integrality_and_reduction.valuation_second_factor_le_one h1 hA2 hValSmall.1.le hValSmall.2.le
  have hlt : v ((W.Δ : ℤ) : F) < 1 := by
    rw [hD]
    refine torsion_integrality_and_reduction.valuation_add_lt_one ?_ ?_
    · rw [mul_comm]
      exact torsion_integrality_and_reduction.valuation_mul_lt_one_of_le_lt hpp hValSmall.1
    · rw [mul_comm]
      exact torsion_integrality_and_reduction.valuation_mul_lt_one_of_le_lt hSecondFactorLeOne hValSmall.2
  rw [hΔ] at hlt
  exact lt_irrefl _ hlt

end ArithmeticCore.AbelianHeights2.Semiabelian2
