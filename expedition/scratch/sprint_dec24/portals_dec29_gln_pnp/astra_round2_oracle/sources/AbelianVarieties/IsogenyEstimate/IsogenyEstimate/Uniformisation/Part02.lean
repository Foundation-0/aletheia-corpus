import Mathlib
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.Uniformisation.WeierstrassHomomorphism
import AbelianVarieties.IsogenyEstimate.LegendreCurve.ValuationBound

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.TranscendenceArgument.UniformisationDescent

open Polynomial WeierstrassCurve.Affine IsogenyEstimate.TranscendenceArgument.U

noncomputable section

theorem alg_x_torsion (l : ℂ) (hl : IsAlgebraic ℚ l) (hl0 : l ≠ 0) (hl1 : l ≠ 1)
    (T : (Leg l).toAffine.Point) (n : ℕ) (hn : 0 < n) (hT : n • T = 0) (hT0 : T ≠ 0) :
    IsAlgebraic ℚ (xc T) := by
  by_contra hx
  set R : Subring ℂ := (integralClosure ℚ ℂ).toSubring with hR
  have hxR : xc T ∉ R := by
    intro hm
    exact hx (isAlgebraic_iff_isIntegral.mpr hm)
  obtain ⟨V, hRV, hxV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hxR
  have hlV : l ∈ V := hRV (show l ∈ integralClosure ℚ ℂ from isAlgebraic_iff_isIntegral.mp hl)
  have hnR : ((n : ℂ)) ∈ V := hRV (show (n : ℂ) ∈ integralClosure ℚ ℂ from
    (integralClosure ℚ ℂ).natCast_mem n)
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hninv : ((n : ℂ))⁻¹ ∈ V := hRV (show ((n : ℂ))⁻¹ ∈ integralClosure ℚ ℂ by
    have : ((n : ℂ))⁻¹ = algebraMap ℚ ℂ ((n : ℚ)⁻¹) := by simp
    rw [this]; exact (integralClosure ℚ ℂ).algebraMap_mem _)
  let u : Vˣ := ⟨⟨n, hnR⟩, ⟨_, hninv⟩, by ext; simp [hn0], by ext; simp [hn0]⟩
  have hvn : V.valuation (n : ℂ) = 1 := V.valuation_unit u
  have hvl : V.valuation l ≤ 1 := (V.valuation_le_one_iff l).mpr hlV
  have h := IsogenyEstimate.C.torsionAbscissaValuationBound_holds ℂ V.ValueGroup V.valuation l hl0 hl1 T n hn hT hT0
  rw [hvn, one_pow, mul_one, max_eq_left hvl] at h
  exact hxV ((V.valuation_le_one_iff _).mp h)

section Nodal

variable (l r s m : ℂ)

theorem prod_lin (x1 x2 x3 ε L c : ℂ)
    (hQ : ∀ t, (L * t + c) ^ 2 - (t - r) ^ 2 * (t - s) = -((t - x1) * (t - x2) * (t - x3)))
    (hm : m ^ 2 = r - s) (hε : ε ^ 2 = m ^ 2) :
    (L * x1 + c - ε * (x1 - r)) * (L * x2 + c - ε * (x2 - r)) * (L * x3 + c - ε * (x3 - r)) =
      (L * r + c) ^ 3 := by
  by_cases hα : L - ε = 0
  · have hL : L = ε := by linear_combination hα
    rw [hL]; ring
  · obtain ⟨α, hα'⟩ : ∃ α, α = L - ε := ⟨_, rfl⟩
    have hα0 : α ≠ 0 := by rw [hα']; exact hα
    obtain ⟨t0, ht0⟩ : ∃ t0, t0 = -(c + ε * r) / α := ⟨_, rfl⟩
    have hc : c = -α * t0 - ε * r := by rw [ht0]; field_simp; ring
    have hL : L = α + ε := by rw [hα']; ring
    subst hc hL
    have h0 := hQ t0
    have key : (t0 - x1) * (t0 - x2) * (t0 - x3) = (t0 - r) ^ 3 := by
      linear_combination h0 - (t0 - r) ^ 2 * hε - (t0 - r) ^ 2 * hm
    linear_combination (-α ^ 3) * key

variable (hf3 : ∀ x : ℂ, x ^ 3 + a2 l * x ^ 2 + l * x = (x - r) ^ 2 * (x - s))
  (hd : 3 * r ^ 2 + 2 * a2 l * r + l = 0) (hm : m ^ 2 = r - s)

include hf3 in
theorem leg_eq {x y : ℂ} (h : (Leg l).toAffine.Equation x y) : y ^ 2 = (x - r) ^ 2 * (x - s) := by
  rw [equation_iff] at h
  simp only [Leg] at h
  rw [← hf3]; linear_combination h

include hf3 hd hm in
theorem add_mul_sub_ne_zero_of_nonsingular {x y : ℂ} (h : (Leg l).toAffine.Nonsingular x y) (ε : ℂ) (hε : ε ^ 2 = m ^ 2) :
    y + ε * (x - r) ≠ 0 := by
  intro h0
  have he := leg_eq l r s hf3 h.1
  have hy : y = -ε * (x - r) := by linear_combination h0
  rw [hy] at he
  have hx3 : (x - r) ^ 3 = 0 := by linear_combination (-1 : ℂ) * he + (x - r) ^ 2 * hε + (x - r) ^ 2 * hm
  have hx : x = r := by have := pow_eq_zero_iff (n := 3) (by norm_num) |>.mp hx3; linear_combination this
  rw [hx, sub_self, mul_zero] at hy
  rw [hx, hy] at h
  have := (leg_two_torsion l r h).2
  apply this
  simp only [a2] at hd
  linear_combination hd

def lineQuotientFunction : (Leg l).toAffine.Point → ℂ
  | .zero => 1
  | .some x y _ => (y - m * (x - r)) / (y + m * (x - r))

include hf3 hd hm in
theorem chi_add (P Q : (Leg l).toAffine.Point) :
    lineQuotientFunction l r m (P + Q) = lineQuotientFunction l r m P * lineQuotientFunction l r m Q := by
  have hm' : (-m) ^ 2 = m ^ 2 := by ring
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · show lineQuotientFunction l r m (0 + Q) = lineQuotientFunction l r m 0 * lineQuotientFunction l r m Q
    rw [zero_add]; show _ = 1 * _; rw [one_mul]
  rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · show lineQuotientFunction l r m (_ + 0) = _ * lineQuotientFunction l r m 0
    rw [add_zero]; show _ = _ * 1; rw [mul_one]
  have d1 := add_mul_sub_ne_zero_of_nonsingular l r s m hf3 hd hm h₁ m rfl
  have n1 := add_mul_sub_ne_zero_of_nonsingular l r s m hf3 hd hm h₁ (-m) hm'
  have d2 := add_mul_sub_ne_zero_of_nonsingular l r s m hf3 hd hm h₂ m rfl
  have n2 := add_mul_sub_ne_zero_of_nonsingular l r s m hf3 hd hm h₂ (-m) hm'
  by_cases hxy : x₁ = x₂ ∧ y₁ = (Leg l).toAffine.negY x₂ y₂
  · rw [Point.add_of_Y_eq hxy.1 hxy.2]
    obtain ⟨rfl, hy⟩ := hxy
    simp only [negY, Leg, zero_mul, sub_zero] at hy
    subst hy
    simp only [lineQuotientFunction]
    rw [div_mul_div_comm, eq_div_iff (mul_ne_zero d1 d2)]
    ring
  · rw [Point.add_some hxy]
    have h3 := nonsingular_add h₁ h₂ hxy
    have d3 := add_mul_sub_ne_zero_of_nonsingular l r s m hf3 hd hm h3 m rfl
    have n3 := add_mul_sub_ne_zero_of_nonsingular l r s m hf3 hd hm h3 (-m) hm'
    have hQ := fun t => congrArg (Polynomial.eval t) (addPolynomial_slope h₁.1 h₂.1 hxy)
    have hy2 : y₂ = (Leg l).toAffine.slope x₁ x₂ y₁ y₂ * (x₂ - x₁) + y₁ := by
      by_cases hx : x₁ = x₂
      · have hy : y₁ ≠ (Leg l).toAffine.negY x₂ y₂ := fun h => hxy ⟨hx, h⟩
        have := Y_eq_of_Y_ne h₁.1 h₂.1 hx hy
        rw [← hx, ← this]; ring
      · rw [slope_of_X_ne hx]
        have : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
        field_simp; ring
    simp only [lineQuotientFunction]
    generalize (Leg l).toAffine.slope x₁ x₂ y₁ y₂ = L at d3 n3 hQ hy2 ⊢
    have hy3 : (Leg l).toAffine.addY x₁ x₂ y₁ L =
        -(L * ((Leg l).toAffine.addX x₁ x₂ L - x₁) + y₁) := by
      simp only [addY, negY, negAddY]
      simp only [Leg]; ring
    rw [hy3] at d3 n3 ⊢
    generalize (Leg l).toAffine.addX x₁ x₂ L = x₃ at d3 n3 hQ ⊢
    have hQ' : ∀ t, (L * t + (y₁ - L * x₁)) ^ 2 - (t - r) ^ 2 * (t - s) =
        -((t - x₁) * (t - x₂) * (t - x₃)) := by
      intro t
      have := hQ t
      simp only [addPolynomial_eq, Cubic.toPoly, Leg, eval_neg, eval_add, eval_mul, eval_pow,
        eval_C, eval_X, eval_sub] at this
      rw [← hf3]
      linear_combination this
    have Pm := prod_lin r s m x₁ x₂ x₃ m L (y₁ - L * x₁) hQ' hm rfl
    have Pp := prod_lin r s m x₁ x₂ x₃ (-m) L (y₁ - L * x₁) hQ' hm hm'
    rw [div_mul_div_comm, div_eq_div_iff d3 (mul_ne_zero d1 d2), hy2]
    linear_combination Pm - Pp

include hf3 hd hm in
theorem chi_nsmul (P : (Leg l).toAffine.Point) (n : ℕ) :
    lineQuotientFunction l r m (n • P) = lineQuotientFunction l r m P ^ n := by
  induction n with
  | zero => simp [lineQuotientFunction]
  | succ k ih => rw [succ_nsmul, chi_add l r s m hf3 hd hm, ih, pow_succ]

include hf3 hd hm in
theorem alg_nodal (hm0 : m ≠ 0) (hma : IsAlgebraic ℚ m) (hsa : IsAlgebraic ℚ s)
    (hra' : IsAlgebraic ℚ r)
    (x y : ℂ) (h : (Leg l).toAffine.Nonsingular x y)
    (hT : addOrderOf (Point.some x y h : (Leg l).toAffine.Point) ≠ 0) :
    IsAlgebraic ℚ x ∧ IsAlgebraic ℚ y := by
  set n := addOrderOf (Point.some x y h : (Leg l).toAffine.Point)
  have hn : 0 < n := Nat.pos_of_ne_zero hT
  have hnT := addOrderOf_nsmul_eq_zero (Point.some x y h : (Leg l).toAffine.Point)
  have hc := chi_nsmul l r s m hf3 hd hm (Point.some x y h) n
  rw [hnT] at hc
  simp only [lineQuotientFunction] at hc
  set u := (y - m * (x - r)) / (y + m * (x - r)) with hu
  have hd1 := add_mul_sub_ne_zero_of_nonsingular l r s m hf3 hd hm h m rfl
  have hn1 := add_mul_sub_ne_zero_of_nonsingular l r s m hf3 hd hm h (-m) (by ring)
  have hua : IsAlgebraic ℚ u := by
    refine ⟨X ^ n - C 1, X_pow_sub_C_ne_zero hn 1, ?_⟩
    simp [← hc]
  have he := leg_eq l r s hf3 h.1
  have hX : x - r ≠ 0 := by
    intro h0
    rw [h0] at hd1 he
    have : y = 0 := by simpa using he
    apply hd1; rw [this]; ring
  set t := y / (x - r) with ht
  have hu1 : u ≠ 1 := by
    intro h1
    rw [hu, div_eq_one_iff_eq hd1] at h1
    apply hm0
    have : 2 * m * (x - r) = 0 := by linear_combination -h1
    rcases mul_eq_zero.mp this with h2 | h2
    · rcases mul_eq_zero.mp h2 with h3 | h3
      · norm_num at h3
      · exact h3
    · exact absurd h2 hX
  have htu : t = m * (1 + u) / (1 - u) := by
    generalize hD : y + m * (x - r) = D at hd1 hu
    have e1 : 1 - u = (2 * m * (x - r)) / D := by
      rw [hu, eq_div_iff hd1, sub_mul, div_mul_cancel₀ _ hd1, one_mul, ← hD]; ring
    have e2 : 1 + u = (2 * y) / D := by
      rw [hu, eq_div_iff hd1, add_mul, div_mul_cancel₀ _ hd1, one_mul, ← hD]; ring
    rw [e1, e2, ht]
    field_simp
  have hxt : x = t ^ 2 + s := by
    rw [ht, div_pow, he]
    field_simp
    ring
  have hyt : y = t * (x - r) := by rw [ht]; field_simp
  have mem : ∀ z : ℂ, IsAlgebraic ℚ z ↔ z ∈ algebraicClosure ℚ ℂ := fun z =>
    (mem_algebraicClosure_iff).symm
  have hta : t ∈ algebraicClosure ℚ ℂ := by
    rw [htu]
    have hu' := (mem u).mp hua
    have hm' := (mem m).mp hma
    exact div_mem (mul_mem hm' (add_mem (one_mem _) hu')) (sub_mem (one_mem _) hu')
  have hxa : x ∈ algebraicClosure ℚ ℂ := by
    rw [hxt]; exact add_mem (pow_mem hta 2) ((mem s).mp hsa)
  have hra : r ∈ algebraicClosure ℚ ℂ := (mem r).mp hra'
  refine ⟨(mem x).mpr hxa, (mem y).mpr ?_⟩
  rw [hyt]; exact mul_mem hta (sub_mem hxa hra)

end Nodal

end

end IsogenyEstimate.TranscendenceArgument.UniformisationDescent

namespace IsogenyEstimate.TranscendenceArgument

open Polynomial WeierstrassCurve.Affine IsogenyEstimate.TranscendenceArgument.U IsogenyEstimate.TranscendenceArgument.UniformisationDescent

theorem U4c_holds : IsogenyEstimate.TranscendenceArgument.U.U4c := by
  intro l hl x y h hT
  have mem : ∀ z : ℂ, IsAlgebraic ℚ z ↔ z ∈ algebraicClosure ℚ ℂ := fun z =>
    (mem_algebraicClosure_iff).symm
  have alg1 : IsAlgebraic ℚ (1 : ℂ) := isAlgebraic_one
  have alg0 : IsAlgebraic ℚ (0 : ℂ) := isAlgebraic_zero
  by_cases hl0 : l = 0
  · subst hl0
    have hI : IsAlgebraic ℚ Complex.I :=
      ⟨X ^ 2 + C 1, X_pow_add_C_ne_zero (by norm_num) 1, by simp [Complex.I_sq]⟩
    exact alg_nodal 0 0 1 Complex.I (fun z => by simp only [a2]; ring) (by simp [a2])
      (by rw [Complex.I_sq]; ring) Complex.I_ne_zero hI alg1 alg0 x y h hT
  by_cases hl1 : l = 1
  · subst hl1
    exact alg_nodal 1 1 0 1 (fun z => by simp only [a2]; ring) (by simp only [a2]; norm_num)
      (by norm_num) one_ne_zero alg1 alg0 alg1 x y h hT
  have hn : 0 < addOrderOf (Point.some x y h : (Leg l).toAffine.Point) := Nat.pos_of_ne_zero hT
  have hx := alg_x_torsion l hl hl0 hl1 (Point.some x y h) _ hn
    (addOrderOf_nsmul_eq_zero _) (by simp)
  change IsAlgebraic ℚ x at hx
  refine ⟨hx, ?_⟩
  have he := h.1
  rw [equation_iff] at he
  simp only [Leg] at he
  have hy2 : y ^ 2 ∈ algebraicClosure ℚ ℂ := by
    have e : y ^ 2 = x ^ 3 + a2 l * x ^ 2 + l * x := by linear_combination he
    have hxA := (mem x).mp hx
    have hlA := (mem l).mp hl
    have ha2 : a2 l ∈ algebraicClosure ℚ ℂ := by
      simp only [a2]; exact neg_mem (add_mem (one_mem _) hlA)
    rw [e]
    exact add_mem (add_mem (pow_mem hxA 3) (mul_mem ha2 (pow_mem hxA 2))) (mul_mem hlA hxA)
  exact IsAlgebraic.of_pow (n := 2) (by norm_num) ((mem _).mpr hy2)

end IsogenyEstimate.TranscendenceArgument
