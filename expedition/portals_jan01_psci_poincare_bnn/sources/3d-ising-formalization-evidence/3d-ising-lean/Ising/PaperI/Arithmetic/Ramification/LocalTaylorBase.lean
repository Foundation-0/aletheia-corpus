import Ising.PaperI.Arithmetic.Ramification.Definitions

/-!
# The Taylor homomorphism of `𝔽₂((1/x))` (helper for `CombRDLocTaylor.lean`)

On `𝕃 = 𝔽₂((w))`, `w = 1/x`, the termwise Hasse derivatives `D_x^{[j]} = combRD_hasseW j`
are the coefficients of a ring homomorphism `combRD_locTaylor_base : 𝕃 →+* 𝕃⟦Z⟧`,
`f ↦ Σ_j D_x^{[j]} f Z^j`, with constant coefficient `f` and `x ↦ x + Z`.

The Leibniz rule `D^{[j]}(fg) = Σ_{a+b=j} D^{[a]} f D^{[b]} g` is proved by writing
`f = w^s F(w)` with `F ∈ 𝔽₂[[w]]` (`combRD_locTaylor_hasseW_shift`): then
`D^{[j]} f = w^{s+j} Σ_n binom(-(n+s), j) F_n w^n`, and the identity reduces to the
Chu-Vandermonde identity `binom(r + r', j) = Σ_{a+b=j} binom(r, a) binom(r', b)` over `ℤ`
(`Ring.add_choose_eq`). The file also proves the `p`-basis decomposition
`𝕃 = 𝕃² + 𝕃² w` (`combRD_locTaylor_sq_decomp`, even and odd parts).
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open PowerSeries

local notation "𝕃" => LaurentSeries (ZMod 2)

/-- The shifted Hasse coefficient series: for `s : ℤ`, `j : ℕ` and `F ∈ 𝔽₂[[w]]`, the power
series `Σ_n binom(-(n + s), j) F_n w^n`, so that `D_x^{[j]}(w^s F) = w^{s+j}` times it. -/
def combRD_locTaylor_shift (s : ℤ) (j : ℕ) (F : PowerSeries (ZMod 2)) : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun n ↦ ((Ring.choose (-((n : ℤ) + s)) j : ℤ) : ZMod 2) * coeff n F

/-- **Leibniz rule for the shifted series** (Chu-Vandermonde): the shifted series of `F G` at
shift `s + t` is `Σ_{a+b=j}` of the products of the shifted series of `F` at `s` and `G` at `t`. -/
theorem combRD_locTaylor_shift_mul (s t : ℤ) (j : ℕ) (F G : PowerSeries (ZMod 2)) :
    combRD_locTaylor_shift (s + t) j (F * G) =
      ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal j,
        combRD_locTaylor_shift s ab.1 F * combRD_locTaylor_shift t ab.2 G := by
  ext n
  simp only [combRD_locTaylor_shift, coeff_mk, coeff_mul, map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hx' : x.1 + x.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have h : -((n : ℤ) + (s + t)) = -((x.1 : ℤ) + s) + -((x.2 : ℤ) + t) := by
    rw [← hx']
    push_cast
    ring
  rw [h, Ring.add_choose_eq _ (Commute.all _ _)]
  push_cast
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun ab _ ↦ by ring

/-- The coefficient of `w^m` in `D_x^{[j]} f` is `binom(-(m - j), j) f_{m-j}`. -/
theorem combRD_locTaylor_hasseW_coeff (j : ℕ) (f : 𝕃) (m : ℤ) :
    (combRD_hasseW j f).coeff m = ((Ring.choose (-(m - j)) j : ℤ) : ZMod 2) * f.coeff (m - j) :=
  rfl

/-- `D_x^{[j]}(w^s F) = w^{s+j} Σ_n binom(-(n + s), j) F_n w^n` for a power series `F`. -/
theorem combRD_locTaylor_hasseW_shift (s : ℤ) (j : ℕ) (F : PowerSeries (ZMod 2)) :
    combRD_hasseW j (HahnSeries.single s 1 * HahnSeries.ofPowerSeries ℤ (ZMod 2) F) =
      HahnSeries.single (s + j) 1 *
        HahnSeries.ofPowerSeries ℤ (ZMod 2) (combRD_locTaylor_shift s j F) := by
  ext m
  rw [combRD_locTaylor_hasseW_coeff, HahnSeries.coeff_single_mul,
    HahnSeries.coeff_single_mul, one_mul, one_mul, PowerSeries.coeff_coe,
    PowerSeries.coeff_coe, show m - j - s = m - (s + j) by ring]
  split_ifs with hlt
  · rw [mul_zero]
  · rw [combRD_locTaylor_shift, coeff_mk, Int.natAbs_of_nonneg (not_lt.mp hlt)]
    congr 4
    ring

/-- Every Laurent series is `w^s F(w)` for some `s : ℤ` and some power series `F`. -/
theorem combRD_locTaylor_exists_shift (f : 𝕃) :
    ∃ (s : ℤ) (F : PowerSeries (ZMod 2)),
      f = HahnSeries.single s 1 * HahnSeries.ofPowerSeries ℤ (ZMod 2) F :=
  ⟨_, _, (LaurentSeries.single_order_mul_powerSeriesPart f).symm⟩

/-- **Leibniz rule** for the Hasse derivatives on `𝕃`:
`D_x^{[j]}(fg) = Σ_{a+b=j} D_x^{[a]} f D_x^{[b]} g`. -/
theorem combRD_locTaylor_hasseW_mul (j : ℕ) (f g : 𝕃) :
    combRD_hasseW j (f * g) =
      ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal j,
        combRD_hasseW ab.1 f * combRD_hasseW ab.2 g := by
  obtain ⟨s, F, rfl⟩ := combRD_locTaylor_exists_shift f
  obtain ⟨t, G, rfl⟩ := combRD_locTaylor_exists_shift g
  have hfg : HahnSeries.single s (1 : ZMod 2) * HahnSeries.ofPowerSeries ℤ (ZMod 2) F *
      (HahnSeries.single t 1 * HahnSeries.ofPowerSeries ℤ (ZMod 2) G) =
      HahnSeries.single (s + t) 1 * HahnSeries.ofPowerSeries ℤ (ZMod 2) (F * G) := by
    have h1 : HahnSeries.single (s + t) (1 : ZMod 2) =
        HahnSeries.single s 1 * HahnSeries.single t 1 := by
      rw [HahnSeries.single_mul_single, one_mul]
    rw [h1, map_mul]
    ring
  rw [hfg, combRD_locTaylor_hasseW_shift, combRD_locTaylor_shift_mul, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ab hab ↦ ?_
  have hab' : ab.1 + ab.2 = j := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
  have h1 : HahnSeries.single (s + t + (j : ℤ)) (1 : ZMod 2) =
      HahnSeries.single (s + ab.1) 1 * HahnSeries.single (t + ab.2) 1 := by
    rw [HahnSeries.single_mul_single, one_mul, ← hab']
    push_cast
    ring_nf
  rw [combRD_locTaylor_hasseW_shift, combRD_locTaylor_hasseW_shift, map_mul, h1]
  ring

/-- `D_x^{[j]}` is additive. -/
theorem combRD_locTaylor_hasseW_add (j : ℕ) (f g : 𝕃) :
    combRD_hasseW j (f + g) = combRD_hasseW j f + combRD_hasseW j g := by
  ext m
  rw [HahnSeries.coeff_add, combRD_locTaylor_hasseW_coeff, combRD_locTaylor_hasseW_coeff,
    combRD_locTaylor_hasseW_coeff, HahnSeries.coeff_add, mul_add]

/-- `D_x^{[j]} 0 = 0`. -/
theorem combRD_locTaylor_hasseW_zero (j : ℕ) : combRD_hasseW j (0 : 𝕃) = 0 := by
  ext m
  rw [combRD_locTaylor_hasseW_coeff, HahnSeries.coeff_zero, HahnSeries.coeff_zero, mul_zero]

/-- `D_x^{[0]}` is the identity. -/
theorem combRD_locTaylor_hasseW_zero_left (f : 𝕃) : combRD_hasseW 0 f = f := by
  ext m
  rw [combRD_locTaylor_hasseW_coeff, Ring.choose_zero_right, Int.cast_one, one_mul,
    Nat.cast_zero, sub_zero]

/-- `D_x^{[j]} 1 = [j = 0]`. -/
theorem combRD_locTaylor_hasseW_one (j : ℕ) :
    combRD_hasseW j (1 : 𝕃) = if j = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [combRD_locTaylor_hasseW_zero_left]
    simp only [↓reduceIte]
  simp only [hj.ne', ↓reduceIte]
  ext m
  rw [combRD_locTaylor_hasseW_coeff, HahnSeries.coeff_one, HahnSeries.coeff_zero]
  split_ifs with hm
  · rw [hm, neg_zero, Ring.choose_zero_pos ℤ hj, Int.cast_zero, zero_mul]
  · rw [mul_zero]

/-- The Taylor homomorphism of `𝕃 = 𝔽₂((1/x))`: `f ↦ Σ_j D_x^{[j]} f Z^j`, a ring homomorphism
`𝕃 →+* 𝕃⟦Z⟧` by the Leibniz rule (it is `f(x) ↦ f(x + Z)`). -/
def combRD_locTaylor_base : 𝕃 →+* PowerSeries 𝕃 where
  toFun f := PowerSeries.mk fun j ↦ combRD_hasseW j f
  map_one' := by
    ext j
    rw [coeff_mk, combRD_locTaylor_hasseW_one, coeff_one]
  map_mul' f g := by
    ext j
    rw [coeff_mk, coeff_mul, combRD_locTaylor_hasseW_mul]
    simp only [coeff_mk]
  map_zero' := by
    ext j
    rw [coeff_mk, combRD_locTaylor_hasseW_zero, map_zero]
  map_add' f g := by
    ext j
    rw [coeff_mk, map_add, coeff_mk, coeff_mk, combRD_locTaylor_hasseW_add]

/-- The coefficients of `combRD_locTaylor_base f` are the Hasse derivatives `D_x^{[j]} f`. -/
theorem combRD_locTaylor_base_coeff (j : ℕ) (f : 𝕃) :
    coeff j (combRD_locTaylor_base f) = combRD_hasseW j f := by
  rw [combRD_locTaylor_base, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, coeff_mk]

/-- The constant coefficient of `combRD_locTaylor_base f` is `f`. -/
theorem combRD_locTaylor_base_constantCoeff (f : 𝕃) :
    constantCoeff (combRD_locTaylor_base f) = f := by
  rw [← coeff_zero_eq_constantCoeff_apply, combRD_locTaylor_base_coeff,
    combRD_locTaylor_hasseW_zero_left]

/-- `combRD_locTaylor_base` sends `x` to `x + Z`. -/
theorem combRD_locTaylor_base_xw :
    combRD_locTaylor_base combRD_xw = C combRD_xw + X := by
  ext j : 1
  rw [combRD_locTaylor_base_coeff, map_add, coeff_C, coeff_X]
  rcases j with _ | _ | j
  · rw [combRD_locTaylor_hasseW_zero_left]
    simp
  · ext m
    simp only [combRD_locTaylor_hasseW_coeff, combRD_xw, HahnSeries.coeff_single,
      HahnSeries.coeff_add]
    split_ifs with h1 h2 h2 <;> first | omega | simp_all
  · ext m
    simp only [combRD_locTaylor_hasseW_coeff, combRD_xw, HahnSeries.coeff_single,
      show j + 1 + 1 ≠ 0 by omega, show j + 1 + 1 ≠ 1 by omega, ↓reduceIte, add_zero,
      HahnSeries.coeff_zero]
    split_ifs with h
    · rw [show -(m - ((j + 1 + 1 : ℕ) : ℤ)) = ((1 : ℕ) : ℤ) by omega, Ring.choose_natCast,
        Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, Int.cast_zero, zero_mul]
    · rw [mul_zero]

/-- `x · w = 1` in `𝕃`. -/
theorem combRD_locTaylor_xw_mul_ww : combRD_xw * combRD_ww = 1 := by
  rw [combRD_xw, combRD_ww, HahnSeries.single_mul_single, one_mul, neg_add_cancel,
    HahnSeries.single_zero_one]

/-- Over `𝔽₂`, every power series is `A² + w B²` (even and odd parts). -/
theorem combRD_locTaylor_ps_sq_decomp (F : PowerSeries (ZMod 2)) :
    ∃ A B : PowerSeries (ZMod 2), F = A ^ 2 + X * B ^ 2 := by
  have hsq : ∀ (G : PowerSeries (ZMod 2)) (k : ℕ),
      coeff k (G ^ 2) = if 2 ∣ k then coeff (k / 2) G else 0 := by
    intro G k
    have h := artTower_coeff_pow_two_pow G 1 k
    rw [pow_one] at h
    rw [h]
    split_ifs
    · exact ZMod.pow_card _
    · rfl
  refine ⟨mk fun n ↦ coeff (2 * n) F, mk fun n ↦ coeff (2 * n + 1) F, ?_⟩
  ext n
  rw [map_add]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [hsq, ite_eq_left (dvd_mul_right 2 k), Nat.mul_div_cancel_left k two_pos, coeff_mk]
    rcases k with _ | k
    · rw [coeff_zero_X_mul, add_zero]
    · rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, coeff_succ_X_mul, hsq,
        ite_eq_right (by omega), add_zero]
  · rw [hsq, ite_eq_right (by omega), zero_add, coeff_succ_X_mul, hsq,
      ite_eq_left (dvd_mul_right 2 k), Nat.mul_div_cancel_left k two_pos, coeff_mk]

/-- **`p`-basis of `𝕃`**: every `f ∈ 𝔽₂((w))` is `a² + b² w`. -/
theorem combRD_locTaylor_sq_decomp (f : 𝕃) : ∃ a b : 𝕃, f = a ^ 2 + b ^ 2 * combRD_ww := by
  have heven : ∀ (r : ℤ) (F : PowerSeries (ZMod 2)), ∃ a b : 𝕃,
      HahnSeries.single (2 * r) 1 * HahnSeries.ofPowerSeries ℤ (ZMod 2) F =
        a ^ 2 + b ^ 2 * combRD_ww := by
    intro r F
    obtain ⟨A, B, rfl⟩ := combRD_locTaylor_ps_sq_decomp F
    refine ⟨HahnSeries.single r 1 * HahnSeries.ofPowerSeries ℤ (ZMod 2) A,
      HahnSeries.single r 1 * HahnSeries.ofPowerSeries ℤ (ZMod 2) B, ?_⟩
    have h2 : HahnSeries.single (2 * r) (1 : ZMod 2) =
        HahnSeries.single r 1 * HahnSeries.single r 1 := by
      rw [HahnSeries.single_mul_single, one_mul, two_mul]
    rw [h2, map_add, map_mul, map_pow, map_pow, HahnSeries.ofPowerSeries_X, combRD_ww]
    ring
  obtain ⟨s, F, rfl⟩ := combRD_locTaylor_exists_shift f
  obtain ⟨r, rfl | rfl⟩ := Int.even_or_odd' s
  · exact heven r F
  · obtain ⟨a, b, h⟩ := heven r (X * F)
    refine ⟨a, b, ?_⟩
    rw [← h, map_mul, HahnSeries.ofPowerSeries_X, ← mul_assoc, HahnSeries.single_mul_single,
      one_mul]

end

end Ising3D
