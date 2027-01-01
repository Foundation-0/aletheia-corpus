import Ising.Shared.Foundations.CollectedResults
import Ising.PaperI.LowTemperature.PlanarGeom

/-!
# The two-dimensional analogue: the first transverse coefficient

The remark of `manuscript/ising_obstructions_combined.tex` on the two-dimensional analogue
(l.1339-1343) concerns the zero-field square lattice with two couplings, `Q` for the
longitudinal bonds (direction `x`) and `V` for the transverse bonds (direction `y`), with plus
boundary condition outside the square `[0, L)²`:
`Ξ²_L(Q, V) = Σ_{S ⊆ [0, L)²} Q^{|∂_x S|/2} V^{|∂_y S|/2}`, with formal logarithm `log Ξ²_L`.
(This is not the isotropic square lattice in a field of the library's `PlaneFld*` files.)

Every occupied column of a nonempty `S` contributes at least two transverse boundary bonds, so
`Ξ²_L - 1` is divisible by `V` and the `V¹` part of `log Ξ²_L` is the `V¹` part of `Ξ²_L - 1`.
The sets with a single pair of transverse boundary bonds are the vertical intervals
`{c} × [m, m + ℓ)`, of weight `Q^ℓ V` (`CombRLowTPlanarGeom`). Hence, for `1 ≤ a ≤ L`,
`[Q^a V] log Ξ²_L = L (L + 1 - a)`, and `[Q⁰ V] log Ξ²_L = 0`. Dividing by `L²` and letting
`L → ∞` gives `[V] 𝓕²_LT(Q, V) = Σ_{ℓ ≥ 1} Q^ℓ = Q/(1 - Q)` coefficientwise: the first
transverse coefficient is not a polynomial in `Q`.
-/

open scoped PowerSeries Polynomial LaurentSeries
open Filter Topology

namespace Ising3D

noncomputable section

local notation "Ω" => LaurentSeries (ZMod 2)
local notation "𝔽" => RatFunc (ZMod 2)
local notation "𝔸" => Polynomial (ZMod 2)

/-- The square `[0, L)²`. -/
def combR_lt2_box (L : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.range L ×ˢ Finset.range L).image fun p ↦ ((p.1 : ℤ), (p.2 : ℤ))

/-- The plus-boundary partition polynomial of the square, normalised by the ground state:
`Ξ²_L(Q, V) = Σ_{S ⊆ [0,L)²} Q^{|∂_x S|/2} V^{|∂_y S|/2}` (`x` longitudinal). -/
def combR_lt2_Xi (L : ℕ) : MvPolynomial (Fin 2) ℤ :=
  ∑ S ∈ (combR_lt2_box L).powerset,
    MvPolynomial.X 0 ^ ((lowT_pbdry (1, 0) S).card / 2) *
      MvPolynomial.X 1 ^ ((lowT_pbdry (0, 1) S).card / 2)

/-- The formal logarithm of `Ξ²_L`. -/
def combR_lt2_logXi (L : ℕ) : MvPowerSeries (Fin 2) ℚ :=
  (PowerSeries.log ℚ).subst
    ((MvPolynomial.map (Int.castRingHom ℚ) (combR_lt2_Xi L) : MvPowerSeries (Fin 2) ℚ) - 1)

/-- `Ξ²_L` as a power series with rational coefficients. -/
noncomputable def combR_lt2_ser (L : ℕ) : MvPowerSeries (Fin 2) ℚ :=
  ((MvPolynomial.map (Int.castRingHom ℚ) (combR_lt2_Xi L) : MvPolynomial (Fin 2) ℚ) :
    MvPowerSeries (Fin 2) ℚ)

/-- The coefficients of `Ξ²_L`: the number of `S ⊆ [0, L)²` of exponent `e`. -/
theorem combR_lt2_coeff_ser (L : ℕ) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (combR_lt2_ser L) =
      ∑ S ∈ (combR_lt2_box L).powerset, if combR_lt2_expo S = e then 1 else 0 := by
  rw [combR_lt2_ser, MvPolynomial.coeff_coe, combR_lt2_Xi, map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [map_mul, map_pow, map_pow, MvPolynomial.map_X, MvPolynomial.map_X,
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, MvPolynomial.coeff_monomial, one_mul]
  rfl

/-- The coefficients of `Ξ²_L - 1`: the number of nonempty `S ⊆ [0, L)²` of exponent `e`. -/
theorem combR_lt2_coeff_ser_sub_one (L : ℕ) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (combR_lt2_ser L - 1) =
      ∑ S ∈ (combR_lt2_box L).powerset, if S.Nonempty ∧ combR_lt2_expo S = e then 1 else 0 := by
  rw [map_sub, combR_lt2_coeff_ser, MvPowerSeries.coeff_one,
    ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset (combR_lt2_box L)),
    ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset (combR_lt2_box L)),
    combR_lt2_expo_empty]
  have h : ∀ S ∈ (combR_lt2_box L).powerset.erase ∅,
      (if combR_lt2_expo S = e then (1 : ℚ) else 0) =
        if S.Nonempty ∧ combR_lt2_expo S = e then 1 else 0 := by
    intro S hS
    have hne : S.Nonempty := Finset.ne_empty_iff_nonempty.1 (Finset.ne_of_mem_erase hS)
    simp [hne]
  rw [Finset.sum_congr rfl h]
  simp only [Finset.not_nonempty_empty, false_and, ↓reduceIte, zero_add, eq_comm (a := e)]
  ring

/-- `Ξ²_L - 1` has no constant term. -/
theorem combR_lt2_constantCoeff_ser_sub_one (L : ℕ) :
    MvPowerSeries.constantCoeff (combR_lt2_ser L - 1) = 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, combR_lt2_coeff_ser_sub_one]
  refine Finset.sum_eq_zero fun S _ ↦ ite_eq_right_iff.2 fun h ↦ ?_
  have h1 := combR_lt2_one_le_expo_one h.1
  rw [h.2] at h1
  simp at h1

/-- Every nonempty `S` carries a factor `V`, so `(Ξ²_L - 1)^k` has no term `Q^a V^m` with
`m < k`. -/
theorem combR_lt2_le_of_coeff_pow_ne_zero (L k : ℕ) :
    ∀ e : Fin 2 →₀ ℕ, MvPowerSeries.coeff e ((combR_lt2_ser L - 1) ^ k) ≠ 0 → k ≤ e 1 := by
  induction k with
  | zero => exact fun e _ ↦ Nat.zero_le _
  | succ k ih =>
    intro e he
    rw [pow_succ, MvPowerSeries.coeff_mul] at he
    obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    have h1 := ih p.1 (left_ne_zero_of_mul hne)
    have h2 : MvPowerSeries.coeff p.2 (combR_lt2_ser L - 1) ≠ 0 := right_ne_zero_of_mul hne
    rw [combR_lt2_coeff_ser_sub_one] at h2
    obtain ⟨S, -, hS⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
    have hS' : S.Nonempty ∧ combR_lt2_expo S = p.2 := by
      by_contra h
      simp [h] at hS
    have hB := combR_lt2_one_le_expo_one hS'.1
    have he : e = p.1 + p.2 := (Finset.HasAntidiagonal.mem_antidiagonal.1 hp).symm
    have e1 : e 1 = p.1 1 + combR_lt2_expo S 1 := by
      rw [he, Finsupp.add_apply, hS'.2]
    omega

/-- The coefficient of `x^e` in `log Ξ²_L`: `Σ_{k ≤ |e|} [log]_k [x^e] (Ξ²_L - 1)^k`. -/
theorem combR_lt2_coeff_log (L : ℕ) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (combR_lt2_logXi L) =
      ∑ k ∈ Finset.range (e.degree + 1), PowerSeries.coeff k (PowerSeries.log ℚ) •
        MvPowerSeries.coeff e ((combR_lt2_ser L - 1) ^ k) := by
  rw [show combR_lt2_logXi L = (PowerSeries.log ℚ).subst (combR_lt2_ser L - 1) from rfl,
    PowerSeries.coeff_subst
      (PowerSeries.HasSubst.of_constantCoeff_zero (combR_lt2_constantCoeff_ser_sub_one L))]
  refine finsum_eq_sum_of_support_subset _ fun k hk ↦ ?_
  rw [Finset.coe_range, Set.mem_Iio]
  by_contra hk'
  apply hk
  dsimp only
  rw [MvPowerSeries.coeff_of_lt_order, smul_zero]
  exact lt_of_lt_of_le (by exact_mod_cast (by omega : e.degree < k))
    (MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero k
      (combR_lt2_constantCoeff_ser_sub_one L))

/-- At first order in `V` only the linear term of the logarithm contributes:
`[Q^a V] log Ξ²_L = [Q^a V] (Ξ²_L - 1)`. -/
theorem combR_lt2_coeff_log_first (L a : ℕ) :
    MvPowerSeries.coeff (lowT_mono a 1) (combR_lt2_logXi L) =
      MvPowerSeries.coeff (lowT_mono a 1) (combR_lt2_ser L - 1) := by
  rw [combR_lt2_coeff_log, Finset.sum_eq_single 1]
  · simp
  · intro k _ hk
    rcases k with _ | _ | k
    · simp
    · exact absurd rfl hk
    · by_cases h : MvPowerSeries.coeff (lowT_mono a 1) ((combR_lt2_ser L - 1) ^ (k + 2)) = 0
      · rw [h, smul_zero]
      · have := combR_lt2_le_of_coeff_pow_ne_zero L (k + 2) _ h
        simp at this
  · intro h1
    exfalso
    apply h1
    rw [Finset.mem_range, lowTM_degree_eq]
    simp

/-- `[V] log Ξ²_L` has no constant term in `Q`: every nonempty set has `|∂_x S| ≥ 2`. -/
theorem combR_lt2_coeff_first_zero (L : ℕ) :
    MvPowerSeries.coeff (lowT_mono 0 1) (combR_lt2_logXi L) = 0 := by
  rw [combR_lt2_coeff_log_first, combR_lt2_coeff_ser_sub_one]
  refine Finset.sum_eq_zero fun S _ ↦ ite_eq_right_iff.2 fun h ↦ ?_
  have h1 := combR_lt2_one_le_expo_zero h.1
  rw [h.2] at h1
  simp at h1

/-- **The first transverse coefficient in finite volume.** For `1 ≤ a ≤ L`,
`[Q^a V] log Ξ²_L = L (L + 1 - a)`, the number of vertical intervals of length `a` in the
square. -/
theorem combR_lt2_coeff_first (L a : ℕ) (ha : 1 ≤ a) (haL : a ≤ L) :
    MvPowerSeries.coeff (lowT_mono a 1) (combR_lt2_logXi L) = (L : ℚ) * ((L + 1 - a : ℕ) : ℚ) := by
  rw [combR_lt2_coeff_log_first, combR_lt2_coeff_ser_sub_one, Finset.sum_boole,
    combR_lt2_box, combR_lt2_card_filter L a ha haL]
  push_cast
  ring

/-- **The two-dimensional remark** (l.1339-1343): in the zero-field square lattice at low
temperature, `[V¹] 𝓕²_LT(Q, V) = Σ_{ℓ ≥ 1} Q^ℓ = Q/(1 - Q)`: the coefficientwise limit of
`L^{-2} [Q^a V¹] log Ξ²_L` is `1` for `a ≥ 1` and `0` for `a = 0`; in particular it is not a
polynomial in `Q`, and the hypothesis of `lt:lem:formal` fails at the first order. -/
theorem combR_lt2_firstCoeff (a : ℕ) :
    Tendsto (fun L : ℕ ↦ ((MvPowerSeries.coeff (lowT_mono a 1) (combR_lt2_logXi L) /
        (L : ℚ) ^ 2 : ℚ) : ℝ)) atTop (𝓝 (if 1 ≤ a then 1 else 0)) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp only [combR_lt2_coeff_first_zero, zero_div, Rat.cast_zero]
    simp
  · simp only [show 1 ≤ a from ha, ↓reduceIte]
    have hlim : Tendsto (fun L : ℕ ↦ (1 : ℝ) + (1 - (a : ℝ)) / (L : ℝ)) atTop (𝓝 1) := by
      have h := (tendsto_const_nhds (x := (1 - (a : ℝ)))).div_atTop tendsto_natCast_atTop_atTop
      simpa using tendsto_const_nhds.add h
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop a] with L hL
    have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [combR_lt2_coeff_first L a ha hL]
    push_cast [Nat.cast_sub (by omega : a ≤ L + 1)]
    field_simp
    ring

end

end Ising3D
