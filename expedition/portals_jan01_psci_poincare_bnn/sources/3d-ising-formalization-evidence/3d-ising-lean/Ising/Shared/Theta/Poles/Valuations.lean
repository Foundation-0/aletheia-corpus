import Ising.Shared.Theta.Growth.CoordinateY

/-!
# Stage C4 (tools): pole bounds for an additive valuation and truncated slope bounds

Tools for Proposition 6.3 of the article on the cubic Ising model. For an intermediate field
`L` of `F₂((y))/F₂(y)` and an additive valuation `v` of `L`, `artTowerC4_Good v k x` says that
`x ∈ L` has pole at most `k ∈ ℚ` (`v x ≥ ⌈-k⌉`). Pole bounds add under products and are stable
under sums.

For a power series `F` over `F₂((y))` (in the increment `t`), `artTowerC4_Slope v α N F` says
that the coefficient of `t^j`, `j < N`, has pole at most `α j`. Slope bounds are stable under
products, powers, inverses (constant coefficient `1`) and odd roots (the article's algebra
`𝓑_c`), and under congruences modulo `t^N`.
-/

open PowerSeries

namespace Ising3D

section Good

variable {L : IntermediateField (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2))}
  (v : AddValuation L (WithTop ℤ))

/-- `x ∈ L` has pole at most `k` for the valuation `v`, i.e. `v x ≥ ⌈-k⌉`. -/
def artTowerC4_Good (k : ℚ) (x : LaurentSeries (ZMod 2)) : Prop :=
  ∃ hx : x ∈ L, ((⌈-k⌉ : ℤ) : WithTop ℤ) ≤ v ⟨x, hx⟩

variable {v}

/-- An element of `L` whose valuation is `m` has pole at most `-m`. -/
theorem artTowerC4_good_of_val {x : LaurentSeries (ZMod 2)} (hx : x ∈ L) {m : ℤ}
    (hm : v ⟨x, hx⟩ = (m : WithTop ℤ)) : artTowerC4_Good v (-m) x :=
  ⟨hx, by rw [hm, neg_neg, Int.ceil_intCast]⟩

/-- An element of `L` whose valuation is at least `m` has pole at most `-m`. -/
theorem artTowerC4_good_of_le {x : LaurentSeries (ZMod 2)} (hx : x ∈ L) {m : ℤ}
    (hm : (m : WithTop ℤ) ≤ v ⟨x, hx⟩) : artTowerC4_Good v (-m) x :=
  ⟨hx, by rwa [neg_neg, Int.ceil_intCast]⟩

/-- The inverse of an element of valuation `m` has pole at most `m`. -/
theorem artTowerC4_good_inv {x : LaurentSeries (ZMod 2)} (hx : x ∈ L) {m : ℤ}
    (hm : v ⟨x, hx⟩ = (m : WithTop ℤ)) : artTowerC4_Good v m x⁻¹ := by
  refine ⟨inv_mem hx, ?_⟩
  have h : (⟨x⁻¹, inv_mem hx⟩ : L) = (⟨x, hx⟩ : L)⁻¹ := rfl
  rw [h, AddValuation.map_inv, hm, Int.ceil_neg, Int.floor_intCast]
  rfl

/-- Pole bounds are monotone. -/
theorem artTowerC4_good_mono {k k' : ℚ} {x : LaurentSeries (ZMod 2)} (h : k ≤ k')
    (hx : artTowerC4_Good v k x) : artTowerC4_Good v k' x := by
  obtain ⟨hx, hv⟩ := hx
  exact ⟨hx, le_trans (WithTop.coe_le_coe.mpr (Int.ceil_mono (neg_le_neg h))) hv⟩

/-- `0` has every pole bound. -/
theorem artTowerC4_good_zero (k : ℚ) : artTowerC4_Good v k 0 :=
  ⟨zero_mem L, by
    have h : (⟨0, zero_mem L⟩ : L) = 0 := rfl
    rw [h, AddValuation.map_zero]
    exact le_top⟩

/-- `1` has pole at most `0`. -/
theorem artTowerC4_good_one : artTowerC4_Good v 0 1 :=
  ⟨one_mem L, by
    have h : (⟨1, one_mem L⟩ : L) = 1 := rfl
    rw [h, AddValuation.map_one, neg_zero, Int.ceil_zero]
    rfl⟩

/-- Pole bounds are stable under sums. -/
theorem artTowerC4_good_add {k : ℚ} {x y : LaurentSeries (ZMod 2)} (hx : artTowerC4_Good v k x)
    (hy : artTowerC4_Good v k y) : artTowerC4_Good v k (x + y) := by
  obtain ⟨hx, hvx⟩ := hx
  obtain ⟨hy, hvy⟩ := hy
  refine ⟨add_mem hx hy, ?_⟩
  have h : (⟨x + y, add_mem hx hy⟩ : L) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
  rw [h]
  exact AddValuation.map_le_add v hvx hvy

/-- Pole bounds are stable under negation. -/
theorem artTowerC4_good_neg {k : ℚ} {x : LaurentSeries (ZMod 2)} (hx : artTowerC4_Good v k x) :
    artTowerC4_Good v k (-x) := by
  obtain ⟨hx, hvx⟩ := hx
  refine ⟨neg_mem hx, ?_⟩
  have h : (⟨-x, neg_mem hx⟩ : L) = -⟨x, hx⟩ := rfl
  rw [h, AddValuation.map_neg]
  exact hvx

/-- Pole bounds are stable under differences. -/
theorem artTowerC4_good_sub {k : ℚ} {x y : LaurentSeries (ZMod 2)} (hx : artTowerC4_Good v k x)
    (hy : artTowerC4_Good v k y) : artTowerC4_Good v k (x - y) := by
  rw [sub_eq_add_neg]
  exact artTowerC4_good_add hx (artTowerC4_good_neg hy)

/-- Pole bounds add under products. -/
theorem artTowerC4_good_mul {k k' : ℚ} {x y : LaurentSeries (ZMod 2)}
    (hx : artTowerC4_Good v k x) (hy : artTowerC4_Good v k' y) :
    artTowerC4_Good v (k + k') (x * y) := by
  obtain ⟨hx, hvx⟩ := hx
  obtain ⟨hy, hvy⟩ := hy
  refine ⟨mul_mem hx hy, ?_⟩
  have h : (⟨x * y, mul_mem hx hy⟩ : L) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
  rw [h, AddValuation.map_mul]
  refine le_trans ?_ (add_le_add hvx hvy)
  rw [← WithTop.coe_add, WithTop.coe_le_coe, neg_add]
  exact Int.ceil_add_le _ _

/-- Pole bounds of powers. -/
theorem artTowerC4_good_pow {k : ℚ} {x : LaurentSeries (ZMod 2)} (hx : artTowerC4_Good v k x)
    (n : ℕ) : artTowerC4_Good v (n * k) (x ^ n) := by
  induction n with
  | zero => simpa using artTowerC4_good_one (v := v)
  | succ n ih =>
    rw [pow_succ]
    convert artTowerC4_good_mul ih hx using 1
    push_cast
    ring

/-- Pole bounds are stable under finite sums. -/
theorem artTowerC4_good_sum {ι : Type*} (s : Finset ι) {k : ℚ} {f : ι → LaurentSeries (ZMod 2)}
    (hf : ∀ i ∈ s, artTowerC4_Good v k (f i)) : artTowerC4_Good v k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact artTowerC4_good_zero k
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact artTowerC4_good_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Pole bounds are stable under multiplication by natural numbers. -/
theorem artTowerC4_good_nsmul {k : ℚ} {x : LaurentSeries (ZMod 2)} (hx : artTowerC4_Good v k x)
    (n : ℕ) : artTowerC4_Good v k (n • x) := by
  induction n with
  | zero => rw [zero_smul]; exact artTowerC4_good_zero k
  | succ n ih => rw [succ_nsmul]; exact artTowerC4_good_add ih hx

end Good

/-! ## Slope bounds for truncated power series -/

section Slope

variable {L : IntermediateField (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2))}
  {v : AddValuation L (WithTop ℤ)}

variable (v) in
/-- The coefficients of `t^j`, `j < N`, of `F` lie in `L` and have pole at most `α j`. -/
def artTowerC4_Slope (α : ℚ) (N : ℕ) (F : PowerSeries (LaurentSeries (ZMod 2))) : Prop :=
  ∀ j < N, artTowerC4_Good v (α * j) (coeff j F)

/-- Slope bounds are monotone in the truncation order. -/
theorem artTowerC4_slope_mono {α : ℚ} {N N' : ℕ} {F : PowerSeries (LaurentSeries (ZMod 2))}
    (h : N' ≤ N) (hF : artTowerC4_Slope v α N F) : artTowerC4_Slope v α N' F :=
  fun j hj ↦ hF j (lt_of_lt_of_le hj h)

/-- The series `1` has every slope bound. -/
theorem artTowerC4_slope_one (α : ℚ) (N : ℕ) : artTowerC4_Slope v α N 1 := by
  intro j _
  rw [coeff_one]
  split_ifs with h
  · rw [h, Nat.cast_zero, mul_zero]
    exact artTowerC4_good_one
  · exact artTowerC4_good_zero _

/-- Slope bounds only depend on the class modulo `t^N`. -/
theorem artTowerC4_slope_congr {α : ℚ} {N : ℕ} {F G : PowerSeries (LaurentSeries (ZMod 2))}
    (h : (X : PowerSeries (LaurentSeries (ZMod 2))) ^ N ∣ F - G)
    (hF : artTowerC4_Slope v α N F) : artTowerC4_Slope v α N G := by
  intro j hj
  rw [X_pow_dvd_iff] at h
  have hj' := h j hj
  rw [map_sub, sub_eq_zero] at hj'
  rw [← hj']
  exact hF j hj

/-- Slope bounds are stable under products. -/
theorem artTowerC4_slope_mul {α : ℚ} {N : ℕ} {F G : PowerSeries (LaurentSeries (ZMod 2))}
    (hF : artTowerC4_Slope v α N F) (hG : artTowerC4_Slope v α N G) :
    artTowerC4_Slope v α N (F * G) := by
  intro j hj
  rw [coeff_mul]
  refine artTowerC4_good_sum _ fun p hp ↦ ?_
  have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have e : α * j = α * p.1 + α * p.2 := by rw [← h]; push_cast; ring
  rw [e]
  exact artTowerC4_good_mul (hF _ (by omega)) (hG _ (by omega))

/-- Slope bounds are stable under powers. -/
theorem artTowerC4_slope_pow {α : ℚ} {N : ℕ} {F : PowerSeries (LaurentSeries (ZMod 2))}
    (hF : artTowerC4_Slope v α N F) (k : ℕ) : artTowerC4_Slope v α N (F ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact artTowerC4_slope_one α N
  | succ k ih => rw [pow_succ]; exact artTowerC4_slope_mul ih hF

/-- Slope bounds pass to inverses: if `F G = 1` with `F(0) = 1` and `F` has slope `α`, so has
`G` (`G_{k+1} = -Σ_{a ≥ 1} F_a G_{k+1-a}`). -/
theorem artTowerC4_slope_of_mul_eq_one {α : ℚ} {N : ℕ}
    {F G : PowerSeries (LaurentSeries (ZMod 2))} (h1 : constantCoeff F = 1)
    (hF : artTowerC4_Slope v α N F) (hFG : F * G = 1) : artTowerC4_Slope v α N G := by
  have h0 : coeff 0 G = 1 := by
    have h := congrArg constantCoeff hFG
    rw [map_mul, h1, one_mul, map_one] at h
    rw [coeff_zero_eq_constantCoeff_apply, h]
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    rcases i with _ | k
    · rw [h0, Nat.cast_zero, mul_zero]
      exact artTowerC4_good_one
    · have h := congrArg (coeff (k + 1)) hFG
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_succ, coeff_one] at h
      simp only [Nat.succ_ne_zero, ↓reduceIte] at h
      rw [coeff_zero_eq_constantCoeff_apply, h1, one_mul] at h
      have hk : coeff (k + 1) G =
          -(∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, coeff (p.1 + 1) F * coeff p.2 G) := by
        rw [eq_neg_iff_add_eq_zero]
        exact h
      rw [hk]
      refine artTowerC4_good_neg (artTowerC4_good_sum _ fun p hp ↦ ?_)
      have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      have e : α * ((k + 1 : ℕ) : ℚ) = α * ((p.1 + 1 : ℕ) : ℚ) + α * (p.2 : ℚ) := by
        rw [← hp']; push_cast; ring
      rw [e]
      exact artTowerC4_good_mul (hF _ (by omega)) (ih _ (by omega) (by omega))

/-- Squares in characteristic two: the slope of `F²` below `N` only needs the slope of `F`
below `⌈N/2⌉`. -/
theorem artTowerC4_slope_sq {α : ℚ} {N : ℕ} {F : PowerSeries (LaurentSeries (ZMod 2))}
    (hF : artTowerC4_Slope v α ((N + 1) / 2) F) : artTowerC4_Slope v α N (F ^ 2) := by
  have hchar : CharP (LaurentSeries (ZMod 2)) 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) (LaurentSeries (ZMod 2))).injective 2
  intro i hi
  rw [modTwo_coeff_sq]
  split_ifs with hd
  · obtain ⟨m, rfl⟩ := hd
    have e : α * ((2 * m : ℕ) : ℚ) = (2 : ℕ) * (α * (((2 * m) / 2 : ℕ) : ℚ)) := by
      rw [Nat.mul_div_cancel_left m two_pos]; push_cast; ring
    rw [e]
    exact artTowerC4_good_pow (hF _ (by omega)) 2
  · exact artTowerC4_good_zero _

/-- Slope bounds are stable under odd roots: if `F(0) = 1`, `c` is odd and `F^c` has slope `α`
below `N`, so has `F` (`F = F^c (F²)^{-k}`, `c = 2k + 1`, induction on `N`). -/
theorem artTowerC4_slope_of_pow_odd {α : ℚ} {N c : ℕ}
    {F : PowerSeries (LaurentSeries (ZMod 2))} (h1 : constantCoeff F = 1) (hc : Odd c)
    (hF : artTowerC4_Slope v α N (F ^ c)) : artTowerC4_Slope v α N F := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rcases Nat.lt_or_ge N 2 with hN | hN
    · intro i hi
      have hi0 : i = 0 := by omega
      rw [hi0, coeff_zero_eq_constantCoeff_apply, h1, Nat.cast_zero, mul_zero]
      exact artTowerC4_good_one
    · have hhalf : artTowerC4_Slope v α ((N + 1) / 2) F :=
        ih ((N + 1) / 2) (by omega) (artTowerC4_slope_mono (by omega) hF)
      have hsq : artTowerC4_Slope v α N (F ^ 2) := artTowerC4_slope_sq hhalf
      obtain ⟨k, rfl⟩ := hc
      have hone : constantCoeff ((F ^ 2) ^ k) = ((1 : (LaurentSeries (ZMod 2))ˣ) :
          LaurentSeries (ZMod 2)) := by
        rw [map_pow, map_pow, h1, one_pow, one_pow, Units.val_one]
      have hFk : F = F ^ (2 * k + 1) * invOfUnit ((F ^ 2) ^ k) 1 := by
        rw [pow_succ, pow_mul, mul_right_comm, mul_invOfUnit _ 1 hone, one_mul]
      rw [hFk]
      exact artTowerC4_slope_mul hF (artTowerC4_slope_of_mul_eq_one hone
        (artTowerC4_slope_pow hsq k) (mul_invOfUnit _ 1 hone))

end Slope

end Ising3D
