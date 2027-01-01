import Ising.Shared.Theta.Poles.Pole
import Ising.Shared.Isotropic.Extraction.Extract

/-!
# The increment of `b`, its inverse, and the pole bound for `B_j(b)`

The middle of the proof of the proposition "Pole growth of normalized derivatives" of the
combined manuscript. Here `b(y) = y(1+y)³`, `F₂(y) = RatFunc (ZMod 2)` with `y = RatFunc.X`, and
the pole order at infinity of `r ∈ F₂(y)` is `RatFunc.intDegree r`.

* `combQI_bInc` is the normalised (multiplicative) increment
  `w(v) = b(y(1+v))/b(y) - 1 = v/(1+y) + y v²/(1+y)² + y² v³/(1+y)³ + y³ v⁴/(1+y)³`
  (`combQI_bInc_spec`: `b(y(1+v)) = b(y)(1 + w(v))` in `F₂(y)⟦v⟧`).
* `combQI_bIncInv` is its compositional inverse `v(w)` (`combQI_bInc_subst_inv`,
  `combQI_bIncInv_subst`); `[w] v(w) = 1 + y`, and `pole([wⁿ] v(w)) ≤ 2n - 1`
  (`combQI_bIncInv_intDegree`): every coefficient of `w` is integral at infinity
  (`combQI_bInc_coeff_intDegree_le`), `pole(w_1) = -1` (`combQI_bInc_coeff_one_intDegree`), and the
  inverse recursion `v_n = (1+y) Σ_{k=2}^4 w_k [wⁿ] v(w)^k` (`combQI_bIncInv_rec`) gives the
  bound by induction (`combQI_PoleLe` is "zero or `intDegree ≤ c`").
* `combQI_pole_B`: under the assumption `pole_∞(y^j a_j(U)) ≤ (4d+2) j` for `j < N = 8d`
  (`d = 2^m`), `pole_∞(B_j(b)) ≤ (4d+3) j` for `j < N`, where `B_j = x^j a_j(ψ)` and
  `B_j(b) = modTwoJetsC combI2_psi b j`. Poles of elements of `L_N` are in norm units
  (`artTowerC4_Good v k x`: `x ∈ L_N` and `pole_∞(x) · N ≤ k`).

The manuscript obtains the last bound from `Σ_j B_j(b) w^j = 𝓡_B(v(w))` and the bound for
`v(w)`. In the additive increment `t = y v` of the library the same chain rule reads
`ν(ψ ∘ b) = Σ_j B_j(b) τ^j` (`modTwoJets_chain`), `τ = ν(b) - 1 = w(t/y)`, and inverting the
triangular system (diagonal `[t^j] τ^j = (y(1+y))^{-j}`) replaces the composition with `v(w)`.
-/

set_option autoImplicit false

open PowerSeries

namespace Ising3D

local notation "𝔽" => RatFunc (ZMod 2)

/-! ## The increment `w` of `b` -/

/-- The normalised increment `w(v) = b(y(1+v))/b(y) - 1` of `b(y) = y(1+y)³`:
`w = v/(1+y) + y v²/(1+y)² + y² v³/(1+y)³ + y³ v⁴/(1+y)³ ∈ F₂(y)⟦v⟧`. -/
noncomputable def combQI_bInc : PowerSeries 𝔽 :=
  C (1 / (1 + RatFunc.X) : 𝔽) * X + C (RatFunc.X / (1 + RatFunc.X) ^ 2 : 𝔽) * X ^ 2 +
    C (RatFunc.X ^ 2 / (1 + RatFunc.X) ^ 3 : 𝔽) * X ^ 3 +
      C (RatFunc.X ^ 3 / (1 + RatFunc.X) ^ 3 : 𝔽) * X ^ 4

/-- `2 = 0` in `F₂(y)⟦v⟧`. -/
theorem combQI_bInc_two_eq_zero : (2 : PowerSeries 𝔽) = 0 := by
  have hchar : CharP 𝔽 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) 𝔽).injective 2
  have h2 : (2 : 𝔽) = 0 := CharTwo.two_eq_zero
  rw [show (2 : PowerSeries 𝔽) = C (2 : 𝔽) from (map_ofNat C 2).symm, h2, map_zero]

/-- **The increment of `b`**: `b(y(1+v)) = b(y) (1 + w(v))` for `b(y) = y(1+y)³`, an identity
in `F₂(y)⟦v⟧` (characteristic two). -/
theorem combQI_bInc_spec :
    C (RatFunc.X : 𝔽) * (1 + X) * (1 + C (RatFunc.X : 𝔽) * (1 + X)) ^ 3 =
      C (RatFunc.X * (1 + RatFunc.X) ^ 3 : 𝔽) * (1 + combQI_bInc) := by
  have h2 := combQI_bInc_two_eq_zero
  have h1 : C ((1 + RatFunc.X : 𝔽)⁻¹) * (1 + C (RatFunc.X : 𝔽)) = 1 := by
    rw [← map_one (C (R := 𝔽)), ← map_add, ← map_mul,
      inv_mul_cancel₀ artTowerC4_one_add_X_ne_zero]
  rw [combQI_bInc, one_div, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← inv_pow, ← inv_pow]
  simp only [map_mul, map_pow, map_add, map_one]
  generalize C ((1 + RatFunc.X : 𝔽)⁻¹) = c at h1 ⊢
  generalize C (RatFunc.X : 𝔽) = Y at h1 ⊢
  linear_combination (2 * Y ^ 2 * (1 + Y) ^ 2 * X + Y ^ 2 * (1 + Y) * (3 * Y + 1) * X ^ 2 +
    Y ^ 3 * (2 * Y + 1) * X ^ 3) * h2 -
      (Y * (1 + Y) ^ 2 * X + Y ^ 2 * (1 + Y) * X ^ 2 * (c * (1 + Y) - 1 + 2) +
        (Y ^ 3 * X ^ 3 + Y ^ 4 * X ^ 4) *
          ((c * (1 + Y) - 1) ^ 2 + 3 * (c * (1 + Y) - 1) + 3)) * h1

/-- The coefficients of `w`. -/
theorem combQI_bInc_coeff (k : ℕ) :
    coeff k combQI_bInc =
      (if k = 1 then (1 / (1 + RatFunc.X) : 𝔽) else 0) +
        (if k = 2 then (RatFunc.X / (1 + RatFunc.X) ^ 2 : 𝔽) else 0) +
          (if k = 3 then (RatFunc.X ^ 2 / (1 + RatFunc.X) ^ 3 : 𝔽) else 0) +
            (if k = 4 then (RatFunc.X ^ 3 / (1 + RatFunc.X) ^ 3 : 𝔽) else 0) := by
  simp only [combQI_bInc, map_add, coeff_C_mul, coeff_X, coeff_X_pow, mul_ite, mul_one, mul_zero]

/-- `w(0) = 0`. -/
theorem combQI_bInc_constantCoeff : constantCoeff combQI_bInc = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, combQI_bInc_coeff]
  simp

/-- `[v] w = 1/(1+y)`. -/
theorem combQI_bInc_coeff_one : coeff 1 combQI_bInc = (1 + RatFunc.X : 𝔽)⁻¹ := by
  rw [combQI_bInc_coeff]
  simp

/-- `[v] w` is a unit. -/
theorem combQI_bInc_isUnit : IsUnit (coeff 1 combQI_bInc) := by
  rw [combQI_bInc_coeff_one]
  exact (inv_ne_zero artTowerC4_one_add_X_ne_zero).isUnit

/-! ## The compositional inverse `v(w)` -/

/-- The compositional inverse `v(w)` of the increment `w(v)` of `b` (Mathlib's
`substInvOfIsUnit`). -/
noncomputable def combQI_bIncInv : PowerSeries 𝔽 := combQI_bInc.substInvOfIsUnit combQI_bInc_isUnit

/-- `v(0) = 0`. -/
theorem combQI_bIncInv_constantCoeff : constantCoeff combQI_bIncInv = 0 :=
  constantCoeff_substInvOfIsUnit _ _

/-- **`w(v(w)) = w`.** -/
theorem combQI_bInc_subst_inv : (combQI_bInc.subst combQI_bIncInv : PowerSeries 𝔽) = X :=
  subst_substInvOfIsUnit_right combQI_bInc combQI_bInc_constantCoeff combQI_bInc_isUnit

/-- **`v(w(v)) = v`.** -/
theorem combQI_bIncInv_subst : (combQI_bIncInv.subst combQI_bInc : PowerSeries 𝔽) = X :=
  subst_substInvOfIsUnit_left combQI_bInc combQI_bInc_constantCoeff combQI_bInc_isUnit

/-- `[w] v(w) = 1 + y`. -/
theorem combQI_bIncInv_coeff_one : coeff 1 combQI_bIncInv = 1 + RatFunc.X := by
  have h := congrArg (coeff 1) combQI_bInc_subst_inv
  rw [modTwo_coeff_subst _ _ combQI_bIncInv_constantCoeff, Finset.sum_range_succ,
    Finset.sum_range_one, coeff_zero_eq_constantCoeff_apply, combQI_bInc_constantCoeff, zero_mul,
    zero_add, combQI_bInc_coeff_one, pow_one, coeff_one_X] at h
  calc coeff 1 combQI_bIncInv
      = (1 + RatFunc.X) * ((1 + RatFunc.X : 𝔽)⁻¹ * coeff 1 combQI_bIncInv) := by
        rw [← mul_assoc, mul_inv_cancel₀ artTowerC4_one_add_X_ne_zero, one_mul]
    _ = 1 + RatFunc.X := by rw [h, mul_one]

/-- **The inverse recursion**: for `n ≥ 2`,
`[wⁿ] v(w) = (1 + y) Σ_{k=2}^{4} w_k [wⁿ] v(w)^k` (characteristic two; `w_1 = 1/(1+y)`). -/
theorem combQI_bIncInv_rec (n : ℕ) (hn : 2 ≤ n) :
    coeff n combQI_bIncInv = (1 + RatFunc.X) *
      ((RatFunc.X / (1 + RatFunc.X) ^ 2 : 𝔽) * coeff n (combQI_bIncInv ^ 2) +
        (RatFunc.X ^ 2 / (1 + RatFunc.X) ^ 3 : 𝔽) * coeff n (combQI_bIncInv ^ 3) +
          (RatFunc.X ^ 3 / (1 + RatFunc.X) ^ 3 : 𝔽) * coeff n (combQI_bIncInv ^ 4)) := by
  have hchar : CharP 𝔽 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) 𝔽).injective 2
  have hsub : coeff n (combQI_bInc.subst combQI_bIncInv : PowerSeries 𝔽) =
      ∑ k ∈ Finset.range (5 + n), coeff k combQI_bInc * coeff n (combQI_bIncInv ^ k) := by
    rw [modTwo_coeff_subst _ _ combQI_bIncInv_constantCoeff]
    refine Finset.sum_subset (fun k hk ↦ ?_) (fun k _ hk ↦ ?_)
    · rw [Finset.mem_range] at hk ⊢
      omega
    · rw [Finset.mem_range, not_lt] at hk
      rw [modTwo_coeff_pow_of_lt _ combQI_bIncInv_constantCoeff (by omega), mul_zero]
  have htail : ∑ k ∈ Finset.range n,
      coeff (5 + k) combQI_bInc * coeff n (combQI_bIncInv ^ (5 + k)) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [combQI_bInc_coeff]
    simp only [show ¬ 5 + k = 1 by omega, show ¬ 5 + k = 2 by omega, show ¬ 5 + k = 3 by omega,
      show ¬ 5 + k = 4 by omega, ↓reduceIte, add_zero, zero_mul]
  rw [combQI_bInc_subst_inv, coeff_X, Finset.sum_range_add, htail, add_zero] at hsub
  simp only [show n ≠ 1 by omega, ↓reduceIte, Finset.sum_range_succ, Finset.sum_range_zero,
    combQI_bInc_coeff, zero_add, add_zero, zero_mul, OfNat.ofNat_ne_one, OfNat.one_ne_ofNat,
    OfNat.zero_ne_ofNat, zero_ne_one, pow_one, Nat.reduceEqDiff] at hsub
  have h1 : (1 / (1 + RatFunc.X) : 𝔽) * coeff n combQI_bIncInv =
      (RatFunc.X / (1 + RatFunc.X) ^ 2 : 𝔽) * coeff n (combQI_bIncInv ^ 2) +
        (RatFunc.X ^ 2 / (1 + RatFunc.X) ^ 3 : 𝔽) * coeff n (combQI_bIncInv ^ 3) +
          (RatFunc.X ^ 3 / (1 + RatFunc.X) ^ 3 : 𝔽) * coeff n (combQI_bIncInv ^ 4) := by
    refine CharTwo.add_eq_zero.mp ?_
    rw [hsub]
    ring
  rw [← h1, ← mul_assoc, mul_one_div, div_self artTowerC4_one_add_X_ne_zero, one_mul]

/-! ### Pole orders at infinity in `F₂(y)` -/

/-- `r ∈ F₂(y)` vanishes or has pole order at most `c` at infinity (`deg r ≤ c`). -/
def combQI_PoleLe (c : ℤ) (r : 𝔽) : Prop := r = 0 ∨ r.intDegree ≤ c

/-- `0` has every pole bound. -/
theorem combQI_poleLe_zero (c : ℤ) : combQI_PoleLe c 0 := Or.inl rfl

/-- `1` has pole order `0`. -/
theorem combQI_poleLe_one : combQI_PoleLe 0 1 := Or.inr (by rw [RatFunc.intDegree_one])

/-- Pole bounds are monotone. -/
theorem combQI_poleLe_mono {c c' : ℤ} {r : 𝔽} (h : c ≤ c') (hr : combQI_PoleLe c r) :
    combQI_PoleLe c' r :=
  hr.imp_right fun h' ↦ h'.trans h

/-- Pole bounds are stable under sums (`RatFunc.intDegree_add_le`). -/
theorem combQI_poleLe_add {c : ℤ} {r s : 𝔽} (hr : combQI_PoleLe c r)
    (hs : combQI_PoleLe c s) : combQI_PoleLe c (r + s) := by
  by_cases hrs : r + s = 0
  · exact Or.inl hrs
  rcases hr with rfl | hr
  · rwa [zero_add]
  rcases hs with rfl | hs
  · rw [add_zero]
    exact Or.inr hr
  exact Or.inr ((RatFunc.intDegree_add_le hrs).trans (max_le hr hs))

/-- Pole bounds add under products (`RatFunc.intDegree_mul`). -/
theorem combQI_poleLe_mul {c c' : ℤ} {r s : 𝔽} (hr : combQI_PoleLe c r)
    (hs : combQI_PoleLe c' s) : combQI_PoleLe (c + c') (r * s) := by
  by_cases hr0 : r = 0
  · subst hr0
    rw [zero_mul]
    exact Or.inl rfl
  by_cases hs0 : s = 0
  · subst hs0
    rw [mul_zero]
    exact Or.inl rfl
  refine Or.inr ?_
  rw [RatFunc.intDegree_mul hr0 hs0]
  exact add_le_add (hr.resolve_left hr0) (hs.resolve_left hs0)

/-- Pole bounds of powers. -/
theorem combQI_poleLe_pow {c : ℤ} {r : 𝔽} (hr : combQI_PoleLe c r) (k : ℕ) :
    combQI_PoleLe (k * c) (r ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact combQI_poleLe_one
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact combQI_poleLe_mul ih hr

/-- Pole bounds are stable under finite sums. -/
theorem combQI_poleLe_sum {ι : Type*} (s : Finset ι) {c : ℤ} {f : ι → 𝔽}
    (hf : ∀ i ∈ s, combQI_PoleLe c (f i)) : combQI_PoleLe c (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact combQI_poleLe_zero c
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact combQI_poleLe_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- `y` has pole order `1`. -/
theorem combQI_poleLe_X : combQI_PoleLe 1 (RatFunc.X : 𝔽) :=
  Or.inr (by rw [RatFunc.intDegree_X])

/-- `1 + y` has pole order `1`. -/
theorem combQI_poleLe_one_add_X : combQI_PoleLe 1 (1 + RatFunc.X : 𝔽) :=
  Or.inr (by rw [artTowerC4_intDegree_one_add_X])

/-- `1/(1 + y)` has pole order `-1`. -/
theorem combQI_poleLe_inv : combQI_PoleLe (-1) ((1 + RatFunc.X : 𝔽)⁻¹) :=
  Or.inr (by rw [RatFunc.intDegree_inv, artTowerC4_intDegree_one_add_X])

/-- The coefficients `w_2 = y/(1+y)²`, `w_3 = y²/(1+y)³`, `w_4 = y³/(1+y)³` of `w` are
integral at infinity: pole orders at most `-1`, `-1`, `0`. -/
theorem combQI_poleLe_bInc :
    combQI_PoleLe (-1) (RatFunc.X / (1 + RatFunc.X) ^ 2 : 𝔽) ∧
      combQI_PoleLe (-1) (RatFunc.X ^ 2 / (1 + RatFunc.X) ^ 3 : 𝔽) ∧
        combQI_PoleLe 0 (RatFunc.X ^ 3 / (1 + RatFunc.X) ^ 3 : 𝔽) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [div_eq_mul_inv, ← inv_pow]
    exact combQI_poleLe_mono (by norm_num)
      (combQI_poleLe_mul combQI_poleLe_X (combQI_poleLe_pow combQI_poleLe_inv 2))
  · rw [div_eq_mul_inv, ← inv_pow]
    exact combQI_poleLe_mono (by norm_num)
      (combQI_poleLe_mul (combQI_poleLe_pow combQI_poleLe_X 2)
        (combQI_poleLe_pow combQI_poleLe_inv 3))
  · rw [div_eq_mul_inv, ← inv_pow]
    exact combQI_poleLe_mono (by norm_num)
      (combQI_poleLe_mul (combQI_poleLe_pow combQI_poleLe_X 3)
        (combQI_poleLe_pow combQI_poleLe_inv 3))

/-- `pole(w_1) = -1`: the linear coefficient `1/(1+y)` of `w` has a simple zero at infinity. -/
theorem combQI_bInc_coeff_one_intDegree : (coeff 1 combQI_bInc).intDegree = -1 := by
  rw [combQI_bInc_coeff_one, RatFunc.intDegree_inv, artTowerC4_intDegree_one_add_X]

/-- **Every coefficient of `w` is integral at infinity**: `pole(w_k) ≤ 0` for all `k`. -/
theorem combQI_bInc_coeff_intDegree_le (k : ℕ) : (coeff k combQI_bInc).intDegree ≤ 0 := by
  obtain ⟨hw2, hw3, hw4⟩ := combQI_poleLe_bInc
  have h : combQI_PoleLe 0 (coeff k combQI_bInc) := by
    rw [combQI_bInc_coeff]
    refine combQI_poleLe_add (combQI_poleLe_add (combQI_poleLe_add ?_ ?_) ?_) ?_
    · split_ifs
      · rw [one_div]
        exact combQI_poleLe_mono (by norm_num) combQI_poleLe_inv
      · exact combQI_poleLe_zero _
    · split_ifs
      · exact combQI_poleLe_mono (by norm_num) hw2
      · exact combQI_poleLe_zero _
    · split_ifs
      · exact combQI_poleLe_mono (by norm_num) hw3
      · exact combQI_poleLe_zero _
    · split_ifs
      · exact hw4
      · exact combQI_poleLe_zero _
  rcases h with h | h
  · rw [h, RatFunc.intDegree_zero]
  · exact h

/-- Truncated bound for powers: if `pole(F_i) ≤ 2i + 1` for `i < N`, then
`pole([tⁱ] F^k) ≤ 2i + k` for `i < N`. -/
theorem combQI_poleLe_coeff_pow {F : PowerSeries 𝔽} {N : ℕ}
    (hF : ∀ i < N, combQI_PoleLe (2 * (i : ℤ) + 1) (coeff i F)) (k : ℕ) :
    ∀ i < N, combQI_PoleLe (2 * (i : ℤ) + k) (coeff i (F ^ k)) := by
  induction k with
  | zero =>
    intro i _
    rw [pow_zero, coeff_one]
    split_ifs with h
    · subst h
      simpa using combQI_poleLe_one
    · exact combQI_poleLe_zero _
  | succ k ih =>
    intro i hi
    rw [pow_succ, coeff_mul]
    refine combQI_poleLe_sum _ fun p hp ↦ ?_
    have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have e : 2 * (i : ℤ) + ((k + 1 : ℕ) : ℤ) =
        (2 * (p.1 : ℤ) + k) + (2 * (p.2 : ℤ) + 1) := by
      rw [← h]
      push_cast
      ring
    rw [e]
    exact combQI_poleLe_mul (ih p.1 (by omega)) (hF p.2 (by omega))

/-- `pole([wⁿ] v(w)) ≤ 2n - 1` for `n ≥ 1`, in the form allowing vanishing coefficients. -/
theorem combQI_bIncInv_poleLe (n : ℕ) (hn : 1 ≤ n) :
    combQI_PoleLe (2 * (n : ℤ) - 1) (coeff n combQI_bIncInv) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 2 with h1 | h2
    · have hn1 : n = 1 := by omega
      subst hn1
      rw [combQI_bIncInv_coeff_one]
      exact combQI_poleLe_mono (by norm_num) combQI_poleLe_one_add_X
    · -- `v(w) = w ṽ(w)` with `pole(ṽ_i) ≤ 2i + 1` for `i < n - 1`
      obtain ⟨W, hW⟩ := PowerSeries.X_dvd_iff.mpr combQI_bIncInv_constantCoeff
      have hWi : ∀ i < n - 1, combQI_PoleLe (2 * (i : ℤ) + 1) (coeff i W) := by
        intro i hi
        have h := ih (i + 1) (by omega) (by omega)
        rw [hW, coeff_succ_X_mul] at h
        refine combQI_poleLe_mono ?_ h
        push_cast
        omega
      -- `pole([wⁿ] v(w)^k) ≤ 2n - k` for `k ≥ 2`
      have hpow : ∀ k : ℕ, 2 ≤ k →
          combQI_PoleLe (2 * (n : ℤ) - k) (coeff n (combQI_bIncInv ^ k)) := by
        intro k hk2
        rcases Nat.lt_or_ge n k with hlt | hkn
        · rw [modTwo_coeff_pow_of_lt _ combQI_bIncInv_constantCoeff hlt]
          exact combQI_poleLe_zero _
        · rw [hW, mul_pow, coeff_X_pow_mul']
          simp only [hkn, ↓reduceIte]
          refine combQI_poleLe_mono ?_ (combQI_poleLe_coeff_pow hWi k (n - k) (by omega))
          push_cast [Nat.cast_sub hkn]
          omega
      obtain ⟨hw2, hw3, hw4⟩ := combQI_poleLe_bInc
      rw [combQI_bIncInv_rec n h2]
      have hsum : combQI_PoleLe (2 * (n : ℤ) - 3)
          ((RatFunc.X / (1 + RatFunc.X) ^ 2 : 𝔽) * coeff n (combQI_bIncInv ^ 2) +
            (RatFunc.X ^ 2 / (1 + RatFunc.X) ^ 3 : 𝔽) * coeff n (combQI_bIncInv ^ 3) +
              (RatFunc.X ^ 3 / (1 + RatFunc.X) ^ 3 : 𝔽) * coeff n (combQI_bIncInv ^ 4)) := by
        refine combQI_poleLe_add (combQI_poleLe_add ?_ ?_) ?_
        · exact combQI_poleLe_mono (by push_cast; omega)
            (combQI_poleLe_mul hw2 (hpow 2 (by norm_num)))
        · exact combQI_poleLe_mono (by push_cast; omega)
            (combQI_poleLe_mul hw3 (hpow 3 (by norm_num)))
        · exact combQI_poleLe_mono (by push_cast; omega)
            (combQI_poleLe_mul hw4 (hpow 4 (by norm_num)))
      exact combQI_poleLe_mono (by omega) (combQI_poleLe_mul combQI_poleLe_one_add_X hsum)

/-- **`pole([wⁿ] v(w)) ≤ 2n - 1`** for `n ≥ 1` (the pole order at infinity of a rational
function is `RatFunc.intDegree`; a vanishing coefficient has `intDegree 0 = 0 ≤ 2n - 1`). -/
theorem combQI_bIncInv_intDegree (n : ℕ) (hn : 1 ≤ n) :
    (coeff n combQI_bIncInv).intDegree ≤ 2 * (n : ℤ) - 1 := by
  rcases combQI_bIncInv_poleLe n hn with h | h
  · rw [h, RatFunc.intDegree_zero]
    omega
  · exact h

/-! ## The pole bound for `B_j(b)` -/

/-- `b = y(1+y)³` has no constant term. -/
theorem combQI_poleB_b_constantCoeff : constantCoeff (X * (1 + X) ^ 3 : (ZMod 2)⟦X⟧) = 0 := by
  rw [map_mul, constantCoeff_X, zero_mul]

/-- `b = y(1+y)³ ≠ 0`. -/
theorem combQI_poleB_b_ne_zero : (X * (1 + X) ^ 3 : (ZMod 2)⟦X⟧) ≠ 0 := by
  refine mul_ne_zero X_ne_zero (pow_ne_zero 3 fun h ↦ ?_)
  have h1 := artTower_one_add_X_mul_inv
  rw [h, zero_mul] at h1
  exact zero_ne_one h1

/-- **`q₀ ∘ b = s̃`**: both have `Δ`-image `b = y(1+y)³` (`artTowerC4_rel`), and
`q₀ ∘ Δ = x`. -/
theorem combQI_poleB_q0_comp_b : modTwoComp combI2_q0 (X * (1 + X) ^ 3) = artTowerC4_s := by
  have hu : IsUnit (coeff 1 combI2_Delta) := by
    rw [combI2_Delta_coeff_one]
    exact isUnit_one
  have hS : combI2_q0 = combI2_Delta.substInvOfIsUnit hu := by
    rw [combI2_q0]
    simp only [hu, ↓reduceDIte]
  have hL : modTwoComp combI2_q0 combI2_Delta = X := by
    rw [hS, modTwoComp]
    exact subst_substInvOfIsUnit_left combI2_Delta combI2_Delta_constantCoeff hu
  have hb : modTwoComp combI2_Delta artTowerC4_s = X * (1 + X) ^ 3 := by
    rw [← artTowerC4_rel, combI2_Delta, modTwoComp,
      ← modTwoSubstHom_apply artTowerC4_s artTowerC4_s_constantCoeff, map_mul, map_pow,
      modTwoSubstHom_X, modTwoSubstHom_apply, artTowerC4_Y, modTwoComp]
  rw [← hb, ← artTowerC4_comp_assoc _ _ _ combI2_Delta_constantCoeff
    artTowerC4_s_constantCoeff, hL, modTwoComp]
  exact subst_X (HasSubst.of_constantCoeff_zero' artTowerC4_s_constantCoeff)

/-- **`(ψ ∘ b) Ỹ = 1`**: `B = ψ ∘ b` is the inverse of `Ỹ = Θ(s̃)` (`ψ = Θ(q₀)⁻¹`). -/
theorem combQI_poleB_psi_b_mul :
    modTwoComp combI2_psi (X * (1 + X) ^ 3) * artTowerC4_Y = 1 := by
  have h := congrArg (modTwoSubstHom (X * (1 + X) ^ 3 : (ZMod 2)⟦X⟧) combQI_poleB_b_constantCoeff)
    combI2_psi_mul
  rw [map_mul, map_one, modTwoSubstHom_apply, modTwoSubstHom_apply] at h
  have h2 := artTowerC4_comp_assoc thetaTowerJacobi combI2_q0 (X * (1 + X) ^ 3)
    combI2_q0_spec_aux.1 combQI_poleB_b_constantCoeff
  rw [combQI_poleB_q0_comp_b] at h2
  rw [artTowerC4_Y, ← h2]
  exact h

/-- **`pole_∞(B_j(b)) ≤ (4d+3) j` under the assumption `pole_∞(y^j a_j(U)) ≤ (4d+2) j`**
(`j < N = 8d`, `d = 2^m`), in norm units at the place `v` of `L_N` above `y = ∞`
(`artTowerC4_IsInfty v`; `y` has pole `N`). Here `B_j(b) = (x^j a_j(ψ))(b(y))`,
`b = y(1+y)³`.

Under the assumption the jets of `U`, hence of `Ỹ` (`artTowerC4_slope_Y`: base bound for the
gauge factor, odd root) and of its inverse `B = ψ ∘ b`, have slope `(4d+1) N`; the increment
`τ = ν(b) - 1 = (1 + t/y)(1 + t/(1+y))³ - 1` has `[t] τ = 1/(y(1+y))` and all its
coefficients have pole at most `-2N`; the triangular chain rule `ν(B) = Σ_j B_j(b) τ^j` gives
`pole(B_j(b)) ≤ 2N j + (4d+1) N j`. -/
theorem combQI_pole_B (m : ℕ) (v : AddValuation (artTower_Ly (m + 3)) (WithTop ℤ))
    (hv : artTowerC4_IsInfty v)
    (hU : ∀ j : ℕ, j < 2 ^ (m + 3) →
      artTowerC4_Good v ((4 * 2 ^ m + 2) * (j : ℚ) * 2 ^ (m + 3))
        (HahnSeries.single (1 : ℤ) (1 : ZMod 2) ^ j * modTwoJet artTower_Uy j)) :
    ∀ j : ℕ, j < 2 ^ (m + 3) →
      artTowerC4_Good v ((4 * 2 ^ m + 3) * (j : ℚ) * 2 ^ (m + 3))
        (modTwoJetsC combI2_psi (X * (1 + X) ^ 3) j) := by
  have hchar := modTwo_laurent_charP
  have hfin := artTowerC4_finrank_q m
  have hN : (0 : ℚ) < 2 ^ (m + 3) := by positivity
  have hd : (0 : ℚ) < 2 ^ m := by positivity
  -- the jets of `U` have slope `(4d+1) N`
  have hUs : artTowerC4_Slope v ((4 * 2 ^ m + 1) * 2 ^ (m + 3)) (2 ^ (m + 3))
      (modTwoNormTaylor artTower_Uy) := by
    intro j hj
    have hy := artTowerC4_good_y_inv (L := artTower_Ly (m + 3)) (v := v) hv
    rw [hfin] at hy
    have heq : coeff j (modTwoNormTaylor artTower_Uy) =
        ((HahnSeries.single (1 : ℤ) (1 : ZMod 2))⁻¹) ^ j *
          (HahnSeries.single (1 : ℤ) (1 : ZMod 2) ^ j * modTwoJet artTower_Uy j) := by
      rw [modTwoNormTaylor, coeff_mk, ← mul_assoc, ← mul_pow,
        inv_mul_cancel₀ (HahnSeries.single_ne_zero one_ne_zero), one_pow, one_mul]
    rw [heq]
    convert artTowerC4_good_mul (artTowerC4_good_pow hy j) (hU j hj) using 1
    ring
  -- hence so have the jets of `Ỹ` and of `B = ψ ∘ b = Ỹ⁻¹`
  have hYs := artTowerC4_slope_Y hv hUs
  have hY0 : constantCoeff artTowerC4_Y ≠ 0 := by
    rw [artTowerC4_Y_constantCoeff]
    exact one_ne_zero
  have hB1 : constantCoeff (modTwoComp combI2_psi (X * (1 + X) ^ 3)) = 1 := by
    have h := congrArg constantCoeff combQI_poleB_psi_b_mul
    rwa [map_mul, artTowerC4_Y_constantCoeff, mul_one, map_one] at h
  have hνBY : modTwoNormTaylor artTowerC4_Y *
      modTwoNormTaylor (modTwoComp combI2_psi (X * (1 + X) ^ 3)) = 1 := by
    rw [← modTwo_normTaylor_mul _ _ hY0 (by rw [hB1]; exact one_ne_zero), mul_comm,
      combQI_poleB_psi_b_mul, modTwoGauge_normTaylor_one]
  have hBs := artTowerC4_slope_of_mul_eq_one
    (modTwoGauge_normTaylor_constantCoeff _ hY0) hYs hνBY
  -- the increment `τ = ν(b) - 1 = W - 1`, `W = (1 + t/y)(1 + t/(1+y))³`
  set a := (HahnSeries.single (1 : ℤ) (1 : ZMod 2))⁻¹ with ha
  set c := (1 + HahnSeries.single (1 : ℤ) (1 : ZMod 2))⁻¹ with hc
  set W := (1 + C a * X) * (1 + C c * X) ^ 3 with hW
  have hνb : modTwoNormTaylor (X * (1 + X) ^ 3 : (ZMod 2)⟦X⟧) = W := by
    rw [← modTwoJetsNorm_coe, map_mul, map_pow, map_add,
      (HahnSeries.ofPowerSeries ℤ (ZMod 2)).map_one, HahnSeries.ofPowerSeries_X,
      modTwoJetsNorm_mul, modTwoJetsNorm_pow, modTwoJetsNorm_X, modTwoJetsNorm_one_add_X]
  set τ := modTwoNormTaylor (X * (1 + X) ^ 3 : (ZMod 2)⟦X⟧) - 1 with hτ
  have hτ0 : constantCoeff τ = 0 := by
    rw [hτ, map_sub, modTwoJets_normTaylor_constantCoeff combQI_poleB_b_ne_zero, map_one, sub_self]
  have hWs : artTowerC4_Slope v (-(2 : ℚ) ^ (m + 3)) (2 ^ (m + 3)) W := by
    have h1 := artTowerC4_slope_linear (artTowerC4_good_y_inv (L := artTower_Ly (m + 3)) (v := v)
      hv) (2 ^ (m + 3))
    have h2 := artTowerC4_slope_linear (artTowerC4_good_one_add_y_inv (L := artTower_Ly (m + 3))
      (v := v) hv) (2 ^ (m + 3))
    rw [hfin] at h1 h2
    exact artTowerC4_slope_mul h1 (artTowerC4_slope_pow h2 3)
  have hτ1 : coeff 1 τ = (HahnSeries.single (1 : ℤ) (1 : ZMod 2) *
      (1 + HahnSeries.single (1 : ℤ) (1 : ZMod 2)))⁻¹ := by
    have eW : W = 1 + X * (C a + 3 * C c + X * (3 * C a * C c + 3 * C c ^ 2 +
        X * (3 * C a * C c ^ 2 + C c ^ 3 + X * (C a * C c ^ 3)))) := by
      rw [hW]
      ring
    rw [hτ, hνb, map_sub, eW, map_add, coeff_one, coeff_succ_X_mul]
    simp only [one_ne_zero, ↓reduceIte, zero_add, sub_zero, coeff_zero_eq_constantCoeff_apply,
      map_add, map_mul, constantCoeff_C, constantCoeff_X, zero_mul, add_zero, map_ofNat]
    rw [ha, hc, artTowerC4_w1_eq]
  -- every coefficient of `τ` has pole at most `-2N`
  have hτq : ∀ q : ℕ, q < 2 ^ (m + 3) →
      artTowerC4_Good v (-2 * 2 ^ (m + 3)) (coeff q τ) := by
    intro q hq
    rcases Nat.lt_trichotomy q 1 with h | rfl | h
    · have hq0 : q = 0 := by omega
      subst hq0
      rw [coeff_zero_eq_constantCoeff_apply, hτ0]
      exact artTowerC4_good_zero _
    · rw [hτ1]
      exact (artTowerC4_good_yy hv).1
    · rw [hτ, hνb, map_sub, coeff_one]
      simp only [show q ≠ 0 by omega, ↓reduceIte, sub_zero]
      refine artTowerC4_good_mono ?_ (hWs q hq)
      have hq2 : (2 : ℚ) ≤ q := by exact_mod_cast h
      nlinarith
  -- powers: `[t^j] τ^i` has pole at most `-2N i`
  have hpow : ∀ i j : ℕ, j < 2 ^ (m + 3) →
      artTowerC4_Good v (-2 * 2 ^ (m + 3) * i) (coeff j (τ ^ i)) := by
    intro i
    induction i with
    | zero =>
      intro j _
      rw [pow_zero, coeff_one]
      split_ifs with h
      · convert artTowerC4_good_one (v := v) using 1
        push_cast
        ring
      · exact artTowerC4_good_zero _
    | succ i ih =>
      intro j hj
      rw [pow_succ τ i, coeff_mul]
      refine artTowerC4_good_sum _ fun p hp ↦ ?_
      have hpj := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      convert artTowerC4_good_mul (ih p.1 (by omega)) (hτq p.2 (by omega)) using 1
      push_cast
      ring
  -- the triangular chain rule
  set w := HahnSeries.single (1 : ℤ) (1 : ZMod 2) *
    (1 + HahnSeries.single (1 : ℤ) (1 : ZMod 2)) with hw
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    have hch := congrArg (coeff j) (modTwoJets_chain combI2_psi (X * (1 + X) ^ 3)
      combQI_poleB_b_constantCoeff combQI_poleB_b_ne_zero)
    rw [← hτ, modTwo_coeff_subst _ _ hτ0, Finset.sum_range_succ, coeff_mk,
      modTwo_coeff_pow_self _ hτ0, hτ1] at hch
    have heq : modTwoJetsC combI2_psi (X * (1 + X) ^ 3) j = w ^ j *
        (coeff j (modTwoNormTaylor (modTwoComp combI2_psi (X * (1 + X) ^ 3))) -
          ∑ i ∈ Finset.range j,
            coeff i (PowerSeries.mk (modTwoJetsC combI2_psi (X * (1 + X) ^ 3))) *
              coeff j (τ ^ i)) := by
      have hw0 : w ≠ 0 := artTowerC4_yy_ne_zero'
      rw [hch, add_sub_cancel_left, inv_pow, mul_left_comm, mul_inv_cancel₀ (pow_ne_zero _ hw0),
        mul_one]
    rw [heq]
    have hsum : artTowerC4_Good v ((4 * 2 ^ m + 1) * 2 ^ (m + 3) * j)
        (coeff j (modTwoNormTaylor (modTwoComp combI2_psi (X * (1 + X) ^ 3))) -
          ∑ i ∈ Finset.range j,
            coeff i (PowerSeries.mk (modTwoJetsC combI2_psi (X * (1 + X) ^ 3))) *
              coeff j (τ ^ i)) := by
      refine artTowerC4_good_sub (hBs j hj) (artTowerC4_good_sum _ fun i hi ↦ ?_)
      have hi' := Finset.mem_range.mp hi
      rw [coeff_mk]
      refine artTowerC4_good_mono ?_
        (artTowerC4_good_mul (ih i hi' (by omega)) (hpow i j hj))
      have hij : (i : ℚ) ≤ j := by exact_mod_cast hi'.le
      have hpos : (0 : ℚ) ≤ (4 * 2 ^ m + 1) * 2 ^ (m + 3) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hij hpos]
    convert artTowerC4_good_mul (artTowerC4_good_pow (artTowerC4_good_yy hv).2 j) hsum using 1
    ring

end Ising3D
