import Ising.PaperII.Numerics.TreeBounds.Sys

/-!
# Order-34 speed-up S4, step II.5c: the majorant series at a real point

Design of 17 December 2026 (`IsingNonDFinite_data/evidence/paper2_2026_12_17/design_bounds/`,
`PLAN.md` section 3.2). The solution `bnd_sys = (A_L, A_H, B_H)` of the majorant system lives in
`ℤ[z]⟦x⟧`; for the tree count (`BndTreeCount.lean`) it is evaluated at a real `z ≥ 0`
(`bnd_ev z`), and the system is unrolled into the four coefficient formulas the recursion of the
count produces (root cluster of `r` labels, the remaining labels spread over the free slots):

* `[x^n] A_L = Σ_{r=1}^n [x^{n-r}] (1 + r z A_H)^5` (odd non-root cluster: 5 free directions);
* `[x^n] B_L = Σ_{r=1}^n [x^{n-r}] (1 + r z A_H)^6` (odd root cluster: 6 free directions);
* `[x^n] A_H = Σ_{r=1}^n [x^{n-r}] (1 + z A_L)^{6r-1}` (even non-root cluster: 6 directions per
  member, minus the parent's direction at the entry member);
* `[x^n] B_H = Σ_{r=1}^n [x^{n-r}] (1 + z A_L)^{6r}` (even root cluster);

and `Maj_m(z) = ([x^m] B_L + [x^m] B_H)/2` (`bnd_maj_aeval`).

All of them use only that `bnd_sys` solves the system (`bnd_sys_existsUnique` and
`Classical.epsilon_spec`).
-/

set_option autoImplicit false

open Polynomial

namespace Ising3D

noncomputable section

/-- Evaluation of the coefficients `ℤ[z] → ℝ` at `z`, on power series. -/
def bnd_ev (z : ℝ) : PowerSeries ℤ[X] →+* PowerSeries ℝ :=
  PowerSeries.map (Polynomial.eval₂RingHom (Int.castRingHom ℝ) z)

/-- `A_L` at `z` (odd non-root cluster). -/
def bnd_AL (z : ℝ) : PowerSeries ℝ := bnd_ev z bnd_sys.1

/-- `A_H` at `z` (even non-root cluster). -/
def bnd_AH (z : ℝ) : PowerSeries ℝ := bnd_ev z bnd_sys.2.1

/-- `B_H` at `z` (even root cluster). -/
def bnd_BH (z : ℝ) : PowerSeries ℝ := bnd_ev z bnd_sys.2.2

/-- `B_L = Σ_r x^r (1 + r z A_H)^6` at `z` (odd root cluster). -/
def bnd_BL (z : ℝ) : PowerSeries ℝ := bnd_ev z (bnd_light bnd_sys.2.1 6)

/-- `bnd_sys` solves the majorant system. -/
theorem bnd_sys_isSys : bnd_IsSys bnd_sys :=
  Classical.epsilon_spec bnd_sys_existsUnique.exists

/-- `A_L` has no constant term. -/
theorem bnd_AL_coeff_zero (z : ℝ) : PowerSeries.coeff 0 (bnd_AL z) = 0 := by
  rw [bnd_AL, bnd_ev, PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    bnd_sys_isSys.1, map_zero]

/-- `A_H` has no constant term. -/
theorem bnd_AH_coeff_zero (z : ℝ) : PowerSeries.coeff 0 (bnd_AH z) = 0 := by
  rw [bnd_AH, bnd_ev, PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    bnd_sys_isSys.2.1, map_zero]

/-- The constant `z` of the system evaluates to `z`. -/
theorem bnd_ev_z (z : ℝ) : bnd_ev z bnd_z = PowerSeries.C z := by
  rw [bnd_ev, bnd_z, PowerSeries.map_C]
  simp

/-- `bnd_light A P` at `z`, coefficientwise. -/
theorem bnd_ev_light_coeff (z : ℝ) (A : PowerSeries ℤ[X]) (P n : ℕ) :
    PowerSeries.coeff n (bnd_ev z (bnd_light A P)) = ∑ r ∈ Finset.Icc 1 n,
      PowerSeries.coeff (n - r) ((1 + PowerSeries.C ((r : ℝ) * z) * bnd_ev z A) ^ P) := by
  rw [bnd_ev, bnd_light, PowerSeries.coeff_map, PowerSeries.coeff_mk, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← PowerSeries.coeff_map, ← bnd_ev, map_pow, map_add, map_one, map_mul, map_mul,
    map_natCast, bnd_ev_z, map_mul, map_natCast]

/-- **Odd non-root clusters**: `[x^n] A_L = Σ_{r=1}^n [x^{n-r}] (1 + r z A_H)^5`. -/
theorem bnd_AL_coeff (z : ℝ) (n : ℕ) :
    PowerSeries.coeff n (bnd_AL z) = ∑ r ∈ Finset.Icc 1 n,
      PowerSeries.coeff (n - r) ((1 + PowerSeries.C ((r : ℝ) * z) * bnd_AH z) ^ 5) := by
  rw [bnd_AL, bnd_sys_isSys.2.2.2.1, bnd_ev_light_coeff]
  rfl

/-- **Odd root clusters**: `[x^n] B_L = Σ_{r=1}^n [x^{n-r}] (1 + r z A_H)^6`. -/
theorem bnd_BL_coeff (z : ℝ) (n : ℕ) :
    PowerSeries.coeff n (bnd_BL z) = ∑ r ∈ Finset.Icc 1 n,
      PowerSeries.coeff (n - r) ((1 + PowerSeries.C ((r : ℝ) * z) * bnd_AH z) ^ 6) := by
  rw [bnd_BL, bnd_ev_light_coeff]
  rfl

/-- **Unrolling a linear equation.** If `B = x W + x U B` in `R⟦x⟧`, then
`[x^n] B = Σ_{r=1}^n [x^{n-r}] U^{r-1} W` (`B = Σ_{r ≥ 1} x^r U^{r-1} W`; induction on `n`, or
`B - Σ_{r ≤ n} x^r U^{r-1} W = (x U)^n B` has order `> n`). -/
theorem bnd_geom_coeff {R : Type*} [CommRing R] (W U B : PowerSeries R)
    (hB : B = PowerSeries.X * W + PowerSeries.X * U * B) (n : ℕ) :
    PowerSeries.coeff n B =
      ∑ r ∈ Finset.Icc 1 n, PowerSeries.coeff (n - r) (U ^ (r - 1) * W) := by
  have hB0 : PowerSeries.constantCoeff B = 0 := by
    rw [hB]
    simp
  have key : ∀ N : ℕ, B = ∑ r ∈ Finset.Icc 1 N, PowerSeries.X ^ r * (U ^ (r - 1) * W) +
      (PowerSeries.X * U) ^ N * B := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1), Nat.add_sub_cancel]
      conv_lhs => rw [ih]
      conv_lhs => rw [hB]
      ring
  rw [key n, map_add, map_sum]
  have h2 : PowerSeries.coeff n ((PowerSeries.X * U) ^ n * B) = 0 := by
    rw [mul_pow, mul_assoc, PowerSeries.coeff_X_pow_mul', Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, hB0, mul_zero]
    simp
  rw [h2, add_zero]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [PowerSeries.coeff_X_pow_mul']
  simp [(Finset.mem_Icc.mp hr).2]

/-- The equations for `A_H` and `B_H` at `z`. -/
theorem bnd_AH_BH_eq (z : ℝ) :
    bnd_AH z = PowerSeries.X * (1 + PowerSeries.C z * bnd_AL z) ^ 5 +
        PowerSeries.X * (1 + PowerSeries.C z * bnd_AL z) ^ 6 * bnd_AH z ∧
      bnd_BH z = PowerSeries.X * (1 + PowerSeries.C z * bnd_AL z) ^ 6 +
        PowerSeries.X * (1 + PowerSeries.C z * bnd_AL z) ^ 6 * bnd_BH z := by
  have h := bnd_sys_isSys
  have hX : bnd_ev z PowerSeries.X = PowerSeries.X := PowerSeries.map_X _
  refine ⟨?_, ?_⟩
  · have e := congrArg (bnd_ev z) h.2.2.2.2.1
    simp only [map_add, map_mul, map_pow, map_one, bnd_ev_z, hX] at e
    exact e
  · have e := congrArg (bnd_ev z) h.2.2.2.2.2
    simp only [map_add, map_mul, map_pow, map_one, bnd_ev_z, hX] at e
    change bnd_ev z bnd_sys.2.2 =
      PowerSeries.X * (1 + PowerSeries.C z * bnd_ev z bnd_sys.1) ^ 6 +
        PowerSeries.X * (1 + PowerSeries.C z * bnd_ev z bnd_sys.1) ^ 6 * bnd_ev z bnd_sys.2.2
    conv_lhs => rw [e]
    ring

/-- **Even non-root clusters**: `[x^n] A_H = Σ_{r=1}^n [x^{n-r}] (1 + z A_L)^{6r-1}` (unroll
`A_H = x (1 + z A_L)^5 + x (1 + z A_L)^6 A_H`, induction on `n`). -/
theorem bnd_AH_coeff (z : ℝ) (n : ℕ) :
    PowerSeries.coeff n (bnd_AH z) = ∑ r ∈ Finset.Icc 1 n,
      PowerSeries.coeff (n - r) ((1 + PowerSeries.C z * bnd_AL z) ^ (6 * r - 1)) := by
  rw [bnd_geom_coeff _ _ _ (bnd_AH_BH_eq z).1 n]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
  rw [← pow_mul, ← pow_add, show 6 * (r - 1) + 5 = 6 * r - 1 by omega]

/-- **Even root clusters**: `[x^n] B_H = Σ_{r=1}^n [x^{n-r}] (1 + z A_L)^{6r}` (unroll
`B_H = x (1 + z A_L)^6 (1 + B_H)`, induction on `n`). -/
theorem bnd_BH_coeff (z : ℝ) (n : ℕ) :
    PowerSeries.coeff n (bnd_BH z) = ∑ r ∈ Finset.Icc 1 n,
      PowerSeries.coeff (n - r) ((1 + PowerSeries.C z * bnd_AL z) ^ (6 * r)) := by
  rw [bnd_geom_coeff _ _ _ (bnd_AH_BH_eq z).2 n]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
  rw [← pow_mul, ← pow_add, show 6 * (r - 1) + 6 = 6 * r by omega]

/-- **The majorant at `z`**: `Maj_m(z) = ([x^m] B_L(z) + [x^m] B_H(z))/2`. -/
theorem bnd_maj_aeval (z : ℝ) (m : ℕ) :
    aeval z (bnd_maj m) =
      (PowerSeries.coeff m (bnd_BL z) + PowerSeries.coeff m (bnd_BH z)) / 2 := by
  rw [bnd_maj, map_smul, bnd_BL, bnd_BH, bnd_ev, PowerSeries.coeff_map, PowerSeries.coeff_map,
    ← map_add, aeval_def, eval₂_map, Rat.smul_def, map_add]
  have h : (algebraMap ℚ ℝ).comp (Int.castRingHom ℚ) = Int.castRingHom ℝ := RingHom.ext_int _ _
  rw [h, ← coe_eval₂RingHom, map_add]
  push_cast
  ring

end

end Ising3D
