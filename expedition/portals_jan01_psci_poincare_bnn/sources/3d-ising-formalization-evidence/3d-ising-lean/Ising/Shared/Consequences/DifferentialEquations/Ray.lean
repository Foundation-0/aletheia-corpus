import Ising.Shared.Arithmetic.Integrality.ExpIntegralAlgebraic
import Ising.Shared.Arithmetic.Integrality.RescaleAlgebraic
import Ising.Shared.Anisotropic.Rays.Nonzero

/-!
# Rays of algebraic slope are not algebraic: statement C16 of `Challenge_full.lean`
-/

open scoped Polynomial PowerSeries

namespace Ising3D

/-- A `ℚ`-linear combination of elements of a subring of `ℂ` lands in the subring after
multiplication by a suitable positive integer (a common denominator). -/
theorem exists_natCast_mul_sum_mem {ι : Type*} (A : Subring ℂ) (s : Finset ι) (q : ι → ℚ)
    (x : ι → ℂ) (hx : ∀ i ∈ s, x i ∈ A) :
    ∃ N : ℕ, N ≠ 0 ∧ (N : ℂ) * ∑ i ∈ s, (q i : ℂ) * x i ∈ A := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | insert j s hj ih =>
    obtain ⟨N, hN, hmem⟩ := ih fun i hi ↦ hx i (Finset.mem_insert_of_mem hi)
    refine ⟨N * (q j).den, mul_ne_zero hN (q j).den_nz, ?_⟩
    have hq : (q j : ℂ) * ((q j).den : ℂ) = ((q j).num : ℂ) := by
      exact_mod_cast Rat.mul_den_eq_num (q j)
    have h1 : ((N * (q j).den : ℕ) : ℂ) * ((q j : ℂ) * x j) =
        ((N * (q j).num : ℤ) : ℂ) * x j := by
      push_cast
      rw [← hq]
      ring
    have h2 : ((N * (q j).den : ℕ) : ℂ) * ∑ i ∈ s, (q i : ℂ) * x i =
        ((q j).den : ℂ) * ((N : ℂ) * ∑ i ∈ s, (q i : ℂ) * x i) := by
      push_cast
      ring
    rw [Finset.sum_insert hj, mul_add, h1, h2]
    exact A.add_mem (A.mul_mem (intCast_mem A _) (hx j (Finset.mem_insert_self j s)))
      (A.mul_mem (natCast_mem A _) hmem)

/-- **C16** (D5): for every algebraic `c ≠ 0` the equal-transverse ray `G(q, c) = F(q, c q)` is
not algebraic over `ℂ(q)`. -/
theorem raySeries_not_algebraic (c : ℂ) (hc : IsAlgebraic ℚ c) (hc₀ : c ≠ 0) :
    ¬ IsAlgebraic ℂ[X] (raySeries c) := by
  intro halg
  obtain ⟨a, ha, hc₁⟩ :=
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).mpr hc).exists_integral_multiple
  rw [zsmul_eq_mul] at hc₁
  set c₁ : ℂ := (a : ℂ) * c with hc₁def
  let A : Subring ℂ := Subring.closure {c₁}
  have hA : ∀ x ∈ A, IsIntegral ℤ x := fun x hx ↦ by
    induction hx using Subring.closure_induction with
    | mem x hx => rw [Set.mem_singleton_iff.mp hx]; exact hc₁
    | zero => exact isIntegral_zero
    | one => exact isIntegral_one
    | add x y _ _ hx hy => exact hx.add hy
    | neg x _ hx => exact hx.neg
    | mul x y _ _ hx hy => exact hx.mul hy
  have hc₁A : c₁ ∈ A := Subring.subset_closure rfl
  have ha' : (a : ℂ) ≠ 0 := Int.cast_ne_zero.mpr ha
  have hterm : ∀ n b : ℕ, b ∈ Finset.range (n + 1) →
      (a : ℂ) ^ n * c ^ b = (a : ℂ) ^ (n - b) * c₁ ^ b := fun n b hb ↦ by
    rw [hc₁def, mul_pow, ← mul_assoc, ← pow_add,
      Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb))]
  have hmem : ∀ n b : ℕ, (a : ℂ) ^ (n - b) * c₁ ^ b ∈ A := fun n b ↦
    A.mul_mem (A.pow_mem (intCast_mem A a) _) (A.pow_mem hc₁A _)
  set P := PowerSeries.rescale (a : ℂ) (raySeries c) with hPdef
  have hP0 : PowerSeries.constantCoeff P = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero,
      one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_raySeries]
  have hP : ∀ n : ℕ, ∃ N : ℕ, N ≠ 0 ∧ (N : ℂ) * PowerSeries.coeff n P ∈ A := by
    intro n
    rw [hPdef, PowerSeries.coeff_rescale, coeff_raySeries, Finset.mul_sum]
    have h : ∀ b ∈ Finset.range (n + 1), (a : ℂ) ^ n *
        (((MvPowerSeries.coeff (Finsupp.single 0 (n - b) + Finsupp.single 1 b)
          equalTransverse : ℚ) : ℂ) * c ^ b) =
        ((MvPowerSeries.coeff (Finsupp.single 0 (n - b) + Finsupp.single 1 b)
          equalTransverse : ℚ) : ℂ) * ((a : ℂ) ^ (n - b) * c₁ ^ b) := fun b hb ↦ by
      rw [← hterm n b hb]
      ring
    rw [Finset.sum_congr rfl h]
    exact exists_natCast_mul_sum_mem A _ _ _ fun b _ ↦ hmem n b
  obtain ⟨E, hE⟩ := exists_int_coeff_exp_raySeries
  have hEP : ∀ n : ℕ, PowerSeries.coeff n ((PowerSeries.exp ℂ).subst P) ∈ A := by
    intro n
    rw [hPdef, exp_subst_rescale _ _ (constantCoeff_raySeries c), PowerSeries.coeff_rescale,
      hE, Finset.mul_sum]
    refine A.sum_mem fun b hb ↦ ?_
    rw [mul_left_comm, hterm n b hb]
    exact A.mul_mem (intCast_mem A _) (hmem n b)
  have hPz := eq_zero_of_isAlgebraic_of_exp_mem_subring A hA P hP0 hP hEP
    (isAlgebraic_rescale _ ha' _ halg)
  apply raySeries_ne_zero c hc₀
  ext n
  have h := congrArg (PowerSeries.coeff n) hPz
  rw [hPdef, PowerSeries.coeff_rescale, map_zero] at h
  rw [map_zero]
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ ha')

end Ising3D
