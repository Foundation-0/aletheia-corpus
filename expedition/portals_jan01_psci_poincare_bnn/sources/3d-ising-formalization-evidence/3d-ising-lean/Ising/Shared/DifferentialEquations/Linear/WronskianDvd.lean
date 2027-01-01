import Ising.Shared.Foundations.PressureSeries

/-!
# Stabilisation of the ratios of a linear recursion whose off-origin columns are divisible by `s`
-/

namespace Ising3D

/-- If `v_{L+1} = T v_L` and every column of `T` other than the column `o` is divisible by `s`,
then the cross products `v_{L+1}(i) v_L(i') - v_L(i) v_{L+1}(i')` are divisible by `s ^ L`. -/
theorem pow_dvd_wronskian {R ι : Type*} [CommRing R] [DecidableEq ι] (I : Finset ι) (o : ι)
    (s : R) (T : ι → ι → R) (hT : ∀ i, ∀ j ∈ I, j ≠ o → s ∣ T i j) (v : ℕ → ι → R)
    (hv : ∀ L i, v (L + 1) i = ∑ j ∈ I, T i j * v L j) (L : ℕ) (i i' : ι) :
    s ^ L ∣ v (L + 1) i * v L i' - v L i * v (L + 1) i' := by
  induction L generalizing i i' with
  | zero => simp
  | succ L ih =>
    have key : v (L + 1 + 1) i * v (L + 1) i' - v (L + 1) i * v (L + 1 + 1) i' =
        ∑ j ∈ I, ∑ k ∈ I, T i j * T i' k * (v (L + 1) j * v L k - v L j * v (L + 1) k) := by
      rw [hv (L + 1) i, hv (L + 1) i', hv L i, hv L i', Finset.sum_mul_sum, Finset.sum_mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [key]
    refine Finset.dvd_sum fun j hj ↦ Finset.dvd_sum fun k hk ↦ ?_
    by_cases hjk : j = k
    · rw [hjk, show v (L + 1) k * v L k - v L k * v (L + 1) k = 0 by ring, mul_zero]
      exact dvd_zero _
    · have hs : s ∣ T i j * T i' k := by
        by_cases hjo : j = o
        · exact (hT i' k hk fun h ↦ hjk (hjo.trans h.symm)).mul_left _
        · exact (hT i j hj hjo).mul_right _
      rw [pow_succ']
      exact mul_dvd_mul hs (ih j k)

/-- Under the same hypotheses, `v_{L+2}(o) v_L(o) - v_{L+1}(o)²` is divisible by `s ^ (L + 1)`. -/
theorem pow_succ_dvd_sq_sub {R ι : Type*} [CommRing R] [DecidableEq ι] (I : Finset ι) (o : ι)
    (s : R) (T : ι → ι → R) (hT : ∀ i, ∀ j ∈ I, j ≠ o → s ∣ T i j) (v : ℕ → ι → R)
    (hv : ∀ L i, v (L + 1) i = ∑ j ∈ I, T i j * v L j) (L : ℕ) :
    s ^ (L + 1) ∣ v (L + 2) o * v L o - v (L + 1) o ^ 2 := by
  have h1 : v (L + 2) o * v L o = ∑ k ∈ I, T o k * v (L + 1) k * v L o := by
    rw [show L + 2 = L + 1 + 1 from rfl, hv (L + 1) o, Finset.sum_mul]
  have h2 : v (L + 1) o ^ 2 = ∑ k ∈ I, T o k * v L k * v (L + 1) o := by
    rw [← Finset.sum_mul, ← hv L o, sq]
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun k hk ↦ ?_
  by_cases hko : k = o
  · rw [hko, show T o o * v (L + 1) o * v L o - T o o * v L o * v (L + 1) o = 0 by ring]
    exact dvd_zero _
  · rw [pow_succ', show T o k * v (L + 1) k * v L o - T o k * v L k * v (L + 1) o =
        T o k * (v (L + 1) k * v L o - v L k * v (L + 1) o) by ring]
    exact mul_dvd_mul (hT o k hk hko) (pow_dvd_wronskian I o s T hT v hv L k o)

end Ising3D
