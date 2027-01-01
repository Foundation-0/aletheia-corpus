import Ising.PaperII.Results.Pressure.IntervalUniqueness
import Ising.PaperII.Results.Pressure.ExactSolution

/-! # From a periodic cube to one coefficient of the magnetic expansion -/

set_option autoImplicit false

noncomputable section

open Polynomial

namespace IsingGalois

/-- **C9 (Theorem 4.5 and equation (1.6)).**
Every periodic cube with `L > 2n` realizes the Kummer trace and the first `n` Newton sums.
The cyclic norms on that same cube give the canonical numerator `C_n`. The field trace
and the root-of-unity average extract every coefficient of `B_n`. -/
theorem coefficients_by_kummer_and_cyclic_trace (n : ℕ) (hn : 1 ≤ n) :
    (∀ (L : ℕ) [NeZero L], 2 * n < L →
      ((7 : KummerBaseField KummerBase (Torus L))⁻¹) ^ Fintype.card (Torus L) *
        Algebra.trace (KummerBaseField KummerBase (Torus L)) (KummerField KummerBase (Torus L))
          (incidenceProduct KummerBase (torusGraph L) kT kY) =
        algebraMap KummerBase (KummerBaseField KummerBase (Torus L)) (evalTY (QV L)) ∧
      (∀ m : ℕ, 1 ≤ m → m ≤ n → newtonSum L m = G m) ∧
      ∃ P : ℕ → Ey[X],
        (∀ m, 1 ≤ m → m ≤ n →
          algebraMap Ey[X] (RatFn Ey) (P m) = cycNorm (QE L) m ∧
          (P m).coeff 0 = 1 ∧ (P m).coeff m = -((L : Ey) ^ 3 * algebraMap ℚ[X] Ey (G m))) ∧
        algebraMap ℚ[X] Ey (Cpoly n) = ((Nat.choose (2 * n) n : ℕ) : Ey) / 2 -
          ((L : Ey) ^ 3)⁻¹ * ∑ m ∈ Finset.Icc 1 n,
            ((Nat.choose (2 * n) (n + m) : ℕ) : Ey) * (P m).coeff m) ∧
    ∀ k : ℕ, k ≤ 2 * n →
      ((2 * n + 1 : ℕ) : RatFn (CyclotomicField (2 * n + 1) ℚ))⁻¹ *
          (Algebra.trace
            (IntermediateField.adjoin (CyclotomicField (2 * n + 1) ℚ)
              {ratVar (CyclotomicField (2 * n + 1) ℚ) ^ (2 * n + 1)})
            (RatFn (CyclotomicField (2 * n + 1) ℚ))
            (algebraMap (CyclotomicField (2 * n + 1) ℚ)[X] (RatFn (CyclotomicField (2 * n + 1) ℚ))
                ((Cpoly n).map (algebraMap ℚ (CyclotomicField (2 * n + 1) ℚ))) /
              (ratVar (CyclotomicField (2 * n + 1) ℚ) ^ k *
                (1 - ratVar (CyclotomicField (2 * n + 1) ℚ)) ^ n)) :
            RatFn (CyclotomicField (2 * n + 1) ℚ)) =
        algebraMap ℚ (RatFn (CyclotomicField (2 * n + 1) ℚ)) ((Bpoly n).coeff k) ∧
      ∀ ω : ℂ, IsPrimitiveRoot ω (2 * n + 1) →
        (((Bpoly n).coeff k : ℚ) : ℂ) = ((2 * n + 1 : ℕ) : ℂ)⁻¹ *
          ∑ j ∈ Finset.range (2 * n + 1), ((ω ^ j)⁻¹) ^ k * aeval (ω ^ j) (Bpoly n) := by
  refine ⟨?_, fun k hk ↦ ⟨coefficients_by_cyclic_trace n hn k hk,
    coefficient_root_average n hn k hk⟩⟩
  intro L inst hL
  have hdeg : ∀ v, (torusGraph L).degree v ≤ 6 := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
    exact (chA_aux_card_nbrs L (by omega) v).le
  refine ⟨((kummer_construction (Torus L)).2.2.2 (torusGraph L) hdeg).1,
    fun m hm hmn ↦ volume_independence m hm L (2 * m + 1) (by omega) (by omega), ?_⟩
  have h : ∀ m : ℕ, ∃ P : Ey[X], 1 ≤ m → m ≤ n →
      algebraMap Ey[X] (RatFn Ey) P = cycNorm (QE L) m ∧ P.coeff 0 = 1 ∧
      P.coeff m = -((L : Ey) ^ 3 * algebraMap ℚ[X] Ey (G m)) := by
    intro m
    by_cases hm : 1 ≤ m
    · obtain ⟨P, hP, h0, _⟩ := cyclotomic_norm_extraction (QE L)
        (chF_aux_QE_coeff_zero L (by omega)) m hm
      refine ⟨P, fun _ hmn ↦ ⟨hP, h0, ?_⟩⟩
      exact chA_aux_coeff_cycNorm L m hm (by omega) (by omega) P hP
    · exact ⟨0, fun h' _ ↦ (hm h').elim⟩
  choose P hP using h
  refine ⟨P, hP, ?_⟩
  have hL0 : (L : Ey) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have hs : ∑ m ∈ Finset.Icc 1 n, ((Nat.choose (2 * n) (n + m) : ℕ) : Ey) * (P m).coeff m =
      -((L : Ey) ^ 3 * ∑ m ∈ Finset.Icc 1 n,
        ((Nat.choose (2 * n) (n + m) : ℕ) : Ey) * algebraMap ℚ[X] Ey (G m)) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hm
    rw [(hP m h1 h2).2.2]
    ring
  rw [hs, Cpoly, map_add, map_sum]
  have hC : ∀ c : ℚ, algebraMap ℚ[X] Ey (C c) = (c : Ey) := fun c ↦ by
    rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply, eq_ratCast]
  simp only [smul_eq_C_mul, map_mul, hC]
  push_cast
  field_simp
  ring

end IsingGalois

end
