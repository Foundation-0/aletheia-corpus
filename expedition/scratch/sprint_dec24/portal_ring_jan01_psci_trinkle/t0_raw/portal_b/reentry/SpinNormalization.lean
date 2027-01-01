import Ising.PaperII.Results.Arithmetic.CoefficientReconstruction
import Ising.PaperII.Results.Pressure.AdditionalIdentities
import Ising.PaperII.Results.MagneticField.Density

/-! # From the spin partition function to the coefficient traces -/

set_option autoImplicit false

noncomputable section

open Polynomial Filter Topology Metric
open scoped PowerSeries

namespace IsingGalois

/-- **C9 (Sections 2–3, Theorem 4.5 and equation (1.6)).**
On each periodic cube of side at least three the exponents are nonnegative and
the all-plus factor recovers the spin partition function. On any one cube with
`L > 2n` the trace and cyclic norms recover the entire row, including both
coefficient extraction formulas. -/
theorem partition_function_and_coefficient_traces :
    (∀ (L : ℕ) [NeZero L], 3 ≤ L →
      (∀ v : Torus L, (torusGraph L).degree v = 6) ∧
      (∀ S : Finset (Torus L), edgesIn (torusGraph L) S ≤ 3 * S.card ∧
        ((3 * S.card - edgesIn (torusGraph L) S : ℕ) : ℤ) =
          3 * (S.card : ℤ) - (edgesIn (torusGraph L) S : ℤ)) ∧
      (QV L).coeff 0 = 1 ∧
      ∀ K h : ℝ, 0 < torusPartitionFn L K h ∧
        torusPartitionFn L K h =
          Real.exp ((3 * K + h) * (L : ℝ) ^ 3) *
            ((QV L).map (eval₂RingHom (Int.castRingHom ℝ) (Real.exp (-4 * K)))).eval
              (Real.exp (-2 * h))) ∧
    ∀ n : ℕ, 1 ≤ n →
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
  refine ⟨?_, coefficients_by_kummer_and_cyclic_trace⟩
  intro L inst hL
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v
    have he : torusGraph L = Ising3D.p2G_torusGraph L :=
      (Ising3D.p2I_coordinate_torus L).1
    rw [← SimpleGraph.ncard_neighborSet, he, SimpleGraph.ncard_neighborSet]
    exact Ising3D.p2G_torus_degree L hL v
  · intro S
    have h : edgesIn (torusGraph L) S ≤ 3 * S.card := by
      rw [chX_aux_edgesIn L hL S]
      exact Ising3D.exAH_cBonds_card_le (Ising3D.infraUnit L) S
    exact ⟨h, by rw [Nat.cast_sub h]; norm_num⟩
  · rw [ch_QV_eq L hL, Ising3D.exAH_Q_coeff_zero]
  · intro K h
    refine ⟨chDn_aux_Z_pos L K h, ?_⟩
    rw [ch_partitionFn_eq L hL, ch_QV_eq L hL]
    exact Ising3D.exAH_field_partition L K h

end IsingGalois

end
