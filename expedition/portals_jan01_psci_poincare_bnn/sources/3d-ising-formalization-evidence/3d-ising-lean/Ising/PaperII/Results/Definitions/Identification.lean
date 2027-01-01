import Ising.PaperII.Results.Definitions.Model
import Ising.PaperII.DifferentialAlgebra.Identifications.Bridge
import Ising.PaperII.Pressure.Truncation.Pressure
import Ising.PaperII.Pressure.Uniqueness.Germ
import Ising.PaperII.DifferentialAlgebra.Identifications.Models

set_option autoImplicit false

/-!
# Paper II challenge: the challenge definitions and the library definitions

The statements are copied verbatim from Part II of `IsingGaloisPressure/Challenge.lean`; a
script compares them (`evidence/paper2_2026_12_16/challenge_proofs/compare.py`). The proofs use the
library.
-/

open Polynomial Filter Topology Metric MeasureTheory
open scoped PowerSeries TensorProduct

namespace IsingGalois

/-- On the cube of side `L ≥ 3` the challenge's `Q_V` is the library's `exAH_Q L`. -/
theorem ch_QV_eq (L : ℕ) [NeZero L] (hL : 3 ≤ L) : QV L = Ising3D.exAH_Q L := by
  exact ((Ising3D.p2I_coordinate_torus L).2 hL (torusGraph L) rfl).1

/-- On the cube of side `L ≥ 3` the challenge's partition function is the library's `exAH_Z`. -/
theorem ch_partitionFn_eq (L : ℕ) [NeZero L] (hL : 3 ≤ L) (K h : ℝ) :
    torusPartitionFn L K h = Ising3D.exAH_Z L K h := by
  exact ((Ising3D.p2I_coordinate_torus L).2 hL (torusGraph L) rfl).2 K h

/-- On the cube of side `L ≥ 3` the finite-volume pressures agree. -/
theorem ch_finitePressure_eq (L : ℕ) [NeZero L] (hL : 3 ≤ L) (K h : ℝ) :
    finitePressure L K h = Ising3D.p2E_psi L K h := by
  rw [finitePressure, Ising3D.p2E_psi, ch_partitionFn_eq L hL]

/-- `K = -¼ log y` in both files. -/
theorem ch_couplingOf_eq : couplingOf = Ising3D.p2F_K := by
  funext y
  rfl

/-- For `0 < y ≤ 1` the challenge's `ψ_3D` is the library's `p2F_psi3D`. -/
theorem ch_pressure3D_eq (y : ℝ) (hy0 : 0 < y) (hy1 : y ≤ 1) (h : ℝ) :
    pressure3D y h = Ising3D.p2F_psi3D y h := by
  have ht := Ising3D.p2F_pressureintro.1 y ⟨hy0, hy1⟩ h
  refine Tendsto.limUnder_eq (ht.congr' ?_)
  filter_upwards [eventually_ge_atTop 2] with L hL
  rw [ch_finitePressure_eq (L + 1) (by omega), ch_couplingOf_eq]

/-- The normalized Newton sums: `G_m = q_m`. -/
theorem ch_G_eq (m : ℕ) (hm : 1 ≤ m) : G m = (Ising3D.exAE_q m).map (Int.castRingHom ℚ) := by
  have h1 : logDerivCoeff (QV (2 * m + 1)) m =
      -((((2 * m + 1 : ℕ) : ℤ[X])) ^ 3 * Ising3D.exAE_q m) := by
    rw [ch_QV_eq (2 * m + 1) (by omega)]
    exact Ising3D.p2B_H_torus (2 * m + 1) m hm (by omega)
  have hL : ((2 * m + 1 : ℕ) : ℚ) ^ 3 ≠ 0 := by positivity
  rw [G, newtonSum, h1, Polynomial.map_neg, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_natCast, smul_neg, neg_neg, ← Polynomial.C_eq_natCast, ← C_pow,
    ← smul_eq_C_mul, smul_smul, inv_mul_cancel₀ hL, one_smul]

/-- `C_n` in both files. -/
theorem ch_Cpoly_eq (n : ℕ) (hn : 1 ≤ n) :
    Cpoly n = (Ising3D.exAE_C n).map (Int.castRingHom ℚ) := by
  have hc : ((Nat.choose (2 * n) n : ℚ) / 2) = ((Nat.centralBinom n / 2 : ℕ) : ℚ) := by
    rw [Nat.cast_div_charZero (Nat.two_dvd_centralBinom_of_one_le (by omega)),
      Nat.centralBinom_eq_two_mul_choose]
    norm_num
  rw [Cpoly, Ising3D.exAE_C, Polynomial.map_add, Polynomial.map_C, Polynomial.map_sum, hc]
  congr 1
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Polynomial.map_mul, Polynomial.map_C, ch_G_eq m (Finset.mem_Icc.1 hm).1, smul_eq_C_mul]
  simp

/-- `B_n` in both files. -/
theorem ch_Bpoly_eq (n : ℕ) (hn : 1 ≤ n) :
    Bpoly n = (Ising3D.exAE_B n).map (Int.castRingHom ℚ) := by
  have hmon : ((X - 1 : ℤ[X]) ^ n).Monic := by
    simpa using (monic_X_sub_C (1 : ℤ)).pow n
  rw [Bpoly, Ising3D.exAE_B, Polynomial.map_mul, Polynomial.map_divByMonic _ hmon,
    ch_Cpoly_eq n hn]
  simp

/-- `B_n(y)` at a real `y` in both files. -/
theorem ch_Bval_eq (n : ℕ) (hn : 1 ≤ n) (y : ℝ) : Bval n y = aeval y (Ising3D.exAE_B n) := by
  rw [Bval, ch_Bpoly_eq n hn, aeval_def, aeval_def, eval₂_map]
  congr 1

/-- `f_y` in both files, on the Lee–Yang disk. -/
theorem ch_fy_eq (y : ℝ) (hy0 : 0 < y) (hy1 : y ≤ 1) :
    Set.EqOn (fy y) (Ising3D.p2D_f y) (ball 0 1) := by
  intro t ht
  have hs := (Ising3D.p2I_series_sum hy0 hy1).1 t (by simpa using ht)
  rw [← hasSum_nat_add_iff' 1] at hs
  simp only [Finset.range_one, Finset.sum_singleton] at hs
  refine HasSum.tsum_eq ?_
  convert hs using 1
  · funext m
    rw [ch_G_eq (m + 1) (by omega), Ising3D.p2C_fser, PowerSeries.coeff_map,
      PowerSeries.coeff_mk, ite_eq_right (by omega), Ising3D.p2Q_at_apply, map_neg, map_smul]
    have hy : aeval (y : ℂ) ((Ising3D.exAE_q (m + 1)).map (Int.castRingHom ℚ)) =
        ((aeval y ((Ising3D.exAE_q (m + 1)).map (Int.castRingHom ℚ)) : ℝ) : ℂ) :=
      Polynomial.aeval_algebraMap_apply ℂ y _
    rw [hy, Rat.smul_def]
    push_cast
    ring
  · simp [Ising3D.p2C_fser]

end IsingGalois
