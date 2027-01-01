import Ising.PaperII.DifferentialAlgebra.Layers.KDT
import Ising.PaperII.DifferentialAlgebra.Layers.Misc
import Ising.PaperII.DifferentialAlgebra.Layers.Minor
import Ising.PaperII.ClosedForms.Moments.Definitions

set_option autoImplicit false

/-!
# Paper II, Appendix I: statements for the later stages

The differential-transcendence chain of Appendix I in the form in which lem:period, lem:closure
and Theorems A and B use it: no nonzero polynomial `P` with coefficients in `E'[ξ]` vanishes on
the jet `(G, ∂_ξ G, …, ∂_ξ^r G)`, for `G = 𝓕` and `G = 𝓑`.

* `p2Q_interface_constants`: over every field of constants `E'` of characteristic zero, at
  every `y₀ ∈ E'` transcendental over `ℚ`.
* `p2Q_interface_extension`: over every extension field `E'` of `k(y)`, `y₀ = y`.
* `p2Q_interface_complex`: at every complex `y₀` transcendental over `ℚ`.
* `p2Q_series_glue`: the coefficients of the three series in terms of the library's formal
  reduced pressure `isoFld_freeEnergy`, of the array `exAR_arr` and of the series of stage P2C.
-/

open PowerSeries
open scoped Polynomial

namespace Ising3D

noncomputable section

/-- **Interface (1), a point of a field of constants.** Let `E'` be a field containing `ℚ` and
`y₀ ∈ E'` transcendental over `ℚ` (equivalently, an embedding `ℚ(y) → E'` is given). For every
`r`, no nonzero polynomial `P ∈ E'[ξ][Y_0, …, Y_r]` vanishes on the jet of `𝓕(ξ, y₀)`, and none
vanishes on the jet of `𝓑(ξ, y₀)`. -/
theorem p2Q_interface_constants (E' : Type*) [Field E'] [Algebra ℚ E'] (y₀ : E')
    (hy : Transcendental ℚ y₀) (r : ℕ) (P : MvPolynomial (Fin (r + 1)) E'[X]) (hP : P ≠ 0) :
    MvPolynomial.aeval (fun i : Fin (r + 1) ↦ spread_iterDeriv i (p2Q_calF E' y₀)) P ≠ 0 ∧
      MvPolynomial.aeval (fun i : Fin (r + 1) ↦ spread_iterDeriv i (p2Q_calB E' y₀)) P ≠ 0 :=
  ⟨fun h ↦ (p2Q_kernels_transcendental hy).1 ((p2Q_DAlg_iff_fin _).mpr ⟨r, P, hP, h⟩),
    fun h ↦ (p2Q_kernels_transcendental hy).2 ((p2Q_DAlg_iff_fin _).mpr ⟨r, P, hP, h⟩)⟩

/-- **Interface (1), an extension of `k(y)`.** Let `E'` be an extension field of `k(y)`, `k` a
field of characteristic zero (`k = ℚ` or `k = ℂ`). For every `r`, no nonzero polynomial
`P ∈ E'[ξ][Y_0, …, Y_r]` vanishes on the jet of `𝓕` or on the jet of `𝓑`, the series over
`k(y)` with their coefficients mapped to `E'`. -/
theorem p2Q_interface_extension (k : Type*) [Field k] [CharZero k] (E' : Type*) [Field E']
    [Algebra (RatFunc k) E'] (r : ℕ) (P : MvPolynomial (Fin (r + 1)) E'[X]) (hP : P ≠ 0) :
    MvPolynomial.aeval (fun i : Fin (r + 1) ↦ spread_iterDeriv i
        (PowerSeries.map (algebraMap (RatFunc k) E') (p2Q_calF (RatFunc k) RatFunc.X))) P ≠ 0 ∧
      MvPolynomial.aeval (fun i : Fin (r + 1) ↦ spread_iterDeriv i
        (PowerSeries.map (algebraMap (RatFunc k) E') (p2Q_calB (RatFunc k) RatFunc.X))) P ≠ 0 := by
  have h := p2Q_fieldext k E'
  rw [p2Q_DAlgField_iff, p2Q_DAlgField_iff] at h
  exact ⟨fun h0 ↦ h.1 ((p2Q_DAlg_iff_fin _).mpr ⟨r, P, hP, h0⟩),
    fun h0 ↦ h.2 ((p2Q_DAlg_iff_fin _).mpr ⟨r, P, hP, h0⟩)⟩

/-- **Interface (2), complex values of `y`.** For every `y₀ ∈ ℂ` transcendental over `ℚ` and
every `r`, no nonzero polynomial `P ∈ ℂ[ξ][Y_0, …, Y_r]` vanishes on the jet of `𝓕(ξ, y₀)`, and
none vanishes on the jet of `𝓑(ξ, y₀)`. -/
theorem p2Q_interface_complex (y₀ : ℂ) (hy : Transcendental ℚ y₀) (r : ℕ)
    (P : MvPolynomial (Fin (r + 1)) ℂ[X]) (hP : P ≠ 0) :
    MvPolynomial.aeval (fun i : Fin (r + 1) ↦ spread_iterDeriv i (p2Q_calF ℂ y₀)) P ≠ 0 ∧
      MvPolynomial.aeval (fun i : Fin (r + 1) ↦ spread_iterDeriv i (p2Q_calB ℂ y₀)) P ≠ 0 :=
  p2Q_interface_constants ℂ y₀ hy r P hP

/-- **The series in terms of the library's objects.** Over a commutative `ℚ`-algebra `E`:

1. `[t^m] f(t, y₀) = B̃_m(y₀)`, where `[y^s] B̃_m = [t^m y^s]` of the formal reduced pressure
   `isoFld_freeEnergy`;
2. `[ξ^n] 𝓑(ξ, y₀) = B_n(y₀) = Σ_{k ≤ 2n} a(n, k) y₀^k` with the library's array
   `a(n, k) = exAR_arr n k`, and `n [ξ^n] 𝓕(ξ, y₀) = B_n(y₀)`;
3. the three series are the values at `y₀` of the series `p2C_fser`, `p2C_Bser`, `p2C_Fser`
   over `ℚ[y]` of stage P2C. -/
theorem p2Q_series_glue (E : Type*) [CommRing E] [Algebra ℚ E] (y₀ : E) :
    (∀ m, PowerSeries.coeff m (p2Q_fser E y₀) = Polynomial.aeval y₀ (isoFld_fieldCoeff m) ∧
      ∀ s, (isoFld_fieldCoeff m).coeff s =
        MvPowerSeries.coeff (lowT_mono m s) isoFld_freeEnergy) ∧
    (∀ n, PowerSeries.coeff n (p2Q_calB E y₀) =
        ∑ k ∈ Finset.range (2 * n + 1), (exAR_arr n k : E) * y₀ ^ k ∧
      (n : E) * PowerSeries.coeff n (p2Q_calF E y₀) = PowerSeries.coeff n (p2Q_calB E y₀)) ∧
    (p2Q_fser E y₀ = PowerSeries.map (p2Q_at y₀) p2C_fser ∧
      p2Q_calB E y₀ = PowerSeries.map (p2Q_at y₀) p2C_Bser ∧
      p2Q_calF E y₀ = PowerSeries.map (p2Q_at y₀) p2C_Fser) := by
  refine ⟨fun m ↦ ⟨by rw [p2Q_fser, PowerSeries.coeff_mk], isoFldS_fieldCoeff_coeff m⟩,
    fun n ↦ ⟨?_, ?_⟩, p2Q_fser_eq_map E y₀, p2Q_calB_eq_map E y₀, p2Q_calF_eq_map E y₀⟩
  · have hdeg : (exAE_B n).natDegree < 2 * n + 1 := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [p2Q_B_zero, Polynomial.natDegree_zero]
        exact Nat.succ_pos _
      · exact Nat.lt_succ_of_le (exAE_height_divisibility n hn).2
    rw [p2Q_calB, PowerSeries.coeff_mk, Polynomial.aeval_eq_sum_range' hdeg]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [zsmul_eq_mul, exAR_arr]
  · rw [p2Q_calB, p2Q_calF, PowerSeries.coeff_mk, PowerSeries.coeff_mk, ← mul_assoc]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [p2Q_B_zero, map_zero, mul_zero]
    · have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [← map_natCast (algebraMap ℚ E) n, ← map_mul, mul_inv_cancel₀ hn0, map_one, one_mul]

end

end Ising3D
