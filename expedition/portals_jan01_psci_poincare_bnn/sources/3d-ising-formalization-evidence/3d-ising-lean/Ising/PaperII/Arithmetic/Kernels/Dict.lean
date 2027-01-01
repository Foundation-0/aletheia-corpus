import Ising.PaperII.Arithmetic.Kernels.Even
import Ising.PaperII.Pressure.TreeExpansion.Field
import Ising.PaperII.Pressure.Analyticity.HighTemperature
import Ising.PaperII.DifferentialAlgebra.Closure.Physical
import Ising.PaperII.DifferentialAlgebra.Layers.Misc
import Ising.PaperII.Arithmetic.SpinReversal.Pressure
import Ising.PaperII.Pressure.Truncation.Append
import Ising.PaperII.Moments.Thermodynamics.Recovery

set_option autoImplicit false

/-!
# Paper II, stage P2W: a dictionary for objects that have several names

The stages of Paper II defined some objects more than once. The theorems here allow the reader to
pass from one name to another.

* `𝓑(ξ, y) = Σ_{n ≥ 1} B_n(y) ξ^n` (eq:Bndef) at complex points is `p2K_calB ξ y`, `p2M_calB y ξ`
  and `p2R_sum (p2Q_calB ℂ y) ξ`; at real points it is `exAG_AisoB y ξ` and `exAF_Aiso y ξ`:
  `p2W_dict_calB`.
* `𝓕(ξ, y) = Σ_{n ≥ 1} B_n(y) ξ^n/n` at complex points is `p2K_calF ξ y` and
  `p2R_sum (p2Q_calF ℂ y) ξ`; at real points it is `p2Q_Freal (ξ, y)`: `p2W_dict_calF`.
* `K = -¼ log y` is `p2D_K y` and `p2F_K y`: `p2W_dict_K`.
* `ψ_{3D}(y, h)` is `p2D_psi y h`, `p2F_psi3D y h`, `p2N_psi (K, K, K) h` and
  `pressure (K, K, K) h`: `p2W_dict_pressure`.
* The right side of (eq:field) at complex `(K, h)` is `p2M_PsiC K h` and `p2K_psiC (K, h)`:
  `p2W_dict_pressure_complex`.
* (eq:field) itself with these names: `p2W_dict_field`; evenness under `y ↦ 1/y`:
  `p2W_psi3D_inv`.

Mind the order of the arguments: `p2K_calB ξ y` but `p2M_calB y ξ`. All sums are the values of
Lean's `tsum`, and the equalities between them hold at every point, also where the series diverge;
the theorems state in addition where the series converge.
-/

open Polynomial (aeval)
open scoped PowerSeries

namespace Ising3D

noncomputable section

/-- A series whose term of index `0` vanishes may be summed from `n = 1` (no convergence is
needed). -/
theorem p2W_tsum_succ {E : Type*} [AddCommGroup E] [TopologicalSpace E] (f : ℕ → E)
    (h0 : f 0 = 0) : ∑' n, f n = ∑' n, f (n + 1) := by
  refine ((Nat.succ_injective).tsum_eq fun n hn ↦ ?_).symm
  rcases n with _ | n
  · exact absurd h0 hn
  · exact ⟨n, rfl⟩

/-- The value of `B_n` at a real point, computed in `ℂ`. -/
theorem p2W_B_ofReal (y : ℝ) (n : ℕ) :
    aeval (y : ℂ) (exAE_B n) = ((aeval y (exAE_B n) : ℝ) : ℂ) :=
  Polynomial.aeval_algebraMap_apply ℂ y (exAE_B n)

/-! ### The generating functions -/

/-- **The names of `𝓑(ξ, y) = Σ_{n ≥ 1} B_n(y) ξ^n` (eq:Bndef).**

1. For complex `y`, `ξ`: `p2M_calB y ξ = p2K_calB ξ y = p2R_sum (p2Q_calB ℂ y) ξ`, the last being
   the sum of the formal power series of Appendix I.
2. For real `y`, `ξ` this number is the library's `exAG_AisoB y ξ = exAF_Aiso y ξ`.
3. The series converges for `|y| ≤ 3/2`, `227 |ξ| < 1`, and, for real `0 < y < 1`, on the disk
   `|ξ| < ξ₀ = (1 - y)/4`. -/
theorem p2W_dict_calB :
    (∀ y ξ : ℂ, p2M_calB y ξ = p2K_calB ξ y ∧ p2R_sum (p2Q_calB ℂ y) ξ = p2K_calB ξ y) ∧
    (∀ y ξ : ℝ, ((exAG_AisoB y ξ : ℝ) : ℂ) = p2K_calB (ξ : ℂ) (y : ℂ) ∧
      exAF_Aiso y ξ = exAG_AisoB y ξ) ∧
    (∀ y ξ : ℂ, ‖y‖ ≤ 3 / 2 → 227 * ‖ξ‖ < 1 →
      HasSum (fun n : ℕ ↦ aeval y (exAE_B (n + 1)) * ξ ^ (n + 1)) (p2K_calB ξ y)) ∧
    ∀ (y : ℝ) (ξ : ℂ), 0 < y → y < 1 → ‖ξ‖ < (1 - y) / 4 →
      HasSum (fun n : ℕ ↦ aeval (y : ℂ) (exAE_B (n + 1)) * ξ ^ (n + 1))
        (p2K_calB ξ (y : ℂ)) := by
  have h2 : ∀ y ξ : ℂ, p2R_sum (p2Q_calB ℂ y) ξ = p2K_calB ξ y := fun y ξ ↦ by
    rw [p2R_sum, p2W_tsum_succ _ (by rw [(p2Q_kernels_constantCoeff ℂ y).1 |>
      (PowerSeries.coeff_zero_eq_constantCoeff_apply _).trans, zero_mul]), p2K_calB]
    exact tsum_congr fun n ↦ by rw [p2Q_calB, PowerSeries.coeff_mk]
  refine ⟨fun y ξ ↦ ⟨tsum_congr fun n ↦ mul_comm _ _, h2 y ξ⟩, fun y ξ ↦ ⟨?_, ?_⟩,
    fun y ξ hy hξ ↦ ?_, fun y ξ h0 h1 hξ ↦ ?_⟩
  · rw [exAG_AisoB, p2K_calB, Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ ?_
    rw [p2W_B_ofReal]
    push_cast
    ring
  · rw [exAG_Aiso_eq]
  · refine Summable.hasSum (Summable.of_norm_bounded (g := fun n ↦ (227 * ‖ξ‖) ^ (n + 1))
      ((summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (by positivity) hξ)) fun n ↦ ?_)
    rw [norm_mul, norm_pow, mul_pow]
    exact mul_le_mul_of_nonneg_right (p2K_B_norm_disk (n + 1) y hy) (by positivity)
  · have h3 := (p2R_physical_holomorphic h0 h1 (p2Q_calB ℂ (y : ℂ)) (by simp)).2.2 ξ
      (mem_ball_zero_iff.2 hξ)
    rw [h2] at h3
    have h4 := (hasSum_nat_add_iff' 1).2 h3
    simpa [p2Q_calB, p2Q_B_zero] using h4

/-- **The names of `𝓕(ξ, y) = Σ_{n ≥ 1} B_n(y) ξ^n/n` (eq:Bndef).**

1. For complex `y`, `ξ`: `p2R_sum (p2Q_calF ℂ y) ξ = p2K_calF ξ y`, the first being the sum of the
   formal power series of Appendix I.
2. For real `y`, `ξ` this number is `p2Q_Freal (ξ, y)`.
3. The series converges for `|y| ≤ 3/2`, `227 |ξ| < 1`, and, for real `0 < y < 1`, on the disk
   `|ξ| < ξ₀ = (1 - y)/4`. -/
theorem p2W_dict_calF :
    (∀ y ξ : ℂ, p2R_sum (p2Q_calF ℂ y) ξ = p2K_calF ξ y) ∧
    (∀ y ξ : ℝ, ((p2Q_Freal (ξ, y) : ℝ) : ℂ) = p2K_calF (ξ : ℂ) (y : ℂ)) ∧
    (∀ y ξ : ℂ, ‖y‖ ≤ 3 / 2 → 227 * ‖ξ‖ < 1 → HasSum (fun n : ℕ ↦
      aeval y (exAE_B (n + 1)) / ((n + 1 : ℕ) : ℂ) * ξ ^ (n + 1)) (p2K_calF ξ y)) ∧
    ∀ (y : ℝ) (ξ : ℂ), 0 < y → y < 1 → ‖ξ‖ < (1 - y) / 4 → HasSum (fun n : ℕ ↦
      aeval (y : ℂ) (exAE_B (n + 1)) / ((n + 1 : ℕ) : ℂ) * ξ ^ (n + 1)) (p2K_calF ξ (y : ℂ)) := by
  have hc : ∀ (y : ℂ) (n : ℕ), PowerSeries.coeff (n + 1) (p2Q_calF ℂ y) =
      aeval y (exAE_B (n + 1)) / ((n + 1 : ℕ) : ℂ) := fun y n ↦ by
    rw [p2Q_calF, PowerSeries.coeff_mk, map_inv₀, map_natCast, div_eq_inv_mul]
  have hc0 : ∀ y : ℂ, PowerSeries.coeff 0 (p2Q_calF ℂ y) = 0 := fun y ↦ by
    rw [p2Q_calF, PowerSeries.coeff_mk, p2Q_B_zero, map_zero, mul_zero]
  have h2 : ∀ y ξ : ℂ, p2R_sum (p2Q_calF ℂ y) ξ = p2K_calF ξ y := fun y ξ ↦ by
    rw [p2R_sum, p2W_tsum_succ _ (by rw [hc0, zero_mul]), p2K_calF]
    exact tsum_congr fun n ↦ by rw [hc]
  refine ⟨h2, fun y ξ ↦ ?_, fun y ξ hy hξ ↦ ?_, fun y ξ h0 h1 hξ ↦ ?_⟩
  · rw [← h2, p2Q_Freal, p2R_sum, Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ ?_
    have h3 := (p2Q_series_map Complex.ofRealHom y).2.2
    simp only [Complex.ofRealHom_eq_coe] at h3
    rw [← h3, PowerSeries.coeff_map, Complex.ofRealHom_eq_coe]
    push_cast
    rfl
  · refine Summable.hasSum (Summable.of_norm_bounded (g := fun n ↦ (227 * ‖ξ‖) ^ (n + 1))
      ((summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (by positivity) hξ)) fun n ↦ ?_)
    rw [norm_mul, norm_pow, mul_pow, norm_div, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine (div_le_self (norm_nonneg _) ?_).trans (p2K_B_norm_disk (n + 1) y hy)
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  · have h3 := (p2R_physical_holomorphic h0 h1 (p2Q_calF ℂ (y : ℂ)) (by simp)).2.2 ξ
      (mem_ball_zero_iff.2 hξ)
    rw [h2] at h3
    have h4 := (hasSum_nat_add_iff' 1).2 h3
    simpa [hc, hc0] using h4

/-! ### The coupling and the pressure -/

/-- **The names of the coupling `K = -¼ log y`**: `p2D_K y = p2F_K y` for every real `y`; it is the
inverse of `y = e^{-4K} = exAE_y K` between `y > 0` and the real `K`, and `0 < y ≤ 1` corresponds to
`K ≥ 0`, `0 < y < 1` to `K > 0`. -/
theorem p2W_dict_K :
    (∀ y : ℝ, p2D_K y = p2F_K y) ∧ (∀ y : ℝ, 0 < y → exAE_y (p2F_K y) = y) ∧
      (∀ K : ℝ, p2F_K (exAE_y K) = K) ∧
      ∀ y : ℝ, 0 < y → (0 ≤ p2F_K y ↔ y ≤ 1) ∧ (0 < p2F_K y ↔ y < 1) ∧
        exAE_d (p2F_K y) = (1 - y) / 4 := by
  refine ⟨fun y ↦ ?_, p2F_y_K, p2F_K_y, fun y hy ↦ ⟨?_, ?_, ?_⟩⟩
  · rw [p2D_K, p2F_K]
    ring
  · rw [p2F_K, ← Real.log_nonpos_iff hy.le]
    constructor <;> intro h <;> linarith
  · rw [p2F_K, ← Real.log_neg_iff hy]
    constructor <;> intro h <;> linarith
  · rw [exAE_d, p2F_y_K y hy]

/-- **The names of the pressure `ψ_{3D}`.**

1. In the paper's variables `(y, h)`: `p2D_psi y h = p2F_psi3D y h`; both are the library's
   `pressure` at the three equal couplings `K = -¼ log y`, and the `d`-dimensional pressure
   `p2N_psi` of Appendix G for `d = 3` at these couplings.
2. In the variables `(K, h)`, `y = e^{-4K}`: the same four names.
3. At zero field the value is `isoPressure K`, and `p2F_Pinf x` is the value at `y = e^{-x}`. -/
theorem p2W_dict_pressure :
    (∀ y h : ℝ, p2D_psi y h = p2F_psi3D y h ∧ p2F_psi3D y h = pressure (fun _ ↦ p2F_K y) h ∧
      p2N_psi (fun _ : Fin 3 ↦ p2F_K y) h = p2F_psi3D y h) ∧
    (∀ K h : ℝ, p2D_psi (exAE_y K) h = pressure (fun _ ↦ K) h ∧
      p2F_psi3D (exAE_y K) h = pressure (fun _ ↦ K) h ∧
      p2N_psi (fun _ : Fin 3 ↦ K) h = pressure (fun _ ↦ K) h) ∧
    (∀ K : ℝ, p2F_psi3D (exAE_y K) 0 = isoPressure K) ∧
    ∀ x : ℝ, p2F_Pinf x = isoPressure (x / 4) := by
  have h1 : ∀ y h : ℝ, p2D_psi y h = p2F_psi3D y h := fun y h ↦ by
    rw [p2D_psi, p2F_psi3D, p2W_dict_K.1]
  refine ⟨fun y h ↦ ⟨h1 y h, rfl, p2N_psi_three _ h⟩, fun K h ↦
    ⟨(h1 _ h).trans (p2F_psi3D_eq K h), p2F_psi3D_eq K h, p2N_psi_three _ h⟩,
    fun K ↦ p2F_psi3D_eq K 0, fun x ↦ ?_⟩
  have h2 : Real.exp (-x) = exAE_y (x / 4) := by
    rw [exAE_y]
    congr 1
    ring
  rw [p2F_Pinf, h2, p2F_psi3D_eq]
  rfl

/-- **The names of the right side of (eq:field) at complex `(K, h)`**: the functions `p2M_PsiC` and
`p2K_psiC` are equal everywhere, and they are `log(2 cosh h) + 3K - 𝓕(ξ, y)` with
`y = e^{-4K}`, `ξ = (1 - y)/(4 cosh² h)`. At real `K ≥ 0` and real `h` the value is the pressure. -/
theorem p2W_dict_pressure_complex :
    (∀ K h : ℂ, p2M_PsiC K h = p2K_psiC (K, h) ∧
      p2M_PsiC K h = Complex.log (2 * Complex.cosh h) + 3 * K -
        p2K_calF ((1 - Complex.exp (-4 * K)) / (4 * Complex.cosh h ^ 2))
          (Complex.exp (-4 * K))) ∧
    ∀ K h : ℝ, 0 ≤ K → p2M_PsiC (K : ℂ) (h : ℂ) = ((pressure (fun _ ↦ K) h : ℝ) : ℂ) ∧
      p2K_psiC ((K : ℂ), (h : ℂ)) = ((pressure (fun _ ↦ K) h : ℝ) : ℂ) := by
  have h1 : ∀ K h : ℂ, p2M_PsiC K h = Complex.log (2 * Complex.cosh h) + 3 * K -
      p2K_calF ((1 - Complex.exp (-4 * K)) / (4 * Complex.cosh h ^ 2))
        (Complex.exp (-4 * K)) := fun K h ↦ by
    simp only [p2M_PsiC, p2K_calF, Nat.cast_add, Nat.cast_one]
  have h2 : ∀ K h : ℂ, p2M_PsiC K h = p2K_psiC (K, h) := fun K h ↦ by
    rw [h1, p2K_psiC, p2K_xi, p2K_y]
  exact ⟨fun K h ↦ ⟨h2 K h, h1 K h⟩, fun K h hK ↦ ⟨p2M_PsiC_real K h hK, p2K_psiC_real K h hK⟩⟩

/-- **(eq:field) with the names of this dictionary.** For `0 < y ≤ 1` and every real `h`,
`ψ_{3D}(y, h) = log(2 cosh h) - ¾ log y - 𝓕((1 - y)/(4 cosh² h), y)`, with `𝓕` the real function
`p2Q_Freal`, whose series converges at this point. -/
theorem p2W_dict_field (y h : ℝ) (hy0 : 0 < y) (hy1 : y ≤ 1) :
    HasSum (fun n : ℕ ↦ aeval y (exAE_B (n + 1)) / (n + 1) *
        ((1 - y) / (4 * Real.cosh h ^ 2)) ^ (n + 1))
      (p2Q_Freal ((1 - y) / (4 * Real.cosh h ^ 2), y)) ∧
    p2F_psi3D y h = Real.log (2 * Real.cosh h) - 3 / 4 * Real.log y -
      p2Q_Freal ((1 - y) / (4 * Real.cosh h ^ 2), y) := by
  have hK := (p2W_dict_K.2.2.2 y hy0).1.2 hy1
  have hd := (p2W_dict_K.2.2.2 y hy0).2.2
  have h1 := exAP_main_J53.2.1 (p2F_K y) hK h
  rw [p2F_y_K y hy0, hd, div_div] at h1
  have h2 : p2Q_Freal ((1 - y) / (4 * Real.cosh h ^ 2), y) =
      ∑' n : ℕ, aeval y (exAE_B (n + 1)) / ((n : ℝ) + 1) *
        ((1 - y) / (4 * Real.cosh h ^ 2)) ^ (n + 1) := by
    have hc0 : PowerSeries.coeff 0 (p2Q_calF ℝ y) = 0 := by
      rw [p2Q_calF, PowerSeries.coeff_mk, p2Q_B_zero, map_zero, mul_zero]
    rw [p2Q_Freal, p2W_tsum_succ _ (by rw [hc0, zero_mul])]
    refine tsum_congr fun n ↦ ?_
    rw [p2Q_calF, PowerSeries.coeff_mk, map_inv₀, map_natCast, Nat.cast_add, Nat.cast_one]
    ring
  rw [h1.tsum_eq] at h2
  rw [h2]
  refine ⟨h1, ?_⟩
  rw [p2F_psi3D, p2F_K]
  ring

/-- **Evenness in the variable `y`.** The exchange `K ↦ -K` is `y ↦ 1/y`: for every real `y`,
`ψ_{3D}(1/y, 0) = ψ_{3D}(y, 0)` (App. E l.14, `p2W_isoPressure_neg`). -/
theorem p2W_psi3D_inv (y : ℝ) : p2F_psi3D y⁻¹ 0 = p2F_psi3D y 0 := by
  have h1 : p2F_K y⁻¹ = -p2F_K y := by
    rw [p2F_K, p2F_K, Real.log_inv]
    ring
  rw [p2F_psi3D, p2F_psi3D, h1]
  exact p2W_isoPressure_neg (p2F_K y)

end

end Ising3D
