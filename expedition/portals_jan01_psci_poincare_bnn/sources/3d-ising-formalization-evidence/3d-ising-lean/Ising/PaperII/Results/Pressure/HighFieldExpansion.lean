import Ising.PaperII.Results.Definitions.ExactSolution
import Ising.PaperII.Results.Definitions.Anisotropy
import Ising.PaperII.Results.MagneticField.Density
import Ising.PaperII.MagneticField.Response.Response
import Ising.PaperII.Pressure.LeeYang.Model
import Ising.PaperII.Moments.Tori.Torus
import Ising.PaperII.Moments.Tori.FieldPressure

/-!
# Paper II, revision 7431775a: new results, part B

Theorems: high_field_expansion.

The statements are word for word the challenge theorems of `IsingGaloisPressure/Challenge.lean`.
-/

set_option autoImplicit false

open Polynomial Filter Topology Metric MeasureTheory Asymptotics
open scoped PowerSeries

noncomputable section

namespace IsingGalois

/-- `|G_{m+1}(y)| ≤ 1` for `0 < y ≤ 1` (`G_{m+1}(y) = -(m + 1) b_{m+1}(K)`). -/
theorem chR74B_aux_G_abs_le {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) (m : ℕ) :
    |aeval y (G (m + 1))| ≤ 1 := by
  have h := chDn_aux_coeff y hy0 hy1 m
  have e : aeval y (G (m + 1)) =
      -(((m + 1 : ℕ) : ℝ) * Ising3D.mayerCoeff (m + 1) (couplingOf y)) := by
    apply Complex.ofReal_injective
    push_cast at h ⊢
    rw [h, neg_neg]
  rw [e, abs_neg]
  exact Ising3D.hfScalar_abs_natCast_mul_mayerCoeff_le (chDn_aux_K_nonneg hy0 hy1) (m + 1)

/-- The real series `-Σ G_m t^m/m` converges for `0 ≤ t < 1`, and its sum is `f_y(t)`. -/
theorem chR74B_aux_fy_hasSum {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t < 1) :
    ∃ s : ℝ, HasSum (fun m : ℕ ↦ -(aeval y (G (m + 1))) / ((m : ℝ) + 1) * t ^ (m + 1)) s ∧
      fy y (t : ℂ) = (s : ℂ) := by
  have hs : Summable fun m : ℕ ↦ -(aeval y (G (m + 1))) / ((m : ℝ) + 1) * t ^ (m + 1) := by
    refine Summable.of_norm_bounded (g := fun m : ℕ ↦ t ^ (m + 1))
      ((summable_geometric_of_lt_one ht0 ht1).comp_injective (add_left_injective 1))
      fun m ↦ ?_
    have hm : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [m.cast_nonneg (α := ℝ)]
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_neg, abs_pow, abs_of_nonneg ht0,
      abs_of_pos (by linarith : (0 : ℝ) < (m : ℝ) + 1)]
    refine mul_le_of_le_one_left (by positivity) ?_
    rw [div_le_one (by linarith)]
    linarith [chR74B_aux_G_abs_le hy0 hy1 m]
  refine ⟨_, hs.hasSum, ?_⟩
  rw [fy, Complex.ofReal_tsum]
  push_cast
  rfl

/-- **C96 (the expansion in the fugacity of a down spin, 7431775a).** (01:35-38) "By the Lee–Yang
circle theorem, the expansion of this difference in the fugacity of a down spin converges for any
positive field, however small"; **(02:208-209)** "We call `V⁻¹ log Q_V` the normalized pressure. For
`h > 0` its thermodynamic limit is `f_y(t)`"; **(01:223-225)** "The series subtracted in
(eq:intro-pressure) sums to `log(1 + t) - f_y(t)` for `h > 0`"; **(01:149-151)** "For `m ≥ 1` the
coefficient of `t^m` in the magnetization per spin is twice the `m`th cosine moment of the Lee–Yang
zeros". Here `t = e^{-2h}`, `f_y = fy y` (C16 clause 1 identifies it with `ψ_3D - 3K - h`), and the
cosine moment is `V⁻¹ Σ_j cos(m θ_j)` over the zeros `r_j = e^{iθ_j}` of `Q_V(t, y)` on any cube
with `L > 2m` (the same for every such `L`, hence also for the limiting distribution). -/
theorem high_field_expansion (y : ℝ) (hy0 : 0 < y) (hy1 : y ≤ 1) :
    (∀ h : ℝ, 0 < h →
      HasSum (fun m : ℕ ↦ -(aeval y (G (m + 1))) / ((m : ℝ) + 1) * Real.exp (-2 * h) ^ (m + 1))
        (pressure3D y h - 3 * couplingOf y - h) ∧
      Tendsto (fun L : ℕ ↦ ((Real.log
          (((QV (L + 3)).map (eval₂RingHom (Int.castRingHom ℝ) y)).eval (Real.exp (-2 * h))) /
            ((L + 3 : ℕ) : ℝ) ^ 3 : ℝ) : ℂ))
        atTop (𝓝 (fy y ((Real.exp (-2 * h) : ℝ) : ℂ))) ∧
      HasSum (fun n : ℕ ↦ ((Bval (n + 1) y / ((n : ℝ) + 1) * xiOf y h ^ (n + 1) : ℝ) : ℂ))
        ((Real.log (1 + Real.exp (-2 * h)) : ℂ) - fy y ((Real.exp (-2 * h) : ℝ) : ℂ)) ∧
      HasSum (fun m : ℕ ↦ 2 * aeval y (G (m + 1)) * Real.exp (-2 * h) ^ (m + 1))
        (magnetization y h - 1)) ∧
    ∀ m : ℕ, 1 ≤ m → ∀ (L : ℕ) [NeZero L], 2 * m < L →
      aeval y (G m) = ((L : ℝ) ^ 3)⁻¹ *
        (((QV L).map (eval₂RingHom (Int.castRingHom ℂ) (y : ℂ))).roots.map
          fun r ↦ Real.cos ((m : ℝ) * Complex.arg r)).sum := by
  have hKy : Ising3D.exAE_y (couplingOf y) = y := Ising3D.p2F_y_K y hy0
  refine ⟨fun h hh ↦ ⟨?_, ?_, ?_, ?_⟩, fun m hm L _ hL ↦ ?_⟩
  · have ht1 : Real.exp (-2 * h) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    obtain ⟨s, hs, hfs⟩ := chR74B_aux_fy_hasSum hy0 hy1 (Real.exp_pos _).le ht1
    have hp := (pressure_uniqueness.1 y hy0 hy1).1.2.2 h hh
    rw [hfs] at hp
    rwa [← Complex.ofReal_injective hp]
  · have e : ∀ L : ℕ, Real.log (((QV (L + 3)).map (eval₂RingHom (Int.castRingHom ℝ) y)).eval
        (Real.exp (-2 * h))) / ((L + 3 : ℕ) : ℝ) ^ 3 =
        finitePressure (L + 3) (couplingOf y) h - 3 * couplingOf y - h := by
      intro L
      rw [ch_finitePressure_eq (L + 3) (by omega), Ising3D.p2E_psi_eq_log_Q,
        ch_QV_eq (L + 3) (by omega), Ising3D.exAH_QR, hKy]
      ring
    simp_rw [e]
    rw [(pressure_uniqueness.1 y hy0 hy1).1.2.2 h hh]
    refine (Complex.continuous_ofReal.tendsto _).comp ?_
    refine Tendsto.sub_const (Tendsto.sub_const ?_ _) _
    exact (pressure_in_magnetic_field.1 y ⟨hy0, hy1⟩ h).comp (tendsto_add_atTop_nat 2)
  · obtain ⟨-, h2, h3, -, -⟩ := pressure_in_magnetic_field
    have hsum := (h3 y ⟨hy0, hy1⟩ h).of_abs.hasSum
    have e := h2 y ⟨hy0, hy1⟩ h
    have hv : ∑' n : ℕ, Bval (n + 1) y / ((n : ℝ) + 1) * xiOf y h ^ (n + 1) =
        Real.log (1 + Real.exp (-2 * h)) - (pressure3D y h - 3 * couplingOf y - h) := by
      have := Ising3D.exAH_log_two_cosh h
      rw [couplingOf]
      linarith
    rw [(pressure_uniqueness.1 y hy0 hy1).1.2.2 h hh, ← Complex.ofReal_sub, ← hv]
    exact Complex.hasSum_ofReal.2 hsum
  · obtain ⟨-, hsum, hder⟩ := minus_density y hy0 hy1 h hh
    have hR : HasDerivAt (fun h' ↦ pressure3D y h')
        (1 - 2 * minusDensity y (Real.exp (-2 * h))).re h := by
      exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt h hder
    have hm : magnetization y h = 1 - 2 * (minusDensity y (Real.exp (-2 * h))).re := by
      rw [magnetization, hR.deriv]
      simp
    rw [hm, show ∀ a : ℝ, 1 - 2 * a - 1 = -2 * a from fun a ↦ by ring]
    refine ((Complex.hasSum_re hsum).mul_left (-2)).congr_fun fun m ↦ ?_
    rw [show -((aeval y (G (m + 1)) : ℝ) : ℂ) * ((Real.exp (-2 * h) : ℝ) : ℂ) ^ (m + 1) =
        ((-(aeval y (G (m + 1))) * Real.exp (-2 * h) ^ (m + 1) : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_re]
    ring
  · have hK := chDn_aux_K_nonneg hy0 hy1
    obtain ⟨-, hc⟩ := Ising3D.p2H_prho_cos L (couplingOf y) hK 0 le_rfl one_pos m hm
    have hroots : ((QV L).map (eval₂RingHom (Int.castRingHom ℂ) (y : ℂ))).roots =
        Ising3D.exAH_zeros L (couplingOf y) := by
      rw [Ising3D.exAH_zeros, Ising3D.exAH_QR, hKy, Polynomial.aroots_def, Polynomial.map_map,
        ch_QV_eq L (by omega)]
      congr 2
      refine Polynomial.ringHom_ext (fun a ↦ ?_) ?_ <;> simp
    have hL0 : (L : ℝ) ^ 3 ≠ 0 := pow_ne_zero 3 (Nat.cast_ne_zero.2 (NeZero.ne L))
    rw [hroots, hc, (Ising3D.p2H_HR_eq L _ m).2, Ising3D.exAH_torus_stab m L hm (by omega),
      ← ch_G_eq m hm, hKy, neg_neg, inv_mul_cancel_left₀ hL0]

end IsingGalois
