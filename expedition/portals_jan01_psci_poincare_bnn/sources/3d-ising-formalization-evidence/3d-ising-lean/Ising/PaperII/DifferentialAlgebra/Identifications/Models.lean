import Ising.PaperII.Arithmetic.Kernels.Dict
import Ising.PaperII.Supplements.Appendices.Traces
import Ising.PaperII.Supplements.Sections.ClausesH
import Ising.PaperII.Arithmetic.Folding.Fold
import Ising.PaperII.DifferentialAlgebra.Closure.Log
import Ising.PaperII.DifferentialAlgebra.Closure.Main
import Ising.PaperII.DifferentialAlgebra.Layers.Field
import Ising.PaperII.Pressure.TreeExpansion.ZeroFree
import Ising.PaperII.Arithmetic.IsotropicCoefficients.Height
import Ising.PaperII.Pressure.Analyticity.SecondDifference
import Ising.PaperII.Arithmetic.LowOrders.Moment

set_option autoImplicit false

/-!
# Paper II: one letter, one object (the model, the polynomials, the resolvent)

The paper uses one letter for one object, while the library has several definitions of it: over
different rings, for different models, as a formal series and as a function. The theorems below
prove that they agree. Statements and proofs by the independent symbol audit of 2026-12-17 (49
symbols, 171 pairs of definitions; table in the evidence folder `symbol_audit/SYMBOLS.md`).
-/

open Filter Topology Polynomial MeasureTheory Metric
open scoped TensorProduct PowerSeries ENNReal

namespace Ising3D

universe u v

/-- `y = e^{-4K}` for `K = -(1/4) log y`, in the notation of section 6.3. -/
theorem p2I_aux_y_K {y : ℝ} (hy0 : 0 < y) : exAE_y (p2D_K y) = y := by
  rw [p2W_dict_K.1, p2W_dict_K.2.1 y hy0]

/-- `K = -(1/4) log y ≥ 0` for `0 < y ≤ 1`. -/
theorem p2I_aux_K_nonneg {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) : 0 ≤ p2D_K y := by
  rw [p2W_dict_K.1]
  exact (p2W_dict_K.2.2.2 y hy0).1.2 hy1

/-- The response `1 - 2tQ_V'/(VQ_V)` of a torus is `M_F` of `F = V⁻¹ log Q_V` on the disk. -/
theorem p2I_aux_resp (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) (t : ℂ) (ht : ‖t‖ < 1) :
    p2H_resp L K t = hfScalarMag (p2D_torusLog L K) t := by
  obtain ⟨-, h1, h2, -⟩ := p2D_torusLog_spec L hK
  have hd : DifferentiableAt ℂ (p2D_torusLog L K) t :=
    (h1 t (mem_ball_zero_iff.2 ht)).differentiableAt
  have hL : (L : ℂ) ^ 3 ≠ 0 := pow_ne_zero 3 (Nat.cast_ne_zero.2 (NeZero.ne L))
  have hQ : (p2H_QC L K).eval t ≠ 0 := p2H_QC_ne_zero L K hK t ht
  have h3 : HasDerivAt (fun s ↦ Complex.exp ((L : ℂ) ^ 3 * p2D_torusLog L K s))
      (Complex.exp ((L : ℂ) ^ 3 * p2D_torusLog L K t) *
        ((L : ℂ) ^ 3 * deriv (p2D_torusLog L K) t)) t :=
    (hd.hasDerivAt.const_mul _).cexp
  have h4 : (fun s ↦ Complex.exp ((L : ℂ) ^ 3 * p2D_torusLog L K s)) =ᶠ[𝓝 t]
      fun s ↦ (p2H_QC L K).eval s := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 ht)] with s hs
    exact h2 s (mem_ball_zero_iff.1 hs)
  have h5 := (h3.congr_of_eventuallyEq h4.symm).unique ((p2H_QC L K).hasDerivAt t)
  have h6 : Complex.exp ((L : ℂ) ^ 3 * p2D_torusLog L K t) = (p2H_QC L K).eval t := h2 t ht
  rw [h6] at h5
  rw [p2H_resp, hfScalarMag, ← h5]
  have h7 : 2 * t * ((p2H_QC L K).eval t * ((L : ℂ) ^ 3 * deriv (p2D_torusLog L K) t)) =
      2 * t * deriv (p2D_torusLog L K) t * ((L : ℂ) ^ 3 * (p2H_QC L K).eval t) := by ring
  rw [h7, mul_div_assoc, div_self (mul_ne_zero hL hQ), mul_one]

/-- (Section 6, l.245-255, S6.32, S6.33; Section 5, l.139-151) `M_F(t) = 1 - 2tF'(t)` at `F = f_y`
is the magnetization `m(y,h) = ∂_hψ_3D` at `t = e^{-2h}`, and it is the limit on the whole disk
of the finite-volume expression `1 - 2tQ_V'/(VQ_V)` of (eq:response-positive), itself `M_F` at
`F = V⁻¹ log Q_V`. -/
theorem p2I_response_magnetization {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    (∀ h : ℝ, 0 < h → hfScalarMag (p2D_f y) ((Real.exp (-2 * h) : ℝ) : ℂ) =
      ((deriv (fun h : ℝ ↦ p2F_psi3D y h) h : ℝ) : ℂ)) ∧
    (∀ h : ℝ, 0 < h → hfScalarMag (p2D_f y) ((Real.exp (-2 * h) : ℝ) : ℂ) =
      ((exAG_mag (p2F_K y) h : ℝ) : ℂ)) ∧
    (∀ (L : ℕ) [NeZero L] (t : ℂ), ‖t‖ < 1 →
      p2H_resp L (p2F_K y) t = hfScalarMag (p2D_torusLog L (p2F_K y)) t) ∧
    TendstoLocallyUniformlyOn (fun (L : ℕ) (t : ℂ) ↦ p2H_resp (L + 1) (p2F_K y) t)
      (hfScalarMag (p2D_f y)) atTop (ball 0 1) := by
  have hK : 0 ≤ p2F_K y := (p2W_dict_K.2.2.2 y hy0).1.2 hy1
  have hf : p2D_f y = hfScalar (p2F_K y) := by rw [p2D_f, p2W_dict_K.1]
  have h1 : ∀ h : ℝ, 0 < h → hfScalarMag (p2D_f y) ((Real.exp (-2 * h) : ℝ) : ℂ) =
      ((exAG_mag (p2F_K y) h : ℝ) : ℂ) := fun h hh ↦ by
    have h0 : 0 < Real.exp (-2 * h) := Real.exp_pos _
    have h1 : Real.exp (-2 * h) < 1 := by
      rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
    rw [hf]
    refine Complex.ext ?_ ?_
    · rw [Complex.ofReal_re, exAG_mag_eq _ hK h hh, hfScalarMag_ofReal_re, Complex.re_ofReal_mul]
      ring
    · rw [Complex.ofReal_im]
      exact (hfScalar_mem_class hK).mag_im_eq_zero _ h0 h1
  refine ⟨fun h hh ↦ ?_, h1, fun L _ t ht ↦ p2I_aux_resp L _ hK t ht, ?_⟩
  · rw [h1 h hh, exAG_mag]
    rfl
  · have h2 := (p2D_torusLog_tendsto hK).deriv
      (Eventually.of_forall fun L ↦ (p2D_torusLog_spec (L + 1) hK).2.1.differentiableOn)
      isOpen_ball
    rw [Metric.tendstoLocallyUniformlyOn_iff] at h2 ⊢
    intro ε hε t ht
    obtain ⟨u, hu, h3⟩ := h2 (ε / 2) (by positivity) t ht
    refine ⟨u ∩ ball 0 1, inter_mem hu self_mem_nhdsWithin, ?_⟩
    filter_upwards [h3] with L hL s hs
    have hs1 : ‖s‖ < 1 := mem_ball_zero_iff.1 hs.2
    have h4 := hL s hs.1
    rw [dist_eq_norm] at h4 ⊢
    rw [p2I_aux_resp (L + 1) _ hK s hs1, hf, hfScalarMag, hfScalarMag]
    have h5 : (1 - 2 * s * deriv (hfScalar (p2F_K y)) s -
        (1 - 2 * s * deriv (p2D_torusLog (L + 1) (p2F_K y)) s)) =
        -(2 * s) * (deriv (hfScalar (p2F_K y)) s -
          deriv (p2D_torusLog (L + 1) (p2F_K y)) s) := by ring
    rw [h5, norm_mul, norm_neg, norm_mul, Complex.norm_ofNat]
    have h6 := norm_nonneg (deriv (hfScalar (p2F_K y)) s -
      deriv (p2D_torusLog (L + 1) (p2F_K y)) s)
    simp only [Function.comp] at h4
    nlinarith [norm_nonneg s]

/-- (Section 6, l.114-124, S6.12; Section 3, l.603-605, S3.60; Appendix I, l.28-33, I.04) "write
`f_y(t) = f(t,y)` for the series in (eq:newton)": the holomorphic function `f_y` on the disk is
the sum of the formal series `f(t,y)` of (eq:newton), (eq:layers) with its coefficients
specialized at `y`, and that formal series is its Taylor series. -/
theorem p2I_series_sum {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    (∀ t : ℂ, ‖t‖ < 1 → HasSum (fun m : ℕ ↦
      PowerSeries.coeff m (PowerSeries.map (p2Q_at (y : ℂ)) p2C_fser) * t ^ m) (p2D_f y t)) ∧
    p2D_taylor (p2D_f y) = p2Q_fser ℂ (y : ℂ) ∧
    p2D_fser y = p2Q_fser ℝ y ∧
    ∀ m s : ℕ, (PowerSeries.coeff m p2C_fser).coeff s =
      MvPowerSeries.coeff (lowT_mono m s) isoFld_freeEnergy := by
  have hK := p2I_aux_K_nonneg hy0 hy1
  have hc : ∀ m : ℕ, PowerSeries.coeff m (p2Q_fser ℝ y) = mayerCoeff m (p2D_K y) := fun m ↦ by
    rw [p2Q_fser, PowerSeries.coeff_mk, isoFld_mayerCoeff_eq]
    congr 1
    have := p2I_aux_y_K hy0
    rw [exAE_y] at this
    rw [this]
  have hcC : ∀ m : ℕ, PowerSeries.coeff m (p2Q_fser ℂ (y : ℂ)) =
      ((mayerCoeff m (p2D_K y) : ℝ) : ℂ) := fun m ↦ by
    rw [← hc m, p2Q_fser, p2Q_fser, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    exact Polynomial.aeval_algebraMap_apply ℂ y _
  have h3 : p2D_fser y = p2Q_fser ℝ y := by
    rw [p2Q_fser_eq_map]
    ext m
    rw [p2D_fser, PowerSeries.coeff_mk, PowerSeries.coeff_map, p2C_fser, PowerSeries.coeff_mk]
    split_ifs with h
    · subst h
      simp
    · rw [map_neg, p2Q_at]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_smul]
      rw [← algebraMap_int_eq, Polynomial.aeval_map_algebraMap, Algebra.smul_def, map_inv₀,
        map_natCast]
      ring
  refine ⟨fun t ht ↦ ?_, ?_, h3, fun m s ↦ ?_⟩
  · rw [← p2Q_fser_eq_map]
    simp only [hcC]
    exact (hfScalar_summable hK ht).hasSum
  · rw [p2D_taylor_f hy0 hy1, h3]
    ext m
    rw [PowerSeries.coeff_map, hc, hcC]
    rfl
  · have h4 := (p2Q_series_glue ℚ[X] X).1 m
    rw [p2Q_fser_eq_map] at h4
    rw [← h4.2 s, ← Polynomial.aeval_X_left_apply (isoFld_fieldCoeff m), ← h4.1,
      PowerSeries.coeff_map, p2Q_at]
    simp

/-- `R_V` as a polynomial in `ξ` over `E = ℚ(y)`: the fixed polynomial `W_V(s)` at
`s = ξ/(1-y)`. -/
noncomputable def p2I_aux_M (L : ℕ) [NeZero L] : (RatFunc ℚ)[X] :=
  ((exAH_W L).map p2B_iota).comp (C (p2B_yc)⁻¹ * X)

/-- `Nm(1 - ξα) = R_V(ξ)²` in `E[ξ]`. -/
theorem p2I_aux_normPoly (L : ℕ) [NeZero L] : p2C_normPoly L = p2I_aux_M L ^ 2 := by
  refine transcendental_iff_injective.1 p2F_xi_transcendental ?_
  have h1 : (RatFunc.C p2B_yc : RatFunc (RatFunc ℚ)) ≠ 0 := by
    simpa using p2B_yc_ne_zero
  have h2 : aeval (p2B_xi p2B_yc) (C (p2B_yc)⁻¹ * X : (RatFunc ℚ)[X]) = p2B_s (RatFunc ℚ) := by
    rw [map_mul, aeval_C, aeval_X, RatFunc.algebraMap_eq_C, map_inv₀, p2B_xi, ← mul_assoc,
      inv_mul_cancel₀ h1, one_mul]
  rw [p2F_normPoly_xi, map_pow, p2I_aux_M, aeval_comp, h2, p2B_RV_eq_W]

/-- (Section 4, l.200-205, S4.22; Section 5, l.256-271, S5.24, S5.25; Appendix I, l.213-215, I.25;
Section 8, l.65-67) the rational function `𝓑_V(ξ,y)` of (eq:Bresolvent), a trace over `A_V ⊗
E(ξ)`, is the element `ξ·(𝓑_V/ξ)` of appendix I, is the `𝓑_V` of (eq:invariant-magnetization)
after `ξ = (1-y)t/(1+t)²`, and has the same formula `-V⁻¹ s W'(s)/W(s)`, `s = ξ/(1-y)`, as the
real function `𝓑_V(ξ,y)` of section 5. -/
theorem p2I_resolvent_forms (L : ℕ) [NeZero L] :
    p2S_calBV L = RatFunc.X * p2R_BVrat L (RatFunc ℚ) ∧
    (∀ φ : RatFunc (RatFunc ℚ) →ₐ[RatFunc ℚ] RatFunc (RatFunc ℚ),
      φ RatFunc.X = RatFunc.C (1 - RatFunc.X : RatFunc ℚ) * RatFunc.X / (1 + RatFunc.X) ^ 2 →
      p2E_TE L = 1 + 2 * φ (p2S_calBV L)) ∧
    (let s : RatFunc (RatFunc ℚ) := RatFunc.C (1 - RatFunc.X : RatFunc ℚ)⁻¹ * RatFunc.X
      let W : (RatFunc ℚ)[X] := (exAH_W L).map p2B_iota
      aeval s W ≠ 0 ∧ p2S_calBV L =
        -((L : RatFunc (RatFunc ℚ)) ^ 3)⁻¹ * (s * aeval s (derivative W) / aeval s W)) ∧
    ∀ K ξ : ℝ, 0 < K → p2E_RV L K ξ ≠ 0 →
      let s : ℝ := ξ / (1 - exAE_y K)
      let W : ℝ[X] := p2E_WF L (exAE_y K)
      W.eval s ≠ 0 ∧ p2E_calB L K ξ =
        -((L : ℝ) ^ 3)⁻¹ * (s * (derivative W).eval s / W.eval s) := by
  have hL : (L : RatFunc (RatFunc ℚ)) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  set N := algebraMap (RatFunc ℚ)[X] (RatFunc (RatFunc ℚ)) (p2C_normPoly L) with hN
  have hN0 : N ≠ 0 := by
    intro h
    have h1 : p2C_normPoly L = 0 :=
      (map_eq_zero_iff _ (IsFractionRing.injective (RatFunc ℚ)[X] (RatFunc (RatFunc ℚ)))).1 h
    have h2 := p2C_normPoly_coeff_zero L
    rw [h1, coeff_zero] at h2
    exact zero_ne_one h2
  have hu := p2C_foldElt_isUnit L (RatFunc (RatFunc ℚ)) RatFunc.X
    (by rw [RatFunc.aeval_X_left_eq_algebraMap]; exact hN0)
  have h1 := (p2C_resolvent_trace L (RatFunc (RatFunc ℚ)) RatFunc.X _
    (Ring.mul_inverse_cancel _ hu)).1
  rw [RatFunc.aeval_X_left_eq_algebraMap, RatFunc.aeval_X_left_eq_algebraMap] at h1
  have hB : p2S_calBV L = (2 * (L : RatFunc (RatFunc ℚ)) ^ 3)⁻¹ *
      (-(RatFunc.X * algebraMap (RatFunc ℚ)[X] (RatFunc (RatFunc ℚ))
        (derivative (p2C_normPoly L))) / N) := by
    rw [p2S_calBV, ← h1, mul_div_assoc, div_self hN0, mul_one]
  refine ⟨?_, fun φ hφ ↦ ?_, ?_, fun K ξ hK hR ↦ ?_⟩
  · rw [hB, p2R_BVrat, (p2R_FVser_self L).2.2, map_neg, map_inv₀, map_mul, map_pow, map_natCast,
      map_ofNat]
    ring
  · have hφ1 : φ RatFunc.X = p2B_xi p2B_yc := by
      rw [hφ, p2B_xi, p2B_s, p2B_yc, mul_div_assoc]
    have hφ2 : ∀ p : (RatFunc ℚ)[X], φ (algebraMap (RatFunc ℚ)[X] (RatFunc (RatFunc ℚ)) p) =
        aeval (p2B_xi p2B_yc) p := fun p ↦ by
      rw [← RatFunc.aeval_X_left_eq_algebraMap, ← aeval_algHom_apply, hφ1]
    obtain ⟨-, h2, h3, -⟩ := p2F_TE_eq L
    have h5 : aeval (p2B_xi p2B_yc) (C ((L : RatFunc ℚ) ^ 3)⁻¹ : (RatFunc ℚ)[X]) =
        ((L : RatFunc (RatFunc ℚ)) ^ 3)⁻¹ := by
      rw [aeval_C, map_inv₀, map_pow, map_natCast]
    have h6 : φ (2 * (L : RatFunc (RatFunc ℚ)) ^ 3)⁻¹ = (2 * (L : RatFunc (RatFunc ℚ)) ^ 3)⁻¹ := by
      rw [map_inv₀, map_mul, map_pow, map_natCast, map_ofNat]
    rw [h3, hB, map_mul, h6, map_div₀, map_neg, map_mul, hφ1, hφ2, hN, hφ2, map_sub, map_mul,
      map_mul, aeval_X, h5]
    field_simp
    ring
  · intro s W
    have hs : aeval (RatFunc.X : RatFunc (RatFunc ℚ)) (C (p2B_yc)⁻¹ * X : (RatFunc ℚ)[X]) = s := by
      rw [map_mul, aeval_C, aeval_X, RatFunc.algebraMap_eq_C]
      rfl
    have hM : algebraMap (RatFunc ℚ)[X] (RatFunc (RatFunc ℚ)) (p2I_aux_M L) = aeval s W := by
      rw [← RatFunc.aeval_X_left_eq_algebraMap, p2I_aux_M, aeval_comp, hs]
    have hM' : algebraMap (RatFunc ℚ)[X] (RatFunc (RatFunc ℚ)) (derivative (p2I_aux_M L)) =
        RatFunc.C (p2B_yc)⁻¹ * aeval s (derivative W) := by
      rw [← RatFunc.aeval_X_left_eq_algebraMap, p2I_aux_M, derivative_comp, map_mul, aeval_comp, hs,
        derivative_C_mul, derivative_X, mul_one, aeval_C, RatFunc.algebraMap_eq_C]
    have hN2 : N = aeval s W ^ 2 := by rw [hN, p2I_aux_normPoly, map_pow, hM]
    have hW0 : aeval s W ≠ 0 := fun h ↦ hN0 (by rw [hN2, h]; simp)
    refine ⟨hW0, ?_⟩
    have hd : algebraMap (RatFunc ℚ)[X] (RatFunc (RatFunc ℚ)) (derivative (p2C_normPoly L)) =
        2 * aeval s W * (RatFunc.C (p2B_yc)⁻¹ * aeval s (derivative W)) := by
      rw [p2I_aux_normPoly, sq, derivative_mul, map_add, map_mul, map_mul, hM, hM']
      ring
    rw [hB, hd, hN2]
    generalize aeval s (derivative W) = D
    generalize aeval s W = A at hW0
    have hs' : s = RatFunc.C (p2B_yc)⁻¹ * RatFunc.X := rfl
    rw [hs']
    generalize (RatFunc.C (p2B_yc)⁻¹ : RatFunc (RatFunc ℚ)) = c
    field_simp
  · intro s W
    obtain ⟨h2, -⟩ := p2E_trace_eq_logDeriv L K hK ξ hR
    have hLr : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
    have hW : p2E_RV L K ξ = W.eval s := rfl
    rw [p2E_deriv_RV, hW] at h2
    rw [hW] at hR
    refine ⟨hR, ?_⟩
    have h3 : p2E_calB L K ξ = -(ξ / (L : ℝ) ^ 3 *
        ((derivative W).eval s / (1 - exAE_y K) / W.eval s)) := by
      have h4 : 1 - 2 * ξ / (L : ℝ) ^ 3 *
          ((derivative W).eval s / (1 - exAE_y K) / W.eval s) = 1 + 2 * p2E_calB L K ξ := h2
      linear_combination (-1 / 2) * h4
    rw [h3]
    ring

/-- The number of bonds that meet a finite set of sites of `ℤ³`: those inside and those that
leave it. -/
theorem p2I_aux_touch_card (V : Finset Site) :
    (p2N_touch V).card = (bonds V).card + (p2H_outEdges V).card := by
  have h1 := p2H_outEdges_card_add V
  have h2 : ((p2N_touch V).filter fun b ↦ (b.1 ∈ V ↔ b.1 + p2N_lu 3 b.2 ∈ V)) = bonds V := by
    ext b
    rw [Finset.mem_filter, p2N_mem_touch, bonds, Finset.mem_filter, Finset.mem_product]
    change _ ↔ (b.1 ∈ V ∧ b.2 ∈ Finset.univ) ∧ b.1 + p2N_lu 3 b.2 ∈ V
    simp only [Finset.mem_univ, and_true]
    tauto
  have h3 : ((p2N_touch V).filter fun b ↦ ¬(b.1 ∈ V ↔ b.1 + p2N_lu 3 b.2 ∈ V)).card =
      ∑ i : Fin 3, 2 * p2N_pi (p2N_lu 3) V i := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun b : Site × Fin 3 ↦ b.2) (t := Finset.univ)
      fun _ _ ↦ Finset.mem_coe.2 (Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← p2N_card_touch_cut V V subset_rfl i, Finset.filter_filter]
    congr 1
    ext b
    simp only [Finset.mem_filter]
    tauto
  have h4 := Finset.card_filter_add_card_filter_not (s := p2N_touch V)
    (fun b ↦ (b.1 ∈ V ↔ b.1 + p2N_lu 3 b.2 ∈ V))
  have h5 : ∑ i, p2N_ei (p2N_lu 3) V i = (bonds V).card := by
    rw [bonds, Finset.card_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [p2N_ei, Finset.card_filter]
    rfl
  have h6 : ∑ i, (p2N_pi (p2N_lu 3) V i + p2N_ei (p2N_lu 3) V i) = 3 * V.card := by
    rw [Finset.sum_congr rfl fun i _ ↦ p2N_pi_add_ei _ V i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  rw [Finset.sum_add_distrib, h5] at h6
  rw [← Finset.mul_sum] at h3
  rw [h2, h3] at h4
  omega

/-- On the diagonal, over every ring and at every point, the box polynomial of appendix G is
`Q_G(t, y)` with plus boundary conditions. -/
theorem p2I_aux_QB_eval (V : Finset Site) {R : Type*} [CommRing R] (t y : R) :
    p2N_QB V t (fun _ ↦ y) =
      ((exAH_QV V).map (eval₂RingHom (Int.castRingHom R) y)).eval t := by
  have h := congrArg ((evalRingHom t).comp (mapRingHom (eval₂RingHom (Int.castRingHom R) y)))
    (p2X_aux_QB_diagonal V)
  rw [p2N_QB, p2N_Q_map] at h
  rw [p2N_QB]
  simpa using h

/-- The partition function with plus boundary conditions on a finite set of sites of `ℤ³`:
all-plus weight times `Q_G(e^{-2h}, y)`, with the number of bonds in the all-plus weight. -/
theorem p2I_aux_Zplus (V : Finset Site) (K h : ℝ) :
    p2H_ZplusE V K h = Real.exp (K * ((bonds V).card + (p2H_outEdges V).card) + h * V.card) *
      ((exAH_QV V).map (eval₂RingHom (Int.castRingHom ℝ) (exAE_y K))).eval (Real.exp (-2 * h)) := by
  refine (p2Y_plus_boundary_partition V K h).2.2.1.trans
    (congrArg (· * _) (congrArg Real.exp ?_))
  have h1 : ∀ x : Site, spin (∅ : Finset Site) x = 1 := fun x ↦ by simp [spin]
  simp only [h1, mul_one, Finset.sum_const, nsmul_eq_mul]
  ring

/-- (Section 5, l.413-426, S5.40; Appendix C, l.84-85, C.19; Appendix G, l.27-42, G.04; Section 3,
l.158-168; Appendix A, l.10-14) the partition function `Z_V` with plus boundary conditions is
one function: the sum with the `6L²` edges to the exterior (section 5), the partition function
of the cube whose pressure is expanded in appendix C, and the sum over all bonds that meet the
region in appendix G at equal couplings; the free boundary condition is also the same in
sections 5 and G, for all couplings. -/
theorem p2I_plus_free_partition :
    (∀ (L : ℕ), 1 ≤ L → ∀ K h : ℝ,
      isoFld_Z L K h = p2H_ZplusE (box fun _ ↦ L) K h) ∧
    (∀ (V : Finset Site) (K h : ℝ), p2N_ZP V (fun _ : Fin 3 ↦ K) h = p2H_ZplusE V K h) ∧
    ∀ (V : Finset Site) (K : Fin 3 → ℝ) (h : ℝ), p2N_ZF V K h = partitionFn V K h := by
  refine ⟨fun L hL K h ↦ ?_, fun V K h ↦ ?_, fun V K h ↦ ?_⟩
  · have hcard : (box fun _ ↦ L).card = L ^ 3 := by
      rw [card_box_eq_prod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h1 := p2H_outEdges_card_add (box fun _ ↦ L)
    rw [p2H_outEdges_card, hcard] at h1
    have h2 : ((bonds (box fun _ ↦ L)).card : ℝ) = 3 * (L : ℝ) ^ 3 - 3 * (L : ℝ) ^ 2 := by
      have := congrArg (Nat.cast (R := ℝ)) h1
      push_cast at this
      linarith
    rw [isoFld_normalization L hL, p2I_aux_Zplus, p2H_outEdges_card, hcard, h2]
    congr 1
    · congr 1
      push_cast
      ring
    · rw [isoFld_Xi, exAH_QV, Polynomial.map_sum, eval_finsetSum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [(p2M_half_eq S).2, Polynomial.map_monomial, eval_monomial]
      simp [exAE_y, mul_comm]
  · have h1 := p2N_normalization_box V (fun _ : Fin 3 ↦ K) h
    have h2 : p2N_wP V (fun _ : Fin 3 ↦ K) h ∅ ≠ 0 := by rw [h1.2]; exact (Real.exp_pos _).ne'
    have h3 : p2N_y (fun _ : Fin 3 ↦ K) = fun _ ↦ exAE_y K := rfl
    rw [(div_eq_iff h2).1 h1.1, h1.2, h3, p2I_aux_QB_eval, p2I_aux_Zplus, Finset.sum_const,
      p2I_aux_touch_card, nsmul_eq_mul, mul_comm]
    congr 2
    push_cast
    ring
  · rw [p2N_ZF, partitionFn]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [boltzmann]
    refine congrArg Real.exp (congrArg (· + h * ∑ x ∈ V, spin S x) ?_)
    exact Finset.sum_congr rfl fun b _ ↦ (mul_assoc _ _ _).symm

/-- The coefficient of `t^n y^s`, for a polynomial in two variables read as a polynomial in `t`
with coefficients in `ℚ[y]`. -/
theorem p2I_aux_two_var (p : MvPolynomial (Fin 2) ℚ) (n s : ℕ) :
    ((MvPolynomial.aeval ![(X : (ℚ[X])[X]), C X] p).coeff n).coeff s =
      p.coeff (lowT_mono n s) := by
  induction p using MvPolynomial.induction_on' with
  | monomial e a =>
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ fun i ↦ pow_zero _,
      Fin.prod_univ_two, MvPolynomial.coeff_monomial]
    have h1 : algebraMap ℚ (ℚ[X])[X] a * (![(X : (ℚ[X])[X]), C X] 0 ^ e 0 *
        ![(X : (ℚ[X])[X]), C X] 1 ^ e 1) = monomial (e 0) (monomial (e 1) a) := by
      have h2 : algebraMap ℚ (ℚ[X])[X] a = C (C a) := rfl
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [h2, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, map_mul, map_pow]
      ring
    rw [h1, Polynomial.coeff_monomial, Finsupp.single_apply]
    by_cases h : e = lowT_mono n s
    · subst h
      simp [lowTM_mono_zero, lowTM_mono_one]
    · rw [ite_eq_right h]
      split_ifs with h3
      · rw [Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_right]
        rintro h4
        refine h ?_
        rw [← lowTM_mono_eq e, h3, h4]
      · simp
  | add p q hp hq =>
    rw [map_add, coeff_add, coeff_add, hp, hq, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

/-- (Appendix I, l.20-33, I.04, I.10, I.11; Appendix C, l.75-85, C.18, C.19, C.23; Appendix A,
l.13-16; Section 3, l.164-168) the two-variable polynomial of the cube with plus boundary
conditions used for the degree bound and for the layers `C_s^*` is `Q_{LLL}(t,y)` of appendix A,
its logarithm is `log Q_{LLL}(t,y)` coefficient by coefficient, and "f(t,y) = lim L⁻³ log
Q_{LLL}(t,y) = Σ_s C_s^*(t) y^s" (eq:layers) with `f` the series of (eq:newton). -/
theorem p2I_cube_polynomial :
    (∀ (L : ℕ) {R : Type u} [CommRing R] (t y : R), MvPolynomial.aeval ![t, y] (isoFld_Xi L) =
      ((p2J_Qbox L L L).map (eval₂RingHom (Int.castRingHom R) y)).eval t) ∧
    (∀ L n s : ℕ, MvPowerSeries.coeff (lowT_mono n s) (isoFld_logXi L) =
      (PowerSeries.coeff n (PowerSeries.logOf (((p2J_Qbox L L L).map
        (mapRingHom (Int.castRingHom ℚ)) : (ℚ[X])[X]) : (ℚ[X])⟦X⟧))).coeff s) ∧
    ∀ n s : ℕ, Tendsto (fun L : ℕ ↦ (((PowerSeries.coeff n (PowerSeries.logOf
        (((p2J_Qbox L L L).map (mapRingHom (Int.castRingHom ℚ)) : (ℚ[X])[X]) :
          (ℚ[X])⟦X⟧))).coeff s : ℚ) : ℝ) / (L : ℝ) ^ 3) atTop
        (𝓝 (((p2Q_magLayer s).coeff n : ℚ) : ℝ)) ∧
      (p2Q_magLayer s).coeff n = (PowerSeries.coeff n p2C_fser).coeff s := by
  have hlog : ∀ L n s : ℕ, MvPowerSeries.coeff (lowT_mono n s) (isoFld_logXi L) =
      (PowerSeries.coeff n (PowerSeries.logOf (((p2J_Qbox L L L).map
        (mapRingHom (Int.castRingHom ℚ)) : (ℚ[X])[X]) : (ℚ[X])⟦X⟧))).coeff s := by
    intro L n s
    set T := lowT_cube L with hT
    set p : MvPolynomial (Fin 2) ℚ :=
      MvPolynomial.map (Int.castRingHom ℚ) (isoFldM_poly T) - 1 with hp
    set Ψ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] (ℚ[X])[X] := MvPolynomial.aeval ![X, C X] with hΨ
    have hΨp : Ψ p = (p2J_Qbox L L L).map (mapRingHom (Int.castRingHom ℚ)) - 1 := by
      rw [hp, map_sub, map_one, p2M_Qbox_cube, ← hT, isoFldM_poly, exAH_QV, map_sum, map_sum,
        Polynomial.map_sum]
      congr 1
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [(p2M_half_eq S).2, map_mul, map_pow, map_pow, MvPolynomial.map_X, MvPolynomial.map_X,
        map_mul, map_pow, map_pow, hΨ, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
        Polynomial.map_monomial, ← C_mul_X_pow_eq_monomial]
      simp [mul_comm]
    have hp1 : ((p : MvPolynomial (Fin 2) ℚ) : MvPowerSeries (Fin 2) ℚ) = isoFldM_ser T - 1 := by
      change MvPolynomial.coeToMvPowerSeries.ringHom p = _
      rw [hp, map_sub, map_one]
      rfl
    have hcoe : ∀ k : ℕ, ∀ e, MvPowerSeries.coeff e ((isoFldM_ser T - 1) ^ k) =
        (p ^ k).coeff e := by
      intro k e
      rw [← hp1, ← MvPolynomial.coe_pow, MvPolynomial.coeff_coe]
    have hg : (((p2J_Qbox L L L).map (mapRingHom (Int.castRingHom ℚ)) : (ℚ[X])[X]) :
        (ℚ[X])⟦X⟧) - 1 = ((Ψ p : (ℚ[X])[X]) : (ℚ[X])⟦X⟧) := by
      rw [hΨp, ← Polynomial.coeToPowerSeries.ringHom_apply,
        ← Polynomial.coeToPowerSeries.ringHom_apply, map_sub, map_one]
    have hg0 : PowerSeries.constantCoeff ((Ψ p : (ℚ[X])[X]) : (ℚ[X])⟦X⟧) = 0 := by
      rw [Polynomial.constantCoeff_coe, hΨp, coeff_sub, coeff_map, p2J_Qbox_coeff_zero, map_one,
        AddMonoidAlgebra.coeff_one_zero, sub_self]
    have hdeg : (lowT_mono n s).degree = n + s := by
      rw [Finsupp.degree_eq_sum, Fin.sum_univ_two, lowTM_mono_zero, lowTM_mono_one]
    rw [isoFldM_logXi_eq, ← hT, isoFldM_coeff_log, hdeg, PowerSeries.logOf, hg,
      exAA_coeff_subst _ _ hg0 n (n + s) (by omega), finsetSum_coeff]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hcoe, ← p2I_aux_two_var, map_pow, ← Polynomial.coe_pow, Polynomial.coeff_coe, smul_eq_mul]
    have h5 : PowerSeries.coeff k (PowerSeries.log ℚ[X]) =
        C (PowerSeries.coeff k (PowerSeries.log ℚ)) := by
      rw [PowerSeries.coeff_log, PowerSeries.coeff_log]
      split_ifs <;> simp
    rw [h5, coeff_C_mul]
  refine ⟨fun L R _ t y ↦ ?_, hlog, fun n s ↦ ⟨?_, ?_⟩⟩
  · rw [p2M_Qbox_cube, isoFld_Xi, exAH_QV, Polynomial.map_sum, eval_finsetSum, map_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [(p2M_half_eq S).2, Polynomial.map_monomial, eval_monomial]
    simp [mul_comm]
  · refine (isoFld_coeff_tendsto (lowT_mono n s)).congr' (Eventually.of_forall fun L ↦ ?_) |>.trans
      (le_of_eq ?_)
    · rw [hlog]
      push_cast
      rfl
    · rw [p2Q_coeff_magLayer]
  · rw [p2Q_coeff_magLayer]
    have h4 := (p2Q_series_glue ℚ[X] X).1 n
    rw [p2Q_fser_eq_map] at h4
    rw [← h4.2 s, ← Polynomial.aeval_X_left_apply (isoFld_fieldCoeff n), ← h4.1,
      PowerSeries.coeff_map, p2Q_at]
    simp

/-- Over every ring the torus polynomial of appendix G with `y₁ = y₂ = y₃ = y` and equal sides is
the isotropic `Q_V(t, y)`. -/
theorem p2I_aux_QT_diag (L : ℕ) [NeZero L] {R : Type*} [CommRing R] (y : R) :
    p2N_QT (fun _ : Fin 3 ↦ L) (X : R[X]) (fun _ ↦ C y) = p2E_QF L y := by
  have h := p2N_QT_map (fun _ : Fin 3 ↦ L) (eval₂RingHom (Int.castRingHom R) y)
    (fun _ ↦ (X : ℤ[X]))
  rw [p2N_QT_diagonal] at h
  rw [p2E_QF, h]
  congr 1
  funext i
  simp

/-- The logarithmic coefficients on the isotropic diagonal. -/
theorem p2I_aux_H_diag (L : ℕ) [NeZero L] (m : ℕ) :
    MvPolynomial.aeval (fun _ : Fin 3 ↦ (RatFunc.X : RatFunc ℚ))
      (p2N_toQ 3 (p2B_H (p2N_QTX fun _ : Fin 3 ↦ L) m)) = p2C_H L m := by
  have h0 : (p2N_QTX fun _ : Fin 3 ↦ L).coeff 0 = 1 := p2N_QTX_coeff_zero _
  let φ : MvPolynomial (Fin 3) ℤ →+* RatFunc ℚ :=
    (MvPolynomial.aeval (R := ℚ) fun _ : Fin 3 ↦ (RatFunc.X : RatFunc ℚ)).toRingHom.comp
      (p2N_toQ 3)
  have hφ : ∀ i, φ (MvPolynomial.X i) = RatFunc.X := fun i ↦ by
    simp [φ, p2N_toQ]
  have h3 := p2I_aux_QT_diag L (RatFunc.X : RatFunc ℚ)
  have h4 : p2E_QF L (RatFunc.X : RatFunc ℚ) = p2B_QV L := by
    rw [p2E_QF, p2B_QV]
    congr 1
    refine Polynomial.ringHom_ext (fun n ↦ ?_) ?_
    · simp [p2B_iota]
    · simp [p2B_iota]
  change φ (p2B_H (p2N_QTX fun _ : Fin 3 ↦ L) m) = _
  rw [p2Z_H_eq, ← p2B_H_map φ _ h0 m, p2N_QTX_map, ← h4, ← h3]
  simp only [hφ]

/-- (Appendix G, l.89-128, 149-158, G.09, G.10, G.14, G.18, G.19; Section 4, l.193-198; Section 5,
l.187-222; Section 7, l.83-98) at `y₁ = y₂ = y₃ = y` and equal sides the finite-volume objects
that appendix G writes with the letters of sections 4-7 are those of sections 4-7, at every
volume: `Q_V`, the zeros `r_j`, `m_{V,n}`, the measure, the magnetization, and `C_{V,n}(y,y,y) =
(1-y)^n B_{V,n}(y)`. -/
theorem p2I_directional_diagonal (L : ℕ) [NeZero L] (K : ℝ) :
    p2N_QR (fun _ : Fin 3 ↦ L) (fun _ ↦ K) = exAH_QR L K ∧
    p2N_zeros (fun _ : Fin 3 ↦ L) (fun _ ↦ K) = exAH_zeros L K ∧
    (∀ n : ℕ, p2N_mom (fun _ : Fin 3 ↦ L) (fun _ ↦ K) n = p2E_mom L K n) ∧
    p2N_nu (fun _ : Fin 3 ↦ L) (fun _ ↦ K) = exAH_nuL L K ∧
    (∀ h : ℝ, p2N_mag (fun _ : Fin 3 ↦ L) (fun _ ↦ K) h = p2E_mag L K h) ∧
    ∀ n : ℕ, 1 ≤ n →
      MvPolynomial.aeval (fun _ : Fin 3 ↦ (RatFunc.X : RatFunc ℚ))
        (p2N_CV (fun _ : Fin 3 ↦ L) n) = (1 - RatFunc.X) ^ n * p2C_BV L n := by
  have hV : ((∏ _i : Fin 3, L : ℕ) : ℝ) = (L : ℝ) ^ 3 := by simp
  have h1 : p2N_QR (fun _ : Fin 3 ↦ L) (fun _ ↦ K) = exAH_QR L K := by
    rw [← p2E_QF_real, ← p2I_aux_QT_diag]
    rfl
  have h2 : p2N_zeros (fun _ : Fin 3 ↦ L) (fun _ ↦ K) = exAH_zeros L K := by
    rw [p2N_zeros, exAH_zeros, h1]
  refine ⟨h1, h2, fun n ↦ by rw [p2N_mom, p2E_mom, h2, hV], ?_, fun h ↦ ?_, fun n hn ↦ ?_⟩
  · rw [p2N_nu, exAH_nuL, h2, Multiset.map_map]
    congr 2
    simp
  · have hw : ∀ S : Finset (InfraSite L),
        p2N_wT (fun _ : Fin 3 ↦ L) (fun _ ↦ K) h S = p2E_weight L K h S := fun S ↦ by
      rw [p2N_wT, p2E_weight]
      refine congrArg Real.exp (congrArg (· + h * ∑ x : InfraSite L, spin S x) ?_)
      exact (Finset.mul_sum _ _ _).symm
    rw [p2N_mag, p2E_mag, p2E_gibbs, hV, (p2X_common_letters.2 L K h).1]
    exact congrArg (fun s : ℝ ↦ s / exAH_Z L K h / (L : ℝ) ^ 3)
      (Finset.sum_congr rfl fun S _ ↦ congrArg (p2E_totalSpin L S * ·) (hw S))
  · rw [(p2C_trace_to_torus L n).1, p2N_CV_transform _ n hn]
    rw [map_sub, MvPolynomial.smul_eq_C_mul, map_mul, map_sum, MvPolynomial.aeval_C,
      MvPolynomial.aeval_C]
    simp only [map_mul, map_natCast, p2I_aux_H_diag]
    rw [map_div₀, map_inv₀, map_natCast, map_natCast, map_ofNat, Nat.centralBinom]
    simp

end Ising3D
