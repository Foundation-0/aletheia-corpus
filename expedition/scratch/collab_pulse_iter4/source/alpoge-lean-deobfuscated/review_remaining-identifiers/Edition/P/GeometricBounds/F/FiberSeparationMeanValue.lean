/- Reading edition
Uses the volume of complex polydisc balls and a comparison of weights near a point to
bound a holomorphic function's value by its weighted mass, yielding a fiber separation
step.
-/

import P.GeometricBounds.T.TowerVolumeArgumentCore

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal

namespace ArithmeticCore.MilnorWood2.Core
open Hyperbolic2 (ComplexVec normSq2)

private lemma norm_sq_nonneg2 {n : ℕ} (ξ : ComplexVec n) : 0 ≤ normSq2 ξ :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma one_add_normSq_le_of_near {n : ℕ} (ξ z : ComplexVec n) (h : ‖z - ξ‖ ≤ 1) :
    1 + normSq2 z ≤ (2 * n + 2) * (1 + normSq2 ξ) := by
  have hi : ∀ i, ‖z i‖ ^ 2 ≤ 2 * ‖ξ i‖ ^ 2 + 2 := by
    intro i
    have h1 : ‖z i - ξ i‖ ≤ 1 := by simpa using (norm_le_pi_norm (z - ξ) i).trans h
    have h2 : ‖z i‖ ≤ ‖ξ i‖ + 1 := by
      calc ‖z i‖ = ‖(z i - ξ i) + ξ i‖ := by rw [sub_add_cancel]
        _ ≤ ‖z i - ξ i‖ + ‖ξ i‖ := norm_add_le _ _
        _ ≤ ‖ξ i‖ + 1 := by linarith
    have h0 : 0 ≤ ‖z i‖ := norm_nonneg _
    nlinarith [sq_nonneg (‖ξ i‖ - 1), mul_le_mul h2 h2 h0 (by positivity)]
  have hs : normSq2 z ≤ 2 * normSq2 ξ + 2 * n := by
    unfold normSq2
    calc ∑ i, ‖z i‖ ^ 2 ≤ ∑ i, (2 * ‖ξ i‖ ^ 2 + 2) := Finset.sum_le_sum fun i _ => hi i
      _ = 2 * ∑ i, ‖ξ i‖ ^ 2 + 2 * n := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp
        ring
  have h0 := norm_sq_nonneg2 ξ
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

private lemma volume_ball_eq {n : ℕ} (ξ : ComplexVec n) {r : ℝ} (hr : 0 < r) :
    volume (ball ξ r) = ENNReal.ofReal ((Real.pi * r ^ 2) ^ n) := by
  rw [volume_pi_ball ξ hr]
  simp only [Complex.volume_ball, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul Real.pi_pos.le, ENNReal.ofReal_pow hr.le, mul_comm]
  congr 2
  rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]

private lemma normSq_le_mass_of_ball (l : BoxEstimates) {n : ℕ} {X : Type} [TopologicalSpace X] (U : BranchedDomain X n)
    (hU : U.IsFiniteCover) (F : X → ℂ) (hF : U.IsRegularAlong F) {x : X} (hx : x ∈ U.Ω) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hΔ : ∀ ζ ∈ ball (U.p x) r, MvPolynomial.eval ζ U.Δ ≠ 0) :
    ENNReal.ofReal (‖F x‖ ^ 2 * (Real.pi * r ^ 2) ^ n) ≤
      ENNReal.ofReal (((2 * n + 2) * (1 + normSq2 (U.p x))) ^ (n + 1)) *
        U.mass2 fun z => ‖F z‖ₑ ^ 2 * ENNReal.ofReal ((1 + normSq2 (U.p z)) ^ (n + 1))⁻¹ := by
  obtain ⟨-, -, hThird, -, -, -, -, -⟩ := l.hAddition3 n X U hU
  obtain ⟨σ, hσ, hbij⟩ := hThird (ball (U.p x) r) isOpen_ball (convex_ball (U.p x) r) hΔ
  have hxf : x ∈ U.stableLead (U.p x) := ⟨hx, rfl⟩
  obtain ⟨i, -, hi⟩ := (hbij (U.p x) (mem_ball_self hr)).surjOn hxf
  have hi' : σ i (U.p x) = x := hi
  have hd : DifferentiableOn ℂ (F ∘ σ i) (ball (U.p x) r) := hF _ _ (hσ i)
  have hEstimate := ((l.hyperbolic_inputs_hold.holomorphicDiscAlgebra n (ball (U.p x) r) isOpen_ball).1 (F ∘ σ i) hd).2 (U.p x) r hr subset_rfl
  simp only [Function.comp_apply, hi'] at hEstimate
  rw [volume_ball_eq (U.p x) hr, ← ENNReal.ofReal_mul (sq_nonneg _)] at hEstimate
  refine hEstimate.trans ?_
  calc ∫⁻ z in ball (U.p x) r, ENNReal.ofReal (‖F (σ i z)‖ ^ 2)
      ≤ ∫⁻ z in ball (U.p x) r, ENNReal.ofReal (((2 * n + 2) * (1 + normSq2 (U.p x))) ^ (n + 1)) *
          ∑' y : U.stableLead z, ‖F y‖ₑ ^ 2 * ENNReal.ofReal ((1 + normSq2 (U.p y)) ^ (n + 1))⁻¹ := by
        refine setLIntegral_mono' measurableSet_ball fun z hz => ?_
        have hz' := (hσ i).2.2 z hz
        have hle : (1 + normSq2 z) ^ (n + 1) ≤ ((2 * n + 2) * (1 + normSq2 (U.p x))) ^ (n + 1) := by
          refine pow_le_pow_left₀ (by linarith [norm_sq_nonneg2 z]) (one_add_normSq_le_of_near _ _ ?_) _
          rw [← dist_eq_norm]
          exact (mem_ball.1 hz).le.trans hr1
        have hpos : 0 < (1 + normSq2 z) ^ (n + 1) := by have := norm_sq_nonneg2 z; positivity
        calc ENNReal.ofReal (‖F (σ i z)‖ ^ 2)
            = ENNReal.ofReal ((1 + normSq2 z) ^ (n + 1) * (‖F (σ i z)‖ ^ 2 * ((1 + normSq2 z) ^ (n + 1))⁻¹)) := by
              congr 1
              field_simp
          _ ≤ ENNReal.ofReal (((2 * n + 2) * (1 + normSq2 (U.p x))) ^ (n + 1) *
                (‖F (σ i z)‖ ^ 2 * ((1 + normSq2 z) ^ (n + 1))⁻¹)) := by
              gcongr
          _ = ENNReal.ofReal (((2 * n + 2) * (1 + normSq2 (U.p x))) ^ (n + 1)) *
                (‖F (σ i z)‖ₑ ^ 2 * ENNReal.ofReal ((1 + normSq2 (U.p (σ i z))) ^ (n + 1))⁻¹) := by
              rw [hz'.2, ENNReal.ofReal_mul (by have := norm_sq_nonneg2 (U.p x); positivity),
                ENNReal.ofReal_mul (by positivity), ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
          _ ≤ _ := by
              gcongr
              exact ENNReal.le_tsum (f := fun y : U.stableLead z =>
                ‖F y‖ₑ ^ 2 * ENNReal.ofReal ((1 + normSq2 (U.p y)) ^ (n + 1))⁻¹) ⟨σ i z, hz'.1, hz'.2⟩
    _ = ENNReal.ofReal (((2 * n + 2) * (1 + normSq2 (U.p x))) ^ (n + 1)) *
          ∫⁻ z in ball (U.p x) r, ∑' y : U.stableLead z, ‖F y‖ₑ ^ 2 * ENNReal.ofReal ((1 + normSq2 (U.p y)) ^ (n + 1))⁻¹ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := by
        gcongr
        exact setLIntegral_le_lintegral _ _

theorem fiber_separation_step : FiberSeparationStep := by
  intro l e hConst n Δ
  obtain ⟨C, hC⟩ := hConst n
  obtain ⟨cg, hcg, hcgSpec⟩ := e.localVariation n Δ
  refine ⟨n + 1 + 2 * Δ.totalDegree * n, fun X _ U hU hUGood x₀ hx₀ => ?_⟩
  subst hUGood
  set D := U.Δ.totalDegree
  have hDeltaNe : ∀ x ∈ U.Ω, MvPolynomial.eval (U.p x) U.Δ ≠ 0 := hU.2.1
  obtain ⟨F, ⟨hFMem, hOutside, hMassLe⟩, hOneLeF, hF0, -⟩ := hC X U (Fin 1) (fun _ _ => (1 : ℂ)) 0 hU
    (fun _ _ _ _ => differentiableOn_const 1) le_rfl x₀ hx₀ (by simp [exists_lattice_matrix_factorization, normSq2])
  have hEvalOne : ∀ z, U.singularPolynomialWeight (fun (_ : Fin 1) (_ : X) => (1 : ℂ)) 0 (n + 1) z =
      ENNReal.ofReal ((1 + normSq2 (U.p z)) ^ (n + 1))⁻¹ := by
    intro z
    simp only [BranchedDomain.singularPolynomialWeight, neg_zero, ENNReal.rpow_zero, one_mul]
  simp only [hEvalOne] at hMassLe
  set M := (U.mass2 fun z => ‖F z‖ₑ ^ 2 * ENNReal.ofReal ((1 + normSq2 (U.p z)) ^ (n + 1))⁻¹).toReal
  have hIntegral : (U.mass2 fun z => ‖F z‖ₑ ^ 2 * ENNReal.ofReal ((1 + normSq2 (U.p z)) ^ (n + 1))⁻¹) = ENNReal.ofReal M :=
    (ENNReal.ofReal_toReal hMassLe.ne).symm
  set a : ℂ := (MvPolynomial.eval (U.p x₀) U.Δ ^ n)⁻¹ with ha
  have hP : U.IsRegularAlong fun x => MvPolynomial.eval (U.p x) U.Δ := ((l.hData27 n X U hU).1 U.Δ).1
  have hPiPos : 0 < (Real.pi * cg ^ 2) ^ n := by have := Real.pi_pos; positivity
  refine ⟨fun x => a * MvPolynomial.eval (U.p x) U.Δ ^ n * F x, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro O σ hσ
    exact (((hP O σ hσ).pow n).const_mul a).mul (hFMem O σ hσ)
  · intro x hx
    simp [hOutside x hx]
  · refine ⟨‖a‖ ^ 2 * (2 * n + 2) ^ (n + 1) * M / (Real.pi * cg ^ 2) ^ n, fun x hx => ?_⟩
    set A := ‖MvPolynomial.eval (U.p x) U.Δ‖ with hA
    set Y := 1 + normSq2 (U.p x) with hY
    have hAPos : 0 < A := norm_pos_iff.2 (hDeltaNe x hx)
    have hOneLeY : 1 ≤ Y := by linarith [norm_sq_nonneg2 (U.p x)]
    have hYPowPos : 0 < Y ^ D := by positivity
    obtain ⟨hGapLeft, hGapRight⟩ := hcgSpec (U.p x)
    set r := cg * A / Y ^ D
    have hr0 : 0 < r := by positivity
    have hr1 : r ≤ 1 := (div_le_one hYPowPos).2 hGapLeft
    have hball : ∀ ζ ∈ ball (U.p x) r, MvPolynomial.eval ζ U.Δ ≠ 0 := by
      intro ζ hζ h0
      have := hGapRight ζ (ball_subset_closedBall hζ)
      rw [h0, zero_sub, norm_neg] at this
      linarith
    have hBall := normSq_le_mass_of_ball l U hU F hFMem hx hr0 hr1 hball
    rw [hIntegral, ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at hBall
    have hRMulY : r * Y ^ D = cg * A := div_mul_cancel₀ _ hYPowPos.ne'
    have hPowEq : A ^ (2 * n) * (Real.pi * cg ^ 2) ^ n = (Real.pi * r ^ 2) ^ n * Y ^ (2 * D * n) := by
      calc A ^ (2 * n) * (Real.pi * cg ^ 2) ^ n = (Real.pi * (cg * A) ^ 2) ^ n := by ring
        _ = (Real.pi * (r * Y ^ D) ^ 2) ^ n := by rw [hRMulY]
        _ = _ := by ring
    have hExpEq : Real.exp ((((n + 1 + 2 * D * n : ℕ) : ℝ) • U.α) x) = Y ^ (n + 1 + 2 * D * n) := by
      rw [Pi.smul_apply, smul_eq_mul, BranchedDomain.α, mul_comm, ← Real.rpow_def_of_pos (by linarith), Real.rpow_natCast]
    rw [← hY] at hBall
    beta_reduce
    rw [hExpEq, div_mul_eq_mul_div, le_div_iff₀ hPiPos]
    have hnorm : ‖a * MvPolynomial.eval (U.p x) U.Δ ^ n * F x‖ ^ 2 = ‖a‖ ^ 2 * A ^ (2 * n) * ‖F x‖ ^ 2 := by
      rw [norm_mul, norm_mul, norm_pow, ← hA]
      ring
    rw [hnorm]
    calc ‖a‖ ^ 2 * A ^ (2 * n) * ‖F x‖ ^ 2 * (Real.pi * cg ^ 2) ^ n
        = ‖a‖ ^ 2 * Y ^ (2 * D * n) * (‖F x‖ ^ 2 * (Real.pi * r ^ 2) ^ n) := by
          rw [show ‖a‖ ^ 2 * A ^ (2 * n) * ‖F x‖ ^ 2 * (Real.pi * cg ^ 2) ^ n =
            ‖a‖ ^ 2 * ‖F x‖ ^ 2 * (A ^ (2 * n) * (Real.pi * cg ^ 2) ^ n) by ring, hPowEq]
          ring
      _ ≤ ‖a‖ ^ 2 * Y ^ (2 * D * n) * (((2 * n + 2) * Y) ^ (n + 1) * M) := by gcongr
      _ = _ := by
          rw [mul_pow, pow_add Y (n + 1) (2 * D * n)]
          ring
  · have h := hDeltaNe x₀ hx₀
    simp only [ha]
    rw [hOneLeF, mul_one, inv_mul_cancel₀ (pow_ne_zero _ h)]
  · intro x hx hxOut
    simp [hF0 x hx hxOut]

end ArithmeticCore.MilnorWood2.Core
