/- Reading edition
Derives complex differentiability of a map from a strict derivative of its composite,
shows the row determinant scales by det Φ under linear change, and bounds a power product.
-/

import P.PureShimura.P.PolynomialSizeAndChartStatements
import P.PureShimura.C.ChartLocalInverseAndCoveringMaps

set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModelValuationsAndHeights.Reduction25
open Matrix W K H Filter Topology

theorem differentiableAt_of_strict_comp {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] {P : F → G} {T : F ≃L[ℂ] G} {g : E → F} {Ψ : E → G} {v : E}
    (h : HasStrictFDerivAt P T.toContinuousLinearMap (g v)) (c : ContinuousAt g v) (d : DifferentiableAt ℂ Ψ v) (e : ∀ᶠ u in 𝓝 v, P (g u) = Ψ u) :
    DifferentiableAt ℂ g v :=
  (DifferentiableAt.comp v (e.self_of_nhds ▸ h.to_localInverse.hasFDerivAt.differentiableAt) d).congr_of_eventuallyEq (by
    filter_upwards [e, c.eventually h.eventually_left_inverse] with u a b
    rw [Function.comp, ← a, b])
theorem scale_rows_matrix_mul {e : ℕ} (x : Fin (e + 1) → ℂ) (l : Fin (e + 1) → Fin e → ℂ) (Φ : Matrix (Fin e) (Fin e) ℂ) :
    dyadicScale x (fun j a => ∑ i, l j i * Φ i a) = dyadicScale x l * Φ.det := by
  rw [← one_mul Φ.det, show 1 * Φ.det = _ from (eq_head_mul_det_of_first_row_zero (Fin.cons 1 0) (fun j a => (Fin.cons 0 (Φ · a) : Fin (e + 1) → ℂ) j) fun _ => rfl).symm, dyadicScale, dyadicScale, dyadicScale, ← det_mul]
  exact congrArg det (Matrix.ext fun j => Fin.cases (by simp [mul_apply, Fin.sum_univ_succ]) fun a => by simp [mul_apply, Fin.sum_univ_succ])
theorem det_eq_det_of_basis {e : ℕ} (T : (Fin e → ℂ) →L[ℂ] Fin e → ℂ) : T.det = (of fun i a => T (Pi.single a 1) i).det :=
  (LinearMap.det_toMatrix' _).symm.trans (congrArg det (Matrix.ext fun _ _ => LinearMap.toMatrix'_apply _ _ _))
theorem mul_pow_le_sqrt_mul_pow {A W d g C C' : ℝ} {m : ℕ} (hgNonneg2 : 0 ≤ g) (hWNonneg21 : 0 ≤ W) (h : (A * W) ^ 2 * g ^ (m + 1) ≤ C) (h' : d ^ 2 ≤ C' * g) :
    A * (W * d) ^ (m + 1) ≤ √(|C'| ^ (m + 1) * C) * W ^ m := by
  rw [show A * (W * d) ^ (m + 1) = A * W * d ^ (m + 1) * W ^ m by ring]
  refine mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le ?_) (pow_nonneg hWNonneg21 m)
  calc _ = (A * W) ^ 2 * (d ^ 2) ^ (m + 1) := by ring
    _ ≤ (A * W) ^ 2 * (|C'| * g) ^ (m + 1) := by gcongr; exact h'.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hgNonneg2)
    _ = |C'| ^ (m + 1) * ((A * W) ^ 2 * g ^ (m + 1)) := by ring
    _ ≤ _ := by gcongr

theorem analyticOnNhd_of_differentiableOn : WronskianBoundFromBridge := by
  classical
  intro hBoundAux boundedCoannihilator period_chart_data_exists D M w β s a 𝒰 N M0 hNilpotent hβ fs fa hCastVal nz
  obtain ⟨cd, c⟩ := ex hBoundAux hβ
  obtain ⟨C', hC'⟩ := period_chart_data_exists D β hβ
  obtain ⟨C, hC⟩ := (boundedCoannihilator D M (w * (N + 1)) _ (fun x j => a x ^ N * s x j) β id M0 hNilpotent
    (fun j => (show N * w + w = w * (N + 1) by ring) ▸ homogeneous_mul (homogeneous_pow3 fa N) (fs j)) hβ).2.1
  have hs := fun j => (fs j).1.1
  refine ⟨√(|C'| ^ (w * (N + 1) * (domainComplexDimension D + 1) + 1) * C), Real.sqrt_nonneg _, fun y hy ψ s0 hPsiMem hPsiSpec hBallSpec => ?_⟩
  have o := Metric.mem_ball_self (x := (0 : Fin (domainComplexDimension D) → ℂ)) one_pos
  have := (convex_ball (0 : Fin (domainComplexDimension D) → ℂ) 1).contractibleSpace ⟨_, o⟩
  have := (Metric.isOpen_ball (x := (0 : Fin (domainComplexDimension D) → ℂ)) (ε := 1)).locallyPathConnectedSpace
  have hDiffOn : DifferentiableOn ℂ (fun v => (Fin.cons 1 (ψ v) : Fin (domainComplexDimension D + 1) → ℂ)) (Metric.ball 0 1) :=
    differentiableOn_pi.2 (Fin.cases (differentiableOn_const 1) (differentiableOn_pi.1 hPsiSpec))
  obtain ⟨L, ⟨hLift, L1⟩, -⟩ := hCastVal.existsUnique_continuousMap_lifts
    (⟨fun v => Fin.cons 1 (ψ v), hDiffOn.continuousOn.restrict⟩ : C(Metric.ball (0 : Fin (domainComplexDimension D) → ℂ) 1, Fin (domainComplexDimension D + 1) → ℂ)) (a₀ := ⟨0, o⟩)
    (e₀ := (⟨y, hy⟩, (Units.mk0 _ s0)⁻¹)) (funext (Fin.cases (inv_mul_cancel₀ s0) fun j => (div_eq_inv_mul _ _).symm.trans (congrFun hPsiMem j).symm))
    fun v => hBallSpec v v.2
  obtain ⟨g, hg⟩ : ∃ g : (Fin (domainComplexDimension D) → ℂ) → (Fin (domainComplexDimension D) → ℂ) × ℂ, ∀ v : Metric.ball (0 : Fin (domainComplexDimension D) → ℂ) 1, g v = (cd (L v).1, ((L v).2 : ℂ)) :=
    ⟨fun v => if h : v ∈ Metric.ball 0 1 then (cd (L ⟨v, h⟩).1, ((L ⟨v, h⟩).2 : ℂ)) else 0, fun v => dif_pos v.2⟩
  have gc : ContinuousOn g (Metric.ball 0 1) := continuousOn_iff_continuous_restrict.2 ((c.copyIndex.continuous.comp L.continuous).congr fun v => (hg v).symm)
  have e : ∀ v ∈ Metric.ball 0 1, (g v).2 • s (point2 D β (g v).1) = Fin.cons 1 (ψ v) := fun v u => by
    rw [hg ⟨v, u⟩, (c.inv _ (L ⟨v, u⟩).1.2).2]; exact congrFun L1 ⟨v, u⟩
  have dg : ∀ v ∈ Metric.ball 0 1, DifferentiableAt ℂ g v := fun v u => by
    have n := Metric.isOpen_ball.mem_nhds u
    obtain ⟨T, h⟩ := c.compare_of_coordinate_dependence hs (L ⟨v, u⟩).1.2 (L ⟨v, u⟩).2.ne_zero (nz _ (L ⟨v, u⟩).1.2 _ (Eq.mpr (congrArg (· ∈ 𝒰) (congrFun L1 ⟨v, u⟩)) (hBallSpec v u)))
    exact differentiableAt_of_strict_comp (hg ⟨v, u⟩ ▸ h :) (gc.continuousAt n) (hDiffOn.differentiableAt n) (mem_of_superset n e)
  have hgNonneg2 : g 0 = (cd y, (s y 0)⁻¹) := (hg ⟨0, o⟩).trans (by rw [hLift]; rfl)
  have n := Metric.isOpen_ball.mem_nhds o
  have b := hC' (fun v => (g v).1) (fun v u => (dg v u).fst.differentiableWithinAt) fun v u =>
    show (g v).1 ∈ _ from (congrArg Prod.fst (hg ⟨v, u⟩)).symm ▸ (c.inv _ (L ⟨v, u⟩).1.2).1
  have d : DifferentiableAt ℂ (fun v => s (point2 D β v)) (g 0).1 := hgNonneg2 ▸ differentiableAt_pi.2 fun j => (c.hAnalytic2 (hs j) _ (c.inv y hy).1).differentiableAt
  have hLocalEq : (fun v => (Fin.cons 1 (ψ v) : Fin (domainComplexDimension D + 1) → ℂ)) =ᶠ[𝓝 0] fun v => (g v).2 • ((fun v => s (point2 D β v)) ∘ fun v => (g v).1) v :=
    mem_of_superset n fun v u => (e v u).symm
  have q := fun a j => ContinuousLinearMap.ext_iff.1 ((hasFDerivAt_pi'.1 (((dg 0 o).snd.hasFDerivAt.fun_smul
    (HasFDerivAt.comp 0 (f := fun v => (g v).1) d.hasFDerivAt (dg 0 o).fst.hasFDerivAt)).congr_of_eventuallyEq hLocalEq) j).unique
      (show HasFDerivAt (fun v => (Fin.cons 1 (ψ v) : Fin (domainComplexDimension D + 1) → ℂ) j) ((Fin.cons 0 fun i => (ContinuousLinearMap.proj i).comp (fderiv ℂ ψ 0) :
        Fin (domainComplexDimension D + 1) → _) j) 0 from Fin.cases (hasFDerivAt_const 1 0) (hasFDerivAt_pi'.1 (hPsiSpec.differentiableAt n).hasFDerivAt) j)) (Pi.single a 1)
  have key : s y 0 ^ (domainComplexDimension D + 1) * (fderiv ℂ ψ 0).det = directionalJetDet D β s y * (fderiv ℂ (fun v => (g v).1) 0).det := by
    have := det_cons_scale_shear (s y 0)⁻¹ (fun a => fderiv ℂ (fun v => (g v).2) 0 (Pi.single a 1)) (s y)
      fun j a => ∑ i, directionalDeriv D (β i) (s · j) y * of (fun i a => fderiv ℂ (fun v => (g v).1) 0 (Pi.single a 1) i) i a
    have r : ∀ j a, (s y 0)⁻¹ * ∑ i, directionalDeriv D (β i) (s · j) y * of (fun i a => fderiv ℂ (fun v => (g v).1) 0 (Pi.single a 1) i) i a +
        s y j * fderiv ℂ (fun v => (g v).2) 0 (Pi.single a 1) = (Fin.cons 0 (fderiv ℂ ψ 0 (Pi.single a 1)) : Fin (domainComplexDimension D + 1) → ℂ) j := fun j a => by
      have := q a j
      induction j using Fin.cases <;> simpa [hgNonneg2, c.fderiv_chart_eq_sum_derivations hs hy, (c.inv y hy).2, mul_comm (s y _)] using this
    rw [scale_rows_matrix_mul, eq_head_mul_det_of_first_row_zero _ _ (r 0), inv_mul_cancel₀ s0, one_mul, inv_pow, eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ s0)] at this
    simp only [r] at this
    rw [det_eq_det_of_basis, det_eq_det_of_basis]
    exact this
  have t : ‖directionalJetDet D β (fun x j => a x ^ N * s x j) y‖ ^ 2 * _ ≤ C := hC y hy
  rw [c.wronskian_mul hs (homogeneous_pow3 fa N).1.1 hy, norm_mul, norm_pow, norm_pow, ← pow_mul] at t
  rw [hgNonneg2, (c.inv y hy).2] at b
  rw [key, norm_mul]
  exact mul_pow_le_sqrt_mul_pow (norm_nonneg _) (norm_nonneg _) t b

end PureShimura2.ModelValuationsAndHeights.Reduction25
