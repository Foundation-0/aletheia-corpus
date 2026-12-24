/- Reading edition
Records explicit constants for the polynomial Remez-type bound, the log-derivative lemma,
height relations and algebraic transitivity, and bounds each constant by Ackermann-style
functions A 1, A 3 or A 5.
-/

import P.SpecialPoints.P.PolynomialGrowthOfRealFunctions
import P.PureShimura.R.RemezInequalityForPolynomials
import P.PureShimura.L.LogDerivativeValencyBound
import P.PureShimura.W.WeightedConeIntegralRelation
import P.PureShimura.A.AlgebraicDegreeTransitivity
import P.PureShimura.D.DehomogenizationAndHeightTransfer
import P.PureShimura.L.LogDerivativeHeightBound

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.W
theorem remez_constant_witness (e : ℕ) : PureShimuraBounds2.Schedule.rowSchedule (fun h : remezPolynomialBound => h e) (e * remezConstant) := fun p S C => mv_remez_bound e p S C p.totalDegree le_rfl
theorem remez_constant_le_A1 {level10 : ℕ} (hContainsSL : PureShimuraBounds2.ScaleAtLeast65536 level10) {e : ℕ} (_ : e ≤ level10) : ∃ c : ℝ, |c| ≤ PureShimuraBounds2.A 1 level10 ∧ PureShimuraBounds2.Schedule.rowSchedule (fun h : remezPolynomialBound => h e) c := ⟨_, by
  have : 0 ≤ remezConstant ∧ remezConstant ≤ (12 : ℕ) := by
    rw [remezConstant]; exact ⟨by positivity, by push_cast; linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 12 by norm_num)]⟩
  rw [abs_of_nonneg (mul_nonneg e.cast_nonneg this.1)]
  exact (mul_le_mul_of_nonneg_left this.2 e.cast_nonneg).trans (by rw [← Nat.cast_mul]; exact Nat.cast_le.2 (by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hContainsSL (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hContainsSL | apply PureShimuraBounds2.Setup6.segmentProfile hContainsSL | apply PureShimuraBounds2.Setup6.scale2 hContainsSL | apply PureShimuraBounds2.Setup6.toPoint2 hContainsSL)), remez_constant_witness e⟩
end PureShimura2.W
namespace PureShimura2.W
open Metric Complex
theorem log_deriv_constant_1280 : PureShimuraBounds2.Schedule.rowSchedule (fun h : logDerivValencyBound => h) 1280 := by
  intro g r n hr hg hPairingNeZero hAux
  obtain ⟨h, hh, hgh⟩ := exists_log_of_nonvanishing g r hg hPairingNeZero
  have hDerivH : ∀ z ∈ ball (0:ℂ) r, HasDerivAt h (deriv h z) z :=
    fun z hz => (hh z hz).differentiableAt.hasDerivAt
  have hd : DifferentiableOn ℂ h (ball 0 r) :=
    fun z hz => (hh z hz).differentiableAt.differentiableWithinAt
  have h0 : (0:ℂ) ∈ ball (0:ℂ) r := mem_ball_self hr
  rw [← (hh 0 h0).deriv]
  by_cases hz : deriv h 0 = 0
  · rw [hz, norm_zero, mul_zero]; positivity
  obtain ⟨z₁, t, ht, hsub, hA, hImage⟩ := exists_good_deriv_ball h r hr hd hz
  have hpos : 0 < r / 2 * ‖deriv h 0‖ := mul_pos (by linarith) (norm_pos_iff.mpr hz)
  have hDerivPos : 0 < ‖deriv h z₁‖ := by
    by_contra hc; push_neg at hc
    have : 2 * t * ‖deriv h z₁‖ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hc
    linarith
  have hCenterMem : z₁ ∈ ball z₁ t := mem_ball_self ht
  have hShiftMem : ∀ u ∈ ball (0:ℂ) t, z₁ + u ∈ ball z₁ t := fun u hu => by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact mem_ball_zero_iff.mp hu
  have hShiftDeriv : ∀ u ∈ ball (0:ℂ) t, HasDerivAt (fun u => h (z₁ + u) - h z₁) (deriv h (z₁ + u)) u :=
    fun u hu => ((hDerivH _ (hsub (hShiftMem u hu))).comp_const_add z₁ u).sub_const _
  have hdisc := ball_subset_image_of_deriv (fun u => h (z₁ + u) - h z₁) t ‖deriv h z₁‖ ht hDerivPos
    (fun u hu => (hShiftDeriv u hu).differentiableAt.differentiableWithinAt) (by simp)
    (by rw [(hShiftDeriv 0 (mem_ball_self ht)).deriv, add_zero])
    (fun u hu => by
      have hMeanValue := (convex_ball z₁ t).norm_image_sub_le_of_norm_deriv_le
        (fun z hz => hd.differentiableAt (isOpen_ball.mem_nhds (hsub hz))) hImage hCenterMem (hShiftMem u hu)
      rw [add_sub_cancel_left] at hMeanValue
      calc ‖h (z₁ + u) - h z₁‖ ≤ 2 * ‖deriv h z₁‖ * ‖u‖ := hMeanValue
        _ ≤ 2 * ‖deriv h z₁‖ * t :=
          mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hu).le (by linarith))
  have hBallImage : ball (h z₁) (‖deriv h z₁‖ * t / 40) ⊆ h '' ball 0 r := by
    intro w hw
    obtain ⟨u, hu, hwu⟩ := hdisc (show w - h z₁ ∈ ball (0:ℂ) (‖deriv h z₁‖ * t / 40) by
      rw [mem_ball_zero_iff]; rwa [mem_ball, dist_eq_norm] at hw)
    have hDiffEq : h (z₁ + u) - h z₁ = w - h z₁ := hwu
    exact ⟨z₁ + u, hsub (hShiftMem u hu), by linear_combination hDiffEq⟩
  have hc := radius_le_of_valency g h r _ n (h z₁) hgh hAux hBallImage
  have hpi := Real.pi_le_four
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith
end PureShimura2.W
namespace PureShimura2.W.Closure4
open MvPolynomial Matrix
theorem relation_constant_witness (e : ℕ) : PureShimuraBounds2.Schedule.rowSchedule (fun h : BoundedSeminormKernelGenerators => h e) (((e + 1) ^ (e + 1) + 3) * (2 * e + 10)) := by
  rintro A κ _ Y a b k Δ B hB h ⟨I, hI⟩ hi
  obtain ⟨M, n, H, m1, n1, n0, h1, h2, h3, h4⟩ := hundred_le_lam h I hI hi
  generalize hE : (e + 1) ^ (e + 1) = E at h ⊢
  generalize hδ : (e + 1) * (Δ * (e + 1) ^ e) = δ at m1
  have d0 : n ≤ δ := n1.trans (hδ ▸ Nat.le_mul_of_pos_left _ (by omega))
  have d1 : δ + 1 ≤ (Δ + k + 2) ^ (E + 1) := by
    have : E < (Δ + k + 2) ^ E := Nat.lt_pow_self (by omega)
    rw [← hδ, mul_left_comm, ← pow_succ', hE, pow_succ]
    nlinarith
  have d2 : (δ + 1) * (k + 2) ≤ (Δ + k + 2) ^ (E + 3) :=
    (Nat.mul_le_mul d1 (by omega : k + 2 ≤ Δ + k + 2)).trans (by rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by omega))
  have d3 : n * k + n + 1 ≤ (δ + 1) * (k + 2) := by nlinarith [Nat.mul_le_mul_right k d0]
  obtain ⟨d, hWidthBound2, hCostLeHeight, hDerivSixZero, -⟩ := small h hB M n H (Fintype.card κ * (2 * (δ + 1))) (by positivity) (fun j => by
    rw [Real.exp_nat_mul]
    refine le_trans (by exact_mod_cast m1 j) (pow_le_pow_left₀ (a := 2 * ((δ : ℝ) + 1)) (by positivity) ?_ _)
    linarith [Real.add_one_le_exp (2 * ((δ : ℝ) + 1))])
    (le_trans (by omega) (d2.trans (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (by omega))))) n0 h1 h2 h3 h4 _ le_rfl
  have c0 : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  have hKNonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hDeltaNonneg : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
  rw [pow_mul]
  have hBaseLePow : (Δ + k + Fintype.card κ + B + 2 : ℝ) ≤ (Δ + k + Fintype.card κ + B + 2) ^ (E + 3) :=
    le_self_pow₀ (by linarith) (by omega)
  have hCastLePow : ∀ x : ℕ, x ≤ (δ + 1) * (k + 2) → (x : ℝ) ≤ (Δ + k + Fintype.card κ + B + 2) ^ (E + 3) := fun x hx =>
    le_trans (by exact_mod_cast hx.trans d2) (pow_le_pow_left₀ (a := (Δ + k + 2 : ℝ)) (by positivity) (by linarith) _)
  generalize (Δ + k + Fintype.card κ + B + 2 : ℝ) ^ (E + 3) = W at hBaseLePow hCastLePow ⊢
  obtain ⟨r1, r2⟩ := poly_bounds_le_pow W ((n * k + n + 1) ^ (e + 2) : ℕ) (n * k + n : ℕ) n k B (Fintype.card κ * (2 * (δ + 1))) e (by linarith)
    (by positivity) hB (by positivity) (by positivity) (by exact_mod_cast n0) hKNonneg
    (by rw [Nat.cast_pow]; exact pow_le_pow_left₀ (by positivity) (hCastLePow _ d3) _) (hCastLePow _ (by omega)) (hCastLePow _ (by omega))
    (by linarith) (by linarith) (by
      rw [sq]
      exact mul_le_mul (by linarith) (by exact_mod_cast hCastLePow (2 * (δ + 1)) (by nlinarith)) (by positivity) (by linarith))
  exact ⟨d, hWidthBound2, CramerKernelSpan.mono hCostLeHeight r1, boundedIntegral_mono hDerivSixZero r2⟩
theorem lattice_kernel_generators_bound {level10 : ℕ} (hContainsSL : PureShimuraBounds2.ScaleAtLeast65536 level10) {e : ℕ} (_ : e ≤ level10) : ∃ c ≤ PureShimuraBounds2.A 5 level10, PureShimuraBounds2.Schedule.rowSchedule (fun h : BoundedSeminormKernelGenerators => h e) c := ⟨_, by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hContainsSL (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hContainsSL | apply PureShimuraBounds2.Setup6.segmentProfile hContainsSL | apply PureShimuraBounds2.Setup6.scale2 hContainsSL | apply PureShimuraBounds2.Setup6.toPoint2 hContainsSL, relation_constant_witness e⟩
end PureShimura2.W.Closure4
namespace PureShimura2.W.AlgebraicTransitivity
open MvPolynomial Matrix Pointwise
open Siegel2.F (AlgNumbers)
theorem alg_transitivity_constant (e : ℕ) : PureShimuraBounds2.Schedule.rowSchedule (fun h : algebraicTransitivity => h e) (3 * e + 4) := by
  classical
  intro κ t x Q f hx hf
  obtain ⟨l, s, a0, a1, a2, a3, hSpec⟩ := exists_common_denominator22 x (fun i => (theta_eq_iff t Q _).1 (hx i)) Finset.univ
  obtain ⟨l', s', hProd, hScaledLe, hCapacityLe, hIndexCardLe, hCostLe⟩ := exists_multiplier_finset_of_algebraicOverModule ((theta_eq_iff x Q f).1 hf)
  rw [Finset.card_univ, Fintype.card_fin] at a1 a2 hSpec
  have h1 : toFamily2 l * V x * Submodule.span AlgNumbers (s : Set ℂ) ≤ (V t ^ Q) ^ e * Submodule.span AlgNumbers (s : Set ℂ) := by
    rw [← Submodule.le_div_iff_mul_le, toFamily2, V, Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, rfl, u, rfl | ⟨i, rfl⟩, rfl⟩ <;> refine span_le_of_mem.1 (Submodule.le_div_iff_mul_le.2 ?_)
    · exact mul_le_mul' (span_le_of_mem.2 (by simpa using a1)) le_rfl
    · exact hSpec i (Finset.mem_univ _)
  have h2 : ∀ z, toFamily2 z * Submodule.span AlgNumbers (s' : Set ℂ) ≤ V x ^ Q * Submodule.span AlgNumbers (s' : Set ℂ) →
      toFamily2 (l ^ Q * z) * Submodule.span AlgNumbers ((s * s' : Finset ℂ) : Set ℂ) ≤
        ((V t ^ Q) ^ e) ^ Q * Submodule.span AlgNumbers ((s * s' : Finset ℂ) : Set ℂ) := fun z hz => by
    rw [Finset.coe_mul, ← Submodule.span_mul_span, span_mul_span_le, toFamily_pow, mul_mul_mul_comm, ← mul_assoc (_ ^ Q)]
    refine (mul_le_mul' le_rfl hz).trans ?_
    rw [← mul_assoc, mul_right_comm (toFamily2 l ^ Q), ← mul_pow]
    exact mul_le_mul' (pow_mul_le h1 Q) le_rfl
  have hOneMem : (1 : ℂ) ∈ ((V t ^ Q) ^ e) ^ Q := by
    rw [← pow_mul, ← pow_mul]; simpa using Submodule.pow_mem_pow _ (one_mem5 t) (Q * (e * Q))
  obtain ⟨G, hGProp, g1, g2, hGBound⟩ := fin hOneMem (l ^ Q * l') f (s * s') (mul_ne_zero (pow_ne_zero _ a0) hProd)
    (by simpa using Finset.mul_mem_mul a3 hIndexCardLe) (h2 _ (mul_le_mul' (span_le_of_mem.2 hScaledLe) le_rfl)) (by rw [mul_assoc]; exact h2 _ hCostLe)
  have n1 : (s * s').card ≤ (Q + 2) ^ (e + 1) := Finset.card_mul_le.trans (by
    rw [pow_succ]; exact Nat.mul_le_mul (a2.trans (Nat.pow_le_pow_left (by omega) _)) (by omega))
  have neg_one_zpow_mul_self3 : e ≤ (Q + 2) ^ e := (Nat.lt_pow_self (by omega)).le
  refine (theta_eq_iff t _ f).2 ⟨G, hGProp, g1.trans (n1.trans (Nat.pow_le_pow_right (by omega) (by omega))), fun m => ?_, hGBound⟩
  have hGm := g2 m
  rw [← pow_mul, ← pow_mul, ← pow_mul] at hGm
  refine scale2 (one_mem5 t) ?_ hGm
  calc _ ≤ (Q + 2) * ((Q + 2) ^ e * ((Q + 2) * ((Q + 2) ^ (e + 1) * (Q + 2) ^ (e + 1)))) := by gcongr <;> omega
    _ = _ := by ring
theorem alg_transitivity_constant_le_A3 {level10 : ℕ} (hContainsSL : PureShimuraBounds2.ScaleAtLeast65536 level10) {e : ℕ} (_ : e ≤ level10) : ∃ c ≤ PureShimuraBounds2.A 3 level10, PureShimuraBounds2.Schedule.rowSchedule (fun h : algebraicTransitivity => h e) c := ⟨_, by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hContainsSL (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hContainsSL | apply PureShimuraBounds2.Setup6.segmentProfile hContainsSL | apply PureShimuraBounds2.Setup6.scale2 hContainsSL | apply PureShimuraBounds2.Setup6.toPoint2 hContainsSL, alg_transitivity_constant e⟩
end PureShimura2.W.AlgebraicTransitivity
namespace PureShimura2.W.Dehomogenization
open MvPolynomial MeasureTheory liftData7
open Siegel2.F (AlgNumbers)
theorem monic_height_constant_of_remez (aut : Siegel2.F.domainAutomorphismProperties) (tb : zeroTubeVolumeBound) (e : ℕ) {c : ℝ} (hc : PureShimuraBounds2.Schedule.rowSchedule (fun h : remezPolynomialBound => h e) c) : PureShimuraBounds2.Schedule.rowSchedule (fun h : SubdataAndModularForms.boundedIntegralFromGaloisBound => h e) |c| := by
  intro t k B a ht hi hO hM
  have ht' : AlgebraicIndependent AlgNumbers t := ht.algebraicClosure
  obtain ⟨n, P, hP⟩ := exists_monic_power_family aut t ht' k a hi
  have := countable4
  have := countable_mvPolynomial2 (Fin e) AlgNumbers
  obtain ⟨m1, -, hRhoInv, -, hBound2, hMul⟩ := hP 1
  have ev : ∀ (σ : ℂ →+* ℂ) x τ, ((P 1).map (map AlgNumbers.subtype)).eval₂ (eval₂Hom σ x) τ =
      (P 1).eval₂ (eval₂Hom (σ.comp AlgNumbers.subtype) x) τ := fun σ x τ => by
    rw [Polynomial.eval₂_map]
    exact congrArg (fun f => (P 1).eval₂ f τ) (RingHom.ext fun p => eval₂_map _ _ _ p)
  refine ⟨(P 1).map (map AlgNumbers.subtype), m1.map _, fun m => ?_, fun _ _ => (ev (RingHom.id ℂ) _ _).trans (by simpa using hBound2),
    fun σ x τ hτ => ?_⟩
  · rw [Polynomial.coeff_map, m1.natDegree_map]
    refine ⟨by simpa using (hRhoInv m).map AlgNumbers.subtype, fun μ => ?_⟩
    rw [coeff_map]
    by_cases hμ : μ ∈ ((P 1).coeff m).support
    swap
    · rw [notMem_support_iff.1 hμ, map_zero]; exact isIntegral_zero
    refine isIntegral_of_forall_valuation t ht' _ fun O hG => ?_
    have h1 := (IsAlgClosed.splits ((P 1).map (eval₂Hom AlgNumbers.subtype (Fin.cons 1 t)))).mem_lift_of_roots_mem_range (m1.map _)
      O.subtype fun z hz => by
        obtain ⟨ψ, p1, p2, hStep16⟩ := hMul z ((Polynomial.eval_map _ _).symm.trans (Polynomial.isRoot_of_mem_roots hz))
        exact ⟨⟨ψ a, hO _ (adapted_comap_of_fixing_aut hG ψ p1 p2)⟩, (pow_one _).symm.trans hStep16⟩
    obtain ⟨y, hy⟩ := (Polynomial.lifts_iff_coeff_lifts _).1 h1 m
    rw [Polynomial.coeff_map, ← eval_dehomogenize7] at hy
    have h2 := (hG (map AlgNumbers.subtype (dehomogenize13 ((P 1).coeff m))) (fun ν => by rw [coeff_map]; exact (_ : AlgNumbers).2) 1).1
      (by rw [one_mul, eval_map]; exact (show _ = eval₂ _ _ _ from hy) ▸ y.2) μ.tail
    rwa [one_mul, coeff_map, coeff_dehomogenize5 (hRhoInv m) hμ] at h2
  obtain ⟨S, s1, s2⟩ := hM σ
  rw [ev] at hτ
  set σ' := σ.toRingHom.comp AlgNumbers.subtype with hσ
  have hVolumeLe : 2 * volume (S ∪ {x : Fin e → ℂ | ‖x‖ ≤ 1 ∧ ¬Function.Injective (eval₂Hom σ' x)}) ≤ 1 :=
    le_trans (mul_le_mul' le_rfl ((measure_union_le _ _).trans (by rw [null tb σ', add_zero]))) (by simpa using s1)
  refine ultralimitFiltration (K := (n + 1) * n) (by positivity) fun N => ?_
  obtain ⟨n1, neg_one_zpow_mul_self3, sampleDegrees, hPeriod, -, hPeriodTwo⟩ := hP N
  have h1 := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ hPeriod hτ
  rw [← Polynomial.eval_map, Polynomial.map_expand, Polynomial.expand_eval, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range,
    Finset.sum_range_succ, n1.coeff_natDegree, map_one, one_mul, add_comm] at h1
  have hDegreeReal : ((P N).natDegree : ℝ) ≤ n := by exact_mod_cast neg_one_zpow_mul_self3
  rw [← norm_pow, mul_assoc]
  refine (estimates6.exists_root_of_pow_eq _ id _ _ (n * (Real.exp (B + |c| * k) * ‖x‖ ^ k) ^ N) _ (by positivity) (fun m hm => Finset.mem_range.1 hm)
    (fun m hm => ?_) h1).trans (by rw [Finset.card_range]; gcongr)
  have h2 := hc (map σ' (dehomogenize13 ((P N).coeff m))) _ ((Real.exp B ^ N) ^ ((P N).natDegree - m) * (P N).natDegree.choose m) hVolumeLe
    fun y hyMem y2 => by
      obtain ⟨φ, hφ⟩ := exists_extend_embedding aut (eval₂Hom AlgNumbers.subtype t) (eval₂Hom σ' y) ht' (by_contra fun h => y2 (Or.inr ⟨hyMem, h⟩))
      rw [eval_map, ← coe_eval₂Hom, eval_dehomogenize7, ← Polynomial.coeff_map]
      refine Polynomial.coeff_le_of_roots_le m n1 (IsAlgClosed.splits _) fun z hz => ?_
      obtain ⟨z, rfl⟩ := φ.surjective z
      obtain ⟨ψ, p1, p2, hStep16⟩ := hPeriodTwo z (φ.injective (by
        rw [map_zero, ← (Polynomial.isRoot_of_mem_roots hz).eq_zero, Polynomial.eval_map]
        refine (Polynomial.hom_eval₂ _ _ φ.toRingHom _).trans (congrArg (fun f => (P N).eval₂ f _) (RingHom.ext fun p => ?_))
        rw [RingHom.comp_apply, ← eval_dehomogenize7, ← eval_dehomogenize7]
        exact hφ _))
      have hCompEq : (ψ.trans φ) ∘ t = y := funext fun i => by simpa [p2] using hφ (X i)
      rw [← hStep16, map_pow, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (s2 (ψ.trans φ) (fun c hc => by simpa [p1 c hc, hσ] using hφ (C ⟨c, hc⟩))
        (hCompEq ▸ hyMem) (hCompEq ▸ fun h => y2 (Or.inl h))) N
  have h3 := norm_eval_le3 ((sampleDegrees m).map σ') (fun y hy => by
    have := h2 y hy
    rwa [eval_map, ← coe_eval₂Hom, eval_dehomogenize7, coe_eval₂Hom, ← eval_map] at this) x
  rw [eval_map] at h3
  refine h3.trans ?_
  have h4 : ((map σ' (dehomogenize13 ((P N).coeff m))).totalDegree : ℝ) ≤ (((P N).natDegree - m) * (k * N) : ℕ) :=
    Nat.cast_le.2 ((Finset.sup_mono (support_map_subset _ _)).trans (totalDegree_dehomogenize_le3 (sampleDegrees m)))
  have h5 : (((P N).natDegree.choose m : ℕ) : ℝ) ≤ n ^ ((P N).natDegree - m) := by
    rw [← Nat.choose_symm (Finset.mem_range.1 hm).le]
    exact_mod_cast (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left neg_one_zpow_mul_self3 _)
  have hExpLe := Real.exp_le_exp.2 (mul_le_mul (le_abs_self c) h4 (Nat.cast_nonneg _) (abs_nonneg c))
  rw [id]
  generalize (P N).natDegree - m = d at h5 hExpLe ⊢
  rw [mul_comm |c| (_ : ℕ), Real.exp_nat_mul] at hExpLe
  calc _ ≤ Real.exp |c| ^ (d * (k * N)) * ((Real.exp B ^ N) ^ d * n ^ d) * ‖x‖ ^ (d * (k * N)) := by gcongr
    _ = _ := by rw [Real.exp_add, mul_comm |c|, Real.exp_nat_mul]; ring
theorem monic_height_constant_le_A1 {level10 : ℕ} (hContainsSL : PureShimuraBounds2.ScaleAtLeast65536 level10) (aut : Siegel2.F.domainAutomorphismProperties) (tb : zeroTubeVolumeBound) {e : ℕ} (l : e ≤ level10) : ∃ c : ℝ, |c| ≤ PureShimuraBounds2.A 1 level10 ∧ PureShimuraBounds2.Schedule.rowSchedule (fun h : SubdataAndModularForms.boundedIntegralFromGaloisBound => h e) c :=
  let ⟨c, a, b⟩ := remez_constant_le_A1 hContainsSL l; ⟨_, (abs_abs c).trans_le a, monic_height_constant_of_remez aut tb e b⟩
end PureShimura2.W.Dehomogenization
namespace PureShimura2.W.LogDerivativeHeights
open MvPolynomial MeasureTheory
open Siegel2.F (AlgNumbers)
theorem log_deriv_height_constant (tb : zeroTubeVolumeBound) {c : ℝ} (hc : PureShimuraBounds2.Schedule.rowSchedule (fun h : logDerivValencyBound => h) c) (e : ℕ) : PureShimuraBounds2.Schedule.rowSchedule (fun h : DerivationBound => h e) (⌈|c|⌉₊ + 2 + (2 * e + 8)) := by
  classical
  intro t δ Q L f j hd hf σ
  by_cases hAtZero3 : f = 0
  · exact ⟨∅, by simp, fun φ _ _ _ => by rw [hAtZero3, div_zero, map_zero, norm_zero]; positivity⟩
  obtain ⟨F, D, f1, e0, e1, f2, hFSpec⟩ := curve_valuation_ratio_cases (indicator2 hd) hf hAtZero3
  have tr := fun φ h => translateWitt φ σ h f t
  generalize σ.toRingHom.comp AlgNumbers.subtype = σ' at tr
  have q0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hLNonneg : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  generalize hDataZ : (Q + L + 2 : ℝ) = Z
  have hZGeTwo : 2 ≤ Z := by linarith
  have hQLeZ : Q ≤ Z := by linarith
  have e2 : (map σ' D).totalDegree ≤ 12 * Q * Q := (Finset.sup_mono (support_map_subset _ _)).trans e1
  have hDegLe : (map σ' F).totalDegree ≤ 2 * Q := (Finset.sup_mono (support_map_subset _ _)).trans f1
  refine ⟨_, le_trans (mul_le_mul' le_rfl (tb e (map σ' D) j (Z ^ (2 * e + 8))⁻¹
    ((map_ne_zero_iff _ (map_injective _ σ'.injective)).2 e0))) ?_, fun φ p1 p2 hStep16 => ?_⟩
  · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hLNonneg, ENNReal.ofReal_le_one]
    exact mul_le_one2 _ _ _ _ e hZGeTwo q0 (Nat.cast_nonneg _) hQLeZ (by linarith) (by exact_mod_cast e2)
  have h1 := congrArg φ (dist2 (δ j) (fun o : Option (Fin e) => o.elim f t) (some j) none (δ j f) (fun o => by
    cases o with
    | none => simp
    | some i =>
      rw [Option.elim_some, hd j i]
      by_cases e : i = j
      · simp [e]
      · rw [if_neg (Ne.symm e), pderiv_X_of_ne (by simpa using e)]; simp) F)
  rw [f2, map_zero, map_zero, map_add, map_mul, tr φ p1, tr φ p1, ← pderiv_map, ← pderiv_map] at h1
  have h0 := (tr φ p1 F).symm
  rw [f2, map_zero] at h0
  generalize φ ∘ t = x at p2 hStep16 h0 h1
  have hG := fun (s v : ℂ) => opt σ' (x + Pi.single j s) v F
  generalize optionEquivLeft AlgNumbers (Fin e) F = q at hG hFSpec
  have hc' : ∀ m, Differentiable ℂ fun s : ℂ => (q.map (eval₂Hom σ' (x + Pi.single j s))).coeff m := fun m => by
    simp only [Polynomial.coeff_map]
    exact differentiable_eval_shift2 σ' x j (q.coeff m)
  have h3 : ∀ s ∈ Metric.ball (0 : ℂ) (Z ^ (2 * e + 8))⁻¹, eval₂Hom σ' (x + Pi.single j s) D ≠ 0 := fun s hs h =>
    hStep16 ⟨p2, s, (mem_ball_zero_iff.1 hs).le, (eval_map σ' _ D).trans h⟩
  have h4 : ∀ χ : MvPolynomial (Fin e) AlgNumbers →+* ℂ, χ D ≠ 0 → ((q.map χ).natDegree ≤ q.natDegree ∧ (q.map χ).coeff q.natDegree ≠ 0) ∧
      ∀ v, (q.map χ).eval v = 0 → v ≠ 0 ∧ (q.map χ).derivative.eval v ≠ 0 := fun χ h =>
    ⟨⟨Polynomial.natDegree_map_le, by rw [Polynomial.coeff_map]; exact (hFSpec χ h).1⟩, (hFSpec χ h).2⟩
  have h2 := analyticOnNhd_of_differentiableOn hc (map σ' F) j x (Z ^ (2 * e + 8))⁻¹ (inv_pos.2 (pow_pos (two_pos.trans_le hZGeTwo) _)) (φ f) (φ (δ j f))
    _ q.natDegree hG hc' (fun s hs => h4 _ (h3 s hs)) h0 h1.symm
  rw [map_div₀]
  exact le_pow_ceil _ _ _ _ _ _ hZGeTwo (Nat.cast_nonneg _) hQLeZ (by exact_mod_cast hDegLe) h2
theorem log_deriv_height_constant_le_A3 {level10 : ℕ} (hContainsSL : PureShimuraBounds2.ScaleAtLeast65536 level10) (tb : zeroTubeVolumeBound) {e : ℕ} (_ : e ≤ level10) : ∃ c ≤ PureShimuraBounds2.A 3 level10, PureShimuraBounds2.Schedule.rowSchedule (fun h : DerivationBound => h e) c :=
  ⟨_, by rw [show ⌈|(1280 : ℝ)|⌉₊ = 1280 by norm_num]; exact by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hContainsSL (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hContainsSL | apply PureShimuraBounds2.Setup6.segmentProfile hContainsSL | apply PureShimuraBounds2.Setup6.scale2 hContainsSL | apply PureShimuraBounds2.Setup6.toPoint2 hContainsSL, log_deriv_height_constant tb log_deriv_constant_1280 e⟩
end PureShimura2.W.LogDerivativeHeights
