/- Reading edition
Shows points with bounded exponential parametrization have norm at most exp Z, and
combines many analytic hypotheses to establish the line period statement.
-/

import P.Siegel.E.ElementaryExponentDominationLemmas
import P.MixedShimura.F.FibreActionsAndLineLifts
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2
open Matrix Complex Filter Topology Metric Siegel2 Siegel2.uniformHeightOrSubspace
open Siegel2.AnalyticUniformization (hNLeMul3 Point3 sym upperTriangularCoords heightSubmodule act5 imagPartMatrix repMatrix conjAction3 StepFiber ParameterFiberPair actFiber IsEquivariantSheetCover upperHalf)
open MvPolynomial (eval)

theorem norm_le_exp_of_bounded_point {d : Type} [Fintype d] {Z : ℝ} {w : d → ℂ} (h : IsSmallRationalPoint Z w) : ‖w‖ ≤ Real.exp Z := by
  obtain ⟨q, a, hq, -, ha⟩ := h
  refine (pi_norm_le_iff_of_nonneg (Real.exp_pos Z).le).2 fun i => ?_
  rw [(ha i).2, norm_div, Complex.norm_intCast, Complex.norm_natCast]
  exact (div_le_self (abs_nonneg _) (by exact_mod_cast hq)).trans (ha i).1
theorem coordinate_bound_mono3 {d : Type} {Z Z' : ℝ} {w : d → ℂ} (h : IsSmallRationalPoint Z w) (hDataZ : Z ≤ Z') : IsSmallRationalPoint Z' w := by
  obtain ⟨q, a, hq, h1, ha⟩ := h
  have := Real.exp_le_exp.2 hDataZ
  exact ⟨q, a, hq, h1.trans this, fun i => ⟨(ha i).1.trans this, (ha i).2⟩⟩
theorem norm_ex2 (u : ℂ) : ‖ex u‖ = Real.exp (-(2 * Real.pi * u.im)) := by
  rw [ex, Complex.norm_exp]; simp

theorem line_period_statement_holds (hAnalyticInput9 : AnalyticUniformization.ActionCocycleIdentities) (hRecursiveBound : AnalyticUniformization.recursive_bound_spec) (coveringMap_holds : AnalyticUniformization.CoverIsCoveringMap) (analyticContinuation_holds : AnalyticUniformization.AnalyticLiftingUpperHalfPlane) (uniq : LiftUniqueness) (exists_int_lift_of_reduction : AnalyticLiftStatement)
    (move : boundedWeightRealization) (two : ProductCompatibility4) (scaleChain : BlockStatementFamily) (hUniformA : GenericDirectionJoinedTransfer) (hUniformB : BallComplementPreconnectedDense) (hUniformC : LocalSectionJoinsBaseFiber) (haAux6 : AnalyticDiscDistortion) (gram_bound_holds : heightComparison3) (ch : BoundedFrobeniusPrime)
    (ind : InducedHomFamilyExists) (bp : UniformStatement) : LinePeriodStatement := by
  classical
  obtain ⟨c₁, bp⟩ := bp
  obtain ⟨C, short⟩ := exists_line_monodromy_bound hAnalyticInput9 coveringMap_holds uniq exists_int_lift_of_reduction move two scaleChain ch
  obtain ⟨c, hc⟩ := exists_pow_dominates_cubic_and_sum c₁ C 0
  refine ⟨c, fun G G' d e _ _ X h S Γ f π hX hSArg hz hS hcon hO hf => ?_⟩
  obtain ⟨n1, -⟩ := hc X hX
  obtain ⟨r, ε, a, o, D, hr, hε, hASpec, hD, ho, hfin, hnon, hcard, hsep, hSpec⟩ :=
    bp d h X hX hSArg (fun h0 => hS.ne (by rw [h0]; exact map_zero _)) hz
  have hb := hASpec a (mem_ball_self hε) I I_mem_region
  have hXY : X ≤ X ^ (c₁ + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have hPowMono : X ^ c₁ ≤ X ^ (c₁ + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
  have hPowCube : X ^ (c₁ + 1) ≤ (X ^ (c₁ + 1)) ^ 3 := le_self_pow₀ (by linarith) three_ne_zero
  have hCNonneg : 0 ≤ (C : ℝ) * (X ^ (c₁ + 1)) ^ 3 := by positivity
  generalize X ^ (c₁ + 1) = Y at hXY hPowMono hPowCube hCNonneg n1
  generalize X ^ c = W at n1 hf ⊢
  have nb : ‖upperRay r a I‖ ≤ Real.exp Y := by
    have := norm_le_exp_of_bounded_point (hSpec 0 1 one_pos zero_le_one)
    simp only [Nat.cast_zero, zero_div, zero_smul, add_zero, Nat.cast_one, Real.log_one] at this
    exact this.trans (Real.exp_le_exp.2 hPowMono)
  have no : ‖o‖ ≤ 2 * Real.exp Y := by
    have := norm_le_exp_of_bounded_point (hSpec 1 1 one_pos le_rfl)
    simp only [Nat.cast_one, div_one, one_smul, add_zero, Real.log_one] at this
    have a1 := norm_sub_le (upperRay r a I + o) (upperRay r a I)
    rw [add_sub_cancel_left] at a1
    linarith [Real.exp_le_exp.2 hPowMono]
  have hOneLeExpY : 1 ≤ Real.exp Y := Real.one_le_exp (by linarith)
  have y2 : 1 ≤ Real.exp (C * Y ^ 3) := Real.one_le_exp hCNonneg
  have hTripleExpProdLeExpW : 3 * (Real.exp (C * Y ^ 3) * Real.exp Y) ≤ Real.exp W := by
    refine le_trans ?_ (Real.exp_le_exp.2 (show 2 + (C * Y ^ 3 + Y) ≤ W by linarith))
    rw [Real.exp_add, Real.exp_add]
    gcongr
    linarith [Real.add_one_le_exp 2]
  have hExpYLeProd : Real.exp Y ≤ Real.exp (C * Y ^ 3) * Real.exp Y := le_mul_of_one_le_left (by linarith) y2
  have hRayNormAddOneLeExpW : ‖upperRay r a I‖ + 1 ≤ Real.exp W := by linarith
  obtain ⟨σ, a₀, k, hValid, hc0, hR, hk, hSpanSpec, hRepSpec, hgen, hrep⟩ := short _ _ _ e _ S Γ _ o _ Y _ f π hS hf
    (by nlinarith [mul_le_mul_of_nonneg_left no (zero_le_one.trans y2)]) hfin hnon hsep
    (by linarith) (hcard.trans hXY) (Real.exp_le_exp.2 (neg_le_neg hPowMono))
    (fun w => (hO w).imp fun _ hT => ⟨hT.1.trans hXY, hT.2⟩) (hRecursiveBound _ _ e _ S Γ hS hcon.nonempty _ hb)
    (joinedIn_fibre_of_connected hAnalyticInput9 hS coveringMap_holds hUniformA hUniformB hUniformC hcon.isPreconnected hD ho)
  have hOnePow : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  have hAtZero := (pow_two_mul_three_and_sq_le_exp k 0 W (by linarith) (by simp; linarith)).1
  have h₀ : a₀.β 0 ∈ heightSubmodule G' := hValid.2.2 (by rw [hc0]; exact mem_ball_self hValid.1)
  obtain ⟨ε', hε', hEpsSpec⟩ := exists_ball_uniform_image_equivalence hAnalyticInput9 hS haAux6 hf hb hRayNormAddOneLeExpW
  obtain ⟨y, hy, hind⟩ := ind d a (min ε (min ε' 1)) (lt_min hε (lt_min hε' one_pos))
  have hY := hASpec y (ball_subset_ball (min_le_left _ _) hy)
  have hya : dist y a < min ε' 1 := lt_of_lt_of_le hy (min_le_right _ _)
  have hyb : upperRay r y I ∈ ball (upperRay r a I) ε' := by
    refine (dist_pi_lt_iff hε').2 ?_
    rintro (_ | i)
    · exact (dist_self _).trans_lt hε'
    · exact (dist_le_pi_dist y a i).trans_lt (lt_of_lt_of_le hya (min_le_left _ _))
  have hExpBound : ∀ u ∈ upperHalf, ‖upperRay r y u‖ ≤ Real.exp W := by
    intro u hu
    refine (pi_norm_le_iff_of_nonneg (Real.exp_pos W).le).2 ?_
    rintro (_ | i)
    · have a1 : ‖(r : ℂ) * ex I‖ ≤ Real.exp Y := (norm_le_pi_norm (upperRay r a I) none).trans nb
      show ‖(r : ℂ) * ex u‖ ≤ _
      rw [norm_mul, norm_ex2, Complex.norm_real, Real.norm_of_nonneg hr.le] at a1 ⊢
      have hu' : 0 < u.im := hu
      have a2 : Real.exp (-(2 * Real.pi * u.im)) ≤ Real.exp (-(2 * Real.pi * I.im)) * Real.exp 8 := by
        rw [← Real.exp_add, I_im]
        exact Real.exp_le_exp.2 (by nlinarith [Real.pi_le_four, Real.pi_pos])
      calc _ ≤ r * (Real.exp (-(2 * Real.pi * I.im)) * Real.exp 8) := by gcongr
        _ ≤ Real.exp Y * Real.exp 8 := by rw [← mul_assoc]; gcongr
        _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    · have a1 : ‖a i‖ ≤ ‖upperRay r a I‖ := norm_le_pi_norm (upperRay r a I) (some i)
      have a2 := (dist_le_pi_dist y a i).trans_lt (lt_of_lt_of_le hya (min_le_right _ _))
      rw [dist_eq_norm] at a2
      show ‖y i‖ ≤ _
      linarith [norm_sub_norm_le (y i) (a i)]
  obtain ⟨hLocalLeft, hLocalRight⟩ := exists_equivariant_period_le hAnalyticInput9 analyticContinuation_holds uniq hS hO hY
  obtain ⟨T₀, hT₀, hTS, hT0Spec⟩ := hO (upperRay r y I)
  have h1 : ∀ i : Fin T₀.card, ∃ β, ∃ γ ∈ Γ, IsUpperRayLift S r y β ∧ β I = actFiber γ (T₀.equivFin.symm i).1 ∧
      ∀ (G'' : ℕ) (F : Point3 G' → Point3 G''), AnalyticOnNhd ℂ F (heightSubmodule G') → Set.MapsTo F (heightSubmodule G') (heightSubmodule G'') →
        Eqv (Real.exp W) (sym (F (a₀.β 0))) (sym (F (f (β I).1))) := by
    intro i
    have hq := hTS _ (T₀.equivFin.symm i).2
    obtain ⟨q', hq', hQRelation⟩ := hEpsSpec _ hyb _ hq
    obtain ⟨γ, a', hst, e0⟩ := hrep q' hq'
    obtain ⟨β, hβ, e1⟩ := hLocalLeft I I_mem_region _ (hS.exists_stabilize_of_monotone γ.1 γ.2 _ hq)
    refine ⟨β, γ.1, γ.2, hβ, e1, fun G'' F hF hF' => ?_⟩
    obtain ⟨_, -, E2⟩ := gram_bound_holds G''
    have m1 : f (actFiber γ.1 q').1 ∈ heightSubmodule G' :=
      hf.mem (upperRay r a I, actFiber γ.1 q') (hS.exists_stabilize_of_monotone γ.1 γ.2 _ hq') (show ‖upperRay r a I‖ ≤ _ by linarith)
    have hfMem : f (β I).1 ∈ heightSubmodule G' := hf.mem _ (hβ.2 I I_mem_region) (hExpBound I I_mem_region)
    obtain ⟨hOneLeIOne, hThreeLeTwoPow⟩ := ((ch _ k a₀ hValid).1 a' hst).2.2 G'' F hF hF'
    have e2 : Eqv (2 ^ k) (sym (F (a₀.β a₀.c))) (sym (F (a'.β a'.c))) := ((ch _ k _ hOneLeIOne).1 _ hThreeLeTwoPow).2.1
    have hFEquivariant : f (actFiber γ.1 q').1 = act5 (π γ) (f q'.1) := hf.stab γ (upperRay r a I, q') hq'
    rw [hc0, e0, ← hFEquivariant] at e2
    have hGammaTransform := hQRelation γ.1 γ.2 G'' F hF hF'
    rw [← e1] at hGammaTransform
    have hAtThree := (((E2 _ (hF' h₀)).2.2.2 _ (hF' m1)).2 _ hOnePow e2).2.2.1 3 _ zero_le_three hGammaTransform
    exact (((E2 _ (hF' h₀)).2.2.2 _ (hF' hfMem)).2 _ (by linarith) hAtThree).2.1 _ hAtZero
  choose β γ hγ hβ hBetaMem3 hMem55 using h1
  have h2 := fun i => (hLocalRight _ (hβ i)).2
  choose remaining_condition T hT hp0 hpX hper using h2
  refine ⟨r, y, T₀.card, β, remaining_condition, fun i => ⟨T i, hT i⟩, _, _, o, σ, a₀, k,
    ⟨hind, hr, hY, hT₀, hβ, fun β' hβ' => ?_, hLocalLeft, fun i => ⟨hp0 i, hpX i, hper i⟩⟩, hExpBound, by linarith, hValid, hc0,
    le_trans (Real.exp_le_exp.2 (by linarith)) hR, hSpanSpec, hRepSpec,
    fun m Q hQ hm => coordinate_bound_mono3 (hSpec m Q hQ hm) (by linarith), hgen, by linarith, fun _ h => h, hMem55⟩
  have hq := hβ'.2 I I_mem_region
  obtain ⟨δ, hδ, hmem⟩ := hT0Spec _ hq
  refine ⟨T₀.equivFin ⟨_, hmem⟩, _, Γ.inv_mem (Γ.mul_mem (hγ _) hδ),
    (hLocalRight _ (hβ _)).1 β' hβ' _ (Γ.inv_mem (Γ.mul_mem (hγ (T₀.equivFin ⟨_, hmem⟩)) hδ)) ?_⟩
  rw [hBetaMem3, Equiv.symm_apply_apply, ← fullBoxFactor_mul hAnalyticInput9 hS _ hδ hq, fullBoxFactor_inv_cancel2 hAnalyticInput9 hS (Γ.mul_mem (hγ _) hδ) hq]

end MixedShimura2.Special2
