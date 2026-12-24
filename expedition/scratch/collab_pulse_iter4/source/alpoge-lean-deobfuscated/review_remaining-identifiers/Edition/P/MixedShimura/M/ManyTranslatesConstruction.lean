/- Reading edition
Chooses denominators and sample counts for a disc, shows complexity bounds are monotone,
and assembles reduction inputs to produce many disc points whose translates share one
controlled Lie algebra.
-/

import P.MixedShimura.G.GeneratorInvarianceAssembly
import P.Siegel.P.PigeonholeMatrixRepetition
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2.MainReduction3
open Matrix Complex Siegel2 Filter Topology Metric
open Siegel2.AnalyticUniformization (Point3 sym heightSubmodule act5 imagPartMatrix repMatrix conjAction3)
open Siegel2.uniformHeightOrSubspace (Control SubmoduleReindexing RelChain IntegralAdjoints StructuralData IsShortProduct Eqv conjHom)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open Siegel2.uniformHeightOrSubspace.G

theorem exists_rational_grid_with_growth_bounds (c₀ p : ℕ) : ∃ m c : ℕ, ∀ Y Z R : ℝ, 2 ≤ Y → Y ≤ Z → Real.exp (-Y) ≤ R → ∃ Q J : ℕ, 0 < Q ∧ J ≤ Q ∧
    (∀ j < J, (j : ℝ) / Q ≤ R / 18) ∧ (Y + Real.log Q) ^ c₀ ≤ Z ^ c ∧ (Y + Real.log Q) ^ c₀ ≤ Real.exp Z ^ (m + 1) ∧
    (Real.exp Z ^ (m + 1)) ^ p * Real.exp Z ≤ J := by
  obtain ⟨k, hk⟩ := uniformHeightOrSubspace.exists_linear_le_two_pow (c₀ * p) (c₀ * p + p + 7)
  obtain ⟨D, hD⟩ : ∃ D, D = ((k + 1) * c₀ + 1) * p + 1 := ⟨_, rfl⟩
  have hDAddSixLePow : (D + 6 : ℝ) ≤ 2 ^ k := by
    have : D + 6 ≤ 2 ^ k := le_trans (le_of_eq (by rw [hD]; ring)) hk
    exact_mod_cast this
  obtain ⟨c, hc⟩ := exists_pow_bound_const_mul ((D + 6) ^ c₀) c₀
  refine ⟨(k + 1) * c₀, c, fun Y Z R hY hPos49 first_index_card_le_two_pow_T => ?_⟩
  have hR : 0 < R := (Real.exp_pos _).trans_le first_index_card_le_two_pow_T
  set E := Real.exp Z with hOneLeExp2
  have hExpGe2 : Z + 1 ≤ E := Real.add_one_le_exp Z
  have hOneLeE : 1 ≤ E := by linarith
  have hYE : Real.exp Y ≤ E := Real.exp_le_exp.2 hPos49
  set q := ⌈18 * E⌉₊ with hq
  set J := ⌈E ^ D⌉₊ with hIndexJ
  have hqGe2 : 18 * E ≤ q := Nat.le_ceil _
  have q0 : 0 < q := Nat.ceil_pos.2 (by positivity)
  have hJPos : 0 < J := Nat.ceil_pos.2 (by positivity)
  have hQJPos : (0 : ℝ) < (q * J : ℕ) := by exact_mod_cast mul_pos q0 hJPos
  have hQ : Real.log (q * J : ℕ) ≤ (D + 5) * Z := by
    have hqLe7 : (q : ℝ) ≤ E ^ 4 := by
      have := (Nat.ceil_lt_add_one (show 0 ≤ 18 * E by positivity)).le
      have h4 : (3 : ℝ) ^ 3 ≤ E ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      rw [pow_succ]
      nlinarith
    have hLambdaBounds : (J : ℝ) ≤ E ^ (D + 1) := by
      have := (Nat.ceil_lt_add_one (show 0 ≤ E ^ D by positivity)).le
      have h4 : 1 ≤ E ^ D := one_le_pow₀ hOneLeE
      rw [pow_succ]
      nlinarith
    rw [Real.log_le_iff_le_exp hQJPos, show (D + 5 : ℝ) = (4 + (D + 1) : ℕ) by push_cast; ring, Real.exp_nat_mul,
      pow_add, Nat.cast_mul]
    exact mul_le_mul hqLe7 hLambdaBounds (Nat.cast_nonneg _) (by positivity)
  have hEqZero3 : (Y + Real.log (q * J : ℕ)) ^ c₀ ≤ ((D + 6) * Z) ^ c₀ :=
    pow_le_pow_left₀ (add_nonneg (by linarith) (Real.log_natCast_nonneg _)) (by linarith) _
  refine ⟨q * J, J, mul_pos q0 hJPos, Nat.le_mul_of_pos_left J q0, fun j hj => ?_, hEqZero3.trans ?_, hEqZero3.trans ?_, ?_⟩
  · have h4 : 1 ≤ R * E := by
      have : Real.exp (-Y) * Real.exp Y = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      exact this.ge.trans (mul_le_mul first_index_card_le_two_pow_T hYE (Real.exp_pos _).le hR.le)
    have h5 : (j : ℝ) ≤ J := by exact_mod_cast hj.le
    rw [div_le_iff₀ hQJPos, Nat.cast_mul, ← mul_assoc]
    refine h5.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) ?_)
    nlinarith
  · rw [mul_pow]
    exact hc Z (by linarith)
  · refine le_trans ?_ (pow_le_pow_right₀ hOneLeE (Nat.le_succ _))
    rw [pow_mul]
    refine pow_le_pow_left₀ (mul_nonneg (by positivity) (by linarith)) ?_ _
    rw [pow_succ]
    exact mul_le_mul (hDAddSixLePow.trans (pow_le_pow_left₀ zero_le_two (by linarith) k)) (by linarith) (by linarith)
      (by positivity)
  · rw [← pow_mul, ← pow_succ, ← hD]
    exact Nat.le_ceil _

theorem row_span_bound_mono {m n : Type} {U : Submodule ℚ (Matrix m n ℚ)} {N N' : ℕ} (h : SpannedByBounded U N) (hN : N ≤ N') : SpannedByBounded U N' :=
  h.trans (Submodule.span_mono fun _ ⟨a, B, b, c⟩ => ⟨a, B, fun i j => (b i j).trans (by exact_mod_cast hN), c⟩)
theorem BoundedSplitPresentation.mono {N N' q v₀ s₀ 𝔥 B L} {𝔮 : Lie (g + r)} (h : BoundedSplitPresentation N q v₀ s₀ 𝔥 B L 𝔮) (hN : N ≤ N') :
    BoundedSplitPresentation N' q v₀ s₀ 𝔥 B L 𝔮 := by
  obtain ⟨a1, a2, a3, hEqZero3, hNLe25, hMem84, a7, hCond10, hPart7, hFinal31⟩ := h
  exact ⟨a1, a2.trans hN, a3, fun i j => (hEqZero3 i j).trans (by exact_mod_cast hN),
    fun i j => (hNLe25 i j).trans (by exact_mod_cast hN), hMem84, a7, row_span_bound_mono hCond10 hN, row_span_bound_mono hPart7 hN, row_span_bound_mono hFinal31 hN⟩
theorem disc_property_map_action (hSum8 : AnalyticUniformization.hLambdaBounds) (hStep53 : AnalyticUniformization.hJCube) {G : ℕ} {a : SubmoduleReindexing G} (h : a.IsAnalyticDisc) (γ : SubFamily G) : (a.map (act5 γ)).IsAnalyticDisc :=
  ⟨h.1, ((hStep53 G).2.2 γ).1.comp h.2.1 h.2.2, fun _ ht => ((hSum8 G).2.2.2 γ _ (h.2.2 ht)).2.1⟩

theorem exists_bounded_data_of_reduced (rho_inv_mul_rho : JacobiGroupLiftStatement) (auxInput6 : ConjugationTransportStatement) (hAdmissible42 : UnipotentDecompositionStatement) (ms : weightSpan) (g r : ℕ) (c : ℝ) (hc : 0 < c) : ∃ e : ℕ,
    ∀ (𝔩 : Lie (g + r)) T N, IsReducedMixedPoint c T → MixedShimura2.TorsionMatrixCompatibility 𝔩 T → MixedShimura2.IsAdmissibleExtension 𝔩 T → SizeAtMost2 𝔩 N →
      ∃ q v₀ s₀ 𝔥 U L, BoundedSplitPresentation ((N + 2) ^ e) q v₀ s₀ 𝔥 U L 𝔩 := by
  obtain ⟨e, he⟩ := ms g r c hc
  refine ⟨e, fun 𝔩 T N h1 h2 h3 h4 => ?_⟩
  obtain ⟨q, v₀, s₀, liePrime, a1, a2, a3, hEqZero3, hNLe25, hMem84, a7, hCond10, hPart7, hFinal31, hFinalCondition⟩ := he 𝔩 T N h1 h2 h4
  have hα : IsLowFixingSymplectic (jacobiBlockMatrix 1 (rationalMatrixQuotient q v₀) (rationalMatrixQuotient q s₀)) := (((rho_inv_mul_rho g r).1 ℚ).1 _).2 ⟨1, one_mem _, _, _, (a3.map _).smul _, rfl⟩
  have hu : IsUnit (jacobiBlockMatrix 1 (rationalMatrixQuotient q v₀) (rationalMatrixQuotient q s₀)).det := SymplecticGroup.symplectic_det hα.1
  have hLiePrimeRelation : Siegel2.HasBoundedDuplicationModel (jacobiBlockMatrix 1 (rationalMatrixQuotient q v₀) (rationalMatrixQuotient q s₀)) liePrime 𝔩 := hMem84
  have b1 := (((auxInput6 g r _ (auxInput6 g r _ hα).1).2.2.2 𝔩 liePrime fun A => by
    rw [hLiePrimeRelation, nonsing_inv_nonsing_inv _ hu, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ hu,
      Matrix.one_mul, Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one]).2.2 T h1.1).2.1 h3
  obtain ⟨b2, -, first_index_card_le_two_pow_T, -⟩ := (hAdmissible42 g r T h1.1).2.2.1 liePrime b1.2.1 a7
  exact ⟨q, v₀, s₀, _, _, _, a1, a2, a3, fun i j => by exact_mod_cast hEqZero3 i j, fun i j => by exact_mod_cast hNLe25 i j, b2,
    first_index_card_le_two_pow_T (hCond10 h3) ▸ hLiePrimeRelation, hPart7, hFinal31, hFinalCondition⟩

theorem many_translates_proof (red : AdaptedPolynomialBasis) (hSum8 : AnalyticUniformization.hLambdaBounds) (hStep53 : AnalyticUniformization.hJCube) (haAux6 : uniformHeightOrSubspace.AnalyticDiscDistortion) (gram_bound_holds : uniformHeightOrSubspace.heightComparison3) (rho_inv_mul_rho : JacobiGroupLiftStatement) (base_ad_cube_mul_vec : MixedCoordinateStatement) (hPullCompat : MumfordTateAlgebraStatement)
    (auxInput6 : ConjugationTransportStatement) (hAdmissible42 : UnipotentDecompositionStatement) (ms : weightSpan) (statement_of_frame_bot : SelfNormalizingFrameStatement) (pow_bound_le_counting_bound : ShiftedMatrixEquivarianceAndBounds) (hLinearGrowth2 : ActionAndInversePowerBounds) (hAux69 : ComplexityPropagationStatement) (left_independent_input_proof : SubspaceCountingAndSeparationBounds) : BoundedGeneratorsStatement := by
  classical
  intro g r c₀
  obtain ⟨c, hc, hReduction⟩ := red g
  obtain ⟨_, -, hE⟩ := gram_bound_holds (g + r)
  obtain ⟨boundB, hB⟩ := pow_bound_le_counting_bound g r
  obtain ⟨inverseStageScale, hR⟩ := hLinearGrowth2 g r c hc
  obtain ⟨boundM, hM⟩ := exists_bounded_data_of_reduced rho_inv_mul_rho auxInput6 hAdmissible42 ms g r c hc
  obtain ⟨e, s1, s2⟩ := hAux69 g r
  obtain ⟨boundC, hC⟩ := left_independent_input_proof (SymplecticIndex (g + r)) (SymplecticIndex (g + r))
  obtain ⟨a1, hFirstExponentDef⟩ : ∃ a, a = 2 * (boundB + 1) * inverseStageScale + 2 * boundM := ⟨_, rfl⟩
  obtain ⟨a3, hThirdExponentDef⟩ : ∃ a, a = ((a1 + 1 + 2) * (e + 1) + 2) * (e + 1) := ⟨_, rfl⟩
  obtain ⟨m, c1, hp⟩ := exists_rational_grid_with_growth_bounds c₀ ((a3 + 2) * boundC)
  obtain ⟨c2, h2⟩ := exists_pow_bound_const_mul (((m + 1) * a3 : ℕ) : ℝ) 1
  refine ⟨c1 + c2, fun Γ _ ρ π 𝒯 A a lam Y Z δ D hδ hb hPos49 => ?_⟩
  obtain ⟨b1, b2, first_index_card_le_two_pow_T⟩ := D.base
  have hY := D.two
  have hOneLeZ : 1 ≤ Z := by linarith
  obtain ⟨Q, J, q0, hqGe2, ht, hqLe7, hParamBound, hParamCondition⟩ := hp Y Z a.R hY hPos49 first_index_card_le_two_pow_T
  have hExpGe2 := Real.add_one_le_exp Z
  have x1 : Real.exp Z ≤ Real.exp Z ^ (m + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have hExpPowLeExp : (Real.exp Z ^ (m + 1)) ^ a3 ≤ Real.exp (Z ^ (c1 + c2)) := by
    rw [← pow_mul, ← Real.exp_nat_mul, Real.exp_le_exp]
    have := h2 Z (by linarith)
    rw [pow_one] at this
    exact this.trans (pow_le_pow_right₀ hOneLeZ (by omega))
  generalize Real.exp Z ^ (m + 1) = X at hParamBound hParamCondition x1 hExpPowLeExp
  have hX : 2 ≤ X := by linarith
  have hYX : Real.exp Y ≤ X := (Real.exp_le_exp.2 hPos49).trans x1
  have st : ∀ (N k l : ℕ), (N : ℝ) ≤ X ^ k → (((N + 2) ^ l : ℕ) : ℝ) ≤ X ^ ((k + 2) * l) := fun N k l h => by
    have h1 : 1 ≤ X ^ k := one_le_pow₀ (by linarith)
    have h2 := pow_add_self_le_pow_succ hX k
    have h3 := pow_add_self_le_pow_succ hX (k + 1)
    push_cast
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith) l
  have hSuccPowBounds : ∀ N : ℕ, N ≤ (N + 2) ^ (e + 1) ∧ (N + 2) ^ e ≤ (N + 2) ^ (e + 1) := fun N =>
    ⟨(Nat.le_add_right N 2).trans (Nat.le_self_pow (Nat.succ_ne_zero _) _), Nat.pow_le_pow_right (by omega) (by omega)⟩
  obtain ⟨natBound, n1, hNatBoundLePow⟩ : ∃ N : ℕ, X ^ a1 ≤ N ∧ (N : ℝ) ≤ X ^ (a1 + 1) :=
    ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le.trans
      (le_trans (by linarith [one_le_pow₀ (n := a1) (show (1 : ℝ) ≤ X by linarith)]) (pow_add_self_le_pow_succ hX a1))⟩
  have hIteratedPowBound := st _ _ (e + 1) (st natBound _ (e + 1) hNatBoundLePow)
  rw [← hThirdExponentDef] at hIteratedPowBound
  have hNatBoundLeSuccPow := (hSuccPowBounds natBound).1
  have hSuccPowLeIteratedPow := (hSuccPowBounds ((natBound + 2) ^ (e + 1))).1
  have hnm : ∀ j : ℕ, ‖(j : ℂ) / Q - a.c‖ = (j : ℝ) / Q := fun j => by
    rw [b2, sub_zero, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  have key : ∀ j < J, imaginaryCornerShift lam (a.β (j / Q)) ∈ 𝒯 ∧
      SpannedByBounded (beta2 ⊥ (act2 δ.1 (imaginaryCornerShift lam (a.β (j / Q))))).toSubmodule (((natBound + 2) ^ (e + 1) + 2) ^ (e + 1)) ∧
      ∃ (N : ℕ) (γ : SubFamily (g + r)), (N : ℝ) ≤ Z ^ (c1 + c2) ∧ SizeAtMost2 (beta2 ⊥ (imaginaryCornerShift lam (a.β (j / Q)))) N ∧ FixesLowVectors γ ∧ Control natBound γ.1 ∧
        Control natBound γ⁻¹.1 ∧ ∃ q v₀ s₀ 𝔥 U L, BoundedSplitPresentation natBound q v₀ s₀ 𝔥 U L (beta2 ⊥ (act2 γ.1 (act2 δ.1 (imaginaryCornerShift lam (a.β (j / Q)))))) := by
    intro j hj
    have t1 := ht j hj
    have t0 : 0 ≤ (j : ℝ) / Q := by positivity
    have hFirstCondition := b1.1
    obtain ⟨m1, N, hSchemeWitness, hSchemeBound⟩ := D.exists_scheme_bound_of_orthogonality j Q q0 (hj.le.trans hqGe2) (by linarith)
    have hball : (j : ℂ) / Q ∈ ball a.c a.R := by rw [mem_ball, dist_eq_norm, hnm]; linarith
    have ok := disc_property_map_action hSum8 hStep53 b1 δ
    have e1 : Eqv ((a.R + ‖(j : ℂ) / Q - a.c‖) / (a.R - ‖(j : ℂ) / Q - a.c‖)) (sym (act5 δ (a.β a.c)))
      (sym (act5 δ (a.β (j / Q)))) := haAux6 _ _ ok _ hball
    have hSymCenterMem : sym (act5 δ (a.β a.c)) ∈ siegelProof _ := ok.2.2 (mem_ball_self hFirstCondition)
    have hSampleMem : act5 δ (a.β (j / Q)) ∈ heightSubmodule _ := ok.2.2 hball
    rw [hnm] at e1
    have e2 := ((hE _ hSymCenterMem).2.2.2 _ hSampleMem).2
    have hIteratedEstimate := (e2 2 one_le_two ((e2 _ (by rw [le_div_iff₀ (by linarith)]; linarith) e1).2.1 2 (by
      rw [div_le_iff₀ (by linarith)]; linarith))).2.2.2.2.1 _ (b2 ▸ hb)
    have hX2 : 2 * X ≤ X ^ 2 := by nlinarith
    obtain ⟨u1, -, hLeMul3⟩ := hB lam _ hSampleMem
    have hSquareEstimate := (hLeMul3 (X ^ 2) (by linarith) (by linarith [D.sz]) (bound_mono8 hIteratedEstimate (by linarith))).2
    rw [(hB lam _ (b1.2.2 hball)).2.1 δ hδ] at u1 hSquareEstimate
    obtain ⟨γ, hγ, hr⟩ := (base_ad_cube_mul_vec g r).2.2.2.2.2.2 c hReduction _ u1
    have up : (X ^ 2) ^ boundB ≤ (X ^ 2) ^ (boundB + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
    obtain ⟨g1, g2⟩ := hR _ u1 γ ((X ^ 2) ^ (boundB + 1))
      (le_trans (by linarith) (le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)))
      ⟨bound_mono8 hSquareEstimate.1 up, bound_mono8 hSquareEstimate.2.1 up, bound_mono8 hSquareEstimate.2.2 up⟩ hγ hr
    have hScaledPowLeNatBound : ((X ^ 2) ^ (boundB + 1)) ^ inverseStageScale ≤ natBound := by
      rw [← pow_mul, ← pow_mul, ← mul_assoc]
      exact (pow_le_pow_right₀ (by linarith) (by omega)).trans n1
    have hDeltaCondition := (statement_of_frame_bot g r _ (D.mem m1)).2.2.2 δ hδ
    have hGammaCondition := (statement_of_frame_bot g r _ u1).2.2.2 γ hγ
    have hGammaEstimate := ((auxInput6 g r _ ((rho_inv_mul_rho g r).2.2.1 γ hγ).1).2.2.2 _ _ hGammaCondition).1 γ rfl N
      (((auxInput6 g r _ ((rho_inv_mul_rho g r).2.2.1 δ hδ).1).2.2.2 _ _ hDeltaCondition).1 δ rfl N hSchemeWitness)
    have ad := (statement_of_frame_bot g r _ hr.1).1
    obtain ⟨q, v₀, s₀, 𝔥, U, L, hG⟩ := hM _ _ N hr (((hPullCompat g r).2.2 _ hr.1).2.2.1 _ ad).1 ad hGammaEstimate
    have hG' := hG.mono (show (N + 2) ^ boundM ≤ natBound by
      have : ((N : ℝ) + 2) ^ boundM ≤ natBound := by
        refine le_trans ?_ ((pow_le_pow_right₀ (by linarith) (show 2 * boundM ≤ a1 by omega)).trans n1)
        rw [pow_mul]
        exact pow_le_pow_left₀ (by positivity) (by linarith) _
      exact_mod_cast this)
    have hCastLeSuccPow : (natBound : ℝ) ≤ ((natBound + 2) ^ (e + 1) : ℕ) := Nat.cast_le.2 hNatBoundLeSuccPow
    exact ⟨m1, row_span_bound_mono (s2 _ γ _ _ (bound_mono8 g1 (hScaledPowLeNatBound.trans hCastLeSuccPow)) (bound_mono8 g2 (hScaledPowLeNatBound.trans hCastLeSuccPow)) hGammaCondition
      (row_span_bound_mono (s1 _ _ _ _ _ _ _ _ hG') (hSuccPowBounds natBound).2)) (hSuccPowBounds _).2, N, γ,
      (hSchemeBound.trans hqLe7).trans (pow_le_pow_right₀ hOneLeZ (by omega)), hSchemeWitness, hγ, bound_mono8 g1 hScaledPowLeNatBound, bound_mono8 g2 hScaledPowLeNatBound, _, _, _, _, _, _, hG'⟩
  obtain ⟨𝒰, u1, hLeMul3⟩ := (hC (((natBound + 2) ^ (e + 1) + 2) ^ (e + 1))).1
  obtain ⟨W, -, hW⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to (s := Finset.range J)
    (f := fun j : ℕ => (beta2 ⊥ (act2 δ.1 (imaginaryCornerShift lam (a.β (j / Q))))).toSubmodule) (t := 𝒰) (b := Real.exp Z)
    (fun j hj => hLeMul3 _ (key j (Finset.mem_range.1 hj)).2.1) ⟨⊥, hLeMul3 _ bot_le⟩ (by
      rw [Finset.card_range, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right ((Nat.cast_le.2 u1).trans (st _ _ boundC hIteratedPowBound)) (Real.exp_pos _).le).trans hParamCondition)
  obtain ⟨sampleIndex, hj0⟩ := Finset.card_pos.1 (Nat.cast_pos.1 ((Real.exp_pos Z).trans_le hW))
  refine ⟨beta2 ⊥ (act2 δ.1 (imaginaryCornerShift lam (a.β (sampleIndex / Q)))), Finset.map ⟨fun j : ℕ => (j : ℂ) / Q, fun i j h => by
    exact_mod_cast (div_left_inj' (Nat.cast_ne_zero.2 q0.ne')).1 h⟩ _, by rw [Finset.card_map]; exact hW, fun t h => ?_⟩
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 h
  obtain ⟨f1, f2⟩ := Finset.mem_filter.1 hj
  obtain ⟨hIndexMemRange, hFilterPred⟩ := Finset.mem_filter.1 hj0
  obtain ⟨keyWitness, -, N, γ, hKeyCondition, hLower, hFirstTerm, hMulLe, hLeMulLeft, q, v₀, s₀, 𝔥, U, L, hKeyConclusion⟩ := key j (Finset.mem_range.1 f1)
  have hCastLeIteratedPow : (natBound : ℝ) ≤ (((natBound + 2) ^ (e + 1) + 2) ^ (e + 1) : ℕ) := Nat.cast_le.2 (hNatBoundLeSuccPow.trans hSuccPowLeIteratedPow)
  exact ⟨by rw [mem_closedBall, dist_eq_norm]; exact (hnm j).trans_le (ht j (Finset.mem_range.1 f1)), keyWitness,
    LieSubalgebra.toSubmodule_injective (f2.trans hFilterPred.symm), N, _, γ, hKeyCondition, hIteratedPowBound.trans hExpPowLeExp, hLower,
    (key sampleIndex (Finset.mem_range.1 hIndexMemRange)).2.1, hFirstTerm, bound_mono8 hMulLe hCastLeIteratedPow, bound_mono8 hLeMulLeft hCastLeIteratedPow, _, _, _, _, _, _, hKeyConclusion.mono (hNatBoundLeSuccPow.trans hSuccPowLeIteratedPow)⟩

end MixedShimura2.Special2.MainReduction3
