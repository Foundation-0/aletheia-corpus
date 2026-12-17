/- Reading edition
Relates theta constants across levels M and M·N, transports them along congruence group
elements with automorphy factors, finds compact representatives for points with bounded
size, and derives a dimension bound for weighted forms.
-/

import P.PureShimura.W.WeightedConeRingAndIntegralClosure
import P.PureShimura.A.ApproximableFamiliesAndCongruenceLifts
import P.PureShimura.D.DiagonalTorsionCommutingSpan
import P.PureShimura.A.AutomorphicFormsAndChartDerivations
import P.Siegel.C.CayleyChartsOnSiegelSpace

set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.U
open Matrix Filter Topology W.Closure4 ModelValuationsAndHeights.A
open MvPolynomial (eval X aeval)
open Siegel2 (CoordinateFamily MatrixFamily siegelProof periodGraphInclusion conjugateTauMatrix gram_bounds thetaConstantAtLevel NonzeroScalarProportional LayeredIndex)
open W (realSquareMatrix IsTrivialOn isIrreducibleDatum Int domainComplexDimension AdmissibleExtension)
open EntrywiseAnalyticAt (blockMinGram domainActionMatrix)
open ModelValuationsAndHeights (point2 SampleDomain)
open ModelValuationsAndHeights.K (complementDigitSum)
open H (blockMinGram_pos)
open ModularFunctionBounds.GradedRelations (mem_coefficientSpace_iff2 isAut_unipotent_real)
variable {D : Datum2} {g B M N p b k Y d : ℕ} {q : ℚ} {r : Fin D.n → MatrixFamily g ℚ} {τ : Vec2 D.n ℝ → CoordinateFamily g} {x y : Vec2 D.n ℝ} {𝒥 f : Vec2 D.n ℝ → ℂ}
  {Γ : Subgroup (IntGL D.n)} {γ : IntGL D.n} {β : Fin (domainComplexDimension D) → Vec2 D.n ℂ} {cd : Vec2 D.n ℝ → Fin (domainComplexDimension D) → ℂ}

def up (n : 0 < N) (c : LayeredIndex g M) : LayeredIndex g (M * N) := fun i => ⟨c i * N, Nat.mul_lt_mul_of_pos_right (c i).2 n⟩
theorem theta_up_level_eq (n : 0 < N) (σ : CoordinateFamily g) (c : LayeredIndex g M) : thetaConstantAtLevel (M * N) σ (up n c) = thetaConstantAtLevel M σ c := congrArg (Siegel2.exceptionRateNNReal σ) (funext fun i => by
  simp only [up, Nat.cast_mul]
  exact mul_div_mul_right _ _ (Nat.cast_ne_zero.2 n.ne'))
theorem lagrangeInterpolant {A κ κ' : Type} {S : Set A} {z : A → κ → ℂ} {j f : A → ℂ} (ε : κ' → κ) (n : ∀ y ∈ S, j y ≠ 0)
    (h : Int S Set.univ k f fun y i => j y * z y (ε i) ^ b) : Int S Set.univ (b * k) (fun y => f y / j y ^ k) z := by
  obtain ⟨P, p1, p2, hPSpec⟩ := h
  refine ⟨P.map (aeval fun i => X (ε i) ^ b : _ →ₐ[ℂ] MvPolynomial κ ℂ).toRingHom, p1.map _, fun m => ⟨?_, fun _ => trivial⟩, fun y a => ?_⟩
  · rw [p1.natDegree_map, Polynomial.coeff_map, mul_left_comm]
    exact (p2 m).1.aeval _ fun i => MvPolynomial.isHomogeneous_X_pow _ _
  refine mul_left_cancel₀ (pow_ne_zero (P.natDegree * k) (n y a)) (.trans ?_ ((hPSpec y a).trans (mul_zero _).symm))
  rw [Polynomial.eval₂_map, Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m l => ?_
  obtain ⟨i, e⟩ := Nat.exists_eq_add_of_le' (Nat.lt_succ_iff.1 (Finset.mem_range.1 l))
  have := n y a
  rw [show eval (fun i => j y * z y (ε i) ^ b) _ = _ * eval _ _ from W.estimates6.eval_scale_homogeneous (RingHom.id ℂ) (p2 m).1 _ _, RingHom.comp_apply,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, eval_aeval13, e, Nat.add_sub_cancel, div_pow, mul_div_assoc', mul_div_assoc',
    div_eq_iff (pow_ne_zero _ (pow_ne_zero _ this))]
  simp only [map_pow, MvPolynomial.eval_X]
  ring
theorem thetaChar_pow (exceptionRateNNReal : thetaChar D 1 τ p b 𝒥) (j : ℕ) : thetaChar D 1 τ (p * j) (b * j) (𝒥 ^ j) :=
  ⟨⟨(ModelValuationsAndHeights.K.holomorphicAtIdentitySubalgebra D).pow_mem exceptionRateNNReal.holomorphic.1 j, exceptionRateNNReal.holomorphic.2⟩, exceptionRateNNReal.norm2.elim fun C a => ⟨C ^ j, pow_pos a.1 j, fun y m => by
    rw [Pi.pow_apply, norm_pow, pow_right_comm, pow_mul, pow_mul, ← mul_pow, ← mul_pow, a.2 y m]⟩, fun γ a δ c e h y m => by
    rw [Pi.pow_apply, Pi.pow_apply, pow_mul, pow_mul, ← mul_pow, ← mul_pow, exceptionRateNNReal.eqv γ a δ c e h y m]⟩
variable (D τ p b 𝒥) in
def SingleStepContraction (M : ℕ) (γ : IntGL D.n) : Prop := ∀ y ∈ D.X, ∃ s : ℂ, s ≠ 0 ∧ thetaConstantAtLevel M (τ (act2 γ y)) = s • thetaConstantAtLevel M (τ y) ∧
  𝒥 (act2 γ y) * s ^ (2 * b) = D.idx5 (domainActionMatrix D γ) y ^ p * 𝒥 y

variable (h : ApproximableFamily D 1 r τ B q)
include h
theorem holomorphic_local_chart (c : complementDigitSum D β cd) (ho : ∀ i j, D.IsHolomorphicAtIdentity (τ · i j)) (m : y ∈ D.X) : Siegel2.GaussianRayAgreement ((fun v => τ (point2 D β (cd y + v))) ''
    ((cd y + ·) ⁻¹' SampleDomain D β)) (τ y) (domainComplexDimension D) ((cd y + ·) ⁻¹' SampleDomain D β) fun v => τ (point2 D β (cd y + v)) := by
  have m0 := mem_trivialOn_one (EntrywiseAnalyticAt.P.base_point_mem_domain (D := D))
  obtain ⟨L, hL⟩ : ∃ L : (Fin (domainComplexDimension D) → ℂ) →ₗ[ℂ] CoordinateFamily g, ∀ x ∈ D.X, (τ x - conjugateTauMatrix (τ D.y₀)) * (1 + L (cd x)) = τ D.y₀ - conjugateTauMatrix (τ D.y₀) :=
    ⟨Fintype.linearCombination ℂ fun i => (R.coordinateLinearMap r (β i) * periodGraphInclusion (τ D.y₀)).toRows₂, fun x a => by
      obtain ⟨V, v1, v2⟩ := R.sigma_equivariant h (mem_trivialOn_one a) m0
      replace v1 := congrArg toRows₂ v1
      rw [show (periodGraphInclusion (τ x) * V).toRows₂ = V by rw [periodGraphInclusion, fromRows_mul, toRows₂_fromRows, Matrix.one_mul], ← c.co x a] at v1
      rw [← v2, ← v1]
      congr 1
      ext i j
      simp only [Fintype.linearCombination_apply, map_sum, map_smul, Matrix.add_mul, Matrix.one_mul, Matrix.sum_mul, Matrix.smul_mul,
        toRows₂_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply]
      rfl⟩
  have op := c.op.preimage (continuous_const_add (cd y))
  have z0 : 0 ∈ (cd y + ·) ⁻¹' SampleDomain D β := by simpa using (c.inv y m).1
  have e0 : point2 D β (cd y + 0) = y := by rw [add_zero, (c.inv y m).2]
  have ln : ∀ v, ∀ᶠ t : ℂ in 𝓝 0, cd y + t • v ∈ SampleDomain D β := fun v =>
    (show Continuous fun t : ℂ => cd y + t • v by fun_prop).continuousAt.eventually_mem (c.op.mem_nhds (by simpa using (c.inv y m).1))
  have u := fun x a => (R.det_sub_conj_pair_ne_zero h (mem_trivialOn_one (y := x) a) m0).isUnit
  obtain ⟨L', l1⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun v e => by
    obtain ⟨t, a, t0⟩ := (((ln v).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := {0}ᶜ))).exists
    have k := hL _ (c.mem _ a).1
    rw [(c.mem _ a).2, map_add, map_smul, e, smul_zero, add_zero, ← hL y m] at k
    have := congrArg cd (R.inj h (mem_trivialOn_one (c.mem _ a).1) (mem_trivialOn_one m) (sub_left_injective (((isUnit_iff_isUnit_det _).2 (right_ne_zero_of_mul
      (by rw [← det_mul, hL y m]; exact (u _ m0.1).ne_zero)).isUnit).mul_right_cancel k)))
    rw [(c.mem _ a).2, add_eq_left] at this
    exact (smul_eq_zero.1 this).resolve_left t0)
  have hd : DifferentiableOn ℂ (fun v i j => τ (point2 D β (cd y + v)) i j) ((cd y + ·) ⁻¹' SampleDomain D β) := differentiableOn_pi.2 fun i =>
    differentiableOn_pi.2 fun j => (c.holomorphic.1 (ho i j)).comp (differentiableOn_id.const_add _) fun _ a => a
  refine ⟨op, c.intCast_mulVec_eq.translate_preimage_right _, z0, congrArg τ e0, hd, rfl, ⟨fun σ => L' (Siegel2.co (τ D.y₀) σ * (τ D.y₀ - conjugateTauMatrix (τ D.y₀))) - cd y,
    ((L'.continuous_of_finiteDimensional.comp (continuous_id.matrix_mul continuous_const)).comp_continuousOn
      (Siegel2.cayley_chart_properties g _ (periodPoint_mem_siegel h m0.1)).2.2.2.2.2.1).sub continuousOn_const, fun v a => ?_⟩, (injective_iff_map_eq_zero _).2 fun v e => ?_⟩
  · have k := hL _ (c.mem _ a).1
    beta_reduce
    rw [Siegel2.co, sub_mul, nonsing_inv_mul _ (u _ m0.1), ← k, nonsing_inv_mul_cancel_left _ _ (u _ (c.mem _ a).1), add_sub_cancel_left,
      (c.mem _ a).2, show L' (L _) = _ from LinearMap.congr_fun l1 _, LinearMap.id_apply, add_sub_cancel_left]
  have d1 := (hd.differentiableAt (op.mem_nhds z0)).hasFDerivAt.comp_hasDerivAt_of_eq 0 ((hasDerivAt_id (0 : ℂ)).smul_const v) (by simp)
  rw [one_smul, e] at d1
  have : (τ y - conjugateTauMatrix (τ D.y₀)) * L v = 0 := Matrix.ext fun i j => by
    have d2 := HasDerivAt.fun_sum (u := Finset.univ) fun l _ => ((hasDerivAt_pi.1 (hasDerivAt_pi.1 d1 i) l).sub_const
      (conjugateTauMatrix (τ D.y₀) i l)).fun_mul (((hasDerivAt_id (0 : ℂ)).mul_const (L v l j)).const_add ((1 + L (cd y)) l j))
    have := d2.unique ((hasDerivAt_const (0 : ℂ) ((τ D.y₀ - conjugateTauMatrix (τ D.y₀)) i j)).congr_of_eventuallyEq ((ln v).mono fun t a => by
      rw [← hL _ (c.mem _ a).1, (c.mem _ a).2, map_add, map_smul, ← add_assoc]
      rfl))
    simpa [mul_apply, (c.inv y m).2] using this
  exact (LinearMap.congr_fun l1 v).symm.trans ((congrArg L' (((isUnit_iff_isUnit_det _).2 (u y m)).mul_right_eq_zero.1 this)).trans
    (map_zero _))

variable (exceptionRateNNReal : thetaChar D 1 τ p b 𝒥)
include exceptionRateNNReal
theorem hJT (m : y ∈ D.X) : 𝒥 y ≠ 0 := exceptionRateNNReal.norm2.elim fun _ a => R.automorphyFactor_ne_zero h a.1 a.2 (mem_trivialOn_one m)
theorem SingleStepContraction.contraction_scaling (v : SingleStepContraction D p b τ 𝒥 M γ) (L : Γ ≤ D.level2 3) (a : γ ∈ Γ) (hf : coefficientSpace D Γ 1 (p * k) f) (m : y ∈ D.X) : ∃ s : ℂ, s ≠ 0 ∧
    thetaConstantAtLevel M (τ (act2 γ y)) = s • thetaConstantAtLevel M (τ y) ∧ f (act2 γ y) / 𝒥 (act2 γ y) ^ k = s ^ (2 * b * k) * (f y / 𝒥 y ^ k) :=
  (v y m).imp fun s c => ⟨c.1, c.2.1, by
    rw [mul_div_assoc', div_eq_div_iff (pow_ne_zero _ (hJT h exceptionRateNNReal (EntrywiseAnalyticAt.P.arithmeticAction_mem_of_terms (isAut_unipotent_real (L a)) m))) (pow_ne_zero _ (hJT h exceptionRateNNReal m)),
      (mem_coefficientSpace_iff2.1 hf).2 γ a y m, mul_right_comm, pow_mul, ← mul_pow, ← c.2.2]
    ring⟩

theorem exists_compact_reps_of_nu_le (bp : finiteCover) (pr : QuotientGrowthBound) (s : isIrreducibleDatum D) (c : complementDigitSum D β cd) (p0 : 0 < p) (L : GradingRep D Γ Y)
    (hTransferInput3 : ∀ k f, D.IsAutomorphicForm 3 (p * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖totalVariationDistance D τ M b 𝒥 y‖ ^ k) (ρ : ℝ) :
    ∃ K ⊆ D.X, IsCompact K ∧ ∀ y ∈ D.X, nu2 M (τ y) ≤ ρ → ∃ y' ∈ K, ∃ γ ∈ Γ, y = act2 γ y' := by
  obtain ⟨_, bp⟩ := bp D.n
  obtain ⟨w, n, baseIndicator, -, ζ, hScaledLe, hTagCapacity⟩ := bp D _ le_rfl s (Int.natCast_natAbs _).ge 3 three_pos dvd_rfl
  obtain ⟨ξ, hComponentsAdm, hNormLe⟩ : ∃ ξ : Vec2 D.n ℝ → Fin (n + 1) → ℂ, (∀ i, D.IsAutomorphicForm 3 w (ξ · i)) ∧ ∀ y, ‖ζ y‖ ≤ ‖ξ y‖ := ⟨fun y => Fin.cons 0 (ζ y),
    Fin.forall_fin_succ.2 ⟨ModelValuationsAndHeights.K.homogeneous_sum2 (ι := Unit) (F := 0) ∅ (by simp), hScaledLe⟩, fun y => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
      fun i => norm_le_pi_norm (Fin.cons 0 (ζ y) : Fin (n + 1) → ℂ) i.succ⟩
  choose C hC using fun i => hTransferInput3 w _ (ModelValuationsAndHeights.K.homogeneous_pow3 (hComponentsAdm i) p)
  obtain ⟨C₀, c0, e⟩ := exceptionRateNNReal.norm2
  obtain ⟨K, hAdjointPairs, hKAddTwo, hLower⟩ := (pr D 3 w _ ξ β 0 three_pos dvd_rfl hComponentsAdm c.bs).2.2 (‖C‖ ^ 2 * (C₀ * |ρ| ^ b) ^ w + 1) baseIndicator fun k f a =>
    (hTagCapacity k f a).elim fun A hA => ⟨|A|, fun y m => (hA y m).trans (mul_le_mul (le_abs_self A) (pow_le_pow_left₀ (norm_nonneg _) (hNormLe y) k)
      (by positivity) (abs_nonneg A))⟩
  obtain ⟨S, -, hS⟩ := exists_coset_representatives4 L
  refine ⟨⋃ δ ∈ (S : Set (IntGL D.n)) ∩ (D.level2 3 : Set (IntGL D.n)), act2 δ '' K, Set.iUnion₂_subset fun δ a => Set.image_subset_iff.2 fun x m =>
    EntrywiseAnalyticAt.P.arithmeticAction_mem_of_terms (isAut_unipotent_real a.2) (hAdjointPairs m), (S.finite_toSet.inter_of_left _).isCompact_biUnion fun δ _ =>
      hKAddTwo.image (continuous_const.matrix_mulVec continuous_id), fun y m l => ?_⟩
  obtain ⟨γ, g1, x, g2, rfl⟩ : y ∈ orbitSet (D.level2 3) K := by_contra fun o => by
    have hLowerAt := hLower y ⟨m, o⟩
    have hCAt := fun i => hC i y m
    generalize ξ y = v at hLowerAt hCAt
    have hNormBound := norm_mul_pow_le v 1 p
    simp only [norm_one, one_mul] at hNormBound
    have hAtM := blockMinGram_pos m
    have n0 := (periodPoint_mem_siegel h m).2.det_pos
    have hNormPowLe : ‖v‖ ^ p ≤ ‖C‖ * (‖𝒥 y‖ * ‖thetaConstantAtLevel M (τ y)‖ ^ (2 * b)) ^ w := (hNormBound.trans
      ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ((hCAt i).trans (mul_le_mul
        ((le_abs_self _).trans (norm_le_pi_norm C i)) (pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (by positivity)).2
          fun j => by rw [totalVariationDistance, norm_mul, norm_pow]; gcongr; exact norm_le_pi_norm _ j) w) (by positivity) (norm_nonneg _)))))
    refine (lt_add_one _).not_ge (hLowerAt.trans ((le_self_pow₀ (le_trans (le_add_of_nonneg_left (by positivity)) hLowerAt)
      (mul_pos two_pos p0).ne').trans ?_))
    calc _ = (‖v‖ ^ p) ^ 2 * (blockMinGram D y ^ p) ^ w := by rw [pow_mul, mul_pow, Real.sq_sqrt (by positivity)]; ring
      _ ≤ (‖C‖ * (‖𝒥 y‖ * ‖thetaConstantAtLevel M (τ y)‖ ^ (2 * b)) ^ w) ^ 2 * (blockMinGram D y ^ p) ^ w := by gcongr
      _ = ‖C‖ ^ 2 * (‖𝒥 y‖ ^ 2 * blockMinGram D y ^ p * ‖thetaConstantAtLevel M (τ y)‖ ^ (4 * b)) ^ w := by ring
      _ = ‖C‖ ^ 2 * (C₀ * nu2 M (τ y) ^ b) ^ w := by rw [e y (mem_trivialOn_one m), nu2]; ring
      _ ≤ _ := by
        have : 0 ≤ nu2 M (τ y) := by rw [nu2]; positivity
        have := l.trans (le_abs_self ρ)
        gcongr
  obtain ⟨δ, d1, d2, d3⟩ := hS _ (inv_mem g1)
  exact ⟨_, Set.mem_biUnion ⟨d1, d2⟩ ⟨x, g2, rfl⟩, _, inv_mem d3, by rw [← EntrywiseAnalyticAt.P.arithmeticAction_mul_apply, _root_.mul_inv_rev, inv_inv, inv_mul_cancel_right]⟩

variable {𝒯 : _} (L' : Siegel2.GradingRep g (M * N) 𝒯) (n0 : 0 < N) (hChoices : choices g M b)
include L' n0 hChoices
theorem transport_of_congruent_symplectic_lift (a : γ ∈ D.level2 3) {δ : Siegel2.SubFamily g} (s : ∀ σ ∈ siegelProof g, NonzeroScalarProportional (thetaConstantAtLevel (M * N) σ) (thetaConstantAtLevel (M * N) (Siegel2.act2 δ.1 σ))) (c : Siegel2.CongruentMod 3 δ.1 1)
    (e : ∀ y ∈ IsTrivialOn D (realSquareMatrix 1), τ (act2 γ y) = Siegel2.act2 δ.1 (τ y)) : SingleStepContraction D p b τ 𝒥 (M * N) γ := fun y m => by
  have down2 : ∀ σ (t : ℂ), thetaConstantAtLevel (M * N) (Siegel2.act2 δ.1 σ) = t • thetaConstantAtLevel (M * N) σ → thetaConstantAtLevel M (Siegel2.act2 δ.1 σ) = (t : ℂ) • thetaConstantAtLevel M σ := fun σ t e =>
    funext fun i => by simpa only [Pi.smul_apply, theta_up_level_eq] using congrFun e (up n0 i)
  refine (s _ (periodPoint_mem_siegel h m)).imp fun t v => ⟨v.1, e y (mem_trivialOn_one m) ▸ v.2, ?_⟩
  rw [hChoices δ t _ (periodPoint_mem_siegel h m) (Subgroup.subset_closure fun σ o => (s σ o).imp fun t => And.imp_right (down2 σ t)) (down2 _ t v.2)]
  exact exceptionRateNNReal.eqv γ a δ c (by simp) e y (mem_trivialOn_one m)

theorem exists_element_of_equal_values (L : Γ ≤ D.level2 3) (down2 : d * 3 ∣ N) (sp : SeparatedByPoints D 1 τ (fun _ => Γ) D.X d) (m : x ∈ D.X) (m' : y ∈ D.X)
    (e : NonzeroScalarProportional (thetaConstantAtLevel (M * N) (τ x)) (thetaConstantAtLevel (M * N) (τ y))) : ∃ γ ∈ Γ, act2 γ x = y ∧ SingleStepContraction D p b τ 𝒥 (M * N) γ := by
  obtain ⟨-, -, _, _, _, -, -, -, -, -, hSepData⟩ := id L'
  obtain ⟨δ, d1, d2⟩ := hSepData.sep _ (periodPoint_mem_siegel h m) _ (periodPoint_mem_siegel h m') e
  obtain ⟨δ', c, a⟩ : ∃ δ' : Siegel2.SubFamily g, Siegel2.CongruentMod (2 * (M * N)) δ'.1 1 ∧ ∀ σ ∈ siegelProof g, Siegel2.act2 δ'.1 σ = Siegel2.act2 δ.1 σ := by
    refine (hSepData.hLiftCongr δ d1).elim (fun c => ⟨δ, c, fun _ _ => rfl⟩) fun c => ⟨⟨-δ.1, SymplecticGroup.neg_mem δ.2⟩, fun i j => ?_, fun σ o => ?_⟩
    · rw [← dvd_neg]
      convert c i j using 1
      simp [add_comm]
    obtain ⟨l1, hRouteLower, hRouteCount, hRouteCost⟩ := gram_bounds g
    rw [l1, l1, ← (hRouteCount (Siegel2.rationalSymplecticAction (Siegel2.intToRat δ.1) σ)).2, ← ((hRouteCost _ (hRouteLower δ).1).2 σ o).2.2 _ (SymplecticGroup.neg_mem (one_mem _)), neg_one_mul]
    exact congrArg (Siegel2.rationalSymplecticAction · σ) (Matrix.ext fun _ _ => Int.cast_neg _)
  have c' : Siegel2.CongruentMod (d * 3) δ'.1 1 := fun i j => (Int.natCast_dvd_natCast.2 ((down2.mul_left M).mul_left 2)).trans (c i j)
  obtain ⟨γ, g1, -, -, g2, hSpecLast⟩ := sp.2 3 three_pos dvd_rfl x m y m' δ' c' (d2.trans (a _ (periodPoint_mem_siegel h m)).symm)
  exact ⟨γ, g1, g2, transport_of_congruent_symplectic_lift h exceptionRateNNReal L' n0 hChoices (L g1) (fun σ o => a σ o ▸ ((Siegel2.theta_level_group_properties g _ 𝒯 L').1 δ).1 d1 σ o)
    (fun i j => (Int.natCast_dvd_natCast.2 (Dvd.intro_left d rfl)).trans (c' i j)) hSpecLast⟩

omit h exceptionRateNNReal L' n0 hChoices
theorem exists_dimension_bound_of_weighted_forms {κ : Type} {z : Vec2 D.n ℝ → κ → ℂ} (hCoordTransfer2 : coordinateDependenceTransfer) (s : isIrreducibleDatum D) (ir : D.IsAnalyticallyIrreducible D.X) (L : GradingRep D Γ Y) (exists_injective_family_of_distinct_fibers : 0 < b) (p0 : 0 < p)
    (hz : ∀ i, D.IsHolomorphicAtIdentity (z · i)) (nz : z D.y₀ ≠ 0) (hJT : ∀ y ∈ D.X, 𝒥 y ≠ 0) (isFormula_set_eq : ∀ j (P : MvPolynomial κ ℂ), P.IsHomogeneous (b * j) →
      coefficientSpace D Γ 1 (p * j) fun y => 𝒥 y ^ j * eval (z y) P) : ∃ Δ, DegreeBound4 D.X 1 z (domainComplexDimension D) Δ := by
  obtain ⟨c, hCoordTransfer2⟩ := hCoordTransfer2 D s D.n
  obtain ⟨i, hi⟩ := Function.ne_iff.1 nz
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero exists_injective_family_of_distinct_fibers.ne'
  refine ⟨((killingMatrix2 D.L ℤ).det.natAbs + 2) ^ c * Y * p ^ domainComplexDimension D, fun j n P u li => (hCoordTransfer2 D 1 ((killingMatrix2 D.L ℤ).det.natAbs) Γ Y _ n _ s le_rfl
    ⟨⟨1, one_pos, Int.natAbs_pos.2 ((Int.cast_ne_zero (α := ℝ)).1 (killing_det_ne_zero4 (D := D))), fun i j => by rw [one_apply]; split_ifs <;> simp⟩, by simp, by simp,
      fun y m => (reindex_one2 y).symm ▸ m, (Int.natCast_natAbs _).ge, fun v _ => Submodule.subset_span ⟨1, v, by simp, by simp⟩⟩ L
    (fun a => isFormula_set_eq j (X i ^ (b * j) * P a) (add_one_mul b j ▸ (MvPolynomial.isHomogeneous_X_pow i _).mul (u a)))
    (Fintype.linearIndependent_iff.2 fun t e => Fintype.linearIndependent_iff.1 li t (funext fun y => ?_))).trans ?_⟩
  · have := (ir _ _ ((ModelValuationsAndHeights.K.holomorphicAtIdentitySubalgebra D).pow_mem (hz i) (b * j)) (ModelValuationsAndHeights.K.analytic_eval (RingHom.id ℂ) hz (∑ a, t a • P a)) fun y m =>
      mul_left_cancel₀ (pow_ne_zero j (hJT y m)) (by
        simpa [Finset.mul_sum, mul_left_comm] using congrFun e ⟨y, m⟩)).resolve_left (fun o => pow_ne_zero _ hi (o _ EntrywiseAnalyticAt.P.base_point_mem_domain)) y y.2
    simpa using this
  · rw [mul_assoc _ (p ^ _), ← mul_pow]
    gcongr
    rw [mul_add]
    omega

end PureShimura2.SubdataAndModularForms.U
