/- Reading edition
Uses a positive definite Hodge-type bilinear form and contraction estimates for adjoint
actions to bound chart points polynomially, giving radius control and polynomial growth
for functions on analytic discs.
-/

import P.PureShimura.E.EntrywiseMatrixAnalyticity
import P.PureShimura.U.UpperHalfPlaneGrowthBounds

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FunctionalTranscendence.BoundedDomainChart
open Matrix Complex Filter Topology Metric HermitianTransfer.B PureShimura2.FunctionalTranscendence.HasBoundedAnnihilatingPolynomial PureShimura2.FunctionalTranscendence.UpperHalfPlaneGrowth PureShimura2.FunctionalTranscendence.MatrixAnalyticity Siegel2.AnalyticUniformization MixedShimura2.AnalyticUniformization

lemma exists_biadditive_polarization {n : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (f : Vec2 n ℝ →ₗ[ℝ] Vec2 n ℝ →ₗ[ℝ] W) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y, ‖f x y‖ ≤ C * ‖x‖ * ‖y‖ :=
  let g := LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ f)
  ⟨‖g‖ + 1, by positivity, fun x y => (g.le_opNorm₂ x y).trans (by gcongr; exact (lt_add_one _).le)⟩

lemma exists_pos_quadratic_lower {n : ℕ} {Q : SquareMatrix n ℝ} (h : Q.PosDef) : ∃ s : ℝ, 0 < s ∧ ∀ x, s * ‖x‖ ^ 2 ≤ x ⬝ᵥ Q *ᵥ x := by
  obtain ⟨s, s0, hs⟩ := (HermitianTransfer.ComplexStructureRigidity.cone2 (X := ℝ) (V := Vec2 n ℝ) (E := {q | q.2 ⬝ᵥ Q *ᵥ q.2 ≤ q.1 * ‖q.2‖ ^ 2})
    (isClosed_le (continuous_snd.dotProduct (continuous_const.matrix_mulVec continuous_snd)) (by fun_prop))
    (fun x v s h => by
      change (s • v) ⬝ᵥ _ *ᵥ (s • v) ≤ x * ‖s • v‖ ^ 2
      rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_smul, smul_eq_mul, norm_smul, mul_pow, Real.norm_eq_abs,
        sq_abs, mul_left_comm, pow_two s]
      exact mul_le_mul_of_nonneg_left h (mul_self_nonneg _)) (x₀ := 0)
    fun u k => by_contra fun u0 => (h.dotProduct_mulVec_pos u0).not_ge (le_of_le_of_eq k (zero_mul _))).exists_gt
  refine ⟨s, s0, fun x => (le_total _ _).elim id fun k => ?_⟩
  rw [hs x k]; simp

section
variable {n : ℕ} {L : LieLattice2 n} {J : Vec2 n ℝ} (hIndexJ : J ∈ periodPoints2 L)
lemma exists_ad_mulVec_bound (L : LieLattice2 n) : ∃ C : ℝ, 0 < C ∧ ∀ x y, ‖ad L ℝ x *ᵥ y‖ ≤ C * ‖x‖ * ‖y‖ :=
  exists_biadditive_polarization (toLin'.toLinearMap ∘ₗ adLinear L ℝ)
variable (L J) in
def pairing2 : Vec2 n ℝ →ₗ[ℝ] Vec2 n ℝ →ₗ[ℝ] ℝ := toBilin' (Lie.extendModuli L J)
lemma gram_eq_dotProduct_mulVec (x y : Vec2 n ℝ) : pairing2 L J x y = x ⬝ᵥ Lie.extendModuli L J *ᵥ y := toBilin'_apply' _ _ _
lemma squareInterp {b : Vec2 n ℝ} (h : b ∈ Lie.boundedDomain L J) :
    Lie.constrainedValue L J b - ad L ℝ b *ᵥ Lie.constrainedValue L J b = J + ad L ℝ b *ᵥ J := by
  have : (1 - ad L ℝ b) *ᵥ Lie.constrainedValue L J b = (1 + ad L ℝ b) *ᵥ J := by
    rw [Lie.constrainedValue, mulVec_mulVec, mul_nonsing_inv_cancel_left _ _ (scaleParameter h).isUnit]
  rwa [sub_mulVec, add_mulVec, one_mulVec, one_mulVec] at this
lemma ad_smul (s : ℝ) (x y : Vec2 n ℝ) : ad L ℝ (s • x) *ᵥ y = s • ad L ℝ x *ᵥ y := by
  rw [ad_eq_ad_linear, map_smul, smul_mulVec, ← ad_eq_ad_linear]
include hIndexJ
lemma gram_symm (x y : Vec2 n ℝ) : pairing2 L J x y = pairing2 L J y x := by
  rw [gram_eq_dotProduct_mulVec, gram_eq_dotProduct_mulVec, dotProduct_mulVec, ← mulVec_transpose, show (Lie.extendModuli L J)ᵀ = Lie.extendModuli L J from hIndexJ.2.1, dotProduct_comm]
lemma gram_ad_selfAdjoint {b : Vec2 n ℝ} (h : b ∈ Lie.pp L J) (x y : Vec2 n ℝ) : pairing2 L J (ad L ℝ b *ᵥ x) y = pairing2 L J x (ad L ℝ b *ᵥ y) := by
  rw [gram_eq_dotProduct_mulVec, gram_eq_dotProduct_mulVec, mulVec_mulVec, ← sym hIndexJ h, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
lemma gram_ad_le_self {b : Vec2 n ℝ} (h : b ∈ Lie.boundedDomain L J) (x : Vec2 n ℝ) : pairing2 L J (ad L ℝ b *ᵥ x) (ad L ℝ b *ᵥ x) ≤ pairing2 L J x x := by
  have : 0 ≤ x ⬝ᵥ _ *ᵥ x := h.2.posSemidef.dotProduct_mulVec_nonneg x
  rwa [← mulVec_mulVec, ← gram_eq_dotProduct_mulVec, sub_mulVec, one_mulVec, pow_two, ← mulVec_mulVec, map_sub, ← gram_ad_selfAdjoint hIndexJ h.1, sub_nonneg] at this

theorem up (rowSchedule : Bornology.IsBounded (Lie.boundedDomain L J)) : ∃ C : ℝ, 0 < C ∧ ∀ b ∈ Lie.boundedDomain L J, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    (1 + ε) • b ∈ Lie.boundedDomain L J → ε * ‖Lie.constrainedValue L J b‖ ≤ C := by
  obtain ⟨R, hRNonneg3, hR⟩ := rowSchedule.exists_pos_norm_le
  obtain ⟨s, s0, hs⟩ := exists_pos_quadratic_lower hIndexJ.2
  obtain ⟨A, hANonneg11, hA⟩ := exists_ad_mulVec_bound L
  obtain ⟨B, hBPos, hB⟩ := exists_biadditive_polarization (pairing2 L J)
  refine ⟨2 * (B * (‖J‖ + A * R * ‖J‖ + 1)) / s, by positivity, fun b hb ε e0 e1 h => ?_⟩
  have e := squareInterp hb
  generalize Lie.constrainedValue L J b = y at *
  have j : ‖J + ad L ℝ b *ᵥ J‖ ≤ ‖J‖ + A * R * ‖J‖ + 1 := (norm_add_le _ _).trans
    ((add_le_add le_rfl ((hA _ _).trans (by gcongr; exact hR b hb))).trans (lt_add_one _).le)
  have one_le_I_two := gram_ad_le_self hIndexJ h y
  have alpha_add_three_le_two_pow_I_two : 0 ≤ pairing2 L J (y - (1 + ε) • ad L ℝ b *ᵥ y) (y - (1 + ε) • ad L ℝ b *ᵥ y) :=
    (gram_eq_dotProduct_mulVec _ _).symm ▸ hIndexJ.2.posSemidef.dotProduct_mulVec_nonneg _
  have one_le_second_constant := ((le_abs_self _).trans (hB y _)).trans (mul_le_mul_of_nonneg_left j (by positivity))
  have scaled_second_constant_le_aux : s * ‖y‖ ^ 2 ≤ pairing2 L J y y := (gram_eq_dotProduct_mulVec y y).symm ▸ hs y
  rw [← e] at one_le_second_constant
  simp only [ad_smul, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    gram_symm hIndexJ (ad L ℝ b *ᵥ y) y] at one_le_I_two alpha_add_three_le_two_pow_I_two one_le_second_constant
  rw [le_div_iff₀ s0]
  rcases (norm_nonneg y).eq_or_lt with z | z
  · rw [← z, mul_zero, zero_mul]; positivity
  refine le_of_mul_le_mul_left ?_ z
  have p : 0 ≤ B * ‖y‖ * (‖J‖ + A * R * ‖J‖ + 1) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left one_le_second_constant (by linarith : 0 ≤ 1 + ε), mul_le_mul_of_nonneg_left scaled_second_constant_le_aux e0.le,
    mul_le_mul_of_nonneg_left e1 p]

theorem down2 (fr : Lie.AnalyticFrameCoordinates) : ∃ c : ℝ, 0 < c ∧ ∀ b ∈ Lie.boundedDomain L J, ∀ ε : ℝ, 0 < ε → ε * ‖Lie.constrainedValue L J b‖ < c →
    (1 + ε) • b ∈ Lie.boundedDomain L J := by
  obtain ⟨s, s0, hs⟩ := exists_pos_quadratic_lower hIndexJ.2
  obtain ⟨A, hANonneg11, hA⟩ := exists_biadditive_polarization ((toLin'.toLinearMap ∘ₗ adLinear L ℝ) ∘ₗ
    ((2 : ℝ)⁻¹ • (ad L ℝ J * (1 - (1 + (2 : ℝ) • ad L ℝ J ^ 2)))).mulVecLin)
  obtain ⟨B, hBPos, hB⟩ := exists_biadditive_polarization (pairing2 L J)
  refine ⟨s / (2 * A * B), by positivity, fun b hb ε e0 h => ?_⟩
  obtain ⟨m, t, c, f, k, -⟩ := fr n L J hIndexJ _ (Submodule.smul_mem _ (1 + ε) hb.1)
  refine k.2 fun a => not_le.1 fun t1 => ?_
  obtain ⟨-, c0, cp, hCubePos⟩ := f.pos a
  rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec] at hCubePos
  have hEigenRel : ∀ x, (∀ a', a' ≠ a → ad L ℝ (c a') *ᵥ x = 0) → (1 + ε) • ad L ℝ b *ᵥ x = t a • ad L ℝ (c a) *ᵥ x :=
    fun x hx => by
      rw [← ad_smul, f.sum, ad_eq_ad_linear, map_sum, sum_mulVec, Finset.sum_eq_single a (fun a' _ e => by
        rw [← ad_eq_ad_linear, ad_smul, hx a' e, smul_zero]) (fun e => (e (Finset.mem_univ a)).elim), ← ad_eq_ad_linear, ad_smul]
  obtain ⟨e, he⟩ : ∃ e, e = ad L ℝ (c a) *ᵥ J + ad L ℝ (c a) *ᵥ ad L ℝ (c a) *ᵥ J := ⟨_, rfl⟩
  have e1 : ad L ℝ (c a) *ᵥ e = e := by rw [he, mulVec_add, hCubePos, add_comm]
  have e2 := hEigenRel e fun a' d => by
    have u : ad L ℝ (c a') *ᵥ ad L ℝ (c a) *ᵥ J = 0 := (f.kernel_iff_of_simple_factors a' a d).2
    have := ad_bracket_eq_commutator (L := L) (c a') (c a)
    rw [show ad L ℝ (c a') *ᵥ c a = 0 from (f.kernel_iff_of_simple_factors a' a d).1, ad_eq_ad_linear, map_zero, eq_comm, sub_eq_zero] at this
    rw [he, mulVec_add, u, mulVec_mulVec, this, ← mulVec_mulVec, u, mulVec_zero, add_zero]
  have hGramDouble : pairing2 L J e e = 2 * pairing2 L J J e := by
    conv_lhs => congr; rw [he]
    rw [map_add, LinearMap.add_apply, gram_ad_selfAdjoint hIndexJ cp, gram_ad_selfAdjoint hIndexJ cp, gram_ad_selfAdjoint hIndexJ cp, e1, e1, two_mul]
  have hRecoverC : ((2 : ℝ)⁻¹ • (ad L ℝ J * (1 - (1 + (2 : ℝ) • ad L ℝ J ^ 2)))) *ᵥ e = c a := by
    have hOpCommute : ∀ x, (1 + (2 : ℝ) • ad L ℝ J ^ 2) *ᵥ ad L ℝ (c a) *ᵥ x =
        -(ad L ℝ (c a) *ᵥ (1 + (2 : ℝ) • ad L ℝ J ^ 2) *ᵥ x) := fun x => by
      rw [mulVec_mulVec, involution_anticommutes_ad hIndexJ cp, neg_mulVec, mulVec_mulVec]
    have z : ad L ℝ J *ᵥ J = 0 := by linear_combination (norm := module) (2 : ℝ)⁻¹ • ad_mul_vec_antisymm (L := L) J J
    have hJFixed : (1 + (2 : ℝ) • ad L ℝ J ^ 2) *ᵥ J = J := by
      rw [add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, z, mulVec_zero, smul_zero, add_zero]
    rw [smul_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec, he, mulVec_add, hOpCommute, hOpCommute, hOpCommute, hJFixed, mulVec_neg, neg_neg,
      add_sub_add_right_eq_sub, sub_neg_eq_add, mulVec_add, ad_mul_vec_antisymm (c a), mulVec_neg, mem_pp_iff2.1 cp]
    module
  have n0 : 0 < ‖e‖ := norm_pos_iff.2 fun z => c0 (by rw [← hRecoverC, z, mulVec_zero])
  have n1 : 1 ≤ A * ‖e‖ := le_of_mul_le_mul_right (by
    have := hA e e
    change ‖ad L ℝ (_ *ᵥ e) *ᵥ e‖ ≤ _ at this
    rw [hRecoverC, e1] at this
    rwa [one_mul]) n0
  rw [e1] at e2
  have one_le_I_two := gram_ad_le_self hIndexJ hb ((1 + ε) • e)
  have alpha_add_three_le_two_pow_I_two := congrArg (fun x => pairing2 L J x ((1 + ε) • e)) (squareInterp hb)
  have one_le_second_constant := hB (Lie.constrainedValue L J b) e
  have scaled_second_constant_le_aux : s * ‖e‖ ^ 2 ≤ pairing2 L J e e := (gram_eq_dotProduct_mulVec e e).symm ▸ hs e
  rw [mulVec_smul, e2] at one_le_I_two
  simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply, gram_ad_selfAdjoint hIndexJ hb.1, mulVec_smul, e2] at alpha_add_three_le_two_pow_I_two
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at one_le_I_two alpha_add_three_le_two_pow_I_two
  generalize Lie.constrainedValue L J b = y at *
  have p : 0 < pairing2 L J e e := lt_of_lt_of_le (by positivity) scaled_second_constant_le_aux
  have hTSqLe : t a * t a ≤ (1 + ε) * (1 + ε) := le_of_mul_le_mul_right (by linarith) p
  have t2 : t a ≤ 1 + ε := by nlinarith
  have hGramDiffLe : (1 + ε - t a) * pairing2 L J y e ≤ ε * (B * ‖y‖ * ‖e‖) :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith)).trans (mul_le_mul (by linarith) one_le_second_constant (abs_nonneg _) e0.le)
  have hSNormLe : s * ‖e‖ ≤ 2 * (ε * (B * ‖y‖)) := le_of_mul_le_mul_right (by nlinarith) n0
  rw [lt_div_iff₀ (by positivity)] at h
  nlinarith [mul_le_mul_of_nonneg_left hSNormLe hANonneg11.le, mul_le_mul_of_nonneg_left n1 s0.le]
end

variable {D : Datum2} (c : ThetaCoordinateChange D)
lemma left : ∃ F : Vec2 D.n ℂ →ₗ[ℂ] Fin c.N → ℂ, (∀ v, F (c.B *ᵥ v) = v) ∧ ∀ y ∈ D.X, F (D.co D.y₀ y) = c.cd y := by
  obtain ⟨F, hF⟩ := c.B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 c.op.2.2.2.1)
  exact ⟨F, LinearMap.congr_fun hF, fun y h => by rw [← (c.bij.2 y h).2.2]; exact LinearMap.congr_fun hF _⟩
lemma coord_pt_eq_mulVec {v : Fin c.N → ℂ} (h : v ∈ c.Ω) : D.co D.y₀ (c.pt v) = c.B *ᵥ v := by
  rw [← (c.bij.2 _ (c.bij.1 v h).1).2.2, (c.bij.1 v h).2]

theorem holomorphic (analyticity_and_normal_sums : AnalyticityAndNormalSums) (f : Vec2 D.n ℝ → ℂ) : D.IsHolomorphicAtIdentity f ↔ AnalyticOnNhd ℂ (fun v => f (c.pt v)) c.Ω := by
  obtain ⟨F, -, hF⟩ := left c
  refine ⟨fun ⟨φ, a, b⟩ => analyticity_and_normal_sums _ _ _ c.op.1 ((a.comp (fun v _ => (ratio_scalar_descends c.B.mulVecLin v).differentiableAt.differentiableWithinAt)
    fun v h => ⟨_, (c.bij.1 v h).1, coord_pt_eq_mulVec c h⟩).congr fun v h => (b _ (c.bij.1 v h).1).trans (congrArg φ (coord_pt_eq_mulVec c h))),
    fun h => ⟨fun ξ => f (c.pt (F ξ)), ?_, fun y hy => by beta_reduce; rw [hF y hy, (c.bij.2 y hy).2.1]⟩⟩
  rintro _ ⟨y, hy, rfl⟩
  exact ((h _ (c.bij.2 y hy).1).comp_of_eq (ratio_scalar_descends F _) (hF y hy)).differentiableAt.differentiableWithinAt

variable (hc : Lie.Comparison2) (ce : Lie.PeriodDomainCompatibility)
include hc ce
lemma logDeriv2 {v : Fin c.N → ℂ} (h : v ∈ c.Ω) : realPartLm _ (c.B *ᵥ v) ∈ Lie.boundedDomain D.L D.y₀ ∧
    c.pt v = Lie.constrainedValue D.L D.y₀ (realPartLm _ (c.B *ᵥ v)) := by
  obtain ⟨b, hb, e1, e2⟩ := admissible_of_choice hc ce basePoint_mem (c.bij.1 v h).1
  rw [← coord_pt_eq_mulVec c h, e2, Lie.residue_partition_sum_mem, re_ofReal_add_I]
  exact ⟨hb, e1⟩
lemma omegaPrime {v : Fin c.N → ℂ} (h : realPartLm _ (c.B *ᵥ v) ∈ Lie.boundedDomain D.L D.y₀) : v ∈ c.Ω := by
  have m := c.bij.2 _ ((hc _ D.L D.y₀ D.mem).1.mapsTo h)
  exact c.op.2.2.2.1 (m.2.2.trans (((ce D _ basePoint_mem).2.2 _ h).1.trans (re_mem_pp_of_eigen (by
    rw [← c.op.2.2.2.2, ← mulVec_mulVec]; exact adjoint_holoProj_eigen D.mem _)).2)) ▸ m.1

theorem pt_norm_polynomialGrowth : polynomialGrowthLiftSubring c.Ω fun v => ‖c.pt v‖ := by
  obtain ⟨C, C0, h⟩ := up D.mem (hc _ D.L D.y₀ D.mem).2.2.1
  obtain ⟨R, hRNonneg3, hR⟩ := c.op.2.2.1.exists_pos_norm_le
  refine ⟨C * (R + 1), 1, by positivity, fun v r p q s => ?_⟩
  have m := s (mem_ball_self p)
  have := h _ (logDeriv2 c hc ce m).1 (r / (R + 1)) (by positivity) ((div_le_self p.le (by linarith)).trans q) (by
    rw [← map_smul, ← mulVec_smul]
    refine (logDeriv2 c hc ce (s ?_)).1
    rw [add_smul, one_smul, mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left ((hR v m).trans_lt (lt_add_one R)) p)
  beta_reduce
  rwa [(logDeriv2 c hc ce m).2, pow_one, ← div_eq_mul_inv, le_div_iff₀' p, ← div_le_iff₀ (by positivity), ← div_mul_eq_mul_div]

theorem radius2 (fr : Lie.AnalyticFrameCoordinates) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ v ∈ c.Ω, ball v (δ / (1 + ‖c.pt v‖)) ⊆ c.Ω := by
  obtain ⟨a, a0, h⟩ := down2 D.mem fr
  obtain ⟨r, hRPos, s⟩ := Metric.isOpen_iff.1 c.op.1 0 (omegaPrime c hc ce (by
    rw [mulVec_zero, map_zero]
    exact zero_mem_ball D.mem))
  refine ⟨min (r * a / (1 + a)) 1, by positivity, min_le_right _ _, fun v m x hx => ?_⟩
  have n := norm_nonneg (c.pt v)
  obtain ⟨ε, he⟩ : ∃ ε, ε = a / (1 + ‖c.pt v‖) := ⟨_, rfl⟩
  have e0 : 0 < ε := by rw [he]; positivity
  have e1 : ε ≤ a := he ▸ div_le_self a0.le (by linarith)
  have m1 : (1 + ε) • v ∈ c.Ω := omegaPrime c hc ce (by
    rw [mulVec_smul, map_smul]
    refine h _ (logDeriv2 c hc ce m).1 ε e0 ?_
    rw [← (logDeriv2 c hc ce m).2, he, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left (by linarith) a0)
  have hScaledMem : ((1 + ε) / ε) • (x - v) ∈ c.Ω := s (by
    have := (mem_ball_iff_norm.1 hx).trans_le (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity))
    rw [div_right_comm, mul_div_assoc, ← he, lt_div_iff₀' (by positivity)] at this
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_lt_iff₀ e0]
    exact (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans_lt this)
  have := c.op.2.1 m1 hScaledMem (show 0 ≤ (1 + ε)⁻¹ by positivity) (show 0 ≤ ε / (1 + ε) by positivity) (by field_simp)
  rwa [smul_smul, smul_smul, inv_mul_cancel₀ (by positivity), div_mul_div_cancel₀ (by positivity), div_self e0.ne',
    one_smul, one_smul, add_sub_cancel] at this

omit c in
theorem exists_scalar_of_commute (analyticity_and_normal_sums : AnalyticityAndNormalSums) (hLower8 : SchwarzPickUpperHalfPlane) : EntrywiseAnalyticAt.polynomialGrowthOfAnalyticDiscs := fun D β m a => by
  obtain ⟨c⟩ := ex hc ce analyticity_and_normal_sums D
  obtain ⟨F, -, hF⟩ := left c
  obtain ⟨C, k, h⟩ := (pt_norm_polynomialGrowth c hc ce).exists_comp_le_pow_bound hLower8 c.op.2.1 c.op.1 (β := fun u => F (D.co D.y₀ (β u)))
    (fun u hu => ((ratio_scalar_descends F _).comp (a u hu)).differentiableAt.differentiableWithinAt)
    fun u hu => by beta_reduce; rw [hF _ (m hu)]; exact (c.bij.2 _ (m hu)).1
  exact ⟨C, k, fun u hu => by have := h u hu; rwa [hF _ (m hu), (c.bij.2 _ (m hu)).2.1] at this⟩

omit c in
theorem nat_mod2 (fr : Lie.AnalyticFrameCoordinates) (analyticity_and_normal_sums : AnalyticityAndNormalSums) : DefiningMatrixHeightBound := fun D c => by
  obtain ⟨δ, d0, d1, hδ⟩ := radius2 c hc ce fr
  obtain ⟨R, -, hR⟩ := c.op.2.2.1.exists_pos_norm_le
  refine ⟨{ carrier := {F | AnalyticOnNhd ℂ F c.Ω ∧ polynomialGrowthLiftSubring c.Ω fun v => ‖F v‖}
            mul_mem' := fun a b => ⟨a.1.mul b.1, (a.2.mul b.2 fun _ => norm_nonneg _).mono fun _ _ => norm_mul_le _ _⟩
            add_mem' := fun a b => ⟨a.1.add b.1, (a.2.add b.2).mono fun _ _ => norm_add_le _ _⟩
            algebraMap_mem' := fun s => ⟨analyticOnNhd_const, polynomialGrowthLiftSubring.const ‖s‖⟩ }, fun F => ?_, fun F h z =>
    ⟨fun v m => ((ContinuousLinearMap.apply ℂ ℂ z).analyticAt _).comp (h.1.fderiv v m),
      h.2.norm_fderiv_apply c.op.1 h.1.differentiableOn z⟩, fun p => ⟨fun v _ => ratio_scalar_descends (LinearMap.proj (R := ℂ) (φ := fun _ => ℂ) p) v,
      (polynomialGrowthLiftSubring.const R).mono fun v m => (norm_le_pi_norm v p).trans (hR v m)⟩, holomorphic c analyticity_and_normal_sums⟩
  have e : Set.EqOn F (fun v => F (c.cd (c.pt v))) c.Ω := fun v m => congrArg F (c.bij.1 v m).2.symm
  refine and_congr ((analyticOnNhd_congr c.op.1 e).trans (holomorphic c analyticity_and_normal_sums fun y => F (c.cd y)).symm)
    ⟨fun ⟨C, k, _, h⟩ => ⟨C * δ⁻¹ ^ k, k, fun y hy => ?_⟩, fun ⟨C, k, h⟩ =>
      ((polynomialGrowthLiftSubring.const C).mul (((polynomialGrowthLiftSubring.const 1).add (pt_norm_polynomialGrowth c hc ce)).pow (fun _ => by positivity) k) fun _ => by positivity).mono
        fun v m => (congrArg _ (e m)).trans_le (h _ (c.bij.1 v m).1)⟩
  have n := norm_nonneg (c.pt (c.cd y))
  have := h _ _ (by positivity) ((div_le_self d0.le (by linarith)).trans d1) (hδ _ (c.bij.2 y hy).1)
  rwa [inv_div, div_eq_mul_inv, mul_comm _ δ⁻¹, mul_pow, ← mul_assoc, (c.bij.2 y hy).2.1] at this

end PureShimura2.FunctionalTranscendence.BoundedDomainChart
