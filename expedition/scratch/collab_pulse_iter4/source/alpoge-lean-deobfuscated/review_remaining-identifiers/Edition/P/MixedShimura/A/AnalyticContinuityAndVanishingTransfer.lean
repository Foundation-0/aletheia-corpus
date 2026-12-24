/- Reading edition
Proves coordinate continuity on the period domain, transfers polynomial vanishing between
compared points via projective ratios, homogenizes polynomials, and exhibits a full Lie
domain covering the entire domain.
-/

import P.MixedShimura.C.CornerShiftsAndLiftInvariance

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.C
open Matrix Complex Siegel2 Filter Topology MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem analytic_at_mv_polynomial_eval2 {κ E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → κ → ℂ} {w : E}
    (h : ∀ i, AnalyticAt ℂ (fun w => f w i) w) (P : MvPolynomial κ ℂ) : AnalyticAt ℂ (fun w => eval (f w) P) w := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact analyticAt_const
  | add p q a b => simp only [map_add]; exact a.add b
  | mul_X p i a => simp only [map_mul, eval_X]; exact a.mul (h i)
theorem continuousOn_coordinate (b1 : hBOne) (M : ℕ) (k : PreservesUpper g r M) : ContinuousOn (fun T => co M T k) (siegelBlockMatrices g r) :=
  fun T h => (((b1 g r).1 T h).2.2.1 _).continuousAt.continuousWithinAt
theorem defined_over_of_dense_algebraic_ratios (hLower8 : F.ProductExpansionNormBounds) {A κ : Type} [Fintype κ] [TopologicalSpace A] {θ : A → κ → ℂ} {W : Set A}
    (hc : ∀ i, ContinuousOn (fun T => θ T i) W) (ne : ∀ T ∈ W, θ T ≠ 0)
    (d : ∀ T ∈ W, T ∈ closure {x ∈ W | ∀ c₀ c, θ x c / θ x c₀ ∈ F.AlgNumbers}) : F.idealDefinedOver θ F.AlgNumbers W :=
  (hLower8 _ _ W θ).2 F.AlgNumbers W {x ∈ W | ∀ c₀ c, θ x c / θ x c₀ ∈ F.AlgNumbers} (fun _ h => h.1) (fun x h => ⟨ne x h.1, h.2⟩) (by
    rintro _ ⟨k, P, -, -, rfl⟩ h T hT
    exact closure_minimal (t := {0}) (by rintro _ ⟨x, hx, rfl⟩; exact h x hx) isClosed_singleton
      ((((MvPolynomial.continuous_eval P).comp_continuousOn (continuousOn_pi.2 hc) T hT).mono
        fun _ h => h.1).mem_closure_image (d T hT)))
theorem compare_vanishing_transfer {A κ : Type} {X : Set A} {θ : A → κ → ℂ} {K : Subfield ℂ} {a b : A} (h : a ∈ F.pointClosureOver X θ K b) {c₀ : κ}
    (ha : θ a c₀ ≠ 0) : θ b c₀ ≠ 0 ∧ ∀ P, Over K P → eval (F.embed2 θ c₀ b) P = 0 → eval (F.embed2 θ c₀ a) P = 0 := by
  have hb : θ b c₀ ≠ 0 := fun e => ha (by
    simpa using h.2 _ ⟨1, MvPolynomial.X c₀, isHomogeneous_X _ _, over_X K c₀, rfl⟩ (by simpa using e))
  refine ⟨hb, fun P o e => ?_⟩
  obtain ⟨n, Q, cartanForm_map_one, complement_mul_add, theta_structure_properties⟩ := exists_homogenization_over o c₀
  exact (mul_eq_zero.1 ((theta_structure_properties _ ha).symm.trans (h.2 _ ⟨n, Q, cartanForm_map_one, complement_mul_add, rfl⟩
    ((theta_structure_properties _ hb).trans (mul_eq_zero_of_right _ e))))).resolve_left (pow_ne_zero _ ha)
theorem eval_ratio_vanish_transfer {A κ ι : Type} {X : Set A} {θ : A → κ → ℂ} {K : Subfield ℂ} {a b : A} (h : a ∈ F.pointClosureOver X θ K b) {c₀ : κ}
    (ha : θ a c₀ ≠ 0) (j : ι → κ) {P : MvPolynomial ι ℂ} (o : Over K P) (e : eval (fun i => θ b (j i) / θ b c₀) P = 0) :
    eval (fun i => θ a (j i) / θ a c₀) P = 0 :=
  (eval_rename j (F.embed2 θ c₀ a) P).symm.trans
    ((compare_vanishing_transfer h ha).2 _ (over_rename2 o j) ((eval_rename j (F.embed2 θ c₀ b) P).trans e))
theorem exists_homogenization13 {κ : Type} (P : MvPolynomial κ ℂ) (c₀ : κ) : ∃ (n : ℕ) (Q : MvPolynomial κ ℂ), Q.IsHomogeneous n ∧
    ∀ x : κ → ℂ, eval x Q = 0 ↔ (x c₀ ≠ 0 → eval (fun c => x c / x c₀) P = 0) := by
  obtain ⟨n, Q, cartanForm_map_one, -, theta_structure_properties⟩ := exists_homogenization_over (K := ⊤) (P := P) (fun _ => trivial) c₀
  refine ⟨_, _, (isHomogeneous_X _ c₀).mul cartanForm_map_one, fun x => ?_⟩
  by_cases h : x c₀ = 0
  · simp [h]
  · simp [h, theta_structure_properties x h]

variable (G : GeometricAndArithmeticHypotheses) (l : auxiliaryForms) (k : Inputs2) (b1 : hBOne) {M : ℕ} {𝒯 : Finset (Finset (LayeredIndex g M))}
include l b1 in
theorem hSegment (blockSumEmbedding : ThetaFamilyStructure g r M 𝒯) {𝔥 : Lie (g + r)} {T : CoordinateFamily (g + r)} (n : TorsionMatrixCompatibility 𝔥 T) {c₀ : PreservesUpper g r M}
    (h0 : co M T c₀ ≠ 0) {m : ℕ} (e : hFinMod 𝔥 T = m) : ∃ (Ψ : (Fin m → ℂ) → PreservesUpper g r M → ℂ) (ρ : ℝ), 0 < ρ ∧
      Ψ 0 = F.embed2 (co M) c₀ T ∧ DifferentiableOn ℂ Ψ (Metric.ball 0 ρ) ∧ Function.Injective (fderiv ℂ Ψ 0) ∧
      ∀ w ∈ Metric.ball (0 : Fin m → ℂ) ρ, Ψ w ∈ F.embed2 (co M) c₀ '' {x ∈ lieLocus 𝔥 T | co M x c₀ ≠ 0} := by
  subst e
  obtain ⟨D, Φ, Ξ, h⟩ := l.dataExists g r 𝔥 T n
  obtain ⟨op, -, z, e0, im⟩ := h.op
  have mem : ∀ w ∈ D, Φ w ∈ lieLocus 𝔥 T := fun w a => im.le ⟨w, a, rfl⟩
  have hAnalytic2 : ∀ w ∈ D, ∀ i, AnalyticAt ℂ (fun w => co M (Φ w) i) w := fun w a =>
    analytic_at_co_comp b1 (fun i j => h.hAnalytic2 i j w a) (mem w a).1 M
  have ev : ∀ᶠ w in 𝓝 0, w ∈ D ∧ co M (Φ w) c₀ ≠ 0 :=
    Eventually.and (op.mem_nhds z) ((hAnalytic2 0 z c₀).continuousAt.eventually_ne (by rwa [e0]))
  obtain ⟨ρ, hRadiusPos7, hρ⟩ := Metric.eventually_nhds_iff_ball.1 ev
  have hDiffAt : ∀ w ∈ Metric.ball 0 ρ, DifferentiableAt ℂ (fun w => F.embed2 (co M) c₀ (Φ w)) w := fun w a =>
    differentiableAt_pi.2 fun i => ((hAnalytic2 w (hρ w a).1 i).div (hAnalytic2 w (hρ w a).1 c₀) (hρ w a).2).differentiableAt
  refine ⟨_, ρ, hRadiusPos7, by rw [e0], fun w a => (hDiffAt w a).differentiableWithinAt,
    (injective_iff_map_eq_zero _).2 fun y hy => (injective_iff_map_eq_zero _).1 (h.tan 0 z).1 y ?_,
    fun w a => ⟨_, ⟨mem w (hρ w a).1, (hρ w a).2⟩, rfl⟩⟩
  have L : HasDerivAt (fun t : ℂ => t • y) y 0 := by simpa using (hasDerivAt_id (0 : ℂ)).smul_const y
  replace ev := (show Tendsto (fun t : ℂ => t • y) (𝓝 0) (𝓝 0) by simpa using L.continuousAt.tendsto).eventually ev
  have d1 := (differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j =>
    (h.hAnalytic2 i j 0 z).differentiableAt : DifferentiableAt ℂ (fun w i j => Φ w i j) 0).hasFDerivAt.comp_hasDerivAt_of_eq
      0 L (zero_smul _ _).symm
  have d2 := (hDiffAt 0 (Metric.mem_ball_self hRadiusPos7)).hasFDerivAt.comp_hasDerivAt_of_eq 0 L (zero_smul _ _).symm
  rw [hy] at d2
  generalize fderiv ℂ (fun w i j => Φ w i j) 0 y = Δ at d1
  have d3 : ∀ i, HasDerivAt (fun t : ℂ => co M (Φ (t • y)) i) (deriv (fun t : ℂ => co M (T + t • Matrix.of Δ) i) 0) 0 :=
    fun i => by
      have a : DifferentiableAt ℂ (fun x : Fin (g + r) → Fin (g + r) → ℂ => co M (Matrix.of x) i) (Matrix.of.symm T) :=
        (((b1 g r).1 T n.1).2.2.1 _).differentiableAt
      have L' : HasDerivAt (fun t : ℂ => Matrix.of.symm T + t • Δ) Δ 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).smul_const Δ).const_add (Matrix.of.symm T)
      exact (a.hasFDerivAt.comp_hasDerivAt_of_eq 0 d1 (by simp only [Function.comp, zero_smul, e0]; rfl)).congr_deriv
        (a.hasFDerivAt.comp_hasDerivAt_of_eq 0 L' (by simp)).deriv.symm
  refine blockSumEmbedding.theta_tangent_eq_zero_of_proportional T n.1 (Matrix.of Δ) (deriv (fun t : ℂ => co M (T + t • Matrix.of Δ) c₀) 0 / co M T c₀) ?_ fun i => ?_
  · ext i j
    exact (hasDerivAt_pi.1 (hasDerivAt_pi.1 d1 j) i).unique
      ((hasDerivAt_pi.1 (hasDerivAt_pi.1 d1 i) j).congr_of_eventuallyEq (ev.mono fun t a => (mem _ a.1).1.1.apply i j))
  · rw [(d3 i).unique (((hasDerivAt_pi.1 d2 i).mul (d3 c₀)).congr_of_eventuallyEq
      (ev.mono fun t a => (div_mul_cancel₀ _ a.2).symm))]
    simp only [Function.comp, zero_smul, e0, F.embed2, Pi.zero_apply]
    ring

include G l k b1 in
theorem closed_iff_common_zero_locus (blockSumEmbedding : isBoundedMeasurable2) (total_degree_aeval_le_sq : IsTaylorDominated) (main_statement_of_component_inputs : BoundedDiagonalTorsion) : uniformThetaSelfBound := by
  intro g r M c 𝒯 hg 𝔥 T a
  classical
  have b := blockSumEmbedding g r M c 𝒯 hg
  have r1 : ∀ x ∈ lieLocus 𝔥 T, growthRate F.AlgNumbers (co M x) ≤ hFinMod 𝔥 T := fun x hx => by
    have hm := G.f.hEquivariant9 g M 𝒯 hg.grading_rep
    have hs := G.exists_theta_specialSet g M 𝒯 hg.grading_rep hg.is_galois_of_algebraic_alg_closed
    have n0 := hm.ne (tau2 x) hx.1.2
    obtain ⟨c₀, hc⟩ := Function.ne_iff.1 n0
    have e1 := (((((G.f.binaryTag _ _ _ _ _ hm).2 (hs.sub _ hs.top).2 F.AlgNumbers inferInstance (tau2 x) hx.1.2).2 c₀ hc).2 _).2
      (((k.hRK _ _ F.AlgNumbers _ _ n0 n0).1 c₀ hc _).1 le_rfl)).trans (((G.f.hNSucc _ _ _ (G.f.hFieldInput _ _ _ _ _ hm).1).2.2.2.1 _ _
        ((G.f.hDyadicTheta _ _ _ _ _ _ _ _ _ hm hs).2.1 F.AlgNumbers inferInstance (tau2 x) hx.1.2).1).trans
          ((G.f.hContinuity g M 𝒯 hg.grading_rep).2.2 (tau2 x) hx.1.2).2.1.le)
    have e2 := (k.hRK _ _ F.AlgNumbers _ _ n0 (co_ne_zero b hx.1)).2.1
    have hMemDomain := total_degree_aeval_le_sq g r M c 𝒯 hg x hx.1
    have hAnalytic := locus_dim_mono ((a.mem_lie_domain_iff_admissible.1 hx).partner_le l) x
    have hBound := a.mixed_dim_eq_kernel_add_projected l (a.mem_lie_domain_iff_admissible.1 hx)
    omega
  obtain ⟨D, Φ, Ξ, h⟩ := l.dataExists g r 𝔥 T (a.left_combined_of_linear_input l)
  obtain ⟨op, hOpSpec, z, -, im⟩ := h.op
  have hAnalytic2 : ∀ P, AnalyticOnNhd ℂ (fun w => eval (co M (Φ w)) P) D := fun P w hw =>
    analytic_at_mv_polynomial_eval2 (analytic_at_co_comp b1 (fun i j => h.hAnalytic2 i j w hw) (im.le ⟨w, hw, rfl⟩).1 M) P
  have : Countable (MvPolynomial (PreservesUpper g r M) F.AlgNumbers) := Cardinal.mk_le_aleph0_iff.1
    (MvPolynomial.cardinalMk_le_max.trans (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
  obtain ⟨w₀, hw₀, gen⟩ := k.genericPoint3 _ D (Set.range fun Q w => eval (co M (Φ w)) (map F.AlgNumbers.subtype Q)) op
    (hOpSpec.isConnected ⟨0, z⟩) (Set.countable_range _) (by rintro _ ⟨Q, rfl⟩; exact hAnalytic2 _)
  have m₀ : Φ w₀ ∈ lieLocus 𝔥 T := im.le ⟨_, hw₀, rfl⟩
  have sub : lieLocus 𝔥 T ⊆ F.pointClosureOver (siegelBlockMatrices g r) (co M) F.AlgNumbers (Φ w₀) := fun x hx => ⟨hx.1, by
    rintro _ ⟨n, P, -, o, rfl⟩ e
    obtain ⟨Q, rfl⟩ := over_iff_exists_map.1 o
    obtain ⟨w, hw, rfl⟩ := im.ge hx
    exact gen _ ⟨Q, rfl⟩ e w hw⟩
  have x0 := co_ne_zero b m₀.1
  refine ⟨r1, ⟨_, m₀, (r1 _ m₀).antisymm ?_, sub⟩, defined_over_of_dense_algebraic_ratios G.f.hBinaryInput (fun i => (continuousOn_coordinate b1 M i).mono fun _ h => h.1)
    (fun x h => co_ne_zero b h.1) fun x h => a.lie_domain_eq_of_admissible (a.mem_lie_domain_iff_admissible.1 h) ▸ main_statement_of_component_inputs g r M c 𝒯 hg 𝔥 x (a.mem_lie_domain_iff_admissible.1 h),
    fun x ⟨⟨U, hU, xU⟩, hxNot⟩ hx => ?_⟩
  · obtain ⟨c₀, hc⟩ := Function.ne_iff.1 (co_ne_zero b a.1)
    obtain ⟨Ψ, ρ, hRadiusPos7, -, d, inj, mem⟩ := hSegment l b1 b (a.left_combined_of_linear_input l) hc rfl
    obtain ⟨j, hj⟩ := G.f.hDominatesAck _ _ Ψ ρ hRadiusPos7 d inj
    refine ((k.hRK _ _ F.AlgNumbers _ _ x0 x0).1 c₀ (compare_vanishing_transfer (sub (mem_own_lie_domain _ a.1)) hc).1 _).2
      ⟨j, algebraic_independent_iff_eval_eq_zero.2 fun P o e => hj P fun w hw => ?_⟩
    obtain ⟨y, hy, e'⟩ := mem w hw
    rw [← e']
    exact eval_ratio_vanish_transfer (sub hy.1) hy.2 j o e
  choose cc hcc using hxNot
  obtain ⟨c₀, hc⟩ : ∃ c₀, x c₀ ≠ 0 := ⟨_, hcc none⟩
  let A := F.embed2 (co M) c₀ '' {y ∈ lieLocus 𝔥 T | co M y c₀ ≠ 0}
  have mv : ∀ P, P ∈ vanishingIdeal ℂ A ↔ ∀ y ∈ lieLocus 𝔥 T, co M y c₀ ≠ 0 → eval (F.embed2 (co M) c₀ y) P = 0 := fun P =>
    ⟨fun h y a b => h _ ⟨y, ⟨a, b⟩, rfl⟩, fun h _ ⟨y, a, e⟩ => e ▸ h y a.1 a.2⟩
  have hVanishEval : ∀ P ∈ vanishingIdeal ℂ A, eval (fun i => x i / x c₀) P = 0 := fun P h =>
    let ⟨n, Q, cartanForm_map_one, complement_mul_add⟩ := exists_homogenization13 P c₀
    (complement_mul_add x).1 (hx n Q cartanForm_map_one fun y a => (complement_mul_add _).2 ((mv P).1 h y a)) hc
  have pr : (vanishingIdeal ℂ A).IsPrime := ⟨(Ideal.ne_top_iff_one _).2 fun h => by simpa using hVanishEval 1 h, fun {P P'} h => by
    obtain ⟨n, Q, -, q⟩ := exists_homogenization13 P c₀
    obtain ⟨n', Q', -, q'⟩ := exists_homogenization13 P' c₀
    refine ((G.f.hTranscDerivations _ D _ op hOpSpec (hAnalytic2 Q).differentiableOn).2 _ (hAnalytic2 Q').differentiableOn fun w hw => ?_).imp
      (fun e => (mv _).2 fun y a => ?_) fun e => (mv _).2 fun y a => ?_
    · rw [mul_eq_zero, q, q', ← imp_or]
      exact fun n => mul_eq_zero.1 ((map_mul _ _ _).symm.trans ((mv _).1 h _ (im.le ⟨w, hw, rfl⟩) n))
    · obtain ⟨w, hw, rfl⟩ := im.ge a; exact (q _).1 (e w hw)
    · obtain ⟨w, hw, rfl⟩ := im.ge a; exact (q' _).1 (e w hw)⟩
  have hh : ∀ y : PreservesUpper g r M → ℂ, eval y ((∏ i ∈ U, X (none, i)) * ∏ o, X (o, cc o)) ≠ 0 ↔
      (∀ i ∈ U, y (none, i) ≠ 0) ∧ ∀ o, y (o, cc o) ≠ 0 := fun y => by
    simp only [map_mul, map_prod, eval_X, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.mem_univ, true_imp_iff]
  obtain ⟨y, hy, e⟩ := G.f.hMonomialLift _ _ ((∏ i ∈ U, X (none, i)) * ∏ o, X (o, cc o)) (hFinMod 𝔥 T) A pr rfl
    (exists_nonzero_aeval_mem_prime pr fun j => by
      by_contra! n
      have c0 : co M (Φ w₀) c₀ ≠ 0 := fun e => pr.1 ((Ideal.eq_top_iff_one _).2 ((mv 1).2 fun y a b =>
        ((compare_vanishing_transfer (sub a) b).1 e).elim))
      have := ((k.hRK _ _ F.AlgNumbers _ _ x0 x0).1 c₀ c0 _).2 ⟨j, algebraic_independent_iff_eval_eq_zero.2 fun P o e => by_contra fun p => n P p
        ((mv _).2 fun y a b => (eval_rename j (F.embed2 (co M) c₀ y) P).trans (eval_ratio_vanish_transfer (sub a) b j o e))⟩
      have := r1 _ m₀
      omega)
    (fun y hy h0 => by
      obtain ⟨K, K1, K2, ProductExpansionNormBounds⟩ := local_compact_nhds ((MvPolynomial.continuous_eval _).continuousAt.eventually_ne h0)
      obtain ⟨K', s1, s2, hProper⟩ := b.proper K ProductExpansionNormBounds fun y h =>
        ⟨⟨U, hU, Finset.prod_ne_zero_iff.2 ((hh y).1 (K2 h)).1⟩, fun o => ⟨_, ((hh y).1 (K2 h)).2 o⟩⟩
      have : ∀ y, ∃ p, y ∈ K ∩ A → p ∈ K' ∧ p ∈ orbitSet (degree_closure_realization g r M) (lieLocus 𝔥 T) ∧ ∀ i, co M p i = y i * co M p c₀ := fun y => by
        by_cases h : y ∈ K ∩ A
        swap
        · exact ⟨T, fun a => (h a).elim⟩
        obtain ⟨h, p, hp, rfl⟩ := h
        obtain ⟨γ, hγ, p', hp', rfl⟩ := hProper p hp.1.1 (co M p c₀)⁻¹ (by
          convert h using 1; funext i; exact (div_eq_inv_mul _ _).symm)
        obtain ⟨s, s0, hScalar4⟩ := ((b.mem γ).1 hγ).2 p' (s1 hp')
        refine ⟨p', fun _ => ⟨hp', ⟨γ⁻¹, inv_mem hγ, _, hp.1, (arithmetic_action_inv_apply2 G l (fixes_low_of_mem_level_group l hγ) (s1 hp')).symm⟩, fun i => ?_⟩⟩
        rw [F.embed2, ratio_eq_of_proportional ⟨s, s0, hScalar4⟩, div_mul_cancel₀ _ (right_ne_zero_of_mul (congrFun hScalar4 c₀ ▸ hp.2))]
      choose p hp using this
      have := mem_closure_iff_nhdsWithin_neBot.1 hy
      have u := Ultrafilter.of_le (𝓝[A] y)
      have ev := Eventually.mono (f := Ultrafilter.of (𝓝[A] y)) (p := (· ∈ K ∩ A))
        (u (inter_mem (nhdsWithin_le_nhds K1) self_mem_nhdsWithin)) hp
      obtain ⟨q, hq, t⟩ := s2.ultrafilter_le_nhds ((Ultrafilter.of (𝓝[A] y)).map p)
        (le_principal_iff.2 (ev.mono fun _ h => h.1))
      have hTendsto := fun i => (continuousOn_coordinate b1 M i q (s1 hq)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨t, ev.mono fun _ h => s1 h.1⟩)
      have e : ∀ i, co M q i = y i * co M q c₀ := fun i => tendsto_nhds_unique (hTendsto i)
        (((((continuous_apply i).tendsto y).mono_left (u.trans nhdsWithin_le_nhds)).mul (hTendsto c₀)).congr'
          (ev.mono fun _ h => (h.2.2 i).symm))
      have q0 : co M q c₀ ≠ 0 := fun n => co_ne_zero b (s1 hq) (funext fun i => by rw [e, n, mul_zero]; rfl)
      obtain ⟨γ, hγ, q', hq', rfl⟩ := (l.closureProp g r).2.2 _ 𝔥 T (fun γ => fixes_low_of_mem_level_group l) a q (s1 hq)
        (mem_closure_of_tendsto t (ev.mono fun _ h => h.2.1))
      obtain ⟨s, s0, hScalar4⟩ := ((b.mem γ).1 hγ).2 q' hq'.1
      exact ⟨q', ⟨hq', right_ne_zero_of_mul (congrFun hScalar4 c₀ ▸ q0)⟩, funext fun i => by
        rw [F.embed2, ← ratio_eq_of_proportional ⟨s, s0, hScalar4⟩, e i, mul_div_cancel_right₀ _ q0]⟩)
    (by
      rintro _ ⟨y, hy, rfl⟩ -
      have := hSegment l b1 b ((a.mem_lie_domain_iff_admissible.1 hy.1).left_combined_of_linear_input l) hy.2 (a.mixed_dim_eq_kernel_add_projected l (a.mem_lie_domain_iff_admissible.1 hy.1))
      rwa [a.lie_domain_eq_of_admissible (a.mem_lie_domain_iff_admissible.1 hy.1)] at this)
    _ hVanishEval ((hh _).2 ⟨fun i h => div_ne_zero (Finset.prod_ne_zero_iff.1 xU i h) hc, fun o => div_ne_zero (hcc o) hc⟩)
  refine ⟨y, hy.1, x c₀ / co M y c₀, div_ne_zero hc hy.2, funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, show co M y i / co M y c₀ = _ from congrFun e i, div_mul_cancel₀ _ hc]

include G l in
theorem exists_full_lie_domain : ∃ (𝔭 : Lie (g + r)) (T : CoordinateFamily (g + r)), IsAdmissibleExtension 𝔭 T ∧ lieLocus 𝔭 T = siegelBlockMatrices g r ∧ ∀ A, IsParabolicInfinitesimal A → A ∈ 𝔭 := by
  obtain ⟨𝔭, hp, h⟩ := (l.hMatrixInput g r).2.1
  obtain ⟨τ, hτ⟩ := (G.f.hCoefficientNorm g).2.2.2
  have m := ((l.hSymmetricInput g r).2.1 τ hτ 0 0 isSymm_zero).1
  exact ⟨𝔭, _, (h _ m).1, (h _ m).2.1, fun A => (hp A).2⟩

include G l in
theorem defining_matrix_height_bound2 (blockSumEmbedding : isBoundedMeasurable2) (cl : uniformThetaSelfBound) : DefiningMatrixHeightBound := by
  intro g r M c 𝒯 hg
  classical
  have b := blockSumEmbedding g r M c 𝒯 hg
  obtain ⟨𝔭, T, a, e, -⟩ := exists_full_lie_domain G l (g := g) (r := r)
  obtain ⟨-, -, d, im⟩ := cl g r M c 𝒯 hg 𝔭 T a
  rw [e] at d im
  refine ⟨⟨Finset.univ.filter fun V => ∀ x : PreservesUpper g r M → ℂ, ∏ i ∈ V, x i ≠ 0 → IsAdapted 𝒯 x, fun x h => co_ne_zero b h,
    fun x h => ⟨Finset.univ.filter fun i => co M x i ≠ 0, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun y hy => ?_⟩,
      Finset.prod_ne_zero_iff.2 fun i h => (Finset.mem_filter.1 h).2⟩,
    fun x _ ⟨V, h1, h2⟩ => im x ((Finset.mem_filter.1 h1).2 x h2)⟩, d⟩
  have : ∀ i, co M x i ≠ 0 → y i ≠ 0 := fun i h =>
    Finset.prod_ne_zero_iff.1 hy i (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  obtain ⟨⟨U, hU, h1⟩, h2⟩ := b.off x h
  exact ⟨⟨U, hU, Finset.prod_ne_zero_iff.2 fun i h => this _ (Finset.prod_ne_zero_iff.1 h1 i h)⟩,
    fun o => (h2 o).imp fun _ => this _⟩

end MixedShimura2.C
