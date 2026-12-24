/- Reading edition
Shows derivations on ultrapower germs kill constant roots of unity, checks a root-of-unity
power identity, and assembles auxiliary hypotheses into the final statement.
-/

import P.MixedShimura.P.ProductSiegelImaginaryPartBounds
import P.MixedShimura.U.UltraproductDerivationAnalyticArcs
import P.MixedShimura.B.BlockDiagonalProductEmbeddings
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2
open Matrix Complex Filter Topology Siegel2
open Siegel2.AnalyticUniformization (Point3 sym upperTriangularCoords)
open MvPolynomial (X aeval rename)

theorem derivation_root_of_unity_eq_zero2 {𝒰 : Ultrafilter ℕ} (δ : Derivation ℤ (Germ (𝒰 : Filter ℕ) ℂ) (Germ (𝒰 : Filter ℕ) ℂ)) {ζ : ℂ} {n : ℕ}
    (h : ζ ^ (n + 1) = 1) : δ (fun _ => ζ : ℕ → ℂ) = 0 := by
  let G := hgZero2 𝒰 fun _ => RingHom.id ℂ
  have a1 := δ.leibniz_pow (G ζ) (n + 1)
  rw [← map_pow, h, map_one, Derivation.map_one_eq_zero, nsmul_eq_mul, smul_eq_mul, ← mul_assoc, ← map_pow,
    ← map_natCast G, ← map_mul] at a1
  refine (mul_eq_zero.1 a1.symm).resolve_left ((_root_.map_ne_zero G).2 (mul_ne_zero (Nat.cast_ne_zero.2 n.succ_ne_zero)
    (pow_ne_zero _ ?_)))
  rintro rfl
  simp at h

theorem root_of_unity_pow_eq_one {M : ℕ} (M0 : 0 < M) : Special2.seq2 M ^ (8 * M ^ 2 - 1 + 1) = 1 := by
  have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  rw [Nat.sub_add_cancel (show 0 < 8 * M ^ 2 by positivity), Special2.seq2, ex, ← Complex.exp_nat_mul]
  refine Eq.trans (congrArg exp ?_) Complex.exp_two_pi_mul_I
  push_cast
  field_simp

theorem final_statement_of_inputs3 (routing_lower_bound : GramDeterminantBounds) (hSum8 : AnalyticUniformization.hLambdaBounds) (hAuxInput12 : AnalyticUniformization.ActionCocycleIdentities) (hStep53 : AnalyticUniformization.hJCube) (c0 : AnalyticUniformization.ArithmeticComputability) (ci : AnalyticUniformization.InverseFunctionTheorem2) (dq : uniformHeightOrSubspace.galoisClosedDescent) (rho_inv_mul_rho : JacobiGroupLiftStatement)
    (base_ad_cube_mul_vec : MixedCoordinateStatement) (hPullCompat : MumfordTateAlgebraStatement) (b1 : hBOne) (good : unipotentGrowth) (hBound44 : isBoundedMeasurable2) (gc : GaloisTransportExists) (cl : uniformThetaSelfBound) : GaloisEquivarianceOfCharpoly := by
  intro g
  obtain ⟨M₀, h₀, hM⟩ := good g
  refine ⟨M₀, h₀, fun M M0 hd r 𝒰 T hTAux δ hT h1 h2 => ?_⟩
  obtain ⟨c', 𝒯, hActivity⟩ := hM M M0 hd
  have b := hBound44 g r M c' 𝒯 hActivity
  have U := UniformizationLift.wittVariables routing_lower_bound hSum8 hStep53 rho_inv_mul_rho base_ad_cube_mul_vec b1 b
  obtain ⟨𝔭, -, hp⟩ := (hPullCompat g r).2.1
  obtain ⟨c₀, hc₀⟩ := Ultrafilter.eventually_exists_iff.1
    (Eventually.of_forall (f := (𝒰 : Filter ℕ)) fun m => (b.off _ (hT m)).2 none)
  obtain ⟨𝓔, hEquations, E2⟩ := UniformizationLift.exists_equations_for_affine_chart dq (Y := siegelBlockMatrices g r) (θ := MixedShimura2.co M) (ζ := Special2.seq2 M)
    (O := fun x => IsAdapted 𝒯 x) (fun x o => (hp _ (hT 0)).2.1 ▸
      (cl g r M c' 𝒯 hActivity 𝔭 _ (hp _ (hT 0)).1).2.2.2 x o) (fun σ u p v => (gc g r M hActivity.grading_rep.1 hActivity.is_galois_of_algebraic_alg_closed σ (by
        rw [IsKeyConsistent.thetaComparison_eq_pow_four, map_pow]; exact congrArg (· ^ 4) u) p v).imp fun _ w => w.elim fun _ w => w.2) (none, c₀)
  have hz : δ (fun _ => Special2.seq2 M : ℕ → ℂ) = 0 := derivation_root_of_unity_eq_zero2 δ (root_of_unity_pow_eq_one M0)
  have hEventuallyNonzero : ∀ᶠ m in (𝒰 : Filter ℕ), ∀ k, MixedShimura2.co M (T m) k ≠ 0 → ∀ᶠ m' in (𝒰 : Filter ℕ), MixedShimura2.co M (T m') k ≠ 0 :=
    eventually_all.2 fun k => (𝒰.em fun m => MixedShimura2.co M (T m) k ≠ 0).elim (fun h => .of_forall fun _ _ => h)
      fun h => h.mono fun _ a a' => absurd a' a
  filter_upwards [hc₀, hEventuallyNonzero, eventually_exists_analytic_arc (δ := δ) c0 (fun m (o : Option (PreservesUpper g r M × PreservesUpper g r M)) => o.elim (Special2.seq2 M) (coordinateRatio (MixedShimura2.co M (T m))))
    (fun m o => o.elim 0 (hTAux m)) {none} (by rintro (_ | j); exacts [hz, h1 j]) (by rintro _ rfl m; rfl)]
    with m n0 pm ⟨x, x1, scaled_C_zero_add_beta_le_C_zero_aux, hDeriv18, hEventually26, hAgree7⟩
  have hSymChart : sym (upperTriangularCoords (T m)) = T m := IsKeyConsistent.sym_of_isSymm (hT m).1
  have v0 : upperTriangularCoords (T m) ∈ {v : Point3 (g + r) | sym v ∈ siegelBlockMatrices g r} := show sym _ ∈ siegelBlockMatrices g r by rw [hSymChart]; exact hT m
  let y : ℂ → PreservesUpper g r M → ℂ := fun s k => x s (some (k, (none, c₀)))
  have xa := analyticAt_pi_iff.1 x1
  have hYAnalytic : AnalyticAt ℂ y 0 := analyticAt_pi_iff.2 fun k => xa _
  have hYZeroCoords : ∀ k, y 0 k = MixedShimura2.co M (T m) k / MixedShimura2.co M (T m) (none, c₀) := fun k => congrFun scaled_C_zero_add_beta_le_C_zero_aux _
  have on : UniformizationLift.IsChartPreimage {v : Point3 (g + r) | sym v ∈ siegelBlockMatrices g r} (fun v => MixedShimura2.co M (sym v)) (none, c₀) (upperTriangularCoords (T m)) (y 0) :=
    ⟨v0, by simpa only [hSymChart] using n0, funext fun k => by simp only [F.embed2, hSymChart, hYZeroCoords]⟩
  obtain ⟨ψ, hFirstThetaCoord, hSecondThetaCoord, hThetaPairCoords⟩ := U.lift ci hAuxInput12 on
  have hPsiYZero : ψ (y 0) = upperTriangularCoords (T m) := on.2.2 ▸ hSecondThetaCoord.self_of_nhds
  have ne : ∀ k, MixedShimura2.co M (T m) k ≠ 0 → ∀ᶠ s in 𝓝 0, y s k ≠ 0 := fun k hk =>
    (xa _).continuousAt.eventually_ne ((hYZeroCoords k).trans_ne (div_ne_zero hk n0))
  have off : ∀ᶠ s in 𝓝 0, IsAdapted 𝒯 (y s) := by
    obtain ⟨⟨V, hV, a1⟩, a2⟩ := b.off _ (hT m)
    choose c hc using a2
    filter_upwards [V.eventually_all.2 fun c hc => ne _ (Finset.prod_ne_zero_iff.1 a1 c hc),
      eventually_all.2 fun o => ne _ (hc o)] with s s1 s2
    exact ⟨⟨V, hV, Finset.prod_ne_zero_iff.2 s1⟩, fun o => ⟨c o, s2 o⟩⟩
  have hEventuallyEvalZero : ∀ᶠ s in 𝓝 0, ∀ f ∈ 𝓔, aeval (x s) (rename (Option.map (·, (none, c₀))) f) = 0 :=
    𝓔.eventually_all.2 fun f hf => hAgree7 _ (hc₀.mono fun m' hm' => by
      rw [MvPolynomial.aeval_rename, ← hEquations _ (hT m') hm' f hf]
      congr 2
      funext o; cases o <;> rfl)
  have hEventuallyChart : ∀ᶠ s in 𝓝 0, UniformizationLift.IsChartPreimage {v : Point3 (g + r) | sym v ∈ siegelBlockMatrices g r} (fun v => MixedShimura2.co M (sym v)) (none, c₀) (ψ (y s)) (y s) := by
    filter_upwards [off, hEventuallyEvalZero, hEventually26, hYAnalytic.continuousAt.eventually hThetaPairCoords] with s s1 s2 mulVec_eq_zero_of_det_ne_zero hFrame6
    obtain ⟨τ, t1, t2, hTauCoords⟩ := E2 (y s) (fun f hf => by
      rw [← s2 f hf, MvPolynomial.aeval_rename]
      congr 2
      funext o
      cases o
      exacts [(mulVec_eq_zero_of_det_ne_zero none rfl).symm, rfl]) s1
    have := IsKeyConsistent.sym_of_isSymm t1.1
    exact hFrame6 ⟨upperTriangularCoords τ, show sym _ ∈ siegelBlockMatrices g r by rwa [this], by simpa only [this] using t2,
      funext fun k => by simpa only [F.embed2, this] using congrFun hTauCoords k⟩
  obtain ⟨w, hw⟩ : ∃ w, HasDerivAt (fun s => ψ (y s)) w 0 := ⟨_, (hFirstThetaCoord.comp hYAnalytic).differentiableAt.hasDerivAt⟩
  have ln : HasDerivAt (fun s : ℂ => upperTriangularCoords (T m) + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add (upperTriangularCoords (T m))
  have sl : ∀ s : ℂ, sym (upperTriangularCoords (T m) + s • w) = T m + s • sym w := fun s =>
    ((IsKeyConsistent.symmetrizeMap _).map_add _ _).trans (congrArg₂ (· + ·) hSymChart ((IsKeyConsistent.symmetrizeMap _).map_smul _ _))
  have hCoordAnalytic := analyticAt_pi_iff.1 (U.hAnalytic2 _ v0)
  have main : ∀ j : PreservesUpper g r M × PreservesUpper g r M, MixedShimura2.co M (T m) j.2 ≠ 0 →
      HasDerivAt (fun s : ℂ => coordinateRatio (MixedShimura2.co M (T m + s • sym w)) j) (hTAux m j) 0 := fun j hj => by
    have a1 := ((hCoordAnalytic j.1).fun_div (hCoordAnalytic j.2) (by simpa only [hSymChart] using hj)).differentiableAt.hasFDerivAt
    have a2 := a1.comp_hasDerivAt_of_eq 0 hw hPsiYZero.symm
    have a3 := a1.comp_hasDerivAt_of_eq 0 ln (by simp)
    have hCoordDeriv : HasDerivAt (fun s => x s (some j)) (hTAux m j) 0 := hasDerivAt_pi.1 hDeriv18 (some j)
    rw [← (a2.congr_of_eventuallyEq ?_).unique hCoordDeriv]
    · simp only [Function.comp_def, sl] at a3
      exact a3
    filter_upwards [hEventuallyChart, ne _ hj, hAgree7 (X (some j) * X (some (j.2, (none, c₀))) - X (some (j.1, (none, c₀))))
      ((pm _ hj).mono fun m' hm' => by
        simp only [map_sub, map_mul, MvPolynomial.aeval_X, Option.elim, coordinateRatio]
        rw [div_mul_div_cancel₀ hm', sub_self])] with s s1 s2 mulVec_eq_zero_of_det_ne_zero
    simp only [map_sub, map_mul, MvPolynomial.aeval_X] at mulVec_eq_zero_of_det_ne_zero
    show _ = MixedShimura2.co M (sym (ψ (y s))) j.1 / MixedShimura2.co M (sym (ψ (y s))) j.2
    rw [congrFun s1.eq j.1, congrFun s1.eq j.2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      mul_div_mul_left _ _ s1.2.1, eq_div_iff s2]
    exact sub_eq_zero.1 mulVec_eq_zero_of_det_ne_zero
  refine ⟨sym w, sym_is_symm2 w, ?_, main⟩
  have d0 := (hCoordAnalytic (none, c₀)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 ln (by simp)
  simp only [Function.comp_def, sl] at d0
  generalize fderiv ℂ (fun v => MixedShimura2.co M (sym v) (none, c₀)) (upperTriangularCoords (T m)) w = D at d0
  refine hActivity.base.theta_tangent_eq_zero_of_proportional (tau2 (T m)) (hT m).2 _ (D / MixedShimura2.co M (T m) (none, c₀)) ((sym_is_symm2 w).submatrix _) fun i => ?_
  have a1 := (main ((none, i), (none, c₀)) n0).fun_mul d0
  rw [h2, zero_mul, zero_add, zero_smul, add_zero] at a1
  rw [← (((b1 g r).1 _ (hT m)).2.2.2 M (none, i)).2, div_mul_comm]
  refine HasDerivAt.deriv (a1.congr_of_eventuallyEq ?_)
  filter_upwards [ln.continuousAt.eventually_mem (U.op.mem_nhds (by simpa using v0)),
    d0.continuousAt.eventually_ne (by simpa using n0)] with s s1 s2
  have mulVec_eq_zero_of_det_ne_zero : T m + s • sym w ∈ siegelBlockMatrices g r := sl s ▸ s1
  rw [coordinateRatio, div_mul_cancel₀ _ s2, (((b1 g r).1 _ mulVec_eq_zero_of_det_ne_zero).2.2.2 M (none, i)).2]
  rfl

end MixedShimura2.Special2
