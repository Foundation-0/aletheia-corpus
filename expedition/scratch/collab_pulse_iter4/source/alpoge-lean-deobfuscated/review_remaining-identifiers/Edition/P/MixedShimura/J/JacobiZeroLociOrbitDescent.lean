/- Reading edition
States that theta zero loci descend to Jacobi polynomial zero loci, proves invariance of
such zeros under the fixed-vector subgroup, and assembles the mixed transfer statement.
-/

import P.MixedShimura.F.FixedVectorSubgroupOnMixedPoints
import P.MixedShimura.M.MixedTransferStatementDef
import P.MixedShimura.B.BlockParabolicLieAlgebra

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.ProjectiveTransfer
open Matrix Complex Siegel2 MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n : ℕ} {Γ : Subgroup (SubFamily g)} {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (LayeredIndex g M))}

def JacobiZeroLocusStatement (H : FiniteCoords) : Prop := ∀ g n M c 𝒯, Good g M c 𝒯 → ∀ (D : AsympMonotone g (n + 1) M (hENondegenerate2 n)) (Γ : Subgroup (SubFamily g)),
  ∀ h ∈ D.coordForm, ∃ f ∈ jacobiPolynomialFunctions Γ n, ∀ p ∈ univ2 g n, f p = 0 ↔ ∃ γ ∈ baseForm H Γ n, h (signMatrix (ua γ p)) = 0

variable (H : FiniteCoords) {γ : SubFamily (g + (n + 1))} {p q : SiegelFiberTorusPoint g n}
include H
theorem saturation_arithmetic_action_image {r : ℕ} (blockSumEmbedding : ThetaFamilyStructure g r M 𝒯) {γ : SubFamily (g + r)} (a : FixesLowVectors γ) {Z : Set (CoordinateFamily (g + r))} (hDataZ : Z ⊆ siegelBlockMatrices g r) :
    orbitSet (degree_closure_realization g r M) (act2 γ.1 '' Z) = act2 γ.1 '' orbitSet (degree_closure_realization g r M) Z := by
  obtain ⟨S, nm⟩ := blockSumEmbedding.fin
  have pairing2 := fun δ h => ((blockSumEmbedding.mem δ).1 h).1
  ext T
  constructor
  · rintro ⟨δ, h, _, ⟨z, hz, rfl⟩, rfl⟩
    have k := (nm _ (FixesLowVectors.inv2 a)).1 δ h
    refine ⟨_, ⟨_, k, z, hz, rfl⟩, ?_⟩
    rw [← H.action_mul_apply3 (pairing2 _ k) a (hDataZ hz), ← H.action_mul_apply3 a (pairing2 δ h) (hDataZ hz)]
    congr 2
    group
  · rintro ⟨_, ⟨δ, h, z, hz, rfl⟩, rfl⟩
    have k := (nm γ a).1 δ h
    refine ⟨_, k, _, ⟨z, hz, rfl⟩, ?_⟩
    rw [← H.action_mul_apply3 a (pairing2 _ k) (hDataZ hz), ← H.action_mul_apply3 (pairing2 δ h) a (hDataZ hz), inv_mul_cancel_right]

variable (hRegimeBound : JacobiRealModelStatement)
include hRegimeBound
theorem jacobiPoly_zero_invariant {f : SiegelFiberTorusPoint g n → ℂ} (hf : f ∈ jacobiPolynomialFunctions Γ n) (a : γ ∈ baseForm H Γ n) (h : p ∈ univ2 g n) (z : f p = 0) :
    f (ua γ p) = 0 := by
  obtain ⟨k, m, s, u, hu, rfl⟩ := hf
  obtain ⟨τ, hτ, v, y, -, rfl⟩ := exists_standard_form_of_mem hRegimeBound h
  obtain ⟨γ₀, b, l, x, d⟩ := levelSet2 H a
  rw [actOnMixedPoint_of_decomp H d hτ]
  have e : ∀ α ∈ s, twistedJacobiFunction m (u α) (act2 γ₀.1 τ) (toR (intToRat γ₀.1) *ᵥ v + fun i => (l i : ℝ)) = _ * (_ * twistedJacobiFunction m (u α) τ v) :=
    fun α hα => by
      obtain ⟨-, hCoverProp, hStabProp, -⟩ := ((hRegimeBound g).2 Γ k m (u α)).1 (hu α hα)
      exact (hStabProp _ (CongruenceAndGaloisLifting.arithmeticAction_mem_of_terms H.routing_lower_bound γ₀ hτ) _ l).trans (congrArg _ (hCoverProp γ₀ b τ hτ v))
  simp only [twistedJacobiFunction] at e z ⊢
  generalize (toR (intToRat γ₀.1) *ᵥ v + fun i => (l i : ℝ)) = w at e ⊢
  have e0 : hIdem4 (-(m * jacobiPhase (act2 γ₀.1 τ) w)) ≠ 0 := exp_ne_zero _
  refine (mul_eq_zero.1 ?_).resolve_right e0
  rw [Finset.sum_mul, ← mul_zero (hIdem4 (m * ((fun i => (l i : ℝ)) ⬝ᵥ J (Fin g) ℝ *ᵥ toR (intToRat γ₀.1) *ᵥ v : ℝ)) *
    (den γ₀.1 τ).det ^ k * hIdem4 (-(m * jacobiPhase τ v))), ← z, Finset.mul_sum]
  exact Finset.sum_congr rfl fun α hα => by linear_combination (∏ j, y j ^ α j) * e α hα

variable (hGridInvariance : MumfordTateAlgebraStatement) (blockSumEmbedding : ThetaFamilyStructure g (n + 1) M 𝒯) (D : AsympMonotone g (n + 1) M (hENondegenerate2 n))
include hGridInvariance blockSumEmbedding
theorem upperSet_chartData_eq_closure {Y : Set (SiegelFiberTorusPoint g n)} (hY : Y ⊆ univ2 g n) : up (siegelBlockMatrices g (n + 1)) D.θ signMatrix Y =
    orbitSet (degree_closure_realization g (n + 1) M) {T | ∃ p ∈ Y, ∃ t, T = signMatrix p + firstDiagonalShift g n t} := by
  ext T
  constructor
  · rintro ⟨h, p, hp, e⟩
    obtain ⟨δ, a, t, e⟩ := (theta_rel_iff_exists_group_slot H hGridInvariance D (lift_mem_and_project_lift H hRegimeBound (hY hp)).1 h).1 e
    exact ⟨δ, a, _, ⟨p, hp, t, rfl⟩, e⟩
  · rintro ⟨δ, a, _, ⟨p, hp, t, rfl⟩, rfl⟩
    have m := (lift_mem_and_project_lift H hRegimeBound (hY hp)).1
    have m' := H.arithmetic_action_mem ((blockSumEmbedding.mem δ).1 a).1 (add_slot_mem_domain H m t)
    exact ⟨m', p, hp, (theta_rel_iff_exists_group_slot H hGridInvariance D m m').2 ⟨δ, a, t, rfl⟩⟩

theorem upperSet_action_image (a : γ ∈ baseForm H Γ n) {Y : Set (SiegelFiberTorusPoint g n)} (hY : Y ⊆ univ2 g n) :
    up (siegelBlockMatrices g (n + 1)) D.θ signMatrix (ua γ '' Y) = act2 γ.1 '' up (siegelBlockMatrices g (n + 1)) D.θ signMatrix Y := by
  rw [upperSet_chartData_eq_closure H hRegimeBound hGridInvariance blockSumEmbedding D hY, upperSet_chartData_eq_closure H hRegimeBound hGridInvariance blockSumEmbedding D (by rintro _ ⟨p, hp, rfl⟩; exact (action_mem_and_exists_diagonal_shift H hRegimeBound a (hY hp)).1),
    ← saturation_arithmetic_action_image H blockSumEmbedding a.1.1 (by rintro _ ⟨p, hp, t, rfl⟩; exact add_slot_mem_domain H (lift_mem_and_project_lift H hRegimeBound (hY hp)).1 t)]
  have k : ∀ p ∈ Y, ∃ u, ∀ t, signMatrix (ua γ p) + firstDiagonalShift g n t = act2 γ.1 (signMatrix p + firstDiagonalShift g n (u + t)) := fun p hp => by
    have m := (lift_mem_and_project_lift H hRegimeBound (hY hp)).1
    exact (action_mem_and_exists_diagonal_shift H hRegimeBound a (hY hp)).2.imp fun u e t => by rw [e, ← action_add_slot_of_fixesLow H a.1.1 (add_slot_mem_domain H m u), add_slot_add_slot H m]
  congr 1
  ext T
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, t, rfl⟩
    obtain ⟨u, e⟩ := k p hp
    exact ⟨_, ⟨p, hp, _, rfl⟩, (e t).symm⟩
  · rintro ⟨_, ⟨p, hp, t, rfl⟩, rfl⟩
    obtain ⟨u, e⟩ := k p hp
    exact ⟨_, ⟨p, hp, rfl⟩, t - u, by rw [e, add_sub_cancel]⟩

theorem exists_fixedTorus_of_theta_rel (b1 : hBOne) (hΓ : ∀ γ₀ : SubFamily g, CongruentMod (2 * M) γ₀.1 1 → γ₀ ∈ Γ) (hp : p ∈ univ2 g n) (hq : q ∈ univ2 g n)
    (h : NonzeroScalarProportional (D.θ (signMatrix p)) (D.θ (signMatrix q))) : ∃ γ ∈ baseForm H Γ n, q = ua γ p := by
  obtain ⟨δ, a, t, e⟩ := (theta_rel_iff_exists_group_slot H hGridInvariance D (lift_mem_and_project_lift H hRegimeBound hp).1 (lift_mem_and_project_lift H hRegimeBound hq).1).1 h
  obtain ⟨τ, hτ, v, y, hy, rfl⟩ := exists_standard_form_of_mem hRegimeBound hp
  obtain ⟨τ', hτ', v', y', hy', rfl⟩ := exists_standard_form_of_mem hRegimeBound hq
  obtain ⟨pairing2, pr⟩ := (blockSumEmbedding.mem δ).1 a
  obtain ⟨γ₀, b, κ, d⟩ := H.exists_scaled_trace_projection pairing2
  rw [embedPoint_eq_pointToModel, embedPoint_eq_pointToModel, firstDiagonalShift, ← H.point_to_model_add_corner hτ _ (logDiag_add_corner_isSymm y _), add_assoc, ← add_smul] at e
  obtain ⟨s, -, hs⟩ := pr _ (H.mem_hom_iff_intertwines hτ (firstColumnMatrix n v) (logDiag_add_corner_isSymm y (jacobiPhase τ v + t)))
  rw [← e] at hs
  obtain ⟨x, hx⟩ := (blockSumEmbedding.off _ (H.mem_hom_iff_intertwines hτ' (firstColumnMatrix n v') (logDiag_add_corner_isSymm y' (jacobiPhase τ' v')))).2 none
  obtain rfl : y' = y := funext fun j => mul_left_cancel₀ hx (by
    rw [← coord_diagSlot_eq_mul H b1 hτ' v' hy', hs, Pi.smul_apply, Pi.smul_apply, coord_diagSlot_eq_mul H b1 hτ v hy, smul_mul_assoc])
  rw [H.action_on_grid_components hτ _ (logDiag_add_corner_isSymm y' _) d] at e
  have hyPolar := (logDiag_add_corner_isSymm y' (jacobiPhase τ v + t)).add (complexify_isSymm (H.shift_isSymm (intToRat γ₀.1) (hBoxCompat b) d.hyPolar (firstColumnMatrix n v)))
  have e1 := congrArg tau2 e
  have e2 := congrArg lowerUnit e
  rw [H.tau_point_to_model hτ' _ (logDiag_add_corner_isSymm y' _), H.tau_point_to_model (CongruenceAndGaloisLifting.arithmeticAction_mem_of_terms H.routing_lower_bound γ₀ hτ) _ hyPolar] at e1
  rw [H.lowerUnit_pointToModel hτ' _ (logDiag_add_corner_isSymm y' _), H.lowerUnit_pointToModel (CongruenceAndGaloisLifting.arithmeticAction_mem_of_terms H.routing_lower_bound γ₀ hτ) _ hyPolar, mul_colEmbed] at e2
  obtain ⟨γ, u, w⟩ := exists_lift_first_column (n := n) H (hΓ γ₀ (H.base_block_eq_of_lift d ▸ (blockSumEmbedding.hLiftCongr δ a).1.resolve_right fun c => n.succ_ne_zero c.1))
    fun i => b i 0
  refine ⟨γ, u, ?_⟩
  rw [actOnMixedPoint_of_decomp H w hτ, e1, show v' = toR (intToRat γ₀.1) *ᵥ v + fun i => (b i 0 : ℝ) from funext fun i => by
    simpa [firstColumnMatrix, realMatrix, hBoxCompat] using congrFun (congrFun e2 i) 0]

omit blockSumEmbedding in
theorem mixed_transfer_of_inputs (hAtZero3 : AuxiliaryResults15) (hNonEmptyStep : ConjugationTransportStatement) (tr : ProjectedTransportBound) (b1 : hBOne) (go : unipotentGrowth) (hb : isBoundedMeasurable2) (mu' : ThetaModelExistence) (quadratic_limit_of_bounded_defect : MonomialCoordinateCompatibility) (al : ThetaModelSpecStatement)
    (hSpecial3 : ClosedZeroLocusOfGrowthBound) (mixed_chart_statement_of_inputs : SpecialSetClassification) (f2 : JacobiZeroLocusStatement H) : MixedTransferStatement := by
  rintro z g n Γ ⟨N, hNPos, hN⟩
  obtain ⟨M₀, p₀, h⟩ := (((go g).conj2 (mu' g)).conj2 (al g)).conj2 (z g)
  have hNDvd : N ∣ M₀ * N := Dvd.intro_left M₀ rfl
  obtain ⟨⟨⟨⟨c, 𝒯, G⟩, mu'⟩, al⟩, z⟩ := h _ (Nat.mul_pos p₀ hNPos) (Dvd.intro N rfl)
  generalize M₀ * N = M at *
  obtain ⟨D⟩ := mu' (n + 1) (hENondegenerate2 n) cornerLine_isSymm
  have blockSumEmbedding := hb g (n + 1) M c 𝒯 G
  obtain ⟨sp, hSpSpec⟩ := al _ _ D
  obtain ⟨u1, 𝔥, T, v1, v2, v3, hTSpec⟩ := mixed_chart_statement_of_inputs g n M c 𝒯 G D
  have hPredMem := fun p (h : p ∈ univ2 g n) => (lift_mem_and_project_lift H hRegimeBound h).1
  have hPairProp := fun p (a : p ∈ univ2 g n) q (b : q ∈ univ2 g n) =>
    exists_fixedTorus_of_theta_rel (Γ := Γ) H hRegimeBound hGridInvariance blockSumEmbedding D b1 (fun γ₀ h => hN γ₀ (CongruenceAndGaloisLifting.matrix_congr_of_dvd (hNDvd.mul_left 2) h)) a b
  have hl : ∀ Y ⊆ univ2 g n, ∀ Y' ⊆ univ2 g n, up (siegelBlockMatrices g (n + 1)) D.θ signMatrix Y = up (siegelBlockMatrices g (n + 1)) D.θ signMatrix Y' →
      hull2 (jacobiOrbitRel Γ) Y ⊆ hull2 (jacobiOrbitRel Γ) Y' := by
    rintro Y a Y' b e q ⟨p, hp, k⟩
    obtain ⟨γ, x, rfl⟩ := (jacobiOrbitRel_iff_exists_fixedTorus H hRegimeBound (a hp)).1 k
    obtain ⟨-, p', hp', k⟩ := e.subset ⟨hPredMem p (a hp), p, hp, proportional_refl _⟩
    obtain ⟨δ, y, rfl⟩ := hPairProp p' (b hp') p (a hp) k
    exact ⟨p', hp', (jacobiOrbitRel_iff_exists_fixedTorus H hRegimeBound (b hp')).2 ⟨_, mul_mem x y, (actOnMixedPoint_mul H hRegimeBound y x (b hp')).symm⟩⟩
  have dX : ∀ 𝔥 B v₀ L w₀, chartData2 𝔥 B v₀ L w₀ ⊆ univ2 g n := fun 𝔥 B v₀ L w₀ p ⟨a, _, w, _, e⟩ =>
    ⟨a.1, fun j => (congrFun e j).trans_ne (exp_ne_zero _)⟩
  refine fin hAtZero3.hNSucc hAtZero3.hApproxQuadForm hAtZero3.hBinaryInput hAtZero3.hFieldStep2 tr (a := ua) (Γ := baseForm H Γ n) (σ := signMatrix) (θ := D.θ)
    (hAtZero3.hFieldInput _ _ _ _ _ D.model).1 (hAtZero3.hDyadicTheta _ _ _ _ _ _ _ _ _ D.model sp).1 (fun V h => z _ _ D V h trivial) D.model.ne
    hPredMem ⟨𝔥, T, v1, v2, v3⟩ ?_
    (fun p a => ⟨by rw [ua, CongruenceAndGaloisLifting.arithmeticAction_one_apply H.routing_lower_bound, (lift_mem_and_project_lift H hRegimeBound a).2], fun γ b => ⟨(action_mem_and_exists_diagonal_shift H hRegimeBound b a).1,
      fun δ d => actOnMixedPoint_mul H hRegimeBound b d a⟩⟩) (fun p a q => jacobiOrbitRel_iff_exists_fixedTorus H hRegimeBound a) (fun γ a W cl => ?_) ?_ hPairProp
    (fun f hf => ⟨zeroLocus_jacobiPoly_closed H hAtZero3.hThetaExtension hGridInvariance b1 hSpecial3 quadratic_limit_of_bounded_defect hRegimeBound G blockSumEmbedding D hNPos hN hNDvd hf, fun γ a p b => jacobiPoly_zero_invariant H hRegimeBound hf a b⟩) (f2 g n M c 𝒯 G D Γ)
    {Y | Y ⊆ univ2 g n ∧ D.SpecialSet2 (up (siegelBlockMatrices g (n + 1)) D.θ signMatrix Y)} ?_ (fun S => ⟨?_, ?_⟩) fun S' s => ⟨fun h => ?_, ?_⟩
  · have := hSpSpec 𝔥 T v1 v2
    rw [show Module.finrank ℚ (hENondegenerate2 n) = 1 from finrank_span_singleton fun e => by
      simpa using congrFun (congrFun e 0) 0, hTSpec, ← v3] at this
    exact Nat.succ_injective this
  · have k : F.Closed2 (siegelBlockMatrices g (n + 1)) D.coordForm {T ∈ siegelBlockMatrices g (n + 1) | act2 γ.1 T ∈ W} :=
      closed_of_separating_functions (fun _ h => h.1) fun T t hCover => by
        obtain ⟨f', x, y, w⟩ := exists_separator_of_closed cl (H.arithmetic_action_mem a.1.1 t) fun c => hCover ⟨t, c⟩
        obtain ⟨f, x', e⟩ := ((quadratic_limit_of_bounded_defect g _ M c 𝒯 G _ D).2.2 γ a.1.1).bwd f' x
        exact ⟨f, x', fun q hq => (e q _ ⟨hq.1, rfl⟩).2 (y _ hq.2), fun c => w ((e T _ ⟨t, rfl⟩).1 c)⟩
    convert dropUnit hPredMem k using 1
    refine Set.ext fun p => and_congr_right fun hp => ?_
    obtain ⟨x, t, e⟩ := action_mem_and_exists_diagonal_shift H hRegimeBound a hp
    have m := H.arithmetic_action_mem a.1.1 (hPredMem p hp)
    exact (mem_closed_of_proportional cl m (hPredMem _ x) ((theta_rel_iff_exists_group_slot H hGridInvariance D m (hPredMem _ x)).2 ⟨1, one_mem _, t, by
      rw [CongruenceAndGaloisLifting.arithmeticAction_one_apply H.routing_lower_bound, e, action_add_slot_of_fixesLow H a.1.1 (hPredMem p hp)]⟩)).trans (and_iff_right (hPredMem p hp)).symm
  · obtain ⟨S, nm⟩ := blockSumEmbedding.fin
    obtain ⟨S', x, y⟩ := exists_finite_coset_reps_in_subgroup (Γ := baseForm H Γ n) (Γ₁ := degree_closure_realization g (n + 1) M) S.finite_toSet fun γ a =>
      (nm γ a.1.1).2.imp fun _ h => ⟨h.1, h.2.2⟩
    refine ⟨S', x, fun γ a => (y γ a).imp fun γ' h => ⟨h.1, h.2.1, fun p hp => ?_⟩⟩
    obtain ⟨w, e⟩ := action_mem_and_exists_diagonal_shift H hRegimeBound (mul_mem (inv_mem h.2.1) a) hp
    exact (theta_rel_iff_exists_group_slot H hGridInvariance D (hPredMem p hp) (hPredMem _ w)).2 ⟨_, h.2.2, e⟩
  · rintro Y ⟨hY, 𝔨, T', a, b, e⟩
    refine ⟨hY, fun γ x => ⟨by rintro _ ⟨p, hp, rfl⟩; exact (action_mem_and_exists_diagonal_shift H hRegimeBound x (hY hp)).1, ?_⟩⟩
    have hGammaMem := ((H.rho_inv_mul_rho g _).2.2.1 γ x.1.1).1
    obtain ⟨kPrime, j⟩ := ParabolicLieAlgebraBounds.exists_conj_image (ParabolicLieAlgebraBounds.det_isUnit_of_lowFixing hGammaMem) 𝔨
    obtain ⟨-, hAdjoint, -, hStep2⟩ := hNonEmptyStep g _ _ hGammaMem
    obtain ⟨-, hLower, hWeightedMul, -⟩ := (hStep2 𝔨 kPrime j).2.2 T' a.1
    refine ⟨kPrime, _, hLower a, (ParabolicLieAlgebraBounds.conj_le_iff (ParabolicLieAlgebraBounds.det_isUnit_of_lowFixing hGammaMem) (hAdjoint _) j).1 b, ?_⟩
    rw [upperSet_action_image H hRegimeBound hGridInvariance blockSumEmbedding D x hY, e, ← saturation_arithmetic_action_image H blockSumEmbedding x.1.1 fun _ h => h.1, ← hWeightedMul,
      show act2 γ.1 = rationalSymplecticAction (intToRat γ.1) from funext (arithmetic_action_of_mem _)]
  · rintro ⟨𝔨, B, v₀, L, w₀, a, b, e⟩
    exact ⟨chartData2 𝔨 B v₀ L w₀, ⟨dX _ _ _ _ _, ((u1 _).2 ⟨𝔨, B, v₀, L, w₀, a, b, rfl⟩).2⟩, e⟩
  · rintro ⟨Y, ⟨hY, s⟩, rfl⟩
    obtain ⟨𝔨, B, v₀, L, w₀, a, b, e⟩ := (u1 (up (siegelBlockMatrices g (n + 1)) D.θ signMatrix Y)).1
      ⟨fun _ ⟨t, p, hp, k⟩ => ⟨t, p, hY hp, k⟩, s⟩
    exact ⟨𝔨, B, v₀, L, w₀, a, b, (hl _ hY _ (dX _ _ _ _ _) e).antisymm (hl _ (dX _ _ _ _ _) _ hY e.symm)⟩
  · have e := up_preimage_eq_of_subset hPredMem (sp.sub S' h).1.1 s
    exact ⟨_, ⟨fun _ h => h.1, e.symm ▸ h⟩, e.symm⟩
  · rintro ⟨Y, h, rfl⟩
    exact h.2

end MixedShimura2.ProjectiveTransfer
