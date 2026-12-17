/- Reading edition
Shows symmetric corner shifts preserve the domain and rescale coordinates by quadratic
exponentials, lift matrices fix low vectors and preserve tangent ranks, and assembles a
Taylor domination statement from inputs.
-/

import P.MixedShimura.E.ExponentialAlgebraicSetAndCountability

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.C
open Matrix Complex Siegel2 Filter Topology MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem cornerHull_bot_eq_partner (T : CoordinateFamily (g + r)) : specialHull ⊥ T = partner T :=
  sup_eq_left.2 (LieSubalgebra.lieSpan_le.2 (by rintro _ ⟨S, h, rfl⟩; simp [(Submodule.mem_bot ℚ).1 h]))
theorem point_to_model_add_eq_add_grid_corner (τ : CoordinateFamily g) (v : IsPowerProductForm g r ℝ) (s S : CoordinateFamily r) : point2 τ v (S + s) = point2 τ v s + idempotent_combination_mul g S := by
  ext i j
  simp only [point2, idempotent_combination_mul, reindex_apply, submatrix_apply, Matrix.add_apply]
  rcases finSumFinEquiv.symm i with a | a <;> rcases finSumFinEquiv.symm j with b | b <;> simp
  ring
theorem tau_point_to_model (τ : CoordinateFamily g) (v : IsPowerProductForm g r ℝ) (s : CoordinateFamily r) : tau2 (point2 τ v s) = τ := by ext i j; simp [tau2, point2]
theorem isSymm_of_mem_span2 {U : Sub r} (h : ∀ S ∈ U, S.IsSymm) {S : CoordinateFamily r} (m : S ∈ baseChangeSubmodule ℂ U) : S.IsSymm := by
  induction m using Submodule.span_induction with
  | mem x hx => obtain ⟨A, a, rfl⟩ := hx; exact (h A a).map _
  | zero => exact isSymm_zero
  | add x y _ _ a b => exact a.add b
  | smul c x _ a => exact a.smul c
theorem exists_representation_and_projection : IsInfinitesimallySymplectic (0 : MatrixFamily g ℚ) := by simp [IsInfinitesimallySymplectic]
def selectCoordinateBlock (S : CoordinateFamily r) (o : UpperIndex r) : ℂ := (fun j => (pairIndicator o j : ℂ)) ⬝ᵥ S *ᵥ (fun j => (pairIndicator o j : ℂ)) / 2
theorem co_ne_zero {M : ℕ} {𝒯 : Finset (Finset (LayeredIndex g M))} (blockSumEmbedding : ThetaFamilyStructure g r M 𝒯) {T : CoordinateFamily (g + r)} (h : T ∈ siegelBlockMatrices g r) :
    co M T ≠ 0 := fun e => let ⟨c, hc⟩ := (blockSumEmbedding.off T h).2 none; hc (congrFun e _)
theorem analytic_at_co_comp (b1 : hBOne) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {Φ : E → CoordinateFamily (g + r)} {w : E}
    (h : ∀ i j, AnalyticAt ℂ (fun w => Φ w i j) w) (m : Φ w ∈ siegelBlockMatrices g r) (M : ℕ) (k : PreservesUpper g r M) :
    AnalyticAt ℂ (fun w => co M (Φ w) k) w :=
  AnalyticAt.comp (g := fun T' : Fin (g + r) → Fin (g + r) → ℂ => co M (Matrix.of T') k) (f := fun w i j => Φ w i j)
    (((b1 g r).1 _ m).2.2.1 _) (analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun j => h i j)
theorem co_none_eq_theta_constant (b1 : hBOne) {M : ℕ} {T : CoordinateFamily (g + r)} (h : T ∈ siegelBlockMatrices g r) (c : LayeredIndex g M) :
    co M T (none, c) = thetaConstantAtLevel M (tau2 T) c := (((b1 g r).1 T h).2.2.2 M (none, c)).2

variable (G : GeometricAndArithmeticHypotheses) (l : auxiliaryForms)
include l
theorem corner_shift_mem_and_coord (b1 : hBOne) {T : CoordinateFamily (g + r)} (h : T ∈ siegelBlockMatrices g r) {S : CoordinateFamily r} (hS : S.IsSymm) :
    T + idempotent_combination_mul g S ∈ siegelBlockMatrices g r ∧ ∀ M k, co M (T + idempotent_combination_mul g S) k = ex (selectCoordinateBlock S k.1) * co M T k := by
  obtain ⟨-, a, -, e⟩ := (l.hSymmetricInput g r).1 T h
  obtain ⟨m, e1, e2, e3, -⟩ := (l.hSymmetricInput g r).2.1 (tau2 T) h.2 (lowerUnit T) _ (a.add hS)
  rw [e]
  refine ⟨m, fun M k => ?_⟩
  rw [(((b1 g r).1 T h).2.2.2 M k).1, (((b1 g r).1 _ m).2.2.2 M k).1, e1, e2, e3,
    add_mulVec, dotProduct_add, add_div, ex_add, selectCoordinateBlock]
  ring
theorem block_condition_iff_decomposition {A : MatrixFamily (g + r) ℚ} : IsParabolicInfinitesimal A ↔ ∃ c a v S, IsInfinitesimallySymplectic a ∧ S.IsSymm ∧ A = toSubmodule2 c a v S :=
  ⟨fun ⟨a, c, h⟩ => ⟨-c, ((l.hML2 g r).2.1 ℚ A (-c)).1 ⟨a, by rwa [neg_neg]⟩⟩,
    fun ⟨c, h⟩ => let ⟨a, b⟩ := ((l.hML2 g r).2.1 ℚ A c).2 h; ⟨a, _, b⟩⟩
theorem lift_isLowFixing (b : IsPowerProductForm g r ℚ) {c : ReducedFourVertexData r ℚ} (h : c.IsSymm) : IsLowFixingSymplectic (jacobiBlockMatrix 1 b c) :=
  (((l.hOptimalInput g r).1 ℚ).1 _).2 ⟨1, one_mem _, b, c, h, rfl⟩
theorem tangentRank_invariant_under_lift {α : MatrixFamily (g + r) ℚ} (h : IsLowFixingSymplectic α) {T : CoordinateFamily (g + r)} (hT : T ∈ siegelBlockMatrices g r) :
    hFinMod (partner (rationalSymplecticAction α T)) (rationalSymplecticAction α T) = hFinMod (partner T) T ∧ ∀ T', IsAdmissibleExtension (partner T) T' → IsAdmissibleExtension (partner (rationalSymplecticAction α T)) (rationalSymplecticAction α T') := by
  have := ((l.subvar g r α h).2.2.2 _ _ ((l.subvar g r α h).2.2.1 ⊥ T hT)).2.2
  rw [cornerHull_bot_eq_partner, cornerHull_bot_eq_partner] at this
  exact ⟨(this T hT).2.2.2, fun T' a => (this T' a.1).2.1 a⟩
include G
theorem lift_action_on_model (b : IsPowerProductForm g r ℚ) {c : ReducedFourVertexData r ℚ} (h : c.IsSymm) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) (v : IsPowerProductForm g r ℝ) {s : CoordinateFamily r}
    (hs : s.IsSymm) : rationalSymplecticAction (jacobiBlockMatrix 1 b c) (point2 τ v s) = point2 τ (v + realMatrix b) (s + local_rules (realMatrix c + (2 : ℝ)⁻¹ • scaledBoxBudget (realMatrix b) v)) := by
  rw [((l.hSymmetricInput g r).2.1 τ hτ v s hs).2.2.2.2 1 (one_mem _) b c h, ((G.f.hLTwo g).2.2.1 τ).1,
    show toR (1 : MatrixFamily g ℚ) = 1 from Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.one_mul]
theorem radius2 : ∃ 𝔯 : Lie (g + r), ∀ T ∈ siegelBlockMatrices g r, TorsionMatrixCompatibility 𝔯 T ∧ (∀ T' ∈ siegelBlockMatrices g r, tau2 T' = tau2 T → T' ∈ lieLocus 𝔯 T) ∧
    hFinMod (𝔯 ⊓ partner T) T + sd (tau2 T) ≤ hFinMod (partner T) T := by
  obtain ⟨𝔭, hp, hPrimeSpec⟩ := (l.hMatrixInput g r).2.1
  refine ⟨mk true ⊥ (weight_polynomial_matrix_bound 𝔭) (two_pow_mono 𝔭), fun T hT => ?_⟩
  have am := ((l.hMatrixInput g r).2.2 T hT).1
  have h7 := (l.subvarSpec g r T hT).2.2.1
  obtain ⟨hLieMem, -, -, a7⟩ := h7 𝔭 (fun A h => (hp A).1 h)
    (𝔭.le_normalizer ((hp _).2 ((block_condition_iff_decomposition l).2 ⟨1, 0, 0, 0, exists_representation_and_projection, isSymm_zero, rfl⟩)))
  obtain ⟨mem, e0, e1, e2⟩ := (l.hML2 g r).2.2.2 true ⊥ (weight_polynomial_matrix_bound 𝔭) (two_pow_mono 𝔭)
    ⟨fun A h => (LieSubalgebra.mem_bot A).1 h ▸ exists_representation_and_projection, hLieMem.2.1,
      fun a h v _ => by rw [(LieSubalgebra.mem_bot a).1 h, Matrix.zero_mul]; exact zero_mem _, hLieMem.2.2.2⟩
  generalize mk true ⊥ (weight_polynomial_matrix_bound 𝔭) (two_pow_mono 𝔭) = 𝔯 at *
  have par : ∀ A ∈ 𝔯, IsParabolicInfinitesimal A := fun A h =>
    let ⟨c, _, a, ha, v, _, S, hS, e⟩ := (mem A).1 h
    (block_condition_iff_decomposition l).2 ⟨c, a, v, S, (LieSubalgebra.mem_bot a).1 ha ▸ exists_representation_and_projection, hLieMem.2.1 S hS, e⟩
  have left_combined_of_linear_input : partner T ≤ 𝔯.normalizer := fun A h => (LieSubalgebra.mem_normalizer_iff _ _).2 fun B hB => by
    obtain ⟨c, a, v, S, ha, hS, rfl⟩ := (block_condition_iff_decomposition l).1 (am.2.1 A h)
    obtain ⟨c', -, a', ha', v', -, S', hS', rfl⟩ := (mem B).1 hB
    obtain rfl := (LieSubalgebra.mem_bot a').1 ha'
    obtain ⟨-, -, -, hyPolar, hPairSpec⟩ := (l.hML2 g r).1 ℚ c c' 0 a 0 v v' S S'
    exact (mem _).2 ⟨0, fun _ => rfl, _, by simp, _,
      Submodule.subset_span ((hp _).2 ((block_condition_iff_decomposition l).2 ⟨0, 0, _, 0, exists_representation_and_projection, isSymm_zero, rfl⟩)), _,
      Submodule.subset_span ((hp _).2 ((block_condition_iff_decomposition l).2 ⟨0, 0, 0, _, exists_representation_and_projection,
        (hyPolar.add (hS.smul _)).sub ((hLieMem.2.1 S' hS').smul _), rfl⟩)), hPairSpec ha exists_representation_and_projection⟩
  have N := (((l.hMatrixInput g r).2.2 T hT).2.2.2.1 𝔯 par).2 left_combined_of_linear_input
  have w : lowerRightBlock2 g r ∈ 𝔯 := (mem _).2 ⟨1, by simp, 0, zero_mem _, 0, zero_mem _, 0, zero_mem _, rfl⟩
  obtain ⟨-, b1, hNSpec⟩ := (h7 𝔯 par (𝔯.le_normalizer w)).2.2.2 N
  obtain ⟨N', add⟩ := ((l.hPartitionInput g r 𝔯 T N).2.2.2.1 _ (am.left_combined_of_linear_input l)).2.2.2.2 left_combined_of_linear_input
  have w' : lowerRightBlock2 g r ∈ 𝔯 ⊔ partner T := (le_sup_left : 𝔯 ≤ _) w
  obtain ⟨hNormalizerCond, -, hNormalizerAux, hNormalizerSpec⟩ := h7 _ N'.2.1 (LieSubalgebra.le_normalizer _ w')
  refine ⟨N, fun T' h e => ?_, ?_⟩
  · have := (hPrimeSpec T hT).2.1.ge h
    rw [(a7 ((hPrimeSpec T hT).1.left_combined_of_linear_input l)).2.1] at this
    rw [b1, e1, e2]
    exact ⟨h, ⟨h.2, by rw [e, sub_self]; exact zero_mem _⟩, this.2.2⟩
  · have s := ((G.f.hStabilizer g _).2.1 _ (((l.subvarSpec g r T hT).2.1 _ _ _ hNormalizerCond).1.1
      (hNormalizerAux w' ▸ am.up le_sup_right N'.2.1)).1).2.2.2.2.1
    have m1 : weight_polynomial_matrix_bound 𝔯 ≤ weight_polynomial_matrix_bound (𝔯 ⊔ partner T) := Submodule.span_mono fun _ h => (le_sup_left : 𝔯 ≤ _) h
    have hSpanLeSupSpan : two_pow_mono 𝔯 ≤ two_pow_mono (𝔯 ⊔ partner T) := Submodule.span_mono fun _ h => (le_sup_left : 𝔯 ≤ _) h
    have z : Siegel2.hFinMod (⊥ : Lie g) (tau2 T) = 0 := by
      rw [Siegel2.hFinMod, show project2 (⊥ : Lie g) = ⊥ by simp [realSpan2], bot_inf_eq, finrank_bot]
    have := Submodule.finrank_mono m1
    have := Submodule.finrank_mono hSpanLeSupSpan
    have := (hNormalizerSpec N').2.2
    rw [e0, z] at hNSpec
    omega

theorem taylor_domination_of_inputs (k : Inputs2) (b1 : hBOne) (blockSumEmbedding : isBoundedMeasurable2) (powAct : TransportPreservesDimension) (gc : GaloisTransportExists) : IsTaylorDominated := by
  intro g r M c 𝒯 hg T hT
  obtain ⟨𝔯, hPrimeIdeal⟩ := radius2 G l (g := g) (r := r)
  have x0 := co_ne_zero (blockSumEmbedding g r M c 𝒯 hg) hT
  obtain ⟨c₀, hc⟩ := Function.ne_iff.1 x0
  have hFieldAux := countable_ratioField F.AlgNumbers (thetaConstantAtLevel M (tau2 T))
  obtain ⟨j, hj⟩ := ((k.hRK _ _ (kerFixedField F.AlgNumbers (thetaConstantAtLevel M (tau2 T))) _ _ x0 x0).1 c₀ hc _).1 le_rfl
  have le := (hPrimeIdeal T hT).2.2
  let Y : Lie (g + r) × SubFamily g → Set (CoordinateFamily (g + r)) := fun p =>
    {x | IsAdmissibleExtension p.1 x ∧ tau2 x = act2 p.2.1 (tau2 T) ∧ co M x c₀ ≠ 0}
  refine (Nat.le_sub_iff_add_le (by omega)).1 (k.chartLift _ _ _ ((fun p => (fun x i => co M x (j i) / co M x c₀) '' Y p) ''
    {p | ∃ x ∈ Y p, hFinMod (𝔯 ⊓ p.1) x ≤ hFinMod (partner T) T - sd (tau2 T)}) hFieldAux ((Set.to_countable _).image _) ?_ fun t ht => ?_)
  · rintro _ ⟨p, ⟨x, hx, d⟩, rfl⟩
    obtain ⟨n, s, -⟩ := hPrimeIdeal x hx.1.1
    obtain ⟨n', e, -⟩ := (l.hPartitionInput g r 𝔯 x n).2.2.2.1 _ (hx.1.left_combined_of_linear_input l)
    obtain ⟨D, Φ, Ξ, h⟩ := l.dataExists g r _ x n'
    refine ⟨_, d, {w ∈ D | Φ w ∈ Y p}, fun w i => co M (Φ w) (j i) / co M (Φ w) c₀, fun w hw =>
      analyticAt_pi_iff.2 fun i => (analytic_at_co_comp b1 (fun a b => h.hAnalytic2 a b w hw.1) hw.2.1.1 M _).div
        (analytic_at_co_comp b1 (fun a b => h.hAnalytic2 a b w hw.1) hw.2.1.1 M _) hw.2.2.2, Set.Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨w, hw, rfl⟩ := h.op.2.2.2.2.ge (e.ge ⟨s y hy.1.1 (hy.2.1.trans hx.2.1.symm), hx.1.mem_lie_domain_iff_admissible.2 hy.1⟩)
      exact ⟨w, ⟨hw, hy⟩, rfl⟩
    · rintro _ ⟨w, hw, rfl⟩
      exact ⟨_, hw.2, rfl⟩
  · obtain ⟨σ, fx, hσ⟩ := (G.f.hFieldTower _ hFieldAux).1 _ _ t hj ht
    obtain ⟨x, u, mk, -, hx, par⟩ := gc g r M hg.grading_rep.1 hg.is_galois_of_algebraic_alg_closed σ (fx _ ((le_sup_left : F.AlgNumbers ≤ _) (exp_inv_two_sq_mem_algebraic_numbers hg.grading_rep.1))) T hT
    obtain ⟨γ, -, hγ⟩ := hg.base.sep (tau2 T) hT.2 (tau2 x) hx.2 (projectively_equivalent_trans
      (proportional_of_fixing_ratio_field ((G.f.hSecondAux2 g M 𝒯 hg.grading_rep).2.2.2.1 _ hT.2) fx) (par.imp fun s h => ⟨h.1, funext fun i => by
        rw [← co_none_eq_theta_constant b1 hx, h.2, Pi.smul_apply, Pi.smul_apply, co_none_eq_theta_constant b1 hT]; rfl⟩))
    have m : x ∈ Y (partner x, γ) := ⟨((l.hMatrixInput g r).2.2 x hx).1, hγ, by
      obtain ⟨s, s0, e⟩ := par
      rw [e]; exact mul_ne_zero s0 ((map_ne_zero σ).2 hc)⟩
    have e1 := (powAct g r σ T x u ⊥ mk fun S h => (Submodule.mem_bot ℚ).1 h ▸ isSymm_zero).1
    have e2 := (G.conj g σ _ _ _ mk.pure).1
    have e3 := (hPrimeIdeal x hx).2.2
    rw [cornerHull_bot_eq_partner, cornerHull_bot_eq_partner] at e1
    exact ⟨_, ⟨_, ⟨x, m, by dsimp only; omega⟩, rfl⟩, x, m, funext fun i => by
      rw [← hσ, map_div₀]; exact ratio_eq_of_proportional par _ _⟩

theorem coordinate_result_of_analytic_hypotheses (k : Inputs2) (b1 : hBOne) (blockSumEmbedding : isBoundedMeasurable2) (total_degree_aeval_le_sq : IsTaylorDominated) : BoundedDiagonalTorsion := by
  intro g r M c 𝒯 hg 𝔥 T a
  obtain ⟨v₀, s₀, hyPolar, hw⟩ := (l.subvarSpec g r T a.1).1
  obtain ⟨m₁, -, mul⟩ := (l.hMFourth g r T a.1).2.2.2 _ (lift_isLowFixing l v₀ hyPolar)
  have pβ := lift_isLowFixing l (-v₀) hyPolar.neg
  have e := mul _ pβ
  rw [(((l.hOptimalInput g r).1 ℚ).2.2 1 (one_mem _) _ _).2.1, show jacobiBlockMatrix (1 * 1) _ _ = jacobiBlockMatrix 1 (0 : IsPowerProductForm g r ℚ) 0 by simp [scaledBoxBudget],
    ((l.hOptimalInput g r).1 ℚ).2.1, ((G.f.hLTwo _).2.2.1 T).1] at e
  generalize rationalSymplecticAction (jacobiBlockMatrix 1 v₀ s₀) T = T₁ at m₁ hw e
  have am := ((l.hMatrixInput g r).2.2 T₁ m₁).1
  obtain ⟨hLieMem, -, eq, -⟩ := (l.subvarSpec g r T₁ m₁).2.2.1 _ am.2.1 (LieSubalgebra.le_normalizer _ hw)
  obtain ⟨a0, a1, a2⟩ := ((l.subvarSpec g r T₁ m₁).2.1 _ _ _ hLieMem).1.1 (eq hw ▸ am)
  have up := (tangentRank_invariant_under_lift l pβ m₁).2
  rw [← e] at up
  obtain ⟨e1, hSymmetricInput2, -⟩ := (l.hSymmetricInput g r).1 T₁ m₁
  rw [← e1, lift_action_on_model G l _ hyPolar.neg (τ := tau2 T₁) m₁.2 _ hSymmetricInput2] at e
  have := map_mem_closure (f := fun p : CoordinateFamily g × IsPowerProductForm g r ℝ × CoordinateFamily r =>
      point2 p.1 (p.2.1 + realMatrix (-v₀)) (p.2.2 + local_rules (realMatrix (-s₀) + (2 : ℝ)⁻¹ • scaledBoxBudget (realMatrix (-v₀)) p.2.1)))
    (t := {T' ∈ lieLocus 𝔥 T | ∀ c₀ k, co M T' k / co M T' c₀ ∈ F.AlgNumbers}) (x := (tau2 T₁, lowerUnit T₁, hSignSq T₁))
    (s := {x ∈ domain2 (baseBlockLieSubalgebra (partner T₁)) | IsSpecialPoint x} ×ˢ (realMatrix '' weight_polynomial_matrix_bound (partner T₁)) ×ˢ {s ∈ baseChangeSubmodule ℂ (two_pow_mono (partner T₁)) | ∀ i j, s i j ∈ algebraicExPreimage})
    ((l.hSymmetricInput g r).2.2.2.2.2.1.comp (f := fun p : CoordinateFamily g × IsPowerProductForm g r ℝ × CoordinateFamily r => (_, _, _))
      (continuous_fst.prodMk (Continuous.prodMk (by fun_prop)
        (continuous_snd.snd.add (Continuous.matrix_map (by unfold scaledBoxBudget; fun_prop) continuous_ofReal))))) ?_ ?_
  · rwa [← e] at this
  · rw [closure_prod_eq, closure_prod_eq]
    refine ⟨G.f.hUniformBlock g _ _ a0, span_mem_closure_of_dense_scalars (Z := realMatrix '' weight_polynomial_matrix_bound (partner T₁)) Rat.denseRange_cast ⟨0, zero_mem _, by ext; simp [realMatrix]⟩ ?_ ?_ a1,
      span_mem_closure_of_dense_scalars (Z := {s ∈ baseChangeSubmodule ℂ (two_pow_mono (partner T₁)) | ∀ i j, s i j ∈ algebraicExPreimage}) algExpSet_dense ⟨zero_mem _, fun i j => by simpa using ratCast_mem_algExpSet 0⟩
        (fun x h y h' => ⟨add_mem h.1 h'.1, fun i j => add_mem_algExpSet (h.2 i j) (h'.2 i j)⟩) ?_ a2⟩
    · rintro _ ⟨x, h, rfl⟩ _ ⟨y, h', rfl⟩
      exact ⟨x + y, add_mem h h', by ext; simp [realMatrix]⟩
    · rintro _ ⟨q, rfl⟩ _ ⟨y, h, rfl⟩
      exact ⟨q • y, Submodule.smul_mem _ q h, by ext; simp [realMatrix]⟩
    · rintro z hz _ ⟨y, h, rfl⟩
      exact ⟨Submodule.smul_mem _ z (Submodule.subset_span ⟨y, h, rfl⟩), fun i j =>
        show z * (y i j : ℂ) ∈ algebraicExPreimage from mul_comm (y i j : ℂ) z ▸ rat_mul_mem_algExpSet _ hz⟩
  rintro ⟨τ, _, s⟩ ⟨⟨hτ, cm⟩, ⟨v, hV, rfl⟩, hs, hTripleCond⟩
  dsimp only at hτ cm hs hTripleCond ⊢
  have hSymmetricS := isSymm_of_mem_span2 hLieMem.2.1 hs
  obtain ⟨m₂, -, e2, e3, -⟩ := (l.hSymmetricInput g r).2.1 τ cm.1 (realMatrix v) s hSymmetricS
  constructor
  · rw [← lift_action_on_model G l _ hyPolar.neg cm.1 _ hSymmetricS]
    refine a.mem_lie_domain_iff_admissible.2 ((up _ (eq hw ▸ ((l.subvarSpec g r _ m₂).2.1 _ _ _ hLieMem).1.2 ?_)).up (a.partner_le l) a.2.1)
    rw [tau_point_to_model, e2, e3]
    exact ⟨(((G.f.hStabilizer g _).2.1 _ a0).2.2.2.1 τ).1 hτ, Submodule.subset_span ⟨v, hV, rfl⟩, hs⟩
  obtain ⟨m₃, -, hZeroEq, hZeroSymmetry, -⟩ := (l.hSymmetricInput g r).2.1 τ cm.1 0 0 isSymm_zero
  have bounded_rat_matrix_algebraic := ((G.f.hLocalUniformization g).2.2.2.2 τ cm.1).1
  have t0 : IsSplitGadget (Siegel2.partner τ) (⊥ : Submodule ℚ (IsPowerProductForm g r ℚ)) ⊥ := ⟨bounded_rat_matrix_algebraic.2.1, by simp, by simp, by simp [scaledBoxBudget]⟩
  obtain ⟨mem, hMemAux, f1, f2⟩ := (l.hML2 g r).2.2.2 true _ _ _ t0
  have a3 := ((l.subvarSpec g r _ m₃).2.1 _ _ _ t0).1.2 (by rw [tau_point_to_model, hZeroEq, hZeroSymmetry]; exact ⟨bounded_rat_matrix_algebraic, zero_mem _, zero_mem _⟩)
  have d := (((l.subvarSpec g r _ m₃).2.2.1 _ a3.2.1 (LieSubalgebra.le_normalizer _
    ((mem _).2 ⟨1, by simp, 0, zero_mem _, 0, zero_mem _, 0, zero_mem _, rfl⟩))).2.2.2 (a3.left_combined_of_linear_input l)).2.2
  rw [hMemAux, f1, f2, tau_point_to_model, finrank_bot, finrank_bot, show Siegel2.hFinMod (Siegel2.partner τ) τ = 0 from (G.f.hBlockComparison g).2 τ cm] at d
  have d1 := locus_dim_mono (a3.partner_le l) (point2 τ 0 0)
  have d2 := (tangentRank_invariant_under_lift l (lift_isLowFixing l v isSymm_zero) m₃).1
  rw [lift_action_on_model G l _ isSymm_zero cm.1 _ isSymm_zero, zero_add, show 0 + local_rules _ = 0 by simp [scaledBoxBudget, local_rules, realMatrix]] at d2
  have m₄ := ((l.hSymmetricInput g r).2.1 τ cm.1 (realMatrix v) 0 isSymm_zero).1
  have d3 := (tangentRank_invariant_under_lift l pβ m₄).1
  have hBetaEq := ((l.hMFourth g r _ m₄).2.2.2 _ pβ).1
  rw [lift_action_on_model G l _ hyPolar.neg cm.1 _ isSymm_zero, zero_add] at d3 hBetaEq
  have hFieldResult := total_degree_aeval_le_sq g r M c 𝒯 hg _ hBetaEq
  rw [tau_point_to_model, show kerFixedField F.AlgNumbers (thetaConstantAtLevel M τ) = F.AlgNumbers from sup_eq_left.2 (Subfield.closure_le.2 (by
    rintro _ ⟨c₀, c, rfl⟩; exact (G.f.hTNonneg6 g M hg.grading_rep.1 hg.is_galois_of_algebraic_alg_closed).2 τ cm c₀ c))] at hFieldResult
  have hc : ∀ o, ex (selectCoordinateBlock s o) ∈ F.AlgNumbers := fun o => by
    have := rat_mul_mem_algExpSet 2⁻¹ (sum_mem_algExpSet .univ fun i => rat_mul_mem_algExpSet (pairIndicator o i) (sum_mem_algExpSet .univ fun j => rat_mul_mem_algExpSet (pairIndicator o j) (hTripleCond i j)))
    convert this using 1
    simp only [algebraicExPreimage, Set.mem_setOf_eq, selectCoordinateBlock, dotProduct, mulVec, div_eq_inv_mul, mul_comm (s _ _)]
    simp
  intro c₀ i
  rw [point_to_model_add_eq_add_grid_corner, (corner_shift_mem_and_coord l b1 hBetaEq hSymmetricS).2, (corner_shift_mem_and_coord l b1 hBetaEq hSymmetricS).2, mul_div_mul_comm]
  exact mul_mem (div_mem (hc _) (hc _)) ((ratio_rank_zero_iff_ratios_mem k.hRK (co_ne_zero (blockSumEmbedding g r M c 𝒯 hg) hBetaEq)).1 (by omega) _ _)

end MixedShimura2.C
