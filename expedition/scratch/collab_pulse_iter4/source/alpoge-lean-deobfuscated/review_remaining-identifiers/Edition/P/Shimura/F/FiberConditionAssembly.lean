/- Reading edition
Shows joining an admissible Lie algebra with the base subalgebra keeps admissibility with
compatible slices, characterizes product slices, and combines these inputs to establish
the fiber condition.
-/

import P.Shimura.M.MixedLocusSubvarietiesAndDimensions

set_option autoImplicit false
noncomputable section
namespace MixedShimura3
open PureShimura2 PureShimura2.L MixedShimura3.L MixedDatum Siegel2.F Module Matrix Metric Filter Topology
open MixedShimura2 (EventuallyOnPositiveMultiples.mono EventuallyOnPositiveMultiples.conj2)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ} {B : MixedDatum g} {𝔲 : MixedShimura2.Sub r}

open MixedShimura2 Siegel2 Complex in
theorem sup_admissible_decomposition (a : OptimalSubvarietyInputs) (hu : Special2.depth4 𝔲) {𝔥 : Siegel2.Lie (g + r)} {T₀ : CoordinateFamily (g + r)} (h : MixedShimura2.TorsionMatrixCompatibility 𝔥 T₀) : MixedShimura2.TorsionMatrixCompatibility (modular_uniform_below_budget g 𝔲 ⊔ 𝔥) T₀ ∧
    ∀ T ∈ MixedShimura2.lieLocus (modular_uniform_below_budget g 𝔲 ⊔ 𝔥) T₀, ∃ T' ∈ MixedShimura2.lieLocus 𝔥 T₀, T ∈ MixedShimura2.lieLocus (modular_uniform_below_budget g 𝔲) T' := by
  have l := a.l
  obtain ⟨a1, -, a3, -⟩ := l.hML2 g r
  have nm := le_normalizer_of_block_condition l 𝔲 h.2.1
  refine ⟨(((l.hPartitionInput g r _ _ (((l.hMatrixInput g r).2.2 _ h.1).2.2.2.2.2 𝔲 hu).2.1).2.2.2.1 _ h).2.2.2.2 nm).1, fun T w => ?_⟩
  have hT := w.1
  obtain ⟨lieSup, e⟩ : ∃ lieSup : Siegel2.Lie (g + r), lieSup.toSubmodule = (modular_uniform_below_budget g 𝔲).toSubmodule ⊔ 𝔥.toSubmodule :=
    ⟨⟨_, fun {x y} hx hy => by
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
      obtain ⟨c, hc, d, hd, rfl⟩ := Submodule.mem_sup.1 hy
      rw [add_lie, lie_add, lie_add, ← add_assoc]
      exact Submodule.add_mem_sup (add_mem (add_mem ((modular_uniform_below_budget g 𝔲).lie_mem ha hc) ((LieSubalgebra.mem_normalizer_iff' _ _).1
        (nm hd) _ ha)) ((LieSubalgebra.mem_normalizer_iff _ _).1 (nm hb) _ hc)) (𝔥.lie_mem hb hd)⟩, rfl⟩
  have l1 : modular_uniform_below_budget g 𝔲 ⊔ 𝔥 ≤ lieSup := sup_le (fun _ h => e.ge (Submodule.mem_sup_left h)) fun _ h => e.ge (Submodule.mem_sup_right h)
  obtain ⟨Y, theta_mem_projective_cone, Y', y2, hDimSplit⟩ := Submodule.mem_sup.1 ((Submodule.span_le (p := MixedShimura2.degreeBlock (modular_uniform_below_budget g 𝔲) ⊔ MixedShimura2.degreeBlock 𝔥)).2 (by
    rintro _ ⟨A, hA, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (e.le hA)
    rw [show MixedShimura2.toC (a + b) = MixedShimura2.toC a + MixedShimura2.toC b from Matrix.ext fun i j => Rat.cast_add _ _]
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨a, ha, rfl⟩) (Submodule.subset_span ⟨b, hb, rfl⟩)) (complex_lie_span_mono l1 w.2))
  have z : ∀ t (S S' : ReducedFourVertexData r ℂ), toSubmodule2 0 0 (0 : IsPowerProductForm g r ℂ) S + t • toSubmodule2 0 0 (0 : IsPowerProductForm g r ℂ) S' = toSubmodule2 0 0 0 (S + t • S') :=
    fun t S S' => by simpa using (a1 ℂ 0 0 t 0 0 0 0 S S').1
  have z0 : toSubmodule2 0 0 (0 : IsPowerProductForm g r ℂ) 0 = 0 := by simpa using z 1 0 0
  obtain ⟨S, hSSymm, rfl⟩ : ∃ S : ReducedFourVertexData r ℂ, S.IsSymm ∧ Y = toSubmodule2 0 0 0 S := by
    clear hDimSplit
    induction theta_mem_projective_cone using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      obtain ⟨S, hS, rfl⟩ := (a3 𝔲 A).1 hA
      refine ⟨_, (hu S hS).map Rat.cast, Matrix.ext fun i j => ?_⟩
      obtain ⟨i | i | i, rfl⟩ := (e3 g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (e3 g r).surjective j <;>
        simp [MixedShimura2.toC, toSubmodule2, matrixBlock]
    | zero => exact ⟨0, isSymm_zero, z0.symm⟩
    | add x y _ _ hx hy =>
      obtain ⟨⟨S, a, rfl⟩, S', b, rfl⟩ := And.intro hx hy
      exact ⟨_, a.add b, by simpa using z 1 S S'⟩
    | smul t x _ hx =>
      obtain ⟨S, a, rfl⟩ := hx
      exact ⟨_, a.smul t, by simpa [z0] using z t 0 S⟩
  obtain ⟨c1, c2, hSymmLeftEq, hSymmRightEq, -⟩ := (l.hSymmetricInput g r).2.1 _ hT.2 (lowerUnit T) _ (((l.hSymmetricInput g r).1 T hT).2.1.add (hSSymm.smul (I / 2)))
  have hMatrixEq := (l.hMFourth g r _ c1).2.2.1
  rw [c2, hSymmLeftEq, hSymmRightEq, smul_add, add_sub_right_comm, smul_smul, show 2 * I * (I / 2) = -1 by linear_combination I_mul_I] at hMatrixEq
  have hBlockEq := hMatrixEq.trans (Eq.trans (by simp [tau2]) ((congrArg (· + (-1 : ℂ) • toSubmodule2 0 0 0 S) (l.hMFourth g r T hT).2.2.1).trans
    (a1 ℂ _ _ _ _ _ _ _ _ _).1).symm)
  exact ⟨_, ⟨c1, by rw [hBlockEq, add_sub_right_comm, ← hDimSplit]; simpa using y2⟩, hT, by rw [hBlockEq]; simpa using theta_mem_projective_cone⟩

theorem flipFirstBlock_inr (x : B.P r) : B.flipFirstBlock x ∘ (B.e ∘ .inr) = x.2 := funext fun i => paired_vector_apply_right i
theorem mem_product_slice_iff {𝔩 : Siegel2.Lie (g + r)} {x z : B.P r} (h : x ∈ B.X r) :
    z ∈ pairedLocus (𝔩, scaledBoxBudget (B.e ∘ .inr) ⊥) x ↔ z.1 ∈ MixedShimura2.lieLocus 𝔩 x.1 ∧ z.2 = x.2 := and_congr_right fun w => by
  have e : (B.flipFirstBlock z - B.flipFirstBlock x) ∘ (B.e ∘ .inr) = z.2 - x.2 := by rw [← flipFirstBlock_inr z, ← flipFirstBlock_inr x]; rfl
  refine ⟨fun u => ?_, fun u => ⟨paired_point_mem_domain ⟨w.1, u ▸ h.2⟩, mem_real_coordinate_comap_iff.2 (by rw [e, u, sub_self]; exact zero_mem _)⟩⟩
  have := mem_real_coordinate_comap_iff.1 u.2
  rw [e] at this
  exact sub_eq_zero.1 (real_span_bot.le this)

theorem fiber_condition_of_inputs (a : OptimalSubvarietyInputs) (x₀ : LieAndAnalyticInputs) (heights_statement_holds : FormCharacterization) (trace_mul_neg : frameTransportUnderBasisChange) (l1 : SpecialSubvarietyAxioms) (locUnif : ProjectionDimensionBound) (quadratic_limit_of_bounded_defect : CoordinateComparisonAndActionGraphs) (normExponent : ProductModelAndOrbitCriterion) (al : SliceSubvarietyAndDimension) : FiberConditionOfNoLift := by
  intro g
  refine EventuallyOnPositiveMultiples.mono (EventuallyOnPositiveMultiples.conj2 (EventuallyOnPositiveMultiples.conj2 (EventuallyOnPositiveMultiples.conj2 (quadratic_limit_of_bounded_defect g) (al g)) (EventuallyOnPositiveMultiples.conj2 (normExponent g) (level_locus_subvariety_and_dim a heights_statement_holds quadratic_limit_of_bounded_defect al g)))
    (EventuallyOnPositiveMultiples.conj2 (a.b.frobBase g) (a.a.hPowResult g))) ?_
  rintro M M0 ⟨⟨⟨quadratic_limit_of_bounded_defect, al⟩, normExponent, a0⟩, ⟨c, hCSpec, hg⟩, as⟩ r 𝔲 𝒟 h3 B κ _ θ 𝒯 b V hV ⟨_, y⟩ hPointInput hPointAux T₁ hT₁ rfl h1 h2 t₀ t1
  obtain ⟨⟨model2, m₀⟩, quadratic_limit_of_bounded_defect, -⟩ := quadratic_limit_of_bounded_defect r 𝔲 𝒟 h3 B κ θ 𝒯 b
  have sep := (normExponent r 𝔲 𝒟 h3 B κ θ 𝒯 b).2
  replace al := al r 𝔲 𝒟 h3 B κ θ 𝒯 b
  replace a0 := a0 r 𝔲 𝒟 h3 B κ θ 𝒯 b
  refine by_contra fun t2 => hPointAux ?_
  have hp := MixedShimura2.N.subset_of_closed6 hV hPointInput
  obtain ⟨c₀, hc⟩ := ((a.b.hMLeB2 g r M c hCSpec hg).off _ hp.1).2 none
  obtain ⟨j₀, hj⟩ := Function.ne_iff.1 (b.model.ne _ hp.2)
  replace hj : θ y j₀ ≠ 0 := hj
  obtain ⟨T, hT, e0, r1, r2, hCurveAux, hCurveSpec⟩ := MixedShimura2.N.shrink_curve_to_eventual a.l hT₁ (P := fun Z => MixedShimura2.co M Z (none, c₀) ≠ 0 ∧ (Z, y) ∈ V)
    ((MixedShimura2.N.eventually_coord_ne_zero (MixedShimura2.N.theta_holomorphic_of_disc a.b hT₁ M) hc).and (eventually_of_mem (ball_mem_nhds _ one_pos) h1))
    ⟨t₀, t1, fun e => t2 (by rw [e]; exact MixedShimura2.mem_own_lie_domain _ hp.1)⟩
  obtain ⟨𝔩, a1, a2, a3⟩ := as r T (none, c₀) hT r2 fun t h => (r1 t h).1
  obtain ⟨W, hWSpec, -, hWMinimal, hPolynomialWitness⟩ := MixedShimura2.N.exists_zariski_closure_of_disc a.G m₀ (T := fun t => ((T t, y) : B.P r))
    (fun i => (MixedShimura2.N.theta_holomorphic_of_disc a.b hT M i.1).mul_const (θ y i.2)) (i₀ := ((none, c₀), j₀))
    fun t h => ⟨⟨hT.2 t h, hp.2⟩, mul_ne_zero (r1 t h).1 hj⟩
  have hCurveBound := a3 1 _ (hCurveAux _ h2) fun j => (hPolynomialWitness fun i => (j i, j₀)).imp fun P u => ⟨u.1, fun t ht => by
    simpa only [embed2, stateAt, mul_div_mul_right _ _ hj] using u.2 t ht⟩
  rw [← e0] at a1 a2 hCurveBound
  have hBasePointProp : B.E.TorsionMatrixCompatibility (scaledBoxBudget (B.e ∘ .inr) ⊥) (B.flipFirstBlock (T₁ 0, y)) := (right_projection_preserves_bracket B.levelPowerOperator_prod).left_combined_of_linear_input (paired_point_mem_domain hp) (by rw [flipFirstBlock_inr]; exact bot_compatible hp.2)
  have n : TorsionMatrixCompatibility (B := B) (𝔩, scaledBoxBudget (B.e ∘ .inr) ⊥) (T₁ 0, y) := ⟨a1, hBasePointProp⟩
  have hBotCase := (locUnif g r B _ _ ⊥ n fun v => Iff.of_eq (congrArg (· ∈ (⊥ : RationalSubspace B.D.n)) (funext fun i => (paired_vector_apply_right i).symm))).2
  rw [locus_dim_bot] at hBotCase
  obtain ⟨hBaseLeft, hBaseRight⟩ := a0 _ _ n
  have hWEq : W = levelOrbit M (pairedLocus (B := B) (𝔩, scaledBoxBudget (B.e ∘ .inr) ⊥) (T₁ 0, y)) := by_contra fun ne => by
    have := ((a.G.f.hNSucc _ _ _ (a.G.f.hFieldInput _ _ _ _ _ m₀).1).2.2.2.2 W hWSpec).2 _ hBaseLeft
      ((hWMinimal _ hBaseLeft.1 fun t h => mem_orbit_hull ((mem_product_slice_iff hp).2 ⟨a2 t h, rfl⟩)).ssubset_of_ne ne)
    dsimp only at hBotCase
    omega
  have hOrbitLeV := hWEq.ge.trans (hWMinimal V (((quadratic_limit_of_bounded_defect ⊤).1 V).1 hV).1 fun t h => (r1 t h).2)
  obtain ⟨s1, s2⟩ := sup_admissible_decomposition a 𝒟.symm a1
  have n' : TorsionMatrixCompatibility (B := B) (MixedShimura2.modular_uniform_below_budget g 𝔲 ⊔ 𝔩, scaledBoxBudget (B.e ∘ .inr) ⊥) (T₁ 0, y) := ⟨s1, hBasePointProp⟩
  obtain ⟨hSupLeft, hSupRight⟩ := al _ _ n' le_sup_left
  obtain ⟨hLieInput, hLieAux, hLower, hWitnessSpec⟩ := ((l1 g r B).2 _ _).2 n'
  obtain ⟨u1, hUOneBound, hUOneSpec, -⟩ := (l1 g r B).1 𝔲 𝒟.symm _ hp
  have nm := fun x hx => (((l1 g r B).2 _ x).1 ((l1 g r B).1 𝔲 𝒟.symm x hx).1).1
  refine ⟨_, hSupLeft, mem_orbit_hull hLieInput, fun z hz => ?_, not_lt.1 fun lt => t2 (hCurveSpec _ _ hUOneBound.1 (fun t h => ?_) t₀ t1), fun z hz => ?_⟩
  · have hZProperty := MixedShimura2.N.subset_of_closed6 hSupLeft.1 hz
    obtain ⟨γ, i, δ, d, z₁, v, e⟩ := hz
    obtain ⟨v1, v2⟩ := (mem_product_slice_iff hp).1 v
    obtain ⟨Z, v3, hZSpec⟩ := s2 _ v1
    have hPairMem : (Z, y) ∈ B.X r := ⟨v3.1, hp.2⟩
    exact MixedShimura2.N.mem_closed_of_proportional hV (hOrbitLeV (mem_orbit_hull ((mem_product_slice_iff (z := (Z, y)) hp).2 ⟨v3, rfl⟩))) hZProperty
      ((sep _ hPairMem z hZProperty).2 ⟨γ, i, δ, d, z₁, (mem_vertical_locus_iff a heights_statement_holds 𝒟.symm hPairMem).2 ⟨hZSpec, v2⟩, e⟩)
  · refine ((hWitnessSpec _ hUOneBound).2.2.2.2 ?_ ((mem_product_slice_iff (z := (T t, y)) hp).2 ⟨MixedShimura2.locus_mono le_sup_right _ (a2 t h), rfl⟩)).1
    rw [inf_eq_right.2 (show ((MixedShimura2.modular_uniform_below_budget g 𝔲, ⊥) : B.L r) ≤ _ from ⟨le_sup_left, bot_le⟩), hUOneSpec]
    omega
  · obtain ⟨γ, i, δ, d, z₁, v, rfl⟩ := hz
    obtain ⟨m1, -, hMOneSpec⟩ := modular_action_preserves_canonical trace_mul_neg l1 𝒟.symm (MixedShimura2.fixes_low_of_mem_level_group a.l i) (roundedWeight_le_scaled x₀.lv _ h3 d) (hLieAux v)
    have theta_mem_projective_cone := (al _ _ (nm _ m1) le_sup_right).2
    have y2 := (al _ _ (nm _ hp) le_sup_right).2
    have hDimSplit := (hLower z₁ v).2.2.2 𝔲 le_sup_left
    have hDerivedSpec := (((((l1 g r B).2 _ _).2 (hWitnessSpec _ (nm _ hp)).1).2.2.2 _ hUOneBound).2.2.1)
    rw [inf_eq_right.2 (show ((MixedShimura2.modular_uniform_below_budget g 𝔲, ⊥) : B.L r) ≤ _ from ⟨le_inf le_sup_left le_sup_right, bot_le⟩), hUOneSpec] at hDerivedSpec
    exact (by omega : ∀ s s' w u m m' m₁ k k', s + u = m → s' + u = m' → m = m₁ → m₁ + k ≤ m' + k' → u ≤ k → w + u = k' → s ≤ s' + w)
      _ _ _ _ _ _ _ _ _ theta_mem_projective_cone y2 hMOneSpec hDimSplit hDerivedSpec hSupRight
end MixedShimura3
