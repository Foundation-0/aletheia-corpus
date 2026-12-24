/- Reading edition
Proves orbit closures of admissible slices are irreducible of the expected dimension and
combines framework, Lie and product hypotheses to establish the fiber condition in the
parametrized setting.
-/

import P.Shimura.M.MixedDomainCoordinateModelObligations
import P.Shimura.F.FiberConditionAssembly

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace MixedShimura3
open PureShimura2 PureShimura2.L MixedShimura3.L MixedDatum Siegel2.F Module Matrix Metric Filter Topology
open Siegel2 (NonzeroScalarProportional)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : MixedDatum g} {𝔲 : MixedShimura2.Sub r}
theorem _root_.MixedCoordinateModels.level_locus_subvariety_and_dim {level8 : ℕ} (lb : MixedCoordinateModels.OptimalSubvarietyHypotheses2 level8) (a : OptimalSubvarietyInputs) (heights_statement_holds : FormCharacterization) (quadratic_limit_of_bounded_defect : MixedCoordinateModels.CoordinateComparisonAndActionGraphs level8) (al : MixedCoordinateModels.SliceSubvarietyAndDimension level8) : MixedCoordinateModels.ForAllBaseCoordinates level8 fun _ r M _ _ B _ _ θ => ∀ (l : B.L r) x, TorsionMatrixCompatibility l x →
    Subvariety2 (B.X r) (coordForm (stateAt (MixedShimura2.co M) θ)) (levelOrbit M (pairedLocus l x)) ∧ dim (B.X r) (coordForm (stateAt (MixedShimura2.co M) θ)) (levelOrbit M (pairedLocus l x)) = hFinMod l x := fun g =>
  ZilberPink3.holdsAtLevel.mono (ZilberPink3.holdsAtLevel.conj2 (ZilberPink3.holdsAtLevel.conj2 (quadratic_limit_of_bounded_defect g) (al g)) (lb.hKappaInput g)) fun M _ ⟨⟨quadratic_limit_of_bounded_defect, al⟩, mu⟩ r _ _ h3 B κ _ θ 𝒯 b l x n => by
    obtain ⟨𝒟⟩ := mu r ⊥ fun S u => by rw [show S = 0 from u]; exact isSymm_zero
    have e : Closed2 (B.X r) (coordForm (stateAt 𝒟.θ θ)) = Closed2 (B.X r) (coordForm (stateAt (MixedShimura2.co M) θ)) := funext fun W => propext
      ((((quadratic_limit_of_bounded_defect r _ 𝒟 h3 B κ θ 𝒯 b).2.1 ⊤).1 W).trans (and_iff_left_of_imp fun c p u z v => by
        have hp := MixedShimura2.N.subset_of_closed6 c u
        obtain ⟨v1, v2⟩ := (mem_vertical_locus_iff a heights_statement_holds 𝒟.symm hp).1 v
        obtain ⟨S, s1, s2⟩ := (((a.l.hMatrixInput g r).2.2 _ hp.1).2.2.2.2.2 _ 𝒟.symm).2.2.2.le v1
        have : S = 0 := by simpa [MixedShimura2.baseChangeSubmodule] using s1
        rwa [show z = p from Prod.ext (by rw [s2, this]; simp [MixedShimura2.idempotent_combination_mul]) v2]))
    have e1 : Subvariety2 (B.X r) (coordForm (stateAt 𝒟.θ θ)) = Subvariety2 (B.X r) (coordForm (stateAt (MixedShimura2.co M) θ)) := by unfold Siegel2.F.Subvariety2; rw [e]
    have e2 : dim (B.X r) (coordForm (stateAt 𝒟.θ θ)) = dim (B.X r) (coordForm (stateAt (MixedShimura2.co M) θ)) := by unfold Siegel2.F.dim Siegel2.F.chains2; rw [e1]
    simpa only [e1, e2, finrank_bot, add_zero] using al r _ 𝒟 h3 B κ θ 𝒯 b l x n (bottom_generated_lie_le a _)
end MixedShimura3
end
noncomputable section
namespace MixedShimura3
open PureShimura2 PureShimura2.L MixedShimura3.L MixedDatum Siegel2.F Module Matrix Metric Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ} {B : MixedDatum g} {𝔲 : MixedShimura2.Sub r}
theorem _root_.MixedCoordinateModels.fiber_condition_of_inputs {level8 : ℕ} (lb : MixedCoordinateModels.OptimalSubvarietyHypotheses2 level8) (a : OptimalSubvarietyInputs) (x₀ : LieAndAnalyticInputs) (heights_statement_holds : FormCharacterization) (trace_mul_neg : frameTransportUnderBasisChange) (l1 : SpecialSubvarietyAxioms) (locUnif : ProjectionDimensionBound) (quadratic_limit_of_bounded_defect : MixedCoordinateModels.CoordinateComparisonAndActionGraphs level8) (normExponent : MixedCoordinateModels.ProductModelAndOrbitCriterion level8) (al : MixedCoordinateModels.SliceSubvarietyAndDimension level8) : MixedCoordinateModels.FiberConditionOfNoLift level8 := by
  intro g
  refine ZilberPink3.holdsAtLevel.mono (ZilberPink3.holdsAtLevel.conj2 (ZilberPink3.holdsAtLevel.conj2 (ZilberPink3.holdsAtLevel.conj2 (quadratic_limit_of_bounded_defect g) (al g)) (ZilberPink3.holdsAtLevel.conj2 (normExponent g) (MixedCoordinateModels.level_locus_subvariety_and_dim lb a heights_statement_holds quadratic_limit_of_bounded_defect al g)))
    (ZilberPink3.holdsAtLevel.conj2 (lb.good g) (lb.as g))) ?_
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
    have hSupRight2 := (al _ _ (nm _ m1) le_sup_right).2
    have y2 := (al _ _ (nm _ hp) le_sup_right).2
    have hLowerSup := (hLower z₁ v).2.2.2 𝔲 le_sup_left
    have hDerivedSpec := (((((l1 g r B).2 _ _).2 (hWitnessSpec _ (nm _ hp)).1).2.2.2 _ hUOneBound).2.2.1)
    rw [inf_eq_right.2 (show ((MixedShimura2.modular_uniform_below_budget g 𝔲, ⊥) : B.L r) ≤ _ from ⟨le_inf le_sup_left le_sup_right, bot_le⟩), hUOneSpec] at hDerivedSpec
    exact (by omega : ∀ s s' w u m m' m₁ k k', s + u = m → s' + u = m' → m = m₁ → m₁ + k ≤ m' + k' → u ≤ k → w + u = k' → s ≤ s' + w)
      _ _ _ _ _ _ _ _ _ hSupRight2 y2 hMOneSpec hLowerSup hDerivedSpec hSupRight
end MixedShimura3
end
