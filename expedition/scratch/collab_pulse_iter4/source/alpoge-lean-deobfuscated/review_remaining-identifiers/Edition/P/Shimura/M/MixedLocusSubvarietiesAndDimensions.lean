/- Reading edition
Identifies loci with fixed second coordinate and derives subvariety and dimension
statements for level saturations and loci defined over algebraically closed subfields.
-/

import P.Shimura.C.CompatibleLociAndBoundedEnlargement
import P.Shimura.O.OrbitClosureOfAdmissibleSlices
import P.Shimura.L.LieBlockProjectionsAndLocusDimensions
import P.MixedShimura.C.CornerShiftHolomorphyAndCurveInvariance

set_option autoImplicit false
noncomputable section
namespace MixedShimura3
open PureShimura2 PureShimura2.L MixedShimura3.L MixedDatum Siegel2.F Module Matrix Metric Filter Topology
open Siegel2 (NonzeroScalarProportional)
open MixedShimura2 (EventuallyOnPositiveMultiples.mono EventuallyOnPositiveMultiples.conj2)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : MixedDatum g} {𝔲 : MixedShimura2.Sub r}

theorem mem_vertical_locus_iff (a : OptimalSubvarietyInputs) (heights_statement_holds : FormCharacterization) (hyPolar : MixedShimura2.Special2.depth4 𝔲) {x z : B.P r} (h : x ∈ B.X r) :
    z ∈ pairedLocus (MixedShimura2.modular_uniform_below_budget g 𝔲, ⊥) x ↔ z.1 ∈ MixedShimura2.lieLocus (MixedShimura2.modular_uniform_below_budget g 𝔲) x.1 ∧ z.2 = x.2 := and_congr_right fun w => by
  have nu := (((a.l.hMatrixInput g r).2.2 _ h.1).2.2.2.2.2 𝔲 hyPolar).2.1
  have hLeBot : toGeometricPoint3 B (MixedShimura2.modular_uniform_below_budget g 𝔲) ≤ ⊥ := fun c hc => B.sum_single_mul_eq.1 (((LieSubalgebra.mem_bot _).1
    (project_lift_le a (block_projection_mono ((vertical_le_kernel_and_valid a nu.2.1).1.trans block_kernel_eq_lift_bot.le) hc))).trans (map_zero _).symm)
  have hEq := sub_eq_zero.1 (real_span_bot.le (realSpan_le_realSpan_iff.2 hLeBot ((projected_comap_dim_and_locus (B := B) a heights_statement_holds nu).2.2 _ w).2))
  refine ⟨fun u => funext fun i => ?_, fun e => ?_⟩
  · exact (paired_vector_apply_right i).symm.trans ((congrFun (sub_eq_zero.1 (real_span_bot.le u.2)) _).trans (paired_vector_apply_right i))
  · rw [show B.flipFirstBlock z = B.flipFirstBlock x from congrArg₂ (LinearGroup.prob B.e) hEq e]; exact ⟨paired_point_mem_domain h, by simp⟩
theorem bottom_generated_lie_le (a : OptimalSubvarietyInputs) (𝔩 : Siegel2.Lie (g + r)) : MixedShimura2.modular_uniform_below_budget g ⊥ ≤ 𝔩 := LieSubalgebra.lieSpan_le.2 (by
  rintro _ ⟨S, u, rfl⟩
  rw [show S = 0 from u]; simp)
theorem level_locus_subvariety_and_dim (a : OptimalSubvarietyInputs) (heights_statement_holds : FormCharacterization) (quadratic_limit_of_bounded_defect : CoordinateComparisonAndActionGraphs) (al : SliceSubvarietyAndDimension) : ForAllBaseCoordinates fun _ r M _ _ B _ _ θ => ∀ (l : B.L r) x, TorsionMatrixCompatibility l x →
    Subvariety2 (B.X r) (coordForm (stateAt (MixedShimura2.co M) θ)) (levelOrbit M (pairedLocus l x)) ∧ dim (B.X r) (coordForm (stateAt (MixedShimura2.co M) θ)) (levelOrbit M (pairedLocus l x)) = hFinMod l x := fun g =>
  EventuallyOnPositiveMultiples.mono (EventuallyOnPositiveMultiples.conj2 (EventuallyOnPositiveMultiples.conj2 (quadratic_limit_of_bounded_defect g) (al g)) (a.b.stabilizer2 g)) fun M _ ⟨⟨quadratic_limit_of_bounded_defect, al⟩, mu⟩ r _ _ h3 B κ _ θ 𝒯 b l x n => by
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
open MvPolynomial in
theorem exists_finite_field_parameters_for_dim (G : MixedShimura2.GeometricAndArithmeticHypotheses) (k : MixedShimura2.Inputs2) {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ} {𝒯} (m : ImportedModel X θ 𝒯) :
    ∃ t : Finset ℂ, ∀ K : Subfield ℂ, IsAlgClosed K → ↑t ⊆ (K : Set ℂ) → ∀ p ∈ X, Subvariety2 X (coordForm θ) (pointClosureOver X θ K p) ∧
      dim X (coordForm θ) (pointClosureOver X θ K p) = MixedShimura2.growthRate K (θ p) := by
  classical
  choose s hs using fun c => IsNoetherian.noetherian (hSegment θ c X)
  refine ⟨Finset.univ.biUnion fun c => (s c).biUnion fun P => P.support.image fun j => P.coeff j, fun K hK ht p hp => ?_⟩
  have n := m.ne p hp
  obtain ⟨c, hc⟩ := Function.ne_iff.1 n
  obtain ⟨p1, p2, hpThird⟩ := G.f.hScaledOrderBound κ K (embed2 θ c p)
  have ev : ∀ j (F : MvPolynomial κ ℂ), F.IsHomogeneous j → (eval (embed2 θ c p) F = 0 ↔ eval (θ p) F = 0) := fun j F h => by
    rw [MixedShimura2.normalized_coords_eq_inv_smul, MixedShimura2.toFiltration_smul2 h, mul_eq_zero, or_iff_right (pow_ne_zero _ (inv_ne_zero hc))]
  have e : gradingPoly X θ (definingIdealOver K (embed2 θ c p)) = pointClosureOver X θ K p := Set.ext fun τ => and_congr_right fun _ =>
    ⟨fun h => by rintro _ ⟨j, F, a, b, rfl⟩ z; exact h F (Ideal.subset_span ⟨b, (ev j F a).2 z⟩) j a, fun h Q a j b =>
      Submodule.span_induction (p := fun Q _ => eval (θ τ) Q = 0) (fun F u => h _ ⟨j, F, u.1, u.2.1, rfl⟩ ((ev j F u.1).1 u.2.2)) (map_zero _)
        (fun _ _ _ _ a b => by rw [map_add, a, b, add_zero]) (fun c _ _ a => by rw [smul_eval, a, mul_zero]) (p2 Q a j b)⟩
  obtain ⟨T, t1, t2⟩ := m.ratIndicator p hp
  obtain ⟨cartanForm_map_one, complement_mul_add⟩ := (((G.f.hAnticommutators _ _ X θ 𝒯 m).2 c).2 (definingIdealOver K (embed2 θ c p)) ((hs c).ge.trans (Submodule.span_mono fun P u =>
    ⟨fun j => (em (P.coeff j = 0)).elim (fun z => z ▸ K.zero_mem) fun z => ht (by
        simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.coe_image]
        exact ⟨c, by simp, P, u, j, mem_support_iff.2 z, rfl⟩),
      (hs c).le (Submodule.subset_span u) _ ⟨p, ⟨hp, hc⟩, rfl⟩⟩))).2 (p1 hK) ⟨T, t1, fun u => by
    have : eval (embed2 θ c p) (∏ i ∈ T, MvPolynomial.X i) = 0 :=
      (show definingIdealOver K (embed2 θ c p) ≤ RingHom.ker (eval _) from Ideal.span_le.2 fun P h => h.2) u
    simp only [map_prod, eval_X, embed2] at this
    exact Finset.prod_ne_zero_iff.2 (fun i hi => div_ne_zero (Finset.prod_ne_zero_iff.1 t2 i hi) hc) this⟩
  rw [e] at cartanForm_map_one complement_mul_add
  refine ⟨cartanForm_map_one, eq_of_forall_le_iff fun j => ?_⟩
  rw [(G.f.hFieldInput _ _ X θ 𝒯 m).2 _ c cartanForm_map_one ⟨p, MixedShimura2.mem_own_locus _ _ hp, hc⟩, complement_mul_add, (G.f.hAdjointPairs _ _ (p1 hK)).1, (k.hRK _ _ K _ _ n n).1 c hc]
  exact exists_congr fun i => hpThird j i

theorem assemble_mixed_model_consequence (a : OptimalSubvarietyInputs) (x₀ : LieAndAnalyticInputs) (heights_statement_holds : FormCharacterization) (routing_lower_bound : SpecialLocalParametrization) (normExponent : ProductModelAndOrbitCriterion) : GeometryFromTransportAndInverse := by
  classical
  intro hBase l1 hStep quadratic_limit_of_bounded_defect al w0 ge g
  refine EventuallyOnPositiveMultiples.mono (EventuallyOnPositiveMultiples.conj2 (EventuallyOnPositiveMultiples.conj2 (EventuallyOnPositiveMultiples.conj2 (quadratic_limit_of_bounded_defect g) (al g)) (EventuallyOnPositiveMultiples.conj2 (w0 g) (ge g))) (EventuallyOnPositiveMultiples.conj2 (normExponent g) (level_locus_subvariety_and_dim a heights_statement_holds quadratic_limit_of_bounded_defect al g))) ?_
  rintro M M0 ⟨⟨⟨quadratic_limit_of_bounded_defect, al⟩, w0, ge⟩, normExponent, a0⟩ r 𝔲 𝒟 h3 B κ _ θ 𝒯 b V hV
  obtain ⟨⟨model, m₀⟩, quadratic_limit_of_bounded_defect, -⟩ := quadratic_limit_of_bounded_defect r 𝔲 𝒟 h3 B κ θ 𝒯 b
  obtain ⟨⟨hmZero, m₁⟩, sep⟩ := normExponent r 𝔲 𝒟 h3 B κ θ 𝒯 b
  replace al := al r 𝔲 𝒟 h3 B κ θ 𝒯 b
  replace a0 := a0 r 𝔲 𝒟 h3 B κ θ 𝒯 b
  have n₀ := (a.G.f.hFieldInput _ _ _ _ _ m₀).1
  have n₁ := (a.G.f.hFieldInput _ _ _ _ _ m₁).1
  obtain ⟨-, cp, hcp, hComponentSpec3, -⟩ := a.G.f.hNSucc _ _ _ n₀
  obtain ⟨int, -, -, hStageSpec, st⟩ := a.G.f.hNSucc _ _ _ n₁
  obtain ⟨t₀, g₀⟩ := exists_finite_field_parameters_for_dim a.G a.k m₀
  obtain ⟨t₁, g₁⟩ := exists_finite_field_parameters_for_dim a.G a.k m₁
  have fd : ∀ Y, Closed2 (B.X r) (coordForm (stateAt 𝒟.θ θ)) Y → ∃ K : Subfield ℂ, (K : Set ℂ).Countable ∧ Closed2 (B.X r) (formsOver (stateAt 𝒟.θ θ) K) Y ∧
      IsAlgClosed K ∧ ↑t₀ ⊆ (K : Set ℂ) ∧ ↑t₁ ⊆ (K : Set ℂ) := fun Y h => by
    obtain ⟨s, c⟩ := ((a.G.f.hBinaryInput _ _ _ _).1 Y h).1
    obtain ⟨_, _, K, -, k2, hLower8, -, -, hKProp⟩ := MixedShimura2.exists_countable_closed_field (s ∪ (t₀ ∪ t₁))
    simp only [Finset.coe_union, Set.union_subset_iff] at hKProp
    exact ⟨K, Set.countable_coe_iff.1 hLower8, MixedShimura2.closed_of_coeff_set_subset (Subfield.closure_le.2 hKProp.1) c, k2, hKProp.2⟩
  have du : ∀ W Y, Subvariety2 (B.X r) (coordForm (stateAt (MixedShimura2.co M) θ)) W → Closed2 (B.X r) (coordForm (stateAt 𝒟.θ θ)) Y → W ⊆ Y → ∃ W',
      Subvariety2 (B.X r) (coordForm (stateAt 𝒟.θ θ)) W' ∧ W ⊆ W' ∧ W' ⊆ Y ∧
        dim (B.X r) (coordForm (stateAt (MixedShimura2.co M) θ)) W ≤ dim (B.X r) (coordForm (stateAt 𝒟.θ θ)) W' + finrank ℚ 𝔲 := fun W Y w y s => by
    obtain ⟨K, k1_2, k2, hLower8, hPowEq19, hMulLe18⟩ := fd Y y
    obtain ⟨q, cartanForm_map_one, complement_mul_add⟩ := (a.G.f.binaryTag _ _ _ _ _ m₀).1 W K w k1_2
    have hq := (complement_mul_add cartanForm_map_one).1
    refine ⟨_, (g₁ K hLower8 hMulLe18 q hq).1, complement_mul_add.trans (MixedShimura2.point_closure_subset_of_mem_closed (((quadratic_limit_of_bounded_defect K).1 _).1 (MixedShimura2.locus_closed _ _ _ q)).1 (MixedShimura2.mem_own_locus _ _ hq)), MixedShimura2.point_closure_subset_of_mem_closed k2 (s cartanForm_map_one), ?_⟩
    rw [(g₁ K hLower8 hMulLe18 q hq).2]
    exact ((hComponentSpec3 _ _ complement_mul_add).trans (g₀ K hLower8 hPowEq19 q hq).2.le).trans ((quadratic_limit_of_bounded_defect K).2 q hq).2.1
  have eq₁ : ∀ W W', Subvariety2 (B.X r) (coordForm (stateAt 𝒟.θ θ)) W → Subvariety2 (B.X r) (coordForm (stateAt 𝒟.θ θ)) W' → W ⊆ W' →
      dim (B.X r) (coordForm (stateAt 𝒟.θ θ)) W' ≤ dim (B.X r) (coordForm (stateAt 𝒟.θ θ)) W → W = W' := fun W W' u v s d =>
    by_contra fun ne => absurd ((st W u).2 W' v (s.ssubset_of_ne ne)) (not_lt.2 d)
  obtain ⟨c1, c2⟩ := cp V (((quadratic_limit_of_bounded_defect ⊤).1 V).1 hV.1).1
  choose! 𝒰 u1 hLeMul3 using ge r 𝔲 𝒟 h3 B κ θ 𝒯 b
  refine ⟨_, c1.biUnion fun Y y => u1 Y y.1.1, fun W w => ?_⟩
  obtain ⟨Z₀, z₀⟩ := (w0 r 𝔲 𝒟 h3 B κ θ 𝒯 b).1.2 W w.1
  have d₀ := defect_eq_dim_sub_of_least a.G.f.hNSucc n₁ z₀
  obtain ⟨⟨l₀, y₀, hlZero, hyZero, rfl⟩, hSpec⟩ := z₀.1
  obtain ⟨K, k1_2, k2, hLower8, hPowEq19, hMulLe18⟩ := fd W w.1.1
  obtain ⟨p, p1, p2⟩ := (a.G.f.binaryTag _ _ _ _ _ m₁).1 W K w.1 k1_2
  have hp := (p2 p1).1
  have nu := fun x h => ((l1 g r B).1 𝔲 𝒟.symm x h).2.1
  obtain ⟨p', hpMem, hSubset2⟩ := (a.G.f.binaryTag _ _ _ _ _ m₀).1 _ K (a0 _ p (nu p hp)).1 k1_2
  have hp' := (hSubset2 hpMem).1
  have par := (sep p hp p' hp').2 hpMem
  have hImageSub : pairedLocus (MixedShimura2.modular_uniform_below_budget g 𝔲, ⊥) p' ⊆ pointClosureOver (B.X r) (stateAt (MixedShimura2.co M) θ) K p' := fun z u => hSubset2 (by
    have hz := (((l1 g r B).2 _ _).2 (nu p' hp')).2.1 u
    obtain ⟨s, s0, e⟩ := par
    obtain ⟨s', hsMem, e'⟩ := (sep p' hp' z hz).2 (mem_orbit_hull u)
    exact (sep p hp z hz).1 ⟨s' * s, mul_ne_zero hsMem s0, by rw [e', e, mul_smul]⟩)
  obtain ⟨s₀, e₀⟩ := g₀ K hLower8 hPowEq19 p' hp'
  have e₁ := ((quadratic_limit_of_bounded_defect K).2 p' hp').2.2 hImageSub
  have e₂ := (hStageSpec _ _ (p2.trans (MixedShimura2.locus_eq_of_proportional K par).ge)).trans (g₁ K hLower8 hMulLe18 p' hp').2.le
  have hBound := MixedShimura2.point_closure_subset_of_mem_closed (((quadratic_limit_of_bounded_defect K).1 W).1 k2).1 (MixedShimura2.N.mem_closed_of_proportional k2 p1 hp' par)
  obtain ⟨Y, hYMem, y2⟩ := (hcp _ c1 fun Y y => y.1.1.1).2 _ s₀ ((hBound.trans w.2.1).trans c2.le)
  obtain ⟨W₁, v1, v2, v3⟩ := exists_superset_mass_le a.G.f.hNSucc n₀ (uniformAuxiliaryCoordinateData M ⊥) s₀ y2
  obtain ⟨l, m, x, n, le⟩ := hLeMul3 Y hYMem.1.1 W₁ v2
  have d₁ := defect_eq_dim_sub_of_least a.G.f.hNSucc n₀ le
  have d₂ := defect_le_dim_sub3 (X := B.X r) (𝓕 := coordForm (stateAt (MixedShimura2.co M) θ)) (SpecialSet2 := uniformAuxiliaryCoordinateData M ⊥) ⟨l₀, y₀, hlZero, bottom_generated_lie_le a _, rfl⟩ (hBound.trans hSpec)
  have ul : MixedShimura2.modular_uniform_below_budget g 𝔲 ≤ l.1 := by
    obtain ⟨⟨Ω, Φ, f1, f2, hCombined3, hConstraint, hSpec12, hRest, -⟩, -⟩ := routing_lower_bound g r B _ p' (nu p' hp')
    obtain ⟨_, ⟨⟨γ, δ⟩, ⟨i, d⟩, rfl⟩, h⟩ := hStep g r B _ Ω Φ ((fun q : Siegel2.SubFamily (g + r) × IntGL B.D.n => modularAction q.1 q.2 '' pairedLocus l x) ''
      {q | MixedShimura2.FixesLowVectors q.1 ∧ q.2 ∈ B.D.level2 3}) f1 (f2.isConnected ⟨0, hCombined3⟩) hRest (hSpec12.le.trans (((l1 g r B).2 _ _).2 (nu p' hp')).2.1)
      ((Set.to_countable _).image _) (by
        rintro _ ⟨⟨γ, δ⟩, ⟨i, d⟩, rfl⟩
        obtain ⟨η, -, -, -, t⟩ := (hBase g r B).1 γ i δ d
        obtain ⟨l', -, -, -, t⟩ := t l
        exact ⟨l', _, (t x n).1, (t x n).2.2.1⟩)
      ⟨0, hCombined3, (f1.eventually_mem hCombined3).mono fun w hw => by
        obtain ⟨γ, i, δ, d, z, q, e⟩ := le.1.2 (v1 (hImageSub (hSpec12.le ⟨w, hw, rfl⟩)))
        exact ⟨_, ⟨(γ, δ), ⟨MixedShimura2.fixes_low_of_mem_level_group a.l i, roundedWeight_le_scaled x₀.lv _ h3 d⟩, rfl⟩, z, q, e.symm⟩⟩
    obtain ⟨η, -, -, -, t⟩ := (hBase g r B).1 γ i δ d
    obtain ⟨l', c, -, -, t⟩ := t l
    have h' := (hSpec12.ge.trans h).trans (t x n).2.2.1.le
    obtain ⟨hLeft, hRight, -⟩ := (a.l.hPartitionInput g r _ _ (t x n).1.1).2.1 p'.1 (h' (((l1 g r B).2 _ _).2 (nu p' hp')).1).1
    have ev := (locus_subset_iff_tangent_span_le a (nu p' hp').1 hLeft).1 fun T u => hRight.ge (h' (a := (T, p'.2)) ((mem_vertical_locus_iff a heights_statement_holds 𝒟.symm hp').2 ⟨u, rfl⟩)).1
    refine (MixedShimura2.eq_zero_of_posDef_adjoint_trace a.G a.l (MixedShimura2.fixes_low_inv a.l i) (MixedShimura2.lie_conjugacy_inv γ c)).2.1 𝔲 fun A hA => ?_
    obtain ⟨S, s1, rfl⟩ := ((a.l.hML2 g r).2.2.1 𝔲 A).1 hA
    exact (a.l.hPartitionInput g r _ _ hLeft).2.2.2.2 S (ev (MixedShimura2.N.corner_span_le_tangentImage a.l 𝒟.symm hp'.1
      ⟨MixedShimura2.local_rules (MixedShimura2.realMatrix S), Submodule.subset_span ⟨S, s1, by ext; simp [MixedShimura2.local_rules, MixedShimura2.realMatrix]⟩, rfl⟩))
  obtain ⟨W', hWOpen, hWSub, hWCard, hWCost⟩ := du W₁ _ v2.1 (int _ _ hV.1 (al l x n ul).1.1) (Set.subset_inter (v2.2.1.trans hYMem.1.2) le.1.2)
  obtain ⟨W'', hCard, -, hSubset, hRest2⟩ := du _ _ s₀ (int _ _ w.1.1 hWOpen.1) (Set.subset_inter hBound (v1.trans hWSub))
  have hWSub2 : W ⊆ W' := (eq₁ _ _ hCard w.1 (hSubset.trans Set.inter_subset_left) (by omega)).ge.trans (hSubset.trans Set.inter_subset_right)
  have d₃ := defect_le_dim_sub3 (X := B.X r) (𝓕 := coordForm (stateAt 𝒟.θ θ)) (SpecialSet2 := uniformAuxiliaryCoordinateData M 𝔲) ⟨l, x, n, ul, rfl⟩ (hWCard.trans Set.inter_subset_right)
  have f1 := (al l x n ul).2
  have f2 := (al l₀ y₀ hlZero hyZero).2
  have hCombined3 := (a0 l x n).2
  have hConstraint := (a0 l₀ y₀ hlZero).2
  have hSpec12 := (d₁.ge.trans v3).trans d₂
  obtain rfl : W = W' := by_contra fun ne => by
    have := (d₀.ge.trans_lt (w.2.2 W' hWOpen (hWSub2.ssubset_of_ne ne) (hWCard.trans Set.inter_subset_left))).trans_le d₃
    omega
  refine ⟨l, Set.mem_biUnion hYMem m, x, n, ul, ?_⟩
  rw [← eq₁ _ _ (al l₀ y₀ hlZero hyZero).1 (al l x n ul).1 (z₀.2 ⟨⟨l, x, n, ul, rfl⟩, hWCard.trans Set.inter_subset_right⟩) (by omega)]
  exact z₀
end MixedShimura3
