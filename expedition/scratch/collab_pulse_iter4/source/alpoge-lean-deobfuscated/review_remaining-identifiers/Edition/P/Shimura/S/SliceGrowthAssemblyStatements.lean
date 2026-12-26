/- Reading edition
States at the root level that combined analytic and definability inputs yield a countable
field slice growth bound, a slice dimension reduction, and a family criterion with
countable cover.
-/

import P.Shimura.M.MixedDomainCoordinateModelObligations
import P.Shimura.S.SliceGrowthReductionAssembly

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace MixedShimura3.LevelStructure4
open PureShimura2 MixedDatum Filter Topology MvPolynomial Matrix Metric
open Siegel2 (CoordinateFamily NonzeroScalarProportional)
open Siegel2.F (coordForm formsOver ImportedModel pointClosureOver embed2)
open MixedShimura2 (co siegelBlockMatrices ThetaFamilyStructure)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : MixedDatum g} {κ : Type} [Fintype κ] {θ : Vec2 B.D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)}
  {cellFamily2 : Finset (Finset (Siegel2.LayeredIndex g M))} {l : B.L r} {x z : B.P r}
theorem _root_.MixedCoordinateModels.countable_field_slice_growth_bound {level8 : ℕ} (lb : MixedCoordinateModels.OptimalSubvarietyHypotheses2 level8) (a : OptimalSubvarietyInputs) (y : LieAndAnalyticInputs) (d : FormCharacterization) (l1 : SpecialSubvarietyAxioms) (routing_lower_bound : SpecialLocalParametrization) (q : MixedCoordinateModels.CoordinateComparisonAndActionGraphs level8) (hcLe2 : MixedCoordinateModels.ClosedPullbackFromCombinedDomain level8) (hFinalInput9 : MixedCoordinateModels.LevelSaturatedSlicesClosed level8) : MixedCoordinateModels.CountableFieldSliceGrowthBound level8 := fun g =>
  ZilberPink3.holdsAtLevel.mono (ZilberPink3.holdsAtLevel.conj2 (lb.good g) (ZilberPink3.holdsAtLevel.conj2 (q g) (ZilberPink3.holdsAtLevel.conj2 (hcLe2 g) (hFinalInput9 g))))
  fun M _ ⟨⟨c, cellFamily2, hg⟩, q, hcLe2, hFinalInput9⟩ r 𝔲 𝒟 base_ad_cube_mul_vec B κ _ θ 𝒯 s l x n => by
  have b := a.b.hMLeB2 g r M c cellFamily2 hg
  obtain ⟨⟨hBound52, normExponent⟩, q, -⟩ := q r 𝔲 𝒟 base_ad_cube_mul_vec B κ θ 𝒯 s
  obtain ⟨n', w', -⟩ := MixedShimura3.L.mixed_projection_maps_locus_onto a d n
  have hW := (((l1 g r B).2 l x).2 n).2.1
  have : Countable (SquareMatrix B.E.n ℤ) := inferInstanceAs (Countable (Fin B.E.n → Fin B.E.n → ℤ))
  have : Countable (IntGL B.E.n) := Units.val_injective.countable
  refine exists_countable_subfield_rank_le a.G a.k normExponent hW (fun η : B.E.level2 3 => {z | z.1 ∈ MixedShimura2.lieLocus l.1 x.1 ∧ B.flipFirstBlock z ∈ act2 η.1 '' B.E.subspaceSlice (MixedShimura3.L.ignoreExtra l) (B.flipFirstBlock x)})
    (fun η => ?_) fun z hz => ?_
  · obtain ⟨t1, t2, hTSpec⟩ := PureShimura2.PrimeFiltrationFamily.translateWitt y.lv y.map_arithmeticAction2 (((y.lv B.E 3).1 η.1).1 η.2).1 n'
    by_cases ne : ∃ p : B.P r, p.1 ∈ MixedShimura2.lieLocus l.1 x.1 ∧ B.flipFirstBlock p ∈ act2 η.1 '' B.E.subspaceSlice (MixedShimura3.L.ignoreExtra l) (B.flipFirstBlock x)
    swap
    · exact ⟨0, Nat.zero_le _, ∅, fun _ => x, fun z h => (ne ⟨z, h⟩).elim, fun _ h => h.elim⟩
    obtain ⟨p, p1, p2⟩ := ne
    replace p2 := t2.le p2
    obtain ⟨u1, hVOne, -⟩ := (a.l.hPartitionInput g r _ _ n.1).2.1 _ p1
    obtain ⟨v1, v2⟩ := (y.energyBounds _ _ _ t1).1 _ p2
    have hPairMem : TorsionMatrixCompatibility (B := B) (l.1, (MixedShimura3.L.ignoreExtra l).map (castMap2 η.1).mulVecLin) p := ⟨u1, v1⟩
    obtain ⟨⟨Ω, Φ, op, -, -, -, im, hAnalytic2, -⟩, -⟩ := routing_lower_bound g r B _ p hPairMem
    refine ⟨_, ?_, Ω, Φ, fun z h => im.ge ⟨hVOne.ge h.1, (PureShimura2.PrimeFiltrationFamily.lie_domain_eq_of_admissible p2.2).ge (t2.le h.2)⟩, fun w hw => stateAt_analyticAt a y s (hAnalytic2 w hw)
      ((op.eventually_mem hw).mono fun w u => (((l1 g r B).2 _ p).2 hPairMem).2.1 (im.le ⟨w, u, rfl⟩))⟩
    exact (MixedShimura3.L.mixed_dim_eq_kernel_add_projected a hPairMem.1.2.1).le.trans ((add_le_add (MixedShimura3.L.kernel_inf_dim_constant_on_locus a n.1 p1).le
      ((MixedShimura3.L.locus_dim_mono inf_le_left).trans (v2.trans hTSpec).le)).trans (MixedShimura3.L.mixed_dim_eq_kernel_add_projected a n.1.2.1).ge)
  obtain ⟨T, hT, e⟩ := hFinalInput9 r l.1 x.1 n.1
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (s.model.ne _ hz.1.2)
  obtain ⟨γ, u, T', h', e'⟩ := (Set.ext_iff.1 e z.1).2 ⟨hz.1.1, fun f hf => by
    obtain ⟨k, P, p, -, rfl⟩ := hT hf
    have ev : ∀ w : B.P r, eval (stateAt (co M) θ w) (rename (·, i) P) = θ w.2 i ^ k * eval (co M w.1) P := fun w => by
      rw [eval_rename, ← MixedShimura2.toFiltration_smul2 p]
      exact congrArg (eval · P) (funext fun _ => mul_comm _ _)
    have := hz.2 _ ⟨k, rename (·, i) P, p.rename_isHomogeneous, fun _ => trivial, rfl⟩ fun w hw => (ev w).trans
      (mul_eq_zero_of_right _ (((Set.ext_iff.1 e w.1).1 ⟨1, one_mem _, _, hw.1, (MixedShimura2.arithmeticAction_one_apply _).symm⟩).2 _ hf))
    exact (mul_eq_zero.1 ((ev z).symm.trans this)).resolve_left (pow_ne_zero _ hi)⟩
  have hStateRel : NonzeroScalarProportional (stateAt (co M) θ ((T', z.2) : B.P r)) (stateAt (co M) θ z) :=
    stateAt_proportional_of_both (by rw [e']; exact ((b.mem γ).1 u).2 _ h'.1) ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  obtain ⟨_, ϑ, 𝒱, s'⟩ := y.base B.E 3 three_pos dvd_rfl
  obtain ⟨-, η, hη, v, hWitness, e⟩ := closure_subset_of_closed2 (((q ⊤).1 _).1 (hcLe2 r 𝔲 𝒟 base_ad_cube_mul_vec B κ θ 𝒯 s _ ((y.hPrimeCase B.E 3 _ ϑ 𝒱 three_pos dvd_rfl s' _).1
    (y.alg B.E 3 _ ϑ 𝒱 three_pos dvd_rfl s' _ _ n').1.1))).1 (fun w hw => ⟨hW hw, PureShimura2.PrimeFiltrationFamily.subset_arithmetic_saturation _ _ (w' w hw)⟩)
    (closure_mem_of_proportional hz (y := (T', z.2)) ⟨h'.1, hz.1.2⟩ (projectively_equivalent_symm hStateRel))
  exact ⟨⟨η, hη⟩, _, ⟨h', v, hWitness, e.symm⟩, hStateRel⟩
theorem _root_.MixedCoordinateModels.slice_dimension_reduction {level8 : ℕ} (lb : MixedCoordinateModels.OptimalSubvarietyHypotheses2 level8) (a : OptimalSubvarietyInputs) (y : LieAndAnalyticInputs) (hMax2 : MixedCoordinateModels.ProductModelAndOrbitCriterion level8) : MixedCoordinateModels.SliceDimensionReduction level8 := fun t l1 routing_lower_bound q lc hCoordData2 g =>
  ZilberPink3.holdsAtLevel.mono (ZilberPink3.holdsAtLevel.conj2 (lb.good g) (ZilberPink3.holdsAtLevel.conj2 (hMax2 g) (ZilberPink3.holdsAtLevel.conj2 (q g) (hCoordData2 g))))
  fun M m0 ⟨⟨c, cellFamily2, hg⟩, hMax2, q, hCoordData2⟩ r 𝔲 𝒟 base_ad_cube_mul_vec B κ _ θ 𝒯 s l x n u => by
  have b := a.b.hMLeB2 g r M c cellFamily2 hg
  obtain ⟨⟨hLinear12, hSpecRight⟩, -⟩ := hMax2 r 𝔲 𝒟 base_ad_cube_mul_vec B κ θ 𝒯 s
  obtain ⟨⟨hBound52, normExponent⟩, q, -⟩ := q r 𝔲 𝒟 base_ad_cube_mul_vec B κ θ 𝒯 s
  obtain ⟨K₀, c₀, r₀⟩ := hCoordData2 r 𝔲 𝒟 base_ad_cube_mul_vec B κ θ 𝒯 s l x n
  obtain ⟨⟨Ω, Φ, op, hPhiCont, z, -, im, hAnalytic2, inj, -⟩, -⟩ := routing_lower_bound g r B l x n
  obtain ⟨-, hW, hImSub, -⟩ := ((l1 g r B).2 l x).2 n
  have hImageSub : Φ '' Ω ⊆ B.X r := im.le.trans hW
  have hOrbitSub : MixedDatum.levelOrbit M (pairedLocus l x) ⊆ B.X r := by
    rintro _ ⟨γ, u, δ, v, w, hw, rfl⟩
    obtain ⟨l', n', e, -⟩ := exists_transported_lie a y t base_ad_cube_mul_vec u v n
    exact (((l1 g r B).2 _ _).2 n').2.1 (e.le ⟨w, hw, rfl⟩)
  have F := subvariety_and_dimension_of_analytic_image a.G a.k normExponent hW op hPhiCont z im
    (fun w hw => stateAt_analyticAt a y s (hAnalytic2 w hw) ((op.eventually_mem hw).mono fun w u => hImageSub ⟨w, u, rfl⟩))
    (fun w hw => theta_tangent_eq_zero_of_proportional a y b s op hImageSub hAnalytic2 hw (inj w hw)) fun p hp c h0 hy => by
      obtain ⟨K, s1, s2, ev⟩ := boundedCoannihilator y b s m0 base_ad_cube_mul_vec hp h0
      obtain ⟨q, hq, q0, e⟩ := weightLevelSet (hCompact2 a y t lc m0 base_ad_cube_mul_vec n s1 s2) (fun _ h => normExponent.ne _ (s1 h.2))
        (fun c => (continuousOn_stateAt a y s c).mono fun _ h => s1 h.2) (ev.mono fun u h z hz z0 e => by
          obtain ⟨p, k, o, o'⟩ := exists_mutual_orbit_mem a s1 (h z (hW hz) z0 e)
          exact ⟨p, ⟨orbit_hull_mono (Set.singleton_subset_iff.2 hz) o, k⟩, (sector_and_auxiliary_inputs b s (s1 k) (hW hz)).2 o'⟩) hy
      obtain ⟨w, hw, -, o⟩ := exists_mutual_orbit_mem a hW hq.1
      exact ⟨w, hw, projectively_equivalent_trans ((sector_and_auxiliary_inputs b s (hW hw) (s1 hq.2)).2 o) (proportional_of_chart_eq q0 h0 e)⟩
  obtain ⟨hSubvariety2, fl, -⟩ := F K₀ c₀ r₀
  have e : domainActionMatrix (B.X r) (stateAt (co M) θ) (pairedLocus l x) = MixedDatum.levelOrbit M (pairedLocus l x) := Set.Subset.antisymm
    (fun p hp => by
      obtain ⟨w, hw, o⟩ := fl p hp
      exact orbit_hull_mono (Set.singleton_subset_iff.2 hw) ((sector_and_auxiliary_inputs b s (hW hw) hp.1).1 o)) fun p hp => by
      obtain ⟨w, hw, -, o⟩ := exists_mutual_orbit_mem a hW hp
      exact closure_mem_of_proportional ⟨hW hw, fun _ _ h => h w hw⟩ (hOrbitSub hp) ((sector_and_auxiliary_inputs b s (hW hw) (hOrbitSub hp)).2 o)
  rw [e] at hSubvariety2
  have un : ∀ (l' : B.L r) p, MixedShimura2.modular_uniform_below_budget g 𝔲 ≤ l'.1 → pairedLocus (MixedShimura2.modular_uniform_below_budget g 𝔲, ⊥) p ⊆ pairedLocus l' p := fun _ _ h _ v =>
    ⟨MixedShimura2.locus_mono h _ v.1, MixedShimura3.L.locus_mono bot_le v.2⟩
  have hRegion : Siegel2.F.Subvariety2 (B.X r) (coordForm (stateAt 𝒟.θ θ)) (MixedDatum.levelOrbit M (pairedLocus l x)) := ⟨((q ⊤).1 _).2 ⟨hSubvariety2.1, by
    rintro _ ⟨γ, u', δ, v, w, hw, rfl⟩
    obtain ⟨l', -, e', h⟩ := exists_transported_lie a y t base_ad_cube_mul_vec u' v (hImSub w hw).1
    refine (un l' _ (h _ u)).trans (e'.ge.trans ?_)
    rintro _ ⟨w', hw', rfl⟩
    exact ⟨γ, u', δ, v, w', (hImSub w hw).2.1.le hw', rfl⟩⟩, hSubvariety2.2.1,
    fun Y Z h h' => hSubvariety2.2.2 Y Z (((q ⊤).1 _).1 h).1 (((q ⊤).1 _).1 h').1⟩
  refine ⟨hRegion, ?_⟩
  obtain ⟨S, cS, d⟩ := dim_eq_growth_rate_generic a.G a.k hSpecRight hRegion
  obtain ⟨-, -, p, hp, sub, hPSpec⟩ := F _ (left_independent_input_proof (cS.union (Set.countable_coe_iff.1 c₀))) fun z hz =>
    ((a.k.hRK _ _ K₀ _ _ (normExponent.ne z (hW hz)) (normExponent.ne z (hW hz))).2.2.2 _ fun t h => Subfield.subset_closure (.inr h)).1.trans (r₀ z hz)
  exact (congrArg (· + _) (d _ (fun t h => Subfield.subset_closure (.inl h)) p (mem_orbit_hull hp)
    (Set.Subset.trans (e.ge.trans (closure_subset_of_closed2 (MixedShimura2.closed_of_coeff_set_subset (Set.subset_univ _) (MixedShimura2.locus_closed _ _ _ _)) sub))
      (MixedShimura2.point_closure_subset_of_mem_closed (((q _).1 _).1 (MixedShimura2.locus_closed _ _ _ _)).1 (MixedShimura2.mem_own_locus _ _ (hW hp)))))).trans
    ((((q _).2 p (hW hp)).2.2 (((un l p u).trans (hImSub p hp).2.1.le).trans sub)).symm.trans hPSpec)
theorem _root_.MixedCoordinateModels.family_criterion_countable_cover {level8 : ℕ} (a : OptimalSubvarietyInputs) (y : LieAndAnalyticInputs) (t : frameTransportUnderBasisChange) (l1 : SpecialSubvarietyAxioms) (hMax2 : MixedCoordinateModels.ProductModelAndOrbitCriterion level8) (al : MixedCoordinateModels.SliceSubvarietyAndDimension level8) : MixedCoordinateModels.FamilyCriterionAndCountableCover level8 := fun g =>
  ZilberPink3.holdsAtLevel.mono (ZilberPink3.holdsAtLevel.conj2 (hMax2 g) (al g)) fun M _ ⟨hMax2, al⟩ r 𝔲 𝒟 base_ad_cube_mul_vec B κ _ θ 𝒯 s => by
  obtain ⟨⟨hLinear12, normExponent⟩, -⟩ := hMax2 r 𝔲 𝒟 base_ad_cube_mul_vec B κ θ 𝒯 s
  have hSubvariety2 : ∀ S, uniformAuxiliaryCoordinateData M 𝔲 S → Siegel2.F.Subvariety2 (B.X r) (coordForm (stateAt 𝒟.θ θ)) S := by
    rintro _ ⟨l, x, n, u, rfl⟩
    exact (al r 𝔲 𝒟 base_ad_cube_mul_vec B κ θ 𝒯 s l x n u).1
  refine ⟨⟨hSubvariety2, fun W w => ?_⟩, fun W 𝒞 w => PureShimura2.PrimeFiltrationFamily.subset_member_of_countable_cover a.G.f.binaryTag normExponent w⟩
  have hWSub : W ⊆ B.X r := by obtain ⟨⟨T, -, rfl⟩, -⟩ := w; exact fun _ h => h.1
  obtain ⟨x₁, h₁⟩ := w.2.1
  obtain ⟨𝔭, p1, p2⟩ := (a.l.hMatrixInput g r).2.1
  obtain ⟨_, ⟨⟨l, x, n, u, rfl⟩, hWSubS⟩, hMinimal⟩ := (a.G.f.hFieldInput _ _ _ _ _ normExponent).1.wf {S | uniformAuxiliaryCoordinateData M 𝔲 S ∧ W ⊆ S}
    ⟨_, ⟨(𝔭, ⊤), x₁, ⟨(p2 _ (hWSub h₁).1).1.left_combined_of_linear_input a.l, MixedShimura3.L.paired_point_mem_domain (hWSub h₁), fun _ _ _ _ => trivial, fun _ _ => PureShimura2.L.mem_realSpan_top⟩,
      fun A h => (p1 A).2 (((l1 g r B).1 𝔲 𝒟.symm x₁ (hWSub h₁)).2.1.1.2.1 A h), rfl⟩,
      fun v h => mem_orbit_hull ⟨(p2 _ (hWSub h₁).1).2.1.ge (hWSub h).1, MixedShimura3.L.paired_point_mem_domain (hWSub h), PureShimura2.L.mem_realSpan_top⟩⟩ fun S h => (hSubvariety2 S h.1).1
  refine ⟨_, ⟨⟨l, x, n, u, rfl⟩, hWSubS⟩, ?_⟩
  rintro _ ⟨⟨k, z, n', u', rfl⟩, hZMem⟩
  have : Countable (SquareMatrix B.D.n ℤ) := inferInstanceAs (Countable (Fin B.D.n → Fin B.D.n → ℤ))
  have : Countable (IntGL B.D.n) := Units.val_injective.countable
  have : Countable (Siegel2.MatrixFamily (g + r) ℤ) := inferInstanceAs (Countable (Siegel2.SymplecticIndex (g + r) → Siegel2.SymplecticIndex (g + r) → ℤ))
  have : Countable (Siegel2.SubFamily (g + r)) := Subtype.countable
  have hLx := (((l1 g r B).2 l x).2 n).2.1
  have hKz := (((l1 g r B).2 k z).2 n').2.1
  have key : ∀ p : MixedShimura2.degree_closure_realization g r M × B.D.level2 M, (pairedLocus l x ∩ modularAction p.1.1 p.2.1 '' pairedLocus k z).Nonempty →
      uniformAuxiliaryCoordinateData M 𝔲 (MixedDatum.levelOrbit M (pairedLocus l x ∩ modularAction p.1.1 p.2.1 '' pairedLocus k z)) := fun p ⟨v, h, h'⟩ => by
    obtain ⟨k', m, e, hNeighbor⟩ := exists_transported_lie a y t base_ad_cube_mul_vec p.1.2 p.2.2 n'
    obtain ⟨a1, a2, -⟩ := (((l1 g r B).2 l x).2 n).2.2.1 v h
    obtain ⟨hScaledLe, hTagCapacity, -⟩ := (((l1 g r B).2 k' _).2 m).2.2.1 v (e.le h')
    obtain ⟨c1, c2⟩ := MixedShimura3.L.inf_compatible_and_locus_inter a a1 hScaledLe
    exact ⟨_, v, c1, le_inf u (hNeighbor _ u'), by rw [c2, a2, hTagCapacity, e]⟩
  obtain ⟨_, ⟨p, hp, rfl⟩, c⟩ := PureShimura2.PrimeFiltrationFamily.subset_member_of_countable_cover a.G.f.binaryTag normExponent w ((Set.to_countable
    {p : MixedShimura2.degree_closure_realization g r M × B.D.level2 M | (pairedLocus l x ∩ modularAction p.1.1 p.2.1 '' pairedLocus k z).Nonempty}).image
      fun p => MixedDatum.levelOrbit M (pairedLocus l x ∩ modularAction p.1.1 p.2.1 '' pairedLocus k z)) (by rintro _ ⟨p, hp, rfl⟩; exact (hSubvariety2 _ (key p hp)).1) fun v hWitness => by
    obtain ⟨p, hp, o, o'⟩ := exists_mutual_orbit_mem a hLx (hWSubS hWitness)
    obtain ⟨γ, h1, δ, h2, q, hq, e⟩ := orbit_is_invariant_family a hKz (orbit_hull_mono (Set.singleton_subset_iff.2 (hZMem hWitness)) o)
    have m : p ∈ pairedLocus l x ∩ modularAction γ δ '' pairedLocus k z := ⟨hp, q, hq, e.symm⟩
    exact ⟨_, ⟨(⟨γ, h1⟩, ⟨δ, h2⟩), ⟨p, m⟩, rfl⟩, orbit_hull_mono (Set.singleton_subset_iff.2 m) o'⟩
  refine Set.Subset.trans (hMinimal ⟨key p hp, c⟩ (orbit_hull_mono Set.inter_subset_left)) ((orbit_hull_mono ?_).trans (orbit_is_invariant_family a hKz))
  rintro _ ⟨-, q, hq, rfl⟩
  exact ⟨_, p.1.2, _, p.2.2, q, hq, rfl⟩
end MixedShimura3.LevelStructure4
end
