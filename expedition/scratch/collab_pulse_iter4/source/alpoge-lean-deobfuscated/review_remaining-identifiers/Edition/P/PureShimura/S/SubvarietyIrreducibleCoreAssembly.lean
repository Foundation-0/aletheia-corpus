/- Reading edition
Defines a property giving each subvariety an analytically irreducible, lattice-invariant
core with rigid analytic vanishing. Assembles many earlier inputs to prove it and then
derive the final statement.
-/

import P.PureShimura.E.EquivariantFunctionAlgebra
set_option autoImplicit false
noncomputable section
namespace PureShimura2.H.SubvarietyAssembly
open Matrix Complex Filter Topology Metric Siegel2.AnalyticUniformization MixedShimura2.AnalyticUniformization PureShimura2.FunctionalTranscendence PureShimura2.L NormedSpace
def SubvarietyIrreducibleCore : Prop := ForAllThetaBases fun D M _ _ θ => ∀ W, Siegel2.F.Subvariety2 D.X (Siegel2.F.coordForm θ) W →
  ∃ (B : Set (Vec2 D.n ℝ)) (h : Vec2 D.n ℝ → ℂ) (U : RationalSubspace D.n), B ⊆ W ∧ h ∈ Siegel2.F.coordForm θ ∧ (∃ y ∈ W, h y ≠ 0) ∧
    (∀ y ∈ W, h y ≠ 0 → y ∈ orbitSet (D.level2 M) B) ∧ D.IsAnalyticallyIrreducible B ∧
    (∀ y ∈ B, D.IsMinimalLie U y ∧ B ⊆ D.subspaceSlice U y ∧ ∀ f, D.IsHolomorphicAtIdentity f → (∀ᶠ x in 𝓝[B] y, f x = 0) → ∀ x ∈ B, f x = 0) ∧
    ∃ Γ ≤ D.level2 M, ∃ 𝓡 : Subalgebra ℂ (Vec2 D.n ℝ → ℂ), (∀ γ ∈ Γ, ∀ y ∈ B, act2 γ y ∈ B) ∧ N.ComplexStructureProjections.HasPolynomialCoordinates 𝓡 permutationTags ∧
      ∀ F ∈ 𝓡, ∀ x, (∀ γ ∈ Γ, F (act2 γ x) = 0) → ∀ y ∈ B, ∀ z ∈ project2 U, ∀ γ ∈ Γ,
        F (act2 γ (exp (ad D.L ℝ (ad D.L ℝ y *ᵥ z)) *ᵥ x)) = 0
theorem subvariety_core_of_inputs (u1 : hNeg) (hLeMul3 : MatrixInvDetDerivative) (key : KeyVanishingStatement) (reduction_main2 : ChartVariationExists) (chartBound_scale : PeriodCoordinateTopology) (hFinMod : DefiningMatrixHeightBound) (hWeight4 : ThetaRatioClosureStatement) (hModelInput : FunctionalTranscendence.IdentityPrincipleOnCover) (hModelAux3 : FunctionalTranscendence.ZeroProductOnConnectedCover)
    (hLocalCover4 : FunctionalTranscendence.ConnectedPrimeLocusLift) (mon : FunctionalTranscendence.CanonicalHeightBoundForInducedHom) (ub : UniformBounds2) : SubvarietyIrreducibleCore := by
  intro D M κ _ θ 𝒯 hM h3 hB W hW
  obtain ⟨c, hc⟩ := chartBound_scale D
  obtain ⟨a, ρ, hWeightControl, hAdmissibleSequence, hImageCondition, h₁, h₂⟩ := hc M
  obtain ⟨-, -, -, -, hChartCondition⟩ := hFinMod D c
  have hWs : ∀ y ∈ W, y ∈ D.X := fun y h => by
    obtain ⟨_, -, rfl⟩ := hW.1
    exact h.1
  obtain ⟨pointInW, hy1⟩ := hW.2.1
  obtain ⟨c₀, h0⟩ := Function.ne_iff.1 (hB.model.ne pointInW (hWs _ hy1))
  obtain ⟨T, hT, 𝒰, s1, s2, hNeighborhoodCondition⟩ := exists_chart_containing3 hB.model (hWs _ hy1) h0
  obtain ⟨U, -, hDomainCondition, hx, sep, -⟩ := ub D c M a ρ hWeightControl hAdmissibleSequence h₁ h₂ hImageCondition κ θ 𝒯 hM hB T hT 𝒰 s1 c₀ s2
  obtain ⟨hhom, hprime⟩ := hWeight4 _ _ D.X θ 𝒰 _ s2
  obtain ⟨P, hP, hPCondition, hiff⟩ := hprime (fun x hx0 => hB.model.image x
    (Function.ne_iff.2 ⟨c₀, Finset.prod_ne_zero_iff.1 hx0 _ s2⟩) ⟨T, hT, Finset.prod_ne_zero_iff.2 fun k hk =>
      Finset.prod_ne_zero_iff.1 hx0 _ (s1 hk)⟩) W hW ⟨pointInW, hy1, hNeighborhoodCondition⟩
  have hxp : ∀ v, U.x v = ratioCoords2 θ c₀ 𝒰 (c.pt v) := fun v => by rw [hx]
  have hChartCoordEq : ∀ y ∈ nonvanishingLocus D.X θ 𝒰, c.cd y ∈ U.Ω ∧ U.x (c.cd y) = ratioCoords2 θ c₀ 𝒰 y := fun y h =>
    ⟨hDomainCondition ▸ ⟨(c.bij.2 y h.1).1, by rwa [Set.mem_preimage, (c.bij.2 y h.1).2.1]⟩, by rw [hxp, (c.bij.2 y h.1).2.1]⟩
  obtain ⟨n, i, Q, S, Γ, -, hcov, hconn, hS, hCoverConclusion⟩ := hLocalCover4 _ _ U P hP fun z hz => by
    obtain ⟨y, hy, rfl⟩ := hPCondition hz
    exact ⟨_, (hChartCoordEq y hy).1, (hChartCoordEq y hy).2⟩
  have hO := fun p hp => hDomainCondition.subset (hS p hp).1.2.1
  have ac := fun (γ : D.level2 M) p hp => (congrArg c.pt (act_of_mem γ (hO p hp).1)).trans (hImageCondition.point2 γ (hO p hp).1)
  obtain ⟨V, hV⟩ := mon D c M a ρ hWeightControl hAdmissibleSequence h₁ h₂ hImageCondition _ _ _ S Γ hcov hconn
  obtain ⟨R, r1, r2⟩ := reduction_main2 D c M a ρ hWeightControl hAdmissibleSequence h₁ h₂ hImageCondition
  obtain ⟨Φ, hΦ, hPhiSpec⟩ := hhom (MvPolynomial.rename i Q.h)
  simp only [MvPolynomial.eval_rename] at hPhiSpec
  have hPointMemW : ∀ p ∈ S, c.pt p.2.1 ∈ W := fun p hp => (hiff _ (hO p hp).2).1 (hxp _ ▸ (hS p hp).2.1)
  have hAnalytic2 := fun f hf p hp => ((hChartCondition f).1 hf _ (hO p hp).1).comp_of_eq (analyticAt_fst.comp (analyticAt_snd (p := p))) rfl
  have hRepresentationAction : ∀ γ x, frameZeroSet (R.ρ γ) *ᵥ x = act2 γ.1 x := fun γ x => congrArg (frameZeroSet · *ᵥ x) (r1 γ)
  refine ⟨(fun p => c.pt p.2.1) '' S, Φ, V, ?_, hΦ, ?_, fun y hy h0 => ?_, fun f f' hf hf' h => ?_,
    fun y hy => ⟨(hV.hConv2 y hy).1, (hV.hConv2 y hy).2, fun f hf z => ?_⟩, Γ.map (D.level2 M).subtype,
    Subgroup.map_subtype_le _, curve_valuation_ratio_cases R, ?_, base_proof u1 hLeMul3 D.mem (fun γ => r1 γ ▸ cast_matrix_intertwines_ad (HasBoundedAnnihilatingPolynomial.isAut_of_mem_congruence γ.2))
      fun w => ⟨_, (r2 w).trans (ad_smul _ _).symm⟩, fun F hF x z => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact hPointMemW p hp
  · obtain ⟨p, hp⟩ := hconn.nonempty
    exact ⟨_, hPointMemW p hp, (hPhiSpec _ (hO p hp).2.1).2 ⟨(hO p hp).2, by rw [← hxp, (hS p hp).2.2]; exact (hcov.mem p hp).1⟩⟩
  · obtain ⟨h3, h4⟩ := (hPhiSpec _ (hWs y hy)).1 h0
    obtain ⟨p, hp, hpx⟩ := hCoverConclusion _ ((hiff _ h3).2 hy) h4
    obtain ⟨γ, -, hh⟩ := sep _ (hS p hp).1.2.1 _ (hChartCoordEq y h3).1 (hpx.trans (hChartCoordEq y h3).2.symm)
    exact ⟨γ.1, γ.2, _, ⟨p, hp, rfl⟩, (c.bij.2 y h3.1).2.1.symm.trans ((congrArg c.pt hh).trans (ac γ p hp))⟩
  · simp only [Set.forall_mem_image] at h ⊢
    exact hModelAux3 _ _ _ _ S Γ hcov hconn.isPreconnected (fun p => f (c.pt p.2.1)) (fun p => f' (c.pt p.2.1)) fun p hp =>
      ⟨hAnalytic2 f hf p hp, hAnalytic2 f' hf' p hp, h hp⟩
  · obtain ⟨p, hp, rfl⟩ := hy
    obtain ⟨r, hRadiusPos, 𝓑, -, b1, b2⟩ := hcov.loc p.1 (hcov.mem p hp).1
    obtain ⟨γ, hγ, σ, hσ, e⟩ := b2 p hp (mem_ball_self hRadiusPos)
    have m := (b1 σ hσ).2 _ (mem_ball_self hRadiusPos)
    have t := ((b1 σ hσ).1 _ (mem_ball_self hRadiusPos)).continuousAt
    have t1 := (((action_identities_hold _ (σ p.1).1).2 γ ((hcov.mem _ m).2 γ hγ)).1.continuousAt.comp (f := fun w => (σ w).1) t.fst).prodMk t.snd
    have ev := mem_of_superset (ball_mem_nhds p.1 hRadiusPos) fun w hw => hcov.exists_stabilize_of_monotone γ hγ _ ((b1 σ hσ).2 w hw)
    have tt : Tendsto (fun w => c.pt (actFiber γ (σ w)).1) (𝓝 p.1) (𝓝[(fun p => c.pt p.2.1) '' S] c.pt p.2.1) :=
      tendsto_nhdsWithin_iff.2 ⟨(c.hAnalytic2.1 _ (hO p hp).1).continuousAt.tendsto.comp (by rw [e]; exact t1.fst),
        mem_of_superset ev fun w hw => ⟨_, hw, rfl⟩⟩
    exact Set.forall_mem_image.2 (hModelInput _ _ _ _ S Γ hcov hconn.isPreconnected (fun p => f (c.pt p.2.1))
      (fun p hp => (hAnalytic2 f hf p hp).restrictScalars) ⟨p.1, fun w => actFiber γ (σ w), t1, Filter.Eventually.and ev
        (tt.eventually z)⟩)
  · rintro _ ⟨δ, hδ, rfl⟩ _ ⟨p, hp, rfl⟩
    exact ⟨_, hcov.exists_stabilize_of_monotone δ hδ p hp, ac δ p hp⟩
  rintro _ ⟨p, hp, rfl⟩ w hw _ ⟨δ, hδ, rfl⟩
  refine (congrArg F (hRepresentationAction δ _)).symm.trans (vanishing_exp_span_differences key hcov hconn hF (fun γ m => hRepresentationAction γ x ▸ z _ ⟨γ, m, rfl⟩)
    (Submodule.mem_comap.1 (ad_mulVec_mem_of_generators (L := D.L) (y := c.pt p.2.1) (W := Submodule.comap (adLinear D.L ℝ) _) (fun x hx => ?_) w hw)) δ hδ)
  obtain ⟨m, t, γ, h1, h2⟩ := hV.span x hx
  have e : ad D.L ℚ x = ∑ j, t j • (castMap2 (γ j) - 1) := Matrix.ext_of_mulVec_single fun k => ad_injective D.mem (by
    rw [ad_bracket_eq_commutator, h2, sum_mulVec, ad_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [smul_mulVec, ad_smul, sub_mulVec, one_mulVec, ad_sub, show castMap2 (γ j) = hgZero2 ℚ (γ j) from rfl,
        ad_mul_vec_eq_conjugate (HasBoundedAnnihilatingPolynomial.isAut_of_mem_congruence (M := M) ((h1 j).elim fun δ z => z.2 ▸ δ.2))])
  rw [ad_mul_vec_antisymm, ad_rat_cast_real, e, show realMatrix (∑ j, t j • (castMap2 (γ j) - 1)) = ∑ j, (t j : ℝ) • (hgZero2 ℝ (γ j) - 1) from
    Matrix.ext fun i l => by simp [realMatrix, castMap2, Matrix.sum_apply, one_apply, apply_ite (Rat.cast : ℚ → ℝ)], sum_mulVec]
  refine neg_mem (sum_mem fun j _ => ?_)
  obtain ⟨β, hβ, b⟩ := h1 j
  rw [smul_mulVec, sub_mulVec, one_mulVec]
  refine Submodule.smul_mem _ _ ((Submodule.smul_mem_iff _ (two_ne_zero' ℝ)).1
    (Submodule.subset_span ⟨_, hcov.exists_stabilize_of_monotone β hβ p hp, p, hp, ?_⟩))
  rw [r2, r2, map_smul, map_sub, smul_sub, ← b]
  exact congrArg (fun y => (2 : ℝ) • ad D.L ℝ y - _) (ac β p hp).symm

theorem main_of_subvariety_core (ch : N.BoundedFrobeniusPrime) (energyBounds : F.SubvarietyBasicProperties) (al : ThetaAlgebraicityFromTorsion) (fieldInput2 : F.LocalFinitenessAndTranslateLifting) (hInput30 : SubvarietyIrreducibleCore) : OrbitDensityOnSubvarieties := fun D M κ _ θ 𝒯 M0 hCommutators hB => by
  have a1 : ∀ x : Vec2 D.n ℝ, act2 1 x = x := fun x => (congrArg (· *ᵥ x) cast_integral_matrix_one).trans (one_mulVec x)
  refine ⟨fun x hx P z y' hy' => ?_, fun W hW => ?_⟩
  · have n0 : D.TorsionMatrixCompatibility ⊤ D.y₀ := ⟨HasBoundedAnnihilatingPolynomial.basePoint_mem, fun _ _ _ _ => trivial, fun _ _ => mem_realSpan_top⟩
    have hW := (al D M _ θ 𝒯 M0 hCommutators hB _ _ n0).1
    obtain ⟨B, h, U, -, h1, ⟨y₁, m1, n1⟩, h2, -, h3, Γ, le, 𝓡, -, hSub13, k⟩ := hInput30 D M _ θ 𝒯 M0 hCommutators hB _ hW
    obtain ⟨-, -, y, hy, -⟩ := h2 _ m1 n1
    obtain ⟨t, sub, -⟩ := h3 y hy
    have h5 := (hW.2.2 _ {x ∈ D.X | ∀ f ∈ ({h} : Set _), f x = 0} (al D M _ θ 𝒯 M0 hCommutators hB _ _ t.1).1.1
      ⟨_, Set.singleton_subset_iff.2 h1, rfl⟩ fun x m => (ne_or_eq (h x) 0).imp
        (fun k => (h2 x m k).imp fun _ k => ⟨k.1, k.2.imp fun _ k => ⟨sub k.1, k.2⟩⟩)
        fun k => ⟨hW.1.elim fun _ e => (e.2.le m).1, fun f e => e ▸ k⟩).resolve_right fun k => n1 ((k m1).2 h rfl)
    obtain ⟨γ, hγ, hGammaWitness⟩ := (fieldInput2 D U y t.1).2 M _ _ n0 fun x m => h5 ⟨1, one_mem _, x, m, (a1 x).symm⟩
    have h7 : D.X ⊆ D.subspaceSlice U y := by
      have := Set.image_mono (f := act2 γ⁻¹) (show D.X ⊆ _ from fun x m => hGammaWitness ⟨m, mem_realSpan_top⟩)
      rwa [(HasBoundedAnnihilatingPolynomial.isAut_of_mem_congruence (inv_mem hγ)).2, ← arithmeticAction_mul_apply, inv_mul_cancel, arithmeticAction_one_apply] at this
    obtain ⟨F, hF, e⟩ := exists_mem_eval_eq_zero_iff ch hSub13 P
    obtain ⟨z₁, hFirstZMem, e1⟩ := exists_exp_ad_eq energyBounds t.1 (h7 hx)
    obtain ⟨z₂, hSecondZMem, e2⟩ := exists_exp_ad_eq energyBounds t.1 (h7 hy')
    have := k F hF _ (k F hF x (fun γ m => (e _ (HasBoundedAnnihilatingPolynomial.arithmeticAction_mem_of_terms (HasBoundedAnnihilatingPolynomial.isAut_of_mem_congruence (le m)) hx)).1 (z γ (le m))) y hy _ (neg_mem hFirstZMem))
      y hy _ hSecondZMem 1 (one_mem _)
    rw [a1, e1, mulVec_neg, ad_neg, mulVec_mulVec y, mul_eq_one_comm.1 (exp_mul_exp_neg2 _), one_mulVec, ← e2] at this
    exact (e _ hy').2 this
  obtain ⟨B, h, U, b1, b2, hIndexCardBound, hConstructionCost, hSizeBound, hFirstBound, Γ, -, 𝓡, st, hSub13, k⟩ := hInput30 D M _ θ 𝒯 M0 hCommutators hB _ hW
  refine ⟨B, h, U, b1, b2, hIndexCardBound, hConstructionCost, hSizeBound, fun y hy => ⟨(hFirstBound y hy).1, (hFirstBound y hy).2.1, (hFirstBound y hy).2.2, fun P z x hx => ?_⟩⟩
  obtain ⟨F, hF, e⟩ := exists_mem_eval_eq_zero_iff ch hSub13 P
  obtain ⟨w, i, e1⟩ := exists_exp_ad_eq energyBounds (hFirstBound y hy).1.1 hx
  have := k F hF y (fun γ m => (e _ ((hFirstBound y hy).2.1 (st γ m y hy)).1).1 (z _ (st γ m y hy))) y hy w i 1 (one_mem _)
  rw [a1, ← e1] at this
  exact (e _ hx.1).2 this
end PureShimura2.H.SubvarietyAssembly
