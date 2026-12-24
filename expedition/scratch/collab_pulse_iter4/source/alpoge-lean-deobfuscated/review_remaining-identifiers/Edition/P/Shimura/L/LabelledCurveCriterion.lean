/- Reading edition
States the curve criterion for lifts in a version parametrized by an extended label,
assembled from analytic, slice and transcendence inputs.
-/

import P.Shimura.M.MixedDomainCoordinateModelObligations
import P.Shimura.L.LocalCurveTranscendenceLemmas

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace MixedShimura3.J
open PureShimura2 MixedShimura3.L MixedDatum Siegel2.F Module Matrix Metric Filter Topology MvPolynomial
open Siegel2 (NonzeroScalarProportional IsHolomorphicAtIdentity HasTranscendenceDegreeAtMost CoordinateFamily)
open MixedShimura2 (modular_uniform_below_budget)
open MixedShimura2.N (analytic_on_nhd_coord analyticOn_unit_comp mem_ball_unit_iff exists_rescaling_unit_ball_of_eventually comp_mul_left2 eventually_coord_ne_zero monomials_holomorphic subset_of_closed6)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : MixedDatum g} {𝔲 : MixedShimura2.Sub r} {x : ℂ → B.P r} {l k : B.L r} {p z : B.P r}
set_option maxHeartbeats 800000 in
theorem _root_.MixedCoordinateModels.curve_criterion_of_inputs {level8 : ℕ} (lb : MixedCoordinateModels.OptimalSubvarietyHypotheses2 level8) (a : OptimalSubvarietyInputs) (x₀ : LieAndAnalyticInputs) (trace_mul_neg : frameTransportUnderBasisChange) (l1 : SpecialSubvarietyAxioms) (routing_lower_bound : SpecialLocalParametrization) (exists_singleton_norm_lower_bound : AnalyticCountableUnionCriterion) (normExponent : MixedCoordinateModels.ProductModelAndOrbitCriterion level8) (as : MixedCoordinateModels.CurveTranscendenceBound level8) (al : MixedCoordinateModels.SliceSubvarietyAndDimension level8) : MixedCoordinateModels.CurveCriterionForLift level8 := fun g =>
    ZilberPink3.holdsAtLevel.mono (ZilberPink3.holdsAtLevel.conj2 (ZilberPink3.holdsAtLevel.conj2 (lb.good g) (al g)) (ZilberPink3.holdsAtLevel.conj2 (as g) (normExponent g)))
    fun M _ ⟨⟨⟨c, 𝒯, hg⟩, al⟩, as, normExponent⟩ r 𝔲 D h3 B κ _ θ hThetaProp hb V Z x₁ hV hx hO hOrbitAux hr => by
  obtain ⟨c₀, hc⟩ := ((a.b.hMLeB2 g r M c 𝒯 hg).off _ hO.1).2 none
  obtain ⟨i₀, hi⟩ := Function.ne_iff.1 (D.discriminant_ne_zero_of_adjoint hO.1)
  obtain ⟨j₀, hj⟩ := Function.ne_iff.1 (hb.model.ne _ (hx.2.2.1 0 (mem_ball_self one_pos)))
  obtain ⟨⟨_, m⟩, -⟩ := normExponent r 𝔲 D h3 B κ θ hThetaProp hb
  replace al := al r 𝔲 D h3 B κ θ hThetaProp hb
  have c1 := MixedShimura2.N.theta_holomorphic_of_disc a.b hx.1 M
  obtain ⟨x, hT, e0, h1, hxAux, h4⟩ := shrink_curve_to_eventual x₀ exists_singleton_norm_lower_bound hx (P := fun p => ((MixedShimura2.co M p.1 (none, c₀) ≠ 0 ∧ MixedShimura2.monomialMap D.α (MixedShimura2.co M p.1) i₀ ≠ 0) ∧
    θ p.2 j₀ ≠ 0) ∧ (∀ i, MixedShimura2.monomialMap Z.β (MixedShimura2.co M p.1) i ≠ 0 ∧ MixedShimura2.monomialMap Z.β' (MixedShimura2.co M p.1) i ≠ 0) ∧ p ∈ V ∧ p.1 ∈ Z.Z)
    ((((eventually_coord_ne_zero c1 hc).and (eventually_coord_ne_zero (monomials_holomorphic c1 D.α) hi)).and (eventually_coord_ne_zero (growth_theta_holomorphic hx hb) hj)).and
      ((eventually_all.2 fun i => (eventually_coord_ne_zero (monomials_holomorphic c1 Z.β) (hO.2 i).1).and (eventually_coord_ne_zero (monomials_holomorphic c1 Z.β') (hO.2 i).2)).and
        (eventually_of_mem (ball_mem_nhds _ one_pos) hOrbitAux)))
  have n0 : ∀ t ∈ ball (0 : ℂ) 1, stateAt (MixedShimura2.co M) θ (x t) ((none, c₀), j₀) ≠ 0 ∧ stateAt D.θ θ (x t) (i₀, j₀) ≠ 0 := fun t h =>
    ⟨mul_ne_zero (h1 t h).1.1.1 (h1 t h).1.2, mul_ne_zero (h1 t h).1.1.2 (h1 t h).1.2⟩
  obtain ⟨l, a1, a2, a3⟩ := as h3 r B κ θ hThetaProp hb x _ hT fun t h => (n0 t h).1
  rw [e0] at hr ⊢
  have c2 := MixedShimura2.N.theta_holomorphic_of_disc a.b hT.1 M
  have hStateRegular : IsHolomorphicAtIdentity fun t => stateAt D.θ θ (x t) := fun i => (monomials_holomorphic c2 D.α i.1).fun_mul (growth_theta_holomorphic hT hb i.2)
  replace c2 : IsHolomorphicAtIdentity fun t => stateAt (MixedShimura2.co M) θ (x t) := fun i => (c2 i.1).fun_mul (growth_theta_holomorphic hT hb i.2)
  obtain ⟨W, hWProp, hWAux, hWThird, hScaleLe⟩ := MixedShimura2.N.exists_zariski_closure_of_disc a.G m hStateRegular fun t h => ⟨mem_X2 hT t h, (n0 t h).2⟩
  have hStateRatioRegular : IsHolomorphicAtIdentity fun t => embed2 (stateAt D.θ θ) (i₀, j₀) (x t) := fun i => (hStateRegular i).fun_div (hStateRegular _) fun t h => (n0 t h).2
  have hCoeffRatioRegular : IsHolomorphicAtIdentity fun t => embed2 (stateAt (MixedShimura2.co M) θ) ((none, c₀), j₀) (x t) := fun i => (c2 i).fun_div (c2 _) fun t h => (n0 t h).1
  have hRatioAux := (a.G.f.hScaleSum _ _ _ _ _ hStateRatioRegular hCoeffRatioRegular hScaleLe).2 fun j => MixedShimura2.N.exists_algebraic_relation6 a.k hStateRatioRegular (f := fun t => embed2 (stateAt (MixedShimura2.co M) θ) ((none, c₀), j₀) (x t) j)
    (fun _ => hCoeffRatioRegular j) fun t ht => MixedShimura2.N.isAlgebraic_ratio_adjoin (x := stateAt D.θ θ (x t)) (n0 t ht).2 (ratioAlgebraic_mul_right (h1 t ht).1.1.2 (h1 t ht).1.2
      (((a.b.degBound3 g r M c 𝒯 hg 𝔲 D).2 Z _ ⟨hT.1.2 t ht, (h1 t ht).2.1⟩).2.2.1 (h1 t ht).2.2.2) _ j)
  have hPathAux := a3 _ _ (transcendence_of_curve_in_slice a routing_lower_bound hT a1 a2) hRatioAux
  have hRestrictionAux := a3 _ _ (hxAux _ (hr l a1 (h4 _ _ a1 a2))) hRatioAux
  have L := (l1 g r B).2
  have nm := fun p h => ((L _ p).1 ((l1 g r B).1 𝔲 D.symm p h).1).1
  have hPointAux := fun p h => (al _ p (nm p h) le_sup_right).2
  have m0 := subset_of_closed6 hWProp.1 hWAux
  obtain ⟨n1, hDualAux⟩ := join_unipotent_dim a D.symm a1
  obtain ⟨hInfDual, hInfDualAux⟩ := join_unipotent_dim a D.symm (inf_compatible_and_locus_inter a a1 (nm _ m0)).1
  have hInfCompatible := dim_le_of_slice_subset l1 hInfDual (inf_compatible_and_locus_inter a n1 (nm _ m0)).1 (slice_mono2 ⟨le_inf (sup_le_sup_left inf_le_left _) (sup_le le_sup_right inf_le_right), le_rfl⟩)
  have hInfMono := MixedShimura2.locus_dim_mono (inf_le_inf_left (modular_uniform_below_budget g 𝔲) (inf_le_left (a := l) (b := specialHull 𝔲 (x 0))).1) (x 0).1
  refine ⟨W, hWProp, hWAux, hWThird V hV fun t h => (h1 t h).2.2.1, by omega, fun τ hτ => ?_⟩
  obtain ⟨γ, u, δ, v, z, w, e⟩ := hWThird _ (al _ _ n1 le_sup_left).1.1 (fun t h => mem_orbit_hull (slice_mono2 (l := l) (k := (modular_uniform_below_budget g 𝔲 ⊔ l.1, l.2)) ⟨le_sup_right, le_rfl⟩ (a2 t h))) hτ
  have hSupAux := ((((L _ _).2 n1).2.2.1 z w).2.2.2 𝔲 le_sup_left)
  have hDualProp := (modular_action_preserves_canonical trace_mul_neg l1 D.symm (MixedShimura2.fixes_low_of_mem_level_group a.l u) (roundedWeight_le_scaled x₀.lv _ h3 v) (((L _ _).2 n1).2.1 w)).2.2
  have hTauProp := hPointAux τ (subset_of_closed6 hWProp.1 hτ)
  have hPointProp := hPointAux _ m0
  rw [← show τ = modularAction γ δ z from e] at hDualProp
  simp only [toFamily2]
  omega
end MixedShimura3.J
end
