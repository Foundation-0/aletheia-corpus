/- Reading edition
Collects lemmas on holomorphic curves in the mixed space, including injectivity of
coordinates, slice monotonicity, dimension comparisons and ratio algebraicity, then
assembles the curve criterion.
-/

import P.Shimura.T.TransporterSubspacesAndCountableFields
import P.Shimura.F.FiltrationHeightBoundAssembly
import P.Shimura.I.IntegralChangeOfBasisStatements
import P.MixedShimura.Z.ZariskiClosureOfDiscs

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.J
open PureShimura2 MixedShimura3.L MixedDatum Siegel2.F Module Matrix Metric Filter Topology MvPolynomial
open Siegel2 (NonzeroScalarProportional IsHolomorphicAtIdentity HasTranscendenceDegreeAtMost CoordinateFamily)
open MixedShimura2 (EventuallyOnPositiveMultiples.mono EventuallyOnPositiveMultiples.conj2 modular_uniform_below_budget)
open MixedShimura2.N (analytic_on_nhd_coord analyticOn_unit_comp mem_ball_unit_iff exists_rescaling_unit_ball_of_eventually comp_mul_left2 eventually_coord_ne_zero monomials_holomorphic subset_of_closed6)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : MixedDatum g} {𝔲 : MixedShimura2.Sub r} {x : ℂ → B.P r} {l k : B.L r} {p z : B.P r}

theorem eq_of_coords_eq2 (x₀ : LieAndAnalyticInputs) (h : p ∈ B.X r) (h' : z ∈ B.X r) (e : lexKey p = lexKey z) : p = z := by
  have c := ((x₀.ch B.D).1 _ N.HeightCounting.hyPos).2
  have u := (x₀.aut B.D).2.2 _ N.HeightCounting.hyPos
  have e' : B.D.co B.D.y₀ p.2 = B.D.co B.D.y₀ z.2 := funext fun i => congrFun e (.inr i)
  exact Prod.ext (Matrix.ext fun i j => congrFun e (.inl (i, j)))
    ((u.2.2.2 _ _ ((x₀.aut B.D).1 _ (u.2.1 _ (c _ h'.2).1)) (c _ h'.2).2.1).1 _ (e' ▸ (c _ h.2).2.1))
theorem growth_coords_holomorphic (h : LocalModelGrowth x) : IsHolomorphicAtIdentity fun t => lexKey (x t) := Sum.rec h.1.1 h.2.1
theorem mem_X2 (h : LocalModelGrowth x) : ∀ t ∈ ball (0 : ℂ) 1, x t ∈ B.X r := fun t m => ⟨h.1.2 t m, h.2.2.1 t m⟩
theorem growth_theta_holomorphic (h : LocalModelGrowth x) {κ : Type} [Fintype κ] {θ : Vec2 B.D.n ℝ → κ → ℂ} {𝒯} (b : B.D.Base M θ 𝒯) : IsHolomorphicAtIdentity fun t => θ (x t).2 := fun i =>
  let ⟨_, u, v⟩ := (b.holomorphic i).1
  (u.comp (differentiableOn_pi.2 h.2.1) fun t m => ⟨_, h.2.2.1 t m, rfl⟩).congr fun t m => v _ (h.2.2.1 t m)
theorem shrink_curve_to_eventual (x₀ : LieAndAnalyticInputs) (exists_singleton_norm_lower_bound : AnalyticCountableUnionCriterion) (h : LocalModelGrowth x) {P : B.P r → Prop} (hP : ∀ᶠ t in 𝓝 0, P (x t)) : ∃ x' : ℂ → B.P r, LocalModelGrowth x' ∧
    x 0 = x' 0 ∧ (∀ t ∈ ball (0 : ℂ) 1, P (x' t)) ∧ (∀ n, HasTranscendenceDegreeAtMost n (fun t => lexKey (x t)) → HasTranscendenceDegreeAtMost n fun t => lexKey (x' t)) ∧
      ∀ l p, TorsionMatrixCompatibility l p → (∀ t ∈ ball (0 : ℂ) 1, x' t ∈ pairedLocus l p) → ∀ t ∈ ball (0 : ℂ) 1, x t ∈ pairedLocus l p := by
  obtain ⟨ρ, r1, r2⟩ := exists_rescaling_unit_ball_of_eventually hP
  have z0 := mem_ball_self (x := (0 : ℂ)) one_pos
  refine ⟨fun t => x (ρ * t), ⟨⟨comp_mul_left2 h.1.1 fun t h => (r1 t h).2, fun t a => h.1.2 _ (r1 t a).2⟩, comp_mul_left2 h.2.1 fun t h => (r1 t h).2,
    fun t a => h.2.2.1 _ (r1 t a).2, ?_⟩, by simp, fun t a => (r1 t a).1,
    fun a b j => (b j).imp fun P c => ⟨c.1, fun t ht => c.2 _ (r1 t ht).2⟩, fun l p a b t m => ?_⟩
  · by_contra! a
    obtain ⟨t, t1, t2⟩ := h.2.2.2
    exact t2 (eq_of_coords_eq2 x₀ (mem_X2 h t t1) (mem_X2 h 0 z0) (funext fun i => (analytic_on_nhd_coord (growth_coords_holomorphic h) i).eqOn_of_preconnected_of_eventuallyEq
      (g := fun _ => lexKey (x 0) i) analyticOnNhd_const (convex_ball _ _).isPreconnected z0
      ((r2 (x · = x 0) (by simpa using a)).mono fun s e => by simp only [e]) t1))
  · obtain ⟨_, rfl, e⟩ := exists_singleton_norm_lower_bound g r B Unit (ball 0 1) (fun w => x (w ())) {pairedLocus l p} isOpen_ball
      ((convex_ball _ _).isConnected (nonempty_ball.2 one_pos)) (analyticOnNhd_pi_iff.2 fun i => analyticOn_unit_comp (analytic_on_nhd_coord (growth_coords_holomorphic h) i))
      (Set.image_subset_iff.2 fun _ hw => mem_X2 h _ (mem_ball_unit_iff.1 hw)) (Set.countable_singleton _) (fun _ e => ⟨l, p, a, e⟩)
      ⟨0, mem_ball_self one_pos, ((continuous_apply ()).tendsto (0 : Unit → ℂ)).eventually
        (p := (x · ∈ ⋃₀ {pairedLocus l p})) (by simpa using r2 (x · ∈ pairedLocus l p) b)⟩
    exact e ⟨fun _ => t, mem_ball_unit_iff.2 m, rfl⟩
theorem transcendence_of_curve_in_slice (a : OptimalSubvarietyInputs) (routing_lower_bound : SpecialLocalParametrization) (h : LocalModelGrowth x) (n : TorsionMatrixCompatibility l (x 0)) (s : ∀ t ∈ ball (0 : ℂ) 1, x t ∈ pairedLocus l (x 0)) :
    HasTranscendenceDegreeAtMost (0 + hFinMod l (x 0)) fun t => lexKey (x t) := by
  obtain ⟨-, e, -, 𝒬, hQSpec, hQFormula⟩ := routing_lower_bound g r B l _ n
  rw [← e]
  exact N.transcendence_add_tangent_rank (S := {u | ∃ z ∈ pairedLocus l (x 0), u = Sum.elim Empty.elim (lexKey z)}) a.G.f.hVanishingRank (w := fun _ => Empty.elim) (·.elim)
    (growth_coords_holomorphic h) (fun j => (j 0).elim) (fun t m => ⟨_, s t m, rfl⟩) fun Δ u => hQFormula Δ fun P m => u _ (N.polynomial_comp_mem N.coords_placeCoefficient P) (by
      rintro _ ⟨z, w, rfl⟩; exact hQSpec P m z w)
theorem dim_le_of_slice_subset (l1 : SpecialSubvarietyAxioms) (h : TorsionMatrixCompatibility l p) (h' : TorsionMatrixCompatibility k p) (s : pairedLocus l p ⊆ pairedLocus k p) : hFinMod l p ≤ hFinMod k p :=
  ((((((l1 g r B).2 l p).2 h).2.2.2 k h').2.2.2.1 s).trans_eq (by rw [inf_comm])).trans ((((l1 g r B).2 k p).2 h').2.2.2 l h).2.2.1
theorem slice_mono2 (h : l ≤ k) : pairedLocus l p ⊆ pairedLocus k p := fun _ u => ⟨MixedShimura2.locus_mono h.1 _ u.1, locus_mono h.2 u.2⟩
theorem join_unipotent_dim (a : OptimalSubvarietyInputs) (hyPolar : MixedShimura2.Special2.depth4 𝔲) (h : TorsionMatrixCompatibility l p) : TorsionMatrixCompatibility (modular_uniform_below_budget g 𝔲 ⊔ l.1, l.2) p ∧
    hFinMod (modular_uniform_below_budget g 𝔲 ⊔ l.1, l.2) p + MixedShimura2.hFinMod (modular_uniform_below_budget g 𝔲 ⊓ l.1) p.1 = hFinMod l p + MixedShimura2.hFinMod (modular_uniform_below_budget g 𝔲) p.1 := by
  have nu := (((a.l.hMatrixInput g r).2.2 _ h.1.1).2.2.2.2.2 𝔲 hyPolar).2.1
  obtain ⟨m1, hm1Mem⟩ := ((a.l.hPartitionInput g r _ _ nu).2.2.2.1 _ h.1).2.2.2.2 (MixedShimura2.N.le_normalizer_of_block_condition a.l 𝔲 h.1.2.1)
  have e : bracket2 (modular_uniform_below_budget g 𝔲 ⊔ l.1) = bracket2 l.1 := le_antisymm ((block_projection_mono ((sup_le_sup_right (vertical_le_kernel_and_valid a nu.2.1).1 _).trans
    (kernel_sup_eq_lift_projection a h.1.2.1).le)).trans (project_lift_le a)) (block_projection_mono le_sup_right)
  have hBlockM1 := (block_projection_dim_and_locus a m1).2.1
  have hBlockH := (block_projection_dim_and_locus a h.1).2.1
  refine ⟨⟨m1, h.2⟩, ?_⟩
  rw [mixed_dim_eq_kernel_add_projected a h.1.2.1, mixed_dim_eq_kernel_add_projected (l := (modular_uniform_below_budget g 𝔲 ⊔ l.1, l.2)) a m1.2.1, show ignoreExtra (B := B) (modular_uniform_below_budget g 𝔲 ⊔ l.1, l.2) = ignoreExtra l by
    simp only [ignoreExtra, toGeometricPoint3, e]]
  rw [e] at hBlockM1
  dsimp only
  omega
theorem ratioAlgebraic_mul_right {κ κ' κ₂ : Type} {u : κ → ℂ} {v : κ' → ℂ} {w : κ₂ → ℂ} {i₀ j₀} (hu : u i₀ ≠ 0) (hWitness : v j₀ ≠ 0) (h : MixedShimura2.IsRatioAlgebraic ⊥ u w) :
    MixedShimura2.IsRatioAlgebraic ⊥ (fun i : κ × κ' => u i.1 * v i.2) fun i : κ₂ × κ' => w i.1 * v i.2 := fun c₀ c => by
  have m : ∀ i j : κ × κ', u i.1 * v i.2 / (u j.1 * v j.2) ∈ MixedShimura2.kerFixedField ⊥ fun i : κ × κ' => u i.1 * v i.2 := fun i j =>
    (le_sup_right (a := (⊥ : Subfield ℂ))) (Subfield.subset_closure ⟨j, i, rfl⟩)
  have le : MixedShimura2.kerFixedField ⊥ u ≤ MixedShimura2.kerFixedField ⊥ fun i : κ × κ' => u i.1 * v i.2 := sup_le bot_le (Subfield.closure_le.2 fun _ ⟨i, j, e⟩ => by
    rw [e, ← mul_div_mul_right _ _ hWitness]; exact m (j, j₀) (i, j₀))
  rw [mul_div_mul_comm, ← mul_div_mul_left (v c.2) _ hu]
  exact ((h c₀.1 c.1).ringHom_of_comp_eq (Subfield.inclusion le) (RingHom.id ℂ) (RingHom.injective _) rfl).mul
    (isAlgebraic_algebraMap (⟨_, m (i₀, c.2) (i₀, c₀.2)⟩ : MixedShimura2.kerFixedField ⊥ _))

set_option maxHeartbeats 800000 in
theorem curve_criterion_of_inputs (a : OptimalSubvarietyInputs) (x₀ : LieAndAnalyticInputs) (trace_mul_neg : frameTransportUnderBasisChange) (l1 : SpecialSubvarietyAxioms) (routing_lower_bound : SpecialLocalParametrization) (exists_singleton_norm_lower_bound : AnalyticCountableUnionCriterion) (normExponent : ProductModelAndOrbitCriterion) (as : CurveTranscendenceBound) (al : SliceSubvarietyAndDimension) : CurveCriterionForLift := fun g =>
    EventuallyOnPositiveMultiples.mono (EventuallyOnPositiveMultiples.conj2 (EventuallyOnPositiveMultiples.conj2 (a.b.frobBase g) (al g)) (EventuallyOnPositiveMultiples.conj2 (as g) (normExponent g)))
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
