/- Reading edition
Obtains bounded-degree polynomials separating nonzero values from zeros of dominated
analytic functions on connected charts and extends the separation result to sums of forms.
-/

import P.SpecialSubvarieties.U.UniformEquationsForAlgebraicGraphs
import P.SpecialSubvarieties.L.LocalAnalyticRepresentativesOfFormSums
import P.AdditionalResults.E.ExplicitOptimalSubvarietyBounds

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace ShimuraComponentBounds.HasBoundedDenominator
open Matrix Complex PureShimura2 MixedShimura3 Filter Topology MixedShimura3.MixedDatum MixedShimura3.L MixedShimura3.LocalUniformization
open Siegel2.F (coordForm)
open Siegel2.AnalyticUniformization (upperHalf)
open MixedShimura2 (co hSignSq)
open MixedShimura2.AnalyticUniformization (nonvanishingLocus ratioCoords2)
open MvPolynomial (eval aeval)
open GrowthBounds (CoordDual)
theorem uniform_chart_zero_separation (he : ∀ R, ∃ h, PureShimuraBounds2.K.SupportingConsequences.SyzygyDegreeBound ℂ R h) (fill : Siegel2.AlgebraicLocusFromLocalCharts) {G : FunctionalTranscendence.ActionDatum} {m : Type} [Fintype m] (U : FunctionalTranscendence.Uniform2 G m) {P} (zc : FunctionalTranscendence.IsDefiningPrime U P)
    (hc : IsPreconnected U.Ω) {v₀} (m₀ : v₀ ∈ U.Ω) {Ψ} (t : FunctionalTranscendence.ShiftChainCondition U Ψ) : ∃ c, ∀ φ, UniformResiduesBelowDepth U.Ω U.x Ψ φ → ∀ v ∈ U.Ω, φ v ≠ 0 →
      ∃ R : MvPolynomial m ℂ, R.totalDegree ≤ c ∧ eval (U.x v) R ≠ 0 ∧ ∀ v' ∈ U.Ω, φ v' = 0 → eval (U.x v') R = 0 := by
  have cl : ∀ φ, UniformResiduesBelowDepth U.Ω U.x Ψ φ → ∃ P' : Ideal (MvPolynomial (Option m) ℂ), P'.IsPrime ∧
      MvPolynomial.zeroLocus ℂ P' = Set.range (optionVector2 (U.Ω.domRestrict U.x) (U.Ω.domRestrict φ)) := fun φ ⟨p1, p2, C, hCSpec⟩ => by
    obtain ⟨U', -, u1, hLeMul3, P', u, hu⟩ := FunctionalTranscendence.P.boundedDenominator_holds3 fill G _ U P U.Γ φ zc hc le_rfl (by rw [Subgroup.subgroupOf_self]; infer_instance) p1
      (fun γ u v m => p2 v m _ (U.exists_stabilize_of_monotone γ u v m).1 (U.exists_stabilize_of_monotone γ u v m).2.symm) fun β xl => mem_strip_iff_growth.1 (mem_ex_of_norm_le
        ((ex intStep).smul_mem (mem_strip_iff_growth.2 (t β xl)) (C : ℂ)) fun u _ m => (hCSpec _ (xl.2.1 m)).trans (by
          rw [Pi.smul_apply, norm_smul, norm_real]; gcongr; exact le_abs_self C))
    exact ⟨P', u, by rw [hu, u1, hLeMul3, Set.image_eq_range]; rfl⟩
  have off : ∀ φ, UniformResiduesBelowDepth U.Ω U.x Ψ φ → ∀ s (v : U.Ω), φ v ≠ s → optionVector2 (U.Ω.domRestrict U.x) (fun _ => s) v ∉
      Set.range (optionVector2 (U.Ω.domRestrict U.x) (U.Ω.domRestrict φ)) := fun φ p s v n ⟨v', e⟩ =>
    n ((p.2.1 _ v'.2 _ v.2 (funext fun j => congrFun e (some j))).trans (congrFun e none))
  obtain ⟨N, r⟩ := wittVariables U.isOpen (y := U.x) (Ψ := Ψ) fun φ p => by
    obtain ⟨P', -, e⟩ := cl φ p
    obtain ⟨R, i, n⟩ : ∃ R ∈ P', _ := by
      simpa only [← e, MvPolynomial.mem_zeroLocus_iff, not_forall, exists_prop] using off φ p (φ v₀ + 1) ⟨v₀, m₀⟩ (by simp)
    exact ⟨_, R, le_rfl, fun v => e.ge ⟨v, rfl⟩ R i, _, _, n⟩
  refine (cut2 (U.Ω.domRestrict U.x) he N).imp fun c h φ p v i n => by_contra fun u => ?_
  obtain ⟨P', q, e⟩ := cl φ p
  refine off φ p 0 ⟨v, i⟩ n (h _ P' q e (r φ p) _ fun R d z => by_contra fun w => ?_)
  have ev : ∀ x, eval x (aeval (fun o => Option.elim o 0 MvPolynomial.X) R) = eval (fun o => Option.elim o 0 x) R := fun x =>
    (MixedShimura2.eval_bind _ _ _).trans (congrArg (eval · R) (funext (Option.rec (map_zero _) fun _ => MvPolynomial.eval_X _)))
  exact u ⟨_, (PureShimuraBounds2.K.SupportingConsequences.totalDegree_aeval_linear_le4 (Option.rec (by simp) fun _ => (MvPolynomial.totalDegree_X _).le) R).trans d, (ev _).trans_ne w,
    fun v' i' y => (ev _).trans (by have := z ⟨v', i'⟩; rw [← y] at this ⊢; exact this)⟩
variable {n g r M : ℕ} {B : MixedDatum g} {κ : Type} [Fintype κ] {θ : Vec2 B.D.n ℝ → κ → ℂ} {D : ActionCompatibilityData n} {μ₀ : Vec2 n ℂ} {𝔲 : MixedShimura2.Sub r}
  (idealUnit : domainAutomorphismProperties) (fx : polynomialFrameExists) (im : linearPeriodDecomposition) (h₀ : μ₀ ∈ periodPoints2 D) (e : CoordinateRankEmbedding D μ₀ r B 𝔲) (a : OptimalSubvarietyInputs) (y : LieAndAnalyticInputs) (down2 : ThetaHeightBoundOfGeneratingSet) {Γ : Subgroup (IntGL n)}
  (gp : e.IsLevelCompatible M Γ) {c packing baseLevel4} (hRelation3 : MixedShimura2.Good g M c packing) (b : B.D.Base M θ baseLevel4) (k : ℕ) (s : Finset (Vec2 n ℚ)) {G : FunctionalTranscendence.ActionDatum} {Φ π}
  (h : LocalUniformizationData M (e.σ '' hermitianDomain2 D μ₀) G Φ π)
include idealUnit fx im h₀ a y down2 gp hRelation3 b h in
theorem eventually_separate_form_sum_zeros (he : ∀ R, ∃ h, PureShimuraBounds2.K.SupportingConsequences.SyzygyDegreeBound ℂ R h) (anchor : AnalyticUniformizationInputs) (M0 : 0 < M) {𝒯} (hFinMod : Siegel2.F.ImportedModel (B.X r) (stateAt (co M) θ) 𝒯)
    (evalMatrix2 : Siegel2.F.Subvariety2 (B.X r) (coordForm (stateAt (co M) θ)) (levelOrbit M (e.σ '' hermitianDomain2 D μ₀))) : ∀ᶠ d in atTop, ∀ f : Vec2 n ℚ → Frame2 D μ₀ → ℂ,
      (∀ χ ∈ s, IsForm2 D μ₀ Γ k χ (f χ)) → ∀ p F, IsAdaptedFrame2 D μ₀ p F → ∑ χ ∈ s, f χ F ≠ 0 → ∃ P, CoordDual Set.univ d P ∧
        eval (stateAt (co M) θ (e.σ p)) P ≠ 0 ∧ ∀ μ F, IsAdaptedFrame2 D μ₀ μ F → ∑ χ ∈ s, f χ F = 0 → eval (stateAt (co M) θ (e.σ μ)) P = 0 := by
  have X := fun μ m => h.im.2 ⟨μ, m, rfl⟩
  refine (eventually_all.2 fun c₀ => eventually_all.2 fun 𝒰 => eventually_imp_distrib_left.2 fun
    ⟨c0, U, o, p₀, m₀, pt0⟩ => ?_).mono fun d (u : ∀ c₀ 𝒰, (c₀ ∈ 𝒰 ∧ ∃ U, Loc θ Φ c₀ 𝒰 U ∧ ∃ p ∈ hermitianDomain2 D μ₀, e.σ p ∈ nonvanishingLocus (B.X r) (stateAt (co M) θ) 𝒰) →
      ∀ f, _ → ∀ p F, _ → _ → e.σ p ∈ nonvanishingLocus (B.X r) (stateAt (co M) θ) 𝒰 → _) f f1 p F m z =>
        let ⟨c₀, 𝒰, c0, hCoverMem2, un⟩ := exists_local_uniformization_at_point a y anchor M0 hRelation3 b hFinMod (X p m.1)
        u c₀ 𝒰 ⟨c0, (un _ G Φ π h evalMatrix2).imp fun _ o => ⟨o, p, m.1, hCoverMem2⟩⟩ f f1 p F m z hCoverMem2
  have g1 : ∀ μ ∈ hermitianDomain2 D μ₀, e.σ μ ∈ nonvanishingLocus (B.X r) (stateAt (co M) θ) 𝒰 → ∃ v ∈ U.Ω, Φ v = e.σ μ ∧ U.x v = ratioCoords2 (stateAt (co M) θ) c₀ 𝒰 (e.σ μ) :=
    fun μ m i => let ⟨v, l, l'⟩ := h.im.1.ge ⟨μ, m, rfl⟩
      ⟨v, o.om.ge ⟨l, l'.symm.subst (motive := (· ∈ _)) i⟩, l', (congrFun o.x v).trans (congrArg _ l')⟩
  obtain ⟨v₀, n₀, -⟩ := g1 p₀ m₀ pt0
  obtain ⟨P, zc⟩ := o.zariski_closure_is_submonoid ⟨v₀, n₀⟩
  obtain ⟨Ψ, t, q⟩ := exists_dominated_form_sum_on_chart idealUnit fx im h₀ e a y down2 gp hRelation3 b k s h c0 o
  obtain ⟨N, w⟩ := uniform_chart_zero_separation he a.G.f.hMonomialLift U zc o.conn n₀ t
  refine (eventually_ge_atTop ((1 + 𝒰.card) * (N + 1))).mono fun d l f f1 p F m z hCoverMem2 => ?_
  obtain ⟨φ, hPhiProp, hPhiIff⟩ := q f f1
  obtain ⟨v, i, e1, e2⟩ := g1 p m.1 hCoverMem2
  obtain ⟨R, r1, r2, hRSpec⟩ := w φ hPhiProp v i (mt (hPhiIff v i p F m e1).1 z)
  obtain ⟨Q, hQProp, hQSpec⟩ := exists_homogeneous_chart_nonvanishing (B.X r) (stateAt (co M) θ) c0 r1
  refine ⟨Q, ⟨⟨_, l, hQProp⟩, fun _ => trivial⟩, (hQSpec _ hCoverMem2.1).2 ⟨hCoverMem2, e2 ▸ r2⟩, fun μ F m z => by_contra fun u => ?_⟩
  obtain ⟨u1, hLeMul3⟩ := (hQSpec _ (X μ m.1)).1 u
  obtain ⟨v, i, e1, e2⟩ := g1 μ m.1 u1
  exact hLeMul3 (e2 ▸ hRSpec v i ((hPhiIff v i μ F m e1).2 z))
end ShimuraComponentBounds.HasBoundedDenominator
