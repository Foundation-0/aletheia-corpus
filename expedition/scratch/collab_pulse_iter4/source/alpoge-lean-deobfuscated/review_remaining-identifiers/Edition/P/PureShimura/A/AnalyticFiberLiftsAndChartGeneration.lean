/- Reading edition
Establishes analytic action properties on period domains, uniqueness and existence of
analytic lifts on compatible fibered sets, path-chain decompositions, and bounded charts
whose stabilizer generators span the monodromy group.
-/

import P.PureShimura.F.FinitenessEstimateStatements
import P.PureShimura.A.AnalyticSectionsOfEquivariantCovers
import P.Siegel.C.ConnectedPolynomialComplement
import P.Siegel.C.CoveringLiftProofs
import P.Siegel.S.SeparatedFiniteSetsAndRetraction
import P.Siegel.P.PowerSumHankelRootCount
import P.Siegel.D.DiscChainEncodingProofs
import P.Siegel.U.UpperRayAnalyticPeriodicity

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FinitenessEstimates.encodedChartWitness
open Matrix Complex PureShimura2.Datum2 PureShimura2.H Filter Topology Metric
open MvPolynomial (eval)
open Siegel2.uniformHeightOrSubspace (Control RelChain IsWellSeparated hPrimeCase valuation_condition_algebraic_iff IsMaximalFiber IsHeightBounded3 complexify2 upperRay IsShortProduct IsSpanQuotient IsAffineModFour placeDividesInt UnitInterval ApproximableFamily squareThickening IsNearPair chain_zero_iff chain_succ_iff infDist_pos_of_not_mem near_of_dist_le_eleventh upperRay_analytic upperRay_add_nat add_nat_mem_region I_mem_region)
open Siegel2.AnalyticUniformization (upperHalf)
open PureShimura2.FunctionalTranscendence (ActionDatum ParameterFiberPair StepFiber IsEquivariantSheetCover actFiber act5 SubFamily Point3)

def IsBasedInDomain {g : ActionDatum} {d e : Type} (S : Set (ParameterFiberPair g d e)) : Prop := ∀ p ∈ S, p.2.1 ∈ g.X
theorem isBasedInDomain_of_compatible {g : ActionDatum} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (ParameterFiberPair g d e)} {Γ : Subgroup (SubFamily g)}
    (hc : IsEquivariantSheetCover h S Γ) : IsBasedInDomain S := fun p hp => (hc.mem p hp).2 1 Γ.one_mem
theorem coveringMap_holds : FunctionalTranscendence.CoverIsCoveringMap := FunctionalTranscendence.H.uniformization_holds2 FunctionalTranscendence.action_identities_hold
theorem analyticContinuation_holds : FunctionalTranscendence.AnalyticLiftingUpperHalfPlane := FunctionalTranscendence.H.lift_extends FunctionalTranscendence.action_identities_hold coveringMap_holds
theorem action_analyticOnNhd {g : ActionDatum} (γ : SubFamily g) : AnalyticOnNhd ℂ (act5 γ) g.X := fun v h => ((FunctionalTranscendence.action_identities_hold g v).2 γ h).1
theorem action_mem_domain4 {g : ActionDatum} (γ : SubFamily g) {v : Point3 g} (h : v ∈ g.X) : act5 γ v ∈ g.X := (((FunctionalTranscendence.action_identities_hold g v).2 γ h).2.2.2 1).1
theorem action_mul13 {g : ActionDatum} (γ δ : SubFamily g) {v : Point3 g} (h : v ∈ g.X) : act5 (γ * δ) v = act5 γ (act5 δ v) :=
  (((FunctionalTranscendence.action_identities_hold g v).2 δ h).2.2.2 γ).2
theorem action_one7 {g : ActionDatum} (v : Point3 g) : act5 1 v = v := (FunctionalTranscendence.action_identities_hold g v).1
def LiftUniqueness : Prop := ∀ (g : ActionDatum) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (ParameterFiberPair g d e))
  (Γ : Subgroup (SubFamily g)), IsEquivariantSheetCover h S Γ → ∀ (Y : Type) [TopologicalSpace Y] (D : Set Y) (f : Y → d → ℂ)
  (β β' : Y → StepFiber g e), IsPreconnected D → ContinuousOn f D → ContinuousOn β D → ContinuousOn β' D →
    (∀ u ∈ D, (f u, β u) ∈ S ∧ (f u, β' u) ∈ S) → ∀ u0 ∈ D, β u0 = β' u0 → Set.EqOn β β' D
def AnalyticLiftStatement : Prop := ∀ (g : ActionDatum) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (ParameterFiberPair g d e))
  (Γ : Subgroup (SubFamily g)), IsEquivariantSheetCover h S Γ → ∀ (c : ℂ) (R : ℝ) (f : ℂ → d → ℂ), 0 < R → AnalyticOnNhd ℂ f (ball c R) →
    (∀ u ∈ ball c R, eval (f u) h ≠ 0) → ∀ q, (f c, q) ∈ S →
      ∃ β : ℂ → StepFiber g e, AnalyticOnNhd ℂ β (ball c R) ∧ β c = q ∧ ∀ u ∈ ball c R, (f u, β u) ∈ S
def preservesIntegerVectors : Prop := ∀ (g : ActionDatum) (d e : Type) [Fintype d] [Fintype e] (h D : MvPolynomial d ℂ) (S : Set (ParameterFiberPair g d e))
  (Γ : Subgroup (SubFamily g)) (b o : d → ℂ), IsEquivariantSheetCover h S Γ → IsBasedInDomain S → IsPreconnected S → (∀ o, eval o D ≠ 0 → IsMaximalFiber h b o) →
  eval o D ≠ 0 → ∀ q q', (b, q) ∈ S → (b, q') ∈ S → JoinedIn (valuation_condition_algebraic_iff S b o Set.univ) (0, q) (0, q')
def PathChainDecomposition : Prop := ∀ (g : ActionDatum) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (ParameterFiberPair g d e))
  (Γ : Subgroup (SubFamily g)) (b o : d → ℂ), IsEquivariantSheetCover h S Γ → IsBasedInDomain S → (hPrimeCase h b o).Finite → (hPrimeCase h b o).Nonempty →
  ∃ σ : ℂ × StepFiber g e → ℂ → StepFiber g e, let P := hPrimeCase h b o
    let el : ℂ × StepFiber g e → SubmoduleReindexing g := fun p => ⟨p.1, infDist p.1 P, fun t => (σ p t).1⟩
    let r : ℂ × StepFiber g e → ℂ × StepFiber g e → Prop := fun p q => IsNearPair P p.1 q.1 ∧ σ p q.1 = q.2
    (∀ p ∈ valuation_condition_algebraic_iff S b o Set.univ, r p p ∧ (∀ t ∈ ball p.1 (infDist p.1 P), (b + t • o, σ p t) ∈ S) ∧
      (∀ q, r p q → r q p ∧ IntegralAdjoints (el p) (el q) ∧ ∀ γ ∈ Γ, r (p.1, actFiber γ p.2) (q.1, actFiber γ q.2)) ∧
      ∀ γ ∈ Γ, IntegralAdjoints (el (p.1, actFiber γ p.2)) ((el p).modularAction γ)) ∧
    ∀ A p q, JoinedIn (valuation_condition_algebraic_iff S b o A) p q →
      Relation.ReflTransGen (fun x y => r x y ∧ x ∈ valuation_condition_algebraic_iff S b o A ∧ y ∈ valuation_condition_algebraic_iff S b o A) p q
def BoundedChartGeneration : Prop := ∃ C : ℕ, ∀ (g : ActionDatum) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (ParameterFiberPair g d e)) (Γ : Subgroup (SubFamily g)) (b o : d → ℂ) (ρ Y : ℝ), IsEquivariantSheetCover h S Γ → IsBasedInDomain S → (hPrimeCase h b o).Finite →
  (hPrimeCase h b o).Nonempty → IsWellSeparated (hPrimeCase h b o) ρ → 1 ≤ Y → ((hPrimeCase h b o).ncard : ℝ) ≤ Y → Real.exp (-Y) ≤ ρ →
  IsFiniteUpToGroup Y S Γ → (∃ q, (b, q) ∈ S) →
  (∀ q q', (b, q) ∈ S → (b, q') ∈ S → JoinedIn (valuation_condition_algebraic_iff S b o Set.univ) (0, q) (0, q')) →
  ∃ (a : SubmoduleReindexing g) (k : ℕ), a.IsAnalyticDisc ∧ a.c = 0 ∧ ρ ≤ a.R ∧ (k : ℝ) ≤ C * Y ^ 3 ∧
    (∀ t ∈ ball (0 : ℂ) a.R, ∃ ξ, (b + t • o, (a.β t, ξ)) ∈ S) ∧
    Submonoid.closure {γ : Γ | RelChain IntegralAdjoints k a (a.modularAction γ.1)} = ⊤ ∧
    ∀ q, (b, q) ∈ S → ∃ γ ∈ Γ, ∃ a', RelChain IntegralAdjoints k a a' ∧ a'.β a'.c = act5 γ q.1

theorem eqOn_ball_of_eq_at_point : LiftUniqueness := by
  intro g d e _ _ h S Γ hc Y _ D f β β' hD hf hβ hβ' hm u0 hu0 h0 u hu
  have key := hD.induction₂ (fun x y => β x = β' x ↔ β y = β' y) (fun x hx => ?_)
    (fun x y z _ _ _ h1 h2 => h1.trans h2) (fun x y _ _ h1 => h1.symm) hu0 hu
  · exact key.1 h0
  by_cases hx0 : β x = β' x
  · obtain ⟨W, hW, hinj⟩ := hc.inj _ (hm x hx).1
    have h1 : ∀ᶠ y in 𝓝[D] x, (f y, β y) ∈ W := ((hf x hx).prodMk (hβ x hx)) hW
    have h2 : ∀ᶠ y in 𝓝[D] x, (f y, β' y) ∈ W := ((hf x hx).prodMk (hβ' x hx)) (by rw [hx0] at hW; exact hW)
    filter_upwards [h1, h2, self_mem_nhdsWithin] with y a1 a2 hy
    have := hinj ⟨(hm y hy).1, a1⟩ ⟨(hm y hy).2, a2⟩ rfl
    exact ⟨fun _ => congrArg Prod.snd this, fun _ => hx0⟩
  · have h1 : ∀ᶠ y in 𝓝[D] x, β y - β' y ≠ 0 :=
      ((hβ x hx).sub (hβ' x hx)).eventually_ne (sub_ne_zero.2 hx0)
    filter_upwards [h1] with y hy
    exact ⟨fun a => absurd a hx0, fun a => absurd a (sub_ne_zero.1 hy)⟩

theorem lift : AnalyticLiftStatement := by
  intro g d e _ _ h S Γ hc c R f hR hf hNonzero q hq
  have hI : ∀ u ∈ upperHalf, u + I ≠ 0 := by
    intro u hu h0
    have := congrArg Complex.im h0
    have hu' : 0 < u.im := hu
    simp at this
    linarith
  have hφ : ∀ u ∈ upperHalf, c + R * ((u - I) / (u + I)) ∈ ball c R := by
    intro u hu
    have hu' : 0 < u.im := hu
    have h1 : ‖u - I‖ < ‖u + I‖ := by
      rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
      simp [Complex.normSq_apply]
      nlinarith
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hR.le]
    have h2 : ‖u - I‖ / ‖u + I‖ < 1 := (div_lt_one (norm_pos_iff.2 (hI u hu))).2 h1
    nlinarith
  have hRadiusCastNe : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hden : ∀ t ∈ ball c R, (R : ℂ) - (t - c) ≠ 0 := by
    intro t ht h0
    rw [mem_ball, dist_eq_norm, ← sub_eq_zero.1 h0, Complex.norm_real, Real.norm_of_nonneg hR.le] at ht
    exact lt_irrefl _ ht
  have hψ : ∀ t ∈ ball c R, I * ((R + (t - c)) / (R - (t - c))) ∈ upperHalf := by
    intro t ht
    have hd := hden t ht
    rw [mem_ball, dist_eq_norm] at ht
    generalize t - c = s at ht hd
    have h1 : s.re * s.re + s.im * s.im < R * R := by
      have := (sq_lt_sq₀ (norm_nonneg _) hR.le).2 ht
      rw [Complex.sq_norm, Complex.normSq_apply] at this
      nlinarith
    show 0 < (I * ((R + s) / (R - s))).im
    have h2 : 0 < normSq (R - s) := normSq_pos.2 hd
    rw [I_mul_im, div_re, ← add_div]
    refine div_pos ?_ h2
    simp
    nlinarith
  have hinv : ∀ t ∈ ball c R, c + R * ((I * ((R + (t - c)) / (R - (t - c))) - I) /
      (I * ((R + (t - c)) / (R - (t - c))) + I)) = t := by
    intro t ht
    have hd := hden t ht
    have h2 := hI _ (hψ t ht)
    rw [← eq_sub_iff_add_eq', ← mul_div_assoc, div_eq_iff h2]
    field_simp
    ring
  have hIMem : I ∈ upperHalf := by show 0 < I.im; simp
  obtain ⟨β, hβ, hBeta, hBetaAux⟩ := analyticContinuation_holds g d e h S Γ hc (fun u => f (c + R * ((u - I) / (u + I))))
    (fun u hu => (hf _ (hφ u hu)).comp_of_eq (f := fun u => c + R * ((u - I) / (u + I)))
      (analyticAt_const.add (analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).div
        (analyticAt_id.add analyticAt_const) (hI u hu)))) rfl)
    (fun u hu => hNonzero _ (hφ u hu)) I hIMem q (by simpa using hq)
  refine ⟨fun t => β (I * ((R + (t - c)) / (R - (t - c)))), fun t ht => ?_, by simpa [hRadiusCastNe] using hBeta,
    fun t ht => ?_⟩
  · exact (hβ _ (hψ t ht)).comp_of_eq (f := fun t => I * ((R + (t - c)) / (R - (t - c))))
      (analyticAt_const.mul ((analyticAt_const.add (analyticAt_id.sub analyticAt_const)).div
        (analyticAt_const.sub (analyticAt_id.sub analyticAt_const)) (hden t ht))) rfl
  · have := hBetaAux _ (hψ t ht)
    simp only [hinv t ht] at this
    exact this

theorem analyticAt_boxFactor {g : ActionDatum} {e E : Type} [Fintype e] [NormedAddCommGroup E] [NormedSpace ℂ E] (γ : SubFamily g)
    {σ : E → StepFiber g e} {x : E} (hσ : AnalyticAt ℂ σ x) (hx : (σ x).1 ∈ g.X) :
    AnalyticAt ℂ (fun y => actFiber γ (σ y)) x :=
  ((action_analyticOnNhd γ _ hx).comp_of_eq (f := fun y => (σ y).1) (analyticAt_fst.comp hσ) rfl).prod
    (analyticAt_snd.comp hσ)

theorem exists_local_analytic_sections {g : ActionDatum} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ}
    {S : Set (ParameterFiberPair g d e)} {Γ : Subgroup (SubFamily g)} (hc : IsEquivariantSheetCover h S Γ) (hH : IsBasedInDomain S) {b : d → ℂ} (hb : eval b h ≠ 0) :
    ∃ r > 0, ∀ p ∈ S, p.1 ∈ ball b r → ∃ σ : (d → ℂ) → StepFiber g e, AnalyticOnNhd ℂ σ (ball b r) ∧
      (∀ x ∈ ball b r, (x, σ x) ∈ S) ∧ σ p.1 = p.2 := by
  obtain ⟨r, hr, 𝓑, -, h1, h2⟩ := hc.loc b hb
  refine ⟨r, hr, fun p hp hpb => ?_⟩
  obtain ⟨γ, hγ, σ, hσ, e1⟩ := h2 p hp hpb
  exact ⟨fun x => actFiber γ (σ x), fun x hx => analyticAt_boxFactor γ ((h1 σ hσ).1 x hx) (hH _ ((h1 σ hσ).2 x hx)),
    fun x hx => hc.exists_stabilize_of_monotone γ hγ _ ((h1 σ hσ).2 x hx), e1.symm⟩

theorem move : Siegel2.uniformHeightOrSubspace.boundedWeightRealization := Siegel2.uniformHeightOrSubspace.joined_in_thickening Siegel2.uniformHeightOrSubspace.path_and_homotopy_lifting Siegel2.uniformHeightOrSubspace.avoiding_retraction_exists

theorem intMatrixCastLinearMap : preservesIntegerVectors := by
  have hMove := Siegel2.uniformHeightOrSubspace.generic_join_transfer Siegel2.AnalyticUniformization.polynomial_complement_connected_proof Siegel2.uniformHeightOrSubspace.generic_root_count_bound Siegel2.uniformHeightOrSubspace.local_separation_of_slices move
  have hUniform := Siegel2.uniformHeightOrSubspace.complement_connected_dense
  have hUniformBound := Siegel2.uniformHeightOrSubspace.local_section_joins_base Siegel2.uniformHeightOrSubspace.path_and_homotopy_lifting Siegel2.uniformHeightOrSubspace.generic_root_count_bound
  intro g d e _ _ h D S Γ b o hc hH hS hD ho q q' hq hq'
  have intCast_mulVec_eq : ApproximableFamily h S := ⟨fun p hp => (hc.mem p hp).1, coveringMap_holds g d e h S Γ hc⟩
  have hb : eval b h ≠ 0 := intCast_mulVec_eq.1 (b, q) hq
  have hD0 : D ≠ 0 := by rintro rfl; simp at ho
  have sec : ∀ p ∈ S, ∃ r > 0, ∃ σ : (d → ℂ) → StepFiber g e, ContinuousOn σ (ball p.1 r) ∧
      (∀ x ∈ ball p.1 r, (x, σ x) ∈ S) ∧ σ p.1 = p.2 ∧ Tendsto (fun x => (x, σ x)) (𝓝 p.1) (𝓝[S] p) ∧
      ∀ᶠ p' in 𝓝[S] p, σ p'.1 = p'.2 := by
    intro p hp
    obtain ⟨r, hr, H⟩ := exists_local_analytic_sections hc hH (intCast_mulVec_eq.1 p hp)
    obtain ⟨σ, h1, h2, h3⟩ := H p hp (mem_ball_self hr)
    have ht : Tendsto (fun x => (x, σ x)) (𝓝 p.1) (𝓝[S] p) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [ball_mem_nhds _ hr] using h2⟩
      have := (continuousAt_id.prodMk (h1 _ (mem_ball_self hr)).continuousAt).tendsto
      simpa [h3] using this
    refine ⟨r, hr, σ, h1.continuousOn, h2, h3, ht, ?_⟩
    obtain ⟨W, hW, hinj⟩ := hc.inj p hp
    have hW' : S ∩ W ∈ 𝓝[S] p := inter_mem_nhdsWithin S hW
    have h5 : Tendsto Prod.fst (𝓝[S] p) (𝓝 p.1) := continuousAt_fst.tendsto.mono_left nhdsWithin_le_nhds
    filter_upwards [hW', (ht.comp h5) hW'] with p' a1 a2
    exact congrArg Prod.snd (hinj a2 a1 rfl)
  let pointRelation : ParameterFiberPair g d e → StepFiber g e → Prop := fun p constC4 =>
    ∀ᶠ p' in 𝓝[S] p, JoinedIn (valuation_condition_algebraic_iff S b (p'.1 - b) Set.univ) (1, p'.2) (0, constC4)
  have A1 : ∀ p ∈ S, ∃ constC4, pointRelation p constC4 := by
    intro p hp
    obtain ⟨r, hr, σ, h1, h2, -, -, h5⟩ := sec p hp
    obtain ⟨constC4, hPointRelation⟩ := hUniformBound d _ h S b p.1 r σ intCast_mulVec_eq hb hr h1 h2
    refine ⟨constC4, ?_⟩
    filter_upwards [h5, (continuousAt_fst.tendsto.mono_left nhdsWithin_le_nhds).eventually hPointRelation] with p' a1 a2
    rwa [a1] at a2
  have hRelatedPointsJoined : ∀ p ∈ S, ∀ constC4 constD, pointRelation p constC4 → pointRelation p constD → JoinedIn (valuation_condition_algebraic_iff S b o Set.univ) (0, constC4) (0, constD) := by
    intro p hp constC4 constD a1 a2
    obtain ⟨r, hr, σ, -, -, -, h4, -⟩ := sec p hp
    obtain ⟨x, hx, hx'⟩ := mem_closure_iff_nhds.1 ((hUniform d D b b 1 hD0).2 p.1) _ (h4.eventually (a1.and a2))
    exact hMove d _ h D S b constC4 constD intCast_mulVec_eq hb hD _ _ hx' ho (hx.1.symm.trans hx.2)
  have hRelatedAtBase : ∀ q, (b, q) ∈ S → pointRelation (b, q) q := by
    intro q hq
    obtain ⟨r, hr, σ, h1, h2, h3, -, h5⟩ := sec _ hq
    filter_upwards [h5, (continuousAt_fst.tendsto.mono_left nhdsWithin_le_nhds).eventually (ball_mem_nhds _ hr)]
      with p' a1 a2
    have hs : ∀ t : UnitInterval, b + ((t : ℝ) : ℂ) • (p'.1 - b) ∈ ball b r := fun t =>
      (convex_ball b r).add_smul_sub_mem (mem_ball_self hr) a2 t.2
    refine JoinedIn.symm ⟨⟨⟨fun t => (((t : ℝ) : ℂ), σ (b + ((t : ℝ) : ℂ) • (p'.1 - b))), ?_⟩, ?_, ?_⟩,
      fun t => ⟨trivial, h2 _ (hs t)⟩⟩
    · exact Continuous.prodMk (by fun_prop) (h1.comp_continuous (by fun_prop) hs)
    · simpa using h3
    · simpa using a1
  refine hS.induction₂ (fun p p' => ∀ constC4 constD, pointRelation p constC4 → pointRelation p' constD → JoinedIn (valuation_condition_algebraic_iff S b o Set.univ) (0, constC4) (0, constD))
    (fun x hx => ?_) (fun x y z _ hy _ h1 h2 constC4 constD a1 a2 => ?_) (fun x y _ _ h1 constC4 constD a1 a2 => (h1 _ _ a2 a1).symm)
    hq hq' q q' (hRelatedAtBase q hq) (hRelatedAtBase q' hq')
  · obtain ⟨q0, h0⟩ := A1 x hx
    filter_upwards [eventually_eventually_nhdsWithin.2 h0, self_mem_nhdsWithin] with y a0 hy constC4 constD a1 a2
    exact (hRelatedPointsJoined x hx _ _ a1 h0).trans (hRelatedPointsJoined y hy _ _ a0 a2)
  · obtain ⟨q0, h0⟩ := A1 y hy
    exact (h1 _ _ a1 h0).trans (h2 _ _ h0 a2)

theorem lemma_main : PathChainDecomposition := by
  intro g d e _ _ h S Γ b o hc hH hP hn
  have hnot : ∀ p ∈ valuation_condition_algebraic_iff S b o Set.univ, p.1 ∉ hPrimeCase h b o := fun p hp h0 => (hc.mem _ hp.2).1 h0
  have hR : ∀ p ∈ valuation_condition_algebraic_iff S b o Set.univ, 0 < infDist p.1 (hPrimeCase h b o) := fun p hp => infDist_pos_of_not_mem hP hn (hnot p hp)
  have hf : Continuous fun t : ℂ => b + t • o := by fun_prop
  have ex : ∀ p ∈ valuation_condition_algebraic_iff S b o Set.univ, ∃ β : ℂ → StepFiber g e, AnalyticOnNhd ℂ β (ball p.1 (infDist p.1 (hPrimeCase h b o))) ∧
      β p.1 = p.2 ∧ ∀ u ∈ ball p.1 (infDist p.1 (hPrimeCase h b o)), (b + u • o, β u) ∈ S := fun p hp =>
    lift g d e h S Γ hc p.1 _ (fun t => b + t • o) (hR p hp)
      (fun t _ => analyticAt_const.add (analyticAt_id.smul analyticAt_const))
      (fun u hu h0 => ball_infDist_subset_compl hu h0) p.2 hp.2
  choose! σ h1 h2 h3 using ex
  refine ⟨σ, ?_⟩
  intro P el r
  have hClosed : ∀ p ∈ valuation_condition_algebraic_iff S b o Set.univ, ∀ q, r p q → q ∈ valuation_condition_algebraic_iff S b o Set.univ := fun p hp q hr =>
    ⟨trivial, hr.2 ▸ h3 p hp _ (hr.1.mem_ball_infDist hP hn)⟩
  have agree : ∀ p ∈ valuation_condition_algebraic_iff S b o Set.univ, ∀ q, r p q →
      Set.EqOn (σ p) (σ q) (ball p.1 (infDist p.1 P) ∩ ball q.1 (infDist q.1 P)) := fun p hp q hr =>
    have hq := hClosed p hp q hr
    eqOn_ball_of_eq_at_point g d e h S Γ hc ℂ _ (fun t => b + t • o) _ _ ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
      hf.continuousOn ((h1 p hp).continuousOn.mono Set.inter_subset_left)
      ((h1 q hq).continuousOn.mono Set.inter_subset_right) (fun u hu => ⟨h3 p hp u hu.1, h3 q hq u hu.2⟩) q.1
      ⟨hr.1.mem_ball_infDist hP hn, mem_ball_self (hR q hq)⟩ (hr.2.trans (h2 q hq).symm)
  have hSymm : ∀ p ∈ valuation_condition_algebraic_iff S b o Set.univ, ∀ q, r p q → r q p := fun p hp q hr =>
    ⟨hr.1.symm _ _, (agree p hp q hr ⟨mem_ball_self (hR p hp), (hr.1.symm _ _).mem_ball_infDist hP hn⟩).symm.trans (h2 p hp)⟩
  have st : ∀ p ∈ valuation_condition_algebraic_iff S b o Set.univ, ∀ γ ∈ Γ, (p.1, actFiber γ p.2) ∈ valuation_condition_algebraic_iff S b o Set.univ := fun p hp γ hγ =>
    ⟨trivial, hc.exists_stabilize_of_monotone γ hγ _ hp.2⟩
  have hGroupAct : ∀ p ∈ valuation_condition_algebraic_iff S b o Set.univ, ∀ γ : SubFamily g,
      AnalyticOnNhd ℂ (fun t => actFiber γ (σ p t)) (ball p.1 (infDist p.1 P)) := fun p hp γ t ht =>
    analyticAt_boxFactor γ (h1 p hp t ht) (hH _ (h3 p hp t ht))
  have inv : ∀ p ∈ valuation_condition_algebraic_iff S b o Set.univ, ∀ γ ∈ Γ,
      Set.EqOn (σ (p.1, actFiber γ p.2)) (fun t => actFiber γ (σ p t)) (ball p.1 (infDist p.1 P)) := fun p hp γ hγ =>
    eqOn_ball_of_eq_at_point g d e h S Γ hc ℂ _ (fun t => b + t • o) _ _ (convex_ball _ _).isPreconnected hf.continuousOn
      (h1 _ (st p hp γ hγ)).continuousOn (hGroupAct p hp γ).continuousOn
      (fun u hu => ⟨h3 _ (st p hp γ hγ) u hu, hc.exists_stabilize_of_monotone γ hγ _ (h3 p hp u hu)⟩) p.1 (mem_ball_self (hR p hp))
      ((h2 _ (st p hp γ hγ)).trans (congrArg (actFiber γ) (h2 p hp).symm))
  have ok : ∀ p ∈ valuation_condition_algebraic_iff S b o Set.univ, (el p).IsAnalyticDisc := fun p hp =>
    ⟨hR p hp, fun t ht => analyticAt_fst.comp (h1 p hp t ht), fun t ht => hH _ (h3 p hp t ht)⟩
  refine ⟨fun p hp => ⟨⟨near_of_dist_le_eleventh hP hn (hnot p hp) ?_, h2 p hp⟩, h3 p hp, fun q hr => ⟨hSymm p hp q hr,
    ⟨ok p hp, ok q (hClosed p hp q hr), hr.1.2.2, ?_, fun t ht => congrArg Prod.fst (agree p hp q hr ht)⟩,
    fun γ hγ => ⟨hr.1, (inv p hp γ hγ (hr.1.mem_ball_infDist hP hn)).trans (congrArg (actFiber γ) hr.2)⟩⟩,
    fun γ hγ => ⟨ok _ (st p hp γ hγ), ⟨hR p hp, fun t ht => analyticAt_fst.comp (hGroupAct p hp γ t ht),
      fun t ht => hH _ (hc.exists_stabilize_of_monotone γ hγ _ (h3 p hp t ht))⟩, ?_, ?_,
      fun t ht => congrArg Prod.fst (inv p hp γ hγ ht.1)⟩⟩, ?_⟩
  · rw [sub_self, norm_zero]; exact div_nonneg infDist_nonneg (by norm_num)
  · have := (lipschitz_infDist_pt P).dist_le_mul p.1 q.1
    rwa [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul] at this
  · show ‖p.1 - p.1‖ ≤ min (infDist p.1 P) (infDist p.1 P) / 10
    rw [sub_self, norm_zero, min_self]; exact div_nonneg infDist_nonneg (by norm_num)
  · show |infDist p.1 P - infDist p.1 P| ≤ ‖p.1 - p.1‖
    simp
  rintro A p q ⟨c, hcSpec⟩
  have hu : ∀ t, c t ∈ valuation_condition_algebraic_iff S b o Set.univ := fun t => ⟨trivial, (hcSpec t).2⟩
  have := PreconnectedSpace.induction₂' (fun s t : UnitInterval =>
    Relation.ReflTransGen (fun x y => r x y ∧ x ∈ valuation_condition_algebraic_iff S b o A ∧ y ∈ valuation_condition_algebraic_iff S b o A) (c s) (c t)) (fun s => ?_)
    ⟨fun _ _ _ a1 a2 => a1.trans a2⟩ 0 1
  · rwa [c.source, c.target] at this
  have c1 : Continuous fun t => (c t).1 := by fun_prop
  have a1 : ∀ᶠ t in 𝓝 s, ‖(c s).1 - (c t).1‖ < infDist (c s).1 P / 11 :=
    (continuous_const.sub c1).norm.continuousAt.eventually_lt continuousAt_const
      (by rw [Pi.sub_apply, sub_self, norm_zero]; exact div_pos (hR _ (hu s)) (by norm_num))
  obtain ⟨W, hW, hinj⟩ := hc.inj _ (hu s).2
  have c2 : Continuous fun t => (b + (c t).1 • o, (c t).2) := by fun_prop
  have hPathCont : ContinuousAt (fun t => (b + (c t).1 • o, σ (c s) (c t).1)) s :=
    (hf.comp c1).continuousAt.prodMk
      (ContinuousAt.comp (f := fun t => (c t).1) (h1 _ (hu s) _ (mem_ball_self (hR _ (hu s)))).continuousAt
        c1.continuousAt)
  have a2 : ∀ᶠ t in 𝓝 s, (b + (c t).1 • o, (c t).2) ∈ W := c2.continuousAt.eventually_mem hW
  have a3 : ∀ᶠ t in 𝓝 s, (b + (c t).1 • o, σ (c s) (c t).1) ∈ W :=
    hPathCont.eventually_mem (by rw [h2 _ (hu s)]; exact hW)
  filter_upwards [a1, a2, a3] with t b1 b2 first_index_card_le_two_pow_T
  have hBoundAtS := near_of_dist_le_eleventh hP hn (hnot _ (hu s)) b1.le
  have hr : r (c s) (c t) :=
    ⟨hBoundAtS, congrArg Prod.snd (hinj ⟨h3 _ (hu s) _ (hBoundAtS.mem_ball_infDist hP hn), first_index_card_le_two_pow_T⟩ ⟨(hu t).2, b2⟩ rfl)⟩
  exact ⟨.single ⟨hr, hcSpec s, hcSpec t⟩, .single ⟨hSymm _ (hu s) _ hr, hcSpec t, hcSpec s⟩⟩

theorem boxFactor_one {g : ActionDatum} {e : Type} {q : StepFiber g e} : actFiber 1 q = q := by
  rw [actFiber, action_one7]
theorem boxFactor_mul {g : ActionDatum} {e : Type} {q : StepFiber g e} (hq : q.1 ∈ g.X) (γ δ : SubFamily g) :
    actFiber (γ * δ) q = actFiber γ (actFiber δ q) := by
  rw [actFiber, actFiber, actFiber, action_mul13 γ δ hq]

@[reducible] def fiberMulAction {g : ActionDatum} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ}
    {S : Set (ParameterFiberPair g d e)} {Γ : Subgroup (SubFamily g)} (hc : IsEquivariantSheetCover h S Γ) (hH : IsBasedInDomain S) (b o : d → ℂ) :
    MulAction Γ (valuation_condition_algebraic_iff S b o Set.univ) where
  smul γ x := ⟨(x.1.1, actFiber γ.1 x.1.2), trivial, hc.exists_stabilize_of_monotone γ.1 γ.2 _ x.2.2⟩
  one_smul x := Subtype.ext (show (x.1.1, actFiber 1 x.1.2) = x.1 by rw [boxFactor_one])
  mul_smul γ δ x := Subtype.ext (show (x.1.1, actFiber (γ.1 * δ.1) x.1.2) = (x.1.1, actFiber γ.1 (actFiber δ.1 x.1.2)) by
    rw [boxFactor_mul (q := x.1.2) (hH _ x.2.2)])

theorem mainStatement_holds : BoundedChartGeneration := by
  classical
  obtain ⟨C, two⟩ := Siegel2.uniformHeightOrSubspace.principal_model_reduction Siegel2.uniformHeightOrSubspace.chain_field_results Siegel2.uniformHeightOrSubspace.straight_path_chain_bound
  have hBasic := Siegel2.uniformHeightOrSubspace.assemble_height_transfer Siegel2.uniformHeightOrSubspace.chain_field_results
  refine ⟨6 * C + 10, fun g d e _ _ h S Γ b o ρ Y hc hH hP hn hsep hY hNormY hρ hConjugates ⟨q₀, hq₀⟩ hj => ?_⟩
  have intCast_mulVec_eq : ApproximableFamily h S := ⟨fun p hp => (hc.mem p hp).1, coveringMap_holds g d e h S Γ hc⟩
  obtain ⟨σ, H1, H2⟩ := lemma_main g d e h S Γ b o hc hH hP hn
  have fib : ∀ q, ((0 : ℂ), q) ∈ valuation_condition_algebraic_iff S b o Set.univ ↔ (b, q) ∈ S := fun q => by simp [valuation_condition_algebraic_iff]
  let act := fiberMulAction hc hH b o
  let el : valuation_condition_algebraic_iff S b o Set.univ → SubmoduleReindexing g := fun p => ⟨p.1.1, infDist p.1.1 (hPrimeCase h b o), fun t => (σ p.1 t).1⟩
  let r : valuation_condition_algebraic_iff S b o Set.univ → valuation_condition_algebraic_iff S b o Set.univ → Prop := fun p q =>
    IsNearPair (hPrimeCase h b o) p.1.1 q.1.1 ∧ σ p.1 q.1.1 = q.1.2
  have lift : ∀ (k : ℕ) (x : valuation_condition_algebraic_iff S b o Set.univ) s, RelChain (IsNearPair (hPrimeCase h b o)) k x.1.1 s →
      ∃ y : valuation_condition_algebraic_iff S b o Set.univ, y.1.1 = s ∧ RelChain r k x y := by
    intro k x
    induction k with
    | zero => exact fun s hs => ⟨x, chain_zero_iff.1 hs, chain_zero_iff.2 rfl⟩
    | succ k ih =>
      intro s hs
      obtain ⟨s', a1, a2⟩ := chain_succ_iff.1 hs
      obtain ⟨y, rfl, a3⟩ := ih s' a1
      exact ⟨⟨(s, σ y.1 s), trivial, (H1 _ y.2).2.1 s (a2.mem_ball_infDist hP hn)⟩, rfl, chain_succ_iff.2 ⟨y, a3, a2, rfl⟩⟩
  obtain ⟨T₀, hT0Card, -, hT0Cover⟩ := hConjugates b
  obtain ⟨T, hT, hT'⟩ : ∃ T : Finset (valuation_condition_algebraic_iff S b o Set.univ), (T.card : ℝ) ≤ Y ∧
      ∀ x : valuation_condition_algebraic_iff S b o Set.univ, x.1.1 = 0 → x.1.2 ∈ T₀ → x ∈ T := by
    refine ⟨(T₀.image fun q => ((0 : ℂ), q)).subtype _, le_trans (Nat.cast_le.2 ?_) hT0Card, fun x a1 a2 =>
      Finset.mem_subtype.2 (Finset.mem_image.2 ⟨_, a2, Prod.ext a1.symm rfl⟩)⟩
    rw [Finset.card_subtype]
    exact (Finset.card_filter_le _ _).trans Finset.card_image_le
  obtain ⟨k₀, hk₀, hk₁⟩ : ∃ k₀ : ℕ, C * Y ^ 2 ≤ k₀ ∧ k₀ ≤ C * Y ^ 2 + 1 :=
    ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩
  let f₀ : valuation_condition_algebraic_iff S b o Set.univ := ⟨(0, q₀), (fib _).2 hq₀⟩
  have key := hBasic Γ (valuation_condition_algebraic_iff S b o Set.univ) r {x | x.1.1 = 0} {x | x.1.1 ∈ squareThickening (hPrimeCase h b o) ρ} T k₀ f₀
    (fun x => (H1 _ x.2).1) (fun x y a => ((H1 _ x.2).2.2.1 _ a).1)
    (fun γ x y a => ((H1 _ x.2).2.2.1 _ a).2.2 γ.1 γ.2) (fun γ f hf => hf)
    (fun x hx => lift _ x 0 (two _ ρ Y _ _ hP hn hsep hY hNormY hρ hx hk₀)) ?_ ?_ rfl
  rotate_left
  · rintro ⟨⟨t, q⟩, hq⟩ (rfl : t = 0) ⟨⟨t', q'⟩, hq'⟩ (rfl : t' = 0)
    have a1 := H2 _ _ _ (move d _ h S b o o ρ q q' intCast_mulVec_eq hP hsep (fun s _ t ht h0 => ?_)
      (hj q q' ((fib _).1 hq) ((fib _).1 hq')))
    · generalize ((0 : ℂ), q') = y at a1 hq'
      induction a1 with
      | refl => exact .refl
      | tail _ a2 ih => exact (ih ⟨trivial, a2.2.1.2⟩).tail ⟨a2.1, a2.2.1.1, a2.2.2.1⟩
    · rw [← add_smul, sub_add_cancel, one_smul] at h0
      have := ht.2 t h0
      rw [sub_self, norm_zero] at this
      linarith [hsep.1]
  · rintro ⟨⟨t, q⟩, hq⟩ (rfl : t = 0)
    obtain ⟨γ, hγ, a⟩ := hT0Cover q ((fib _).1 hq)
    exact ⟨⟨γ, hγ⟩, hT' _ rfl a⟩
  have hK : (((2 * T.card + 1) * (2 * k₀ + 1) : ℕ) : ℝ) + 1 ≤ (6 * C + 10) * Y ^ 3 := by
    have a2 : 1 ≤ Y ^ 2 := one_le_pow₀ hY
    have a3 : 1 ≤ Y ^ 3 := one_le_pow₀ hY
    push_cast
    calc _ ≤ (3 * Y) * ((2 * C + 3) * Y ^ 2) + Y ^ 3 := by gcongr <;> linarith
      _ = _ := by ring
  generalize (2 * T.card + 1) * (2 * k₀ + 1) = K at key hK
  obtain ⟨hFirstRel, G2⟩ := key
  have adj : ∀ x y, r x y → IntegralAdjoints (el x) (el y) := fun x y a => ((H1 _ x.2).2.2.1 _ a).2.1
  have last : ∀ k (γ : Γ) x, RelChain r k f₀ (γ • x) → RelChain IntegralAdjoints (k + 1) (el f₀) ((el x).modularAction γ.1) :=
    fun k γ x a => chain_succ_iff.2 ⟨_, a.map el adj, (H1 _ x.2).2.2.2 γ.1 γ.2⟩
  refine ⟨el f₀, K + 1, (adj _ _ (H1 _ f₀.2).1).1, rfl, ?_, ?_,
    fun t ht => ⟨_, (H1 _ f₀.2).2.1 t ht⟩, ?_, fun q hq => ?_⟩
  · exact (le_infDist hn).2 fun p hp => by rw [dist_comm]; simpa [f₀] using (hsep.2.2.1 p hp).1
  · push_cast; exact hK
  · exact eq_top_iff.2 (hFirstRel.symm.le.trans (Submonoid.closure_mono fun γ hγ => last _ γ f₀ hγ))
  · obtain ⟨γ, a⟩ := G2 ⟨(0, q), (fib _).2 hq⟩ rfl
    exact ⟨γ.1, γ.2, _, last _ γ _ a, congrArg (fun x : StepFiber g e => act5 γ.1 x.1) (H1 _ ((fib _).2 hq)).1.2⟩

theorem chartWithDiscriminant_holds : AnalyticDiscChainCover := mainStatement_holds.imp fun _ H g d e _ _ h Δ S Γ b o ρ Y hc hS h1 h2 a1 a2 a3 hTwoPowAckFour hTwoPowAckFive hAckFourSix a7 hAckSixEight =>
  H g d e h S Γ b o ρ Y hc (isBasedInDomain_of_compatible hc) a1 a2 a3 hTwoPowAckFour hTwoPowAckFive hAckFourSix a7 hAckSixEight (intMatrixCastLinearMap g d e h Δ S Γ b o hc (isBasedInDomain_of_compatible hc) hS h1 h2)

variable {g : ActionDatum}
theorem transform_mul {e : Type} (γ δ : SubFamily g) (q : StepFiber g e) (hq : q.1 ∈ g.X) : actFiber (γ * δ) q = actFiber γ (actFiber δ q) := boxFactor_mul hq γ δ
theorem action_inv_action7 {e : Type} (γ : SubFamily g) (q : StepFiber g e) (hq : q.1 ∈ g.X) : actFiber γ⁻¹ (actFiber γ q) = q := by
  rw [← transform_mul _ _ _ hq, inv_mul_cancel, boxFactor_one]
theorem analyticOnNhd_fst {e : Type} [Fintype e] {β : ℂ → StepFiber g e} {D : Set ℂ} (h : AnalyticOnNhd ℂ β D) :
    AnalyticOnNhd ℂ (fun u => (β u).1) D := fun u hu => analyticAt_fst.comp (h u hu)

theorem monoElt : algebraicPeriodicity := by
  classical
  intro g d e _ _ h S Γ X r y hS hO hNonzero
  have hH := isBasedInDomain_of_compatible hS
  have hact : ∀ β, IsUpperRayLift S r y β → ∀ γ ∈ Γ, IsUpperRayLift S r y fun u => actFiber γ (β u) := fun β hβ γ hγ =>
    ⟨((action_analyticOnNhd γ).comp (analyticOnNhd_fst hβ.1) fun u hu => hH _ (hβ.2 u hu)).prod
      fun u hu => analyticAt_snd.comp (hβ.1 u hu), fun u hu => hS.exists_stabilize_of_monotone γ hγ _ (hβ.2 u hu)⟩
  have heq : ∀ β β', IsUpperRayLift S r y β → IsUpperRayLift S r y β' → ∀ u ∈ upperHalf, β u = β' u → Set.EqOn β β' upperHalf :=
    fun β β' h1 h2 => eqOn_ball_of_eq_at_point g _ e h S Γ hS ℂ upperHalf (upperRay r y) β β' (convex_halfSpace_im_gt 0).isPreconnected
      (upperRay_analytic r y upperHalf).continuousOn h1.1.continuousOn h2.1.continuousOn fun u hu => ⟨h1.2 u hu, h2.2 u hu⟩
  refine ⟨fun u hu q hq => ?_, fun β hβ => ⟨fun β' hβ' γ hγ e0 => heq _ _ hβ' (hact β hβ γ hγ) I I_mem_region e0, ?_⟩⟩
  · obtain ⟨β, h1, h2, h3⟩ := analyticContinuation_holds g _ e h S Γ hS _ (upperRay_analytic r y upperHalf) hNonzero u hu q hq
    exact ⟨β, ⟨h1, h3⟩, h2⟩
  obtain ⟨T, hT, -, hT2⟩ := hO (upperRay r y I)
  have h1 : ∀ j : ℕ, ∃ γ ∈ Γ, actFiber γ (β (I + j)) ∈ T := fun j =>
    hT2 _ (by rw [← upperRay_add_nat r y I j]; exact hβ.2 _ (add_nat_mem_region _ I_mem_region j))
  choose γ hγ hm using h1
  have key : ∀ j m : ℕ, actFiber (γ j) (β (I + j)) = actFiber (γ (j + m)) (β (I + (j + m : ℕ))) →
      ∀ u ∈ upperHalf, β (u + m) = actFiber ((γ (j + m))⁻¹ * γ j) (β u) := by
    intro j m e0
    refine heq (fun u => β (u + m)) _ ⟨hβ.1.comp (analyticOnNhd_id.add analyticOnNhd_const) fun u hu => add_nat_mem_region u hu m,
      fun u hu => by rw [← upperRay_add_nat r y u m]; exact hβ.2 _ (add_nat_mem_region u hu m)⟩
      (hact β hβ _ (Γ.mul_mem (Γ.inv_mem (hγ _)) (hγ _))) (I + j) (add_nat_mem_region _ I_mem_region j) ?_
    rw [transform_mul _ _ _ (hH _ (hβ.2 _ (add_nat_mem_region _ I_mem_region j))), e0, action_inv_action7 _ _ (hH _ (hβ.2 _ (add_nat_mem_region _ I_mem_region _))),
      Nat.cast_add, add_assoc]
  have fin : ∀ j k : ℕ, j < k → k < T.card + 1 → actFiber (γ j) (β (I + j)) = actFiber (γ k) (β (I + k)) →
      ∃ m : ℕ, ∃ T ∈ Γ, 0 < m ∧ (m : ℝ) ≤ X ∧ ∀ u ∈ upperHalf, β (u + m) = actFiber T (β u) := by
    intro j k hjk hk e0
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjk.le
    exact ⟨m, _, Γ.mul_mem (Γ.inv_mem (hγ _)) (hγ _), by omega,
      le_trans (Nat.cast_le.2 (by omega)) hT, key j m e0⟩
  obtain ⟨j, hj, k, hk, hjk, e0⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (T.card + 1)) (t := T) (by simp) (f := fun j : ℕ => actFiber (γ j) (β (I + j))) fun j _ => hm j
  rcases lt_or_gt_of_ne hjk with h1 | h1
  · exact fin j k h1 (Finset.mem_range.1 hk) e0
  · exact fin k j h1 (Finset.mem_range.1 hj) e0.symm

end PureShimura2.FinitenessEstimates.encodedChartWitness
