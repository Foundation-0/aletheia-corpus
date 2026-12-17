/- Reading edition
Combines many previously established inputs, including orbit criteria, coordinate
comparisons, slice dimension bounds and local finiteness, into a single concluding
statement about mixed coordinate models at a fixed level.
-/

import P.Shimura.K.KappaFiberConditionAssembly
import P.Shimura.P.ProportionalityAndAnalyticSections

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace MixedShimura3.LocalUniformization
open Matrix Complex PureShimura2 Filter Topology MixedDatum MixedShimura3.L
open Siegel2 (CoordinateFamily NonzeroScalarProportional)
open Siegel2.F (coordForm)
open Siegel2.AnalyticUniformization (upperHalf)
open MixedShimura2 (co local_rules hSignSq siegelBlockMatrices)
open MixedShimura2.AnalyticUniformization (nonvanishingLocus ratioCoords2)
variable {n g r M : ℕ} {B : MixedDatum g} {κ : Type} [Fintype κ] {θ : Vec2 B.D.n ℝ → κ → ℂ} {D : ActionCompatibilityData n} {μ₀ : Vec2 n ℂ} {𝔲 : MixedShimura2.Sub r}
theorem _root_.MixedCoordinateModels.chart_assembly {level8 : ℕ} (lb : MixedCoordinateModels.OptimalSubvarietyHypotheses2 level8) (a : OptimalSubvarietyInputs) (y : LieAndAnalyticInputs) (anchor : AnalyticUniformizationInputs) (d : FormCharacterization) (t : frameTransportUnderBasisChange) (lc : LocalFinitenessOfTranslates) (normExponent : MixedCoordinateModels.ProductModelAndOrbitCriterion level8) (quadratic_limit_of_bounded_defect : MixedCoordinateModels.CoordinateComparisonAndActionGraphs level8) (al : MixedCoordinateModels.SliceSubvarietyAndDimension level8) (complexDimension2 : embeddingDomainCorrespondence) (idealUnit : domainAutomorphismProperties)
    (hOrderAux : formClosureAndSeparation) (down2 : ThetaHeightBoundOfGeneratingSet) (fx : polynomialFrameExists) (im : linearPeriodDecomposition) : MixedCoordinateModels.FormClosedImpliesCoordinateClosed level8 := fun g => ZilberPink3.holdsAtLevel.mono (ZilberPink3.holdsAtLevel.conj2 (ZilberPink3.holdsAtLevel.conj2 (lb.good g) (normExponent g))
      (ZilberPink3.holdsAtLevel.conj2 (quadratic_limit_of_bounded_defect g) (ZilberPink3.holdsAtLevel.conj2 (al g) (MixedCoordinateModels.level_locus_subvariety_and_dim lb a d quadratic_limit_of_bounded_defect al g)))) fun M M0 ⟨⟨⟨c, hWitness, hWeightBound⟩, normExponent⟩, quadratic_limit_of_bounded_defect, al, a0⟩ r 𝔲 𝒟 hCubeMul B κ _ θ hFirstBound6 b
        n D μ₀ e Γ h₀ gp W cl => by
  have hDetProd2 := a.b.hMLeB2 g r M c hWitness hWeightBound
  obtain ⟨-, normExponent⟩ := normExponent r 𝔲 𝒟 hCubeMul B κ θ hFirstBound6 b
  obtain ⟨⟨𝒯, hTSpec⟩, quadratic_limit_of_bounded_defect, -⟩ := quadratic_limit_of_bounded_defect r 𝔲 𝒟 hCubeMul B κ θ hFirstBound6 b
  have top : domain2 D μ₀ ⊤ = hermitianDomain2 D μ₀ := Set.ext fun μ => and_iff_left (PureShimura2.L.mem_span_iff_functionals.2 fun _ => trivial)
  obtain ⟨ad, un, hMem⟩ := (complexDimension2 n D μ₀ h₀ g r B 𝔲 e).2.2.1 ⊤ (fun _ _ _ _ => trivial) μ₀ (top.ge (mem_connectedComponentIn h₀))
  have hTopProp : TorsionMatrixCompatibility (e.hLabelCoord ⊤) (e.σ μ₀) := ⟨ad.1.left_combined_of_linear_input a.l, PureShimura2.L.compatible_of_admissible ad.2⟩
  obtain ⟨G, Φ, π, hGSpec⟩ := interp a y d t lc anchor.hSum8 M0 hCubeMul hTopProp
  obtain ⟨⟨T₁, s₁, z₁⟩, -⟩ := (al r 𝔲 𝒟 hCubeMul B κ θ hFirstBound6 b _ _ hTopProp (un le_top)).1
  have hLevelBound := (a0 r 𝔲 𝒟 hCubeMul B κ θ hFirstBound6 b _ _ hTopProp).1
  rw [hMem, top] at hGSpec z₁ hLevelBound
  have X := fun μ m => hGSpec.im.2 ⟨μ, m, rfl⟩
  have st := (((hOrderAux n D μ₀ h₀ Γ gp.1).1 W).1 cl).2
  obtain ⟨T, s, w⟩ := cl
  have wd : W ⊆ hermitianDomain2 D μ₀ := fun μ m => (w.le m).1
  have p1 : ∀ x ∈ B.X r, ∀ z ∈ B.X r, z ∈ levelOrbit M {x} → NonzeroScalarProportional (stateAt 𝒟.θ θ x) (stateAt 𝒟.θ θ z) := fun x m z m' i => (normExponent x m z m').2
    (orbit_hull_mono (W' := pairedLocus _ x) (Set.singleton_subset_iff.2 ⟨MixedShimura2.mem_own_lie_domain _ m.1, paired_point_mem_domain m, by simp⟩) i)
  have p2 : ∀ μ ∈ W, ∀ μ' ∈ hermitianDomain2 D μ₀, NonzeroScalarProportional (stateAt 𝒟.θ θ (e.σ μ)) (stateAt 𝒟.θ θ (e.σ μ')) → μ' ∈ W := fun μ m μ' m' i =>
    st.le ⟨μ, m, (gp.2.2 μ (wd m) μ' m').2.1 ((normExponent _ (X μ (wd m)) _ (X μ' m')).1 i)⟩
  let V := {z ∈ B.X r | ∃ μ ∈ W, NonzeroScalarProportional (stateAt 𝒟.θ θ (e.σ μ)) (stateAt 𝒟.θ θ z)}
  have hCover : ∀ z ∈ V, ∃ μ ∈ W, z ∈ levelOrbit M {e.σ μ} := fun z ⟨m, μ, i, j⟩ => by
    obtain ⟨γ, u, δ, v, _, ⟨μ', m', rfl⟩, k⟩ := z₁.ge ⟨m, fun f k => (MixedShimura2.eq_zero_iff_of_proportional (s₁ k) j).2 ((z₁.le (mem_orbit_hull ⟨μ, wd i, rfl⟩)).2 f k)⟩
    exact ⟨μ', p2 μ i μ' m' (proportional_trans j (proportional_symm (p1 _ (X μ' m') z m ⟨γ, u, δ, v, _, rfl, k⟩))), γ, u, δ, v, _, rfl, k⟩
  suffices h : ∀ z ∈ B.X r, (∀ f ∈ {f ∈ coordForm (stateAt (co M) θ) | ∀ z ∈ V, f z = 0}, f z = 0) → z ∈ V by
    obtain ⟨T', s', w'⟩ := ((quadratic_limit_of_bounded_defect ⊤).1 V).2 ⟨⟨_, fun _ m => m.1, Set.ext fun z => ⟨fun m => ⟨m.1, fun f i => i.2 z m⟩, fun m => h z m.1 m.2⟩⟩,
      fun x ⟨m, μ, i, j⟩ z k => ⟨mem_domain_of_mem_leaf k, μ, i, proportional_trans j ((normExponent x m z (mem_domain_of_mem_leaf k)).2 (mem_orbit_hull k))⟩⟩
    refine ⟨(· ∘ e.σ) '' T', Set.image_subset_iff.2 fun f m => ?_, Set.ext fun μ => ⟨fun m => ⟨wd m, Set.forall_mem_image.2
      (w'.le ⟨X μ (wd m), μ, m, 1, one_ne_zero, (one_smul _ _).symm⟩).2⟩, fun m => ?_⟩⟩
    · obtain ⟨k, P, i, -, rfl⟩ := s' m
      exact ⟨k, P, i, fun _ => trivial, rfl⟩
    · obtain ⟨-, μ', i, j⟩ := w'.ge ⟨X μ m.1, Set.forall_mem_image.1 m.2⟩
      exact p2 μ' i μ m.1 j
  intro z m h
  obtain ⟨T₀, s₀, z₀⟩ := hLevelBound.1
  obtain ⟨γ, u, δ, v, _, ⟨p, m', rfl⟩, k⟩ := z₀.ge ⟨m, fun f i => h f ⟨s₀ i, fun z j => let ⟨μ, k, l⟩ := hCover z j
    (z₀.le (orbit_hull_mono (Set.singleton_subset_iff.2 (Set.mem_image_of_mem _ (wd k))) l)).2 f i⟩⟩
  replace k : z ∈ levelOrbit M {e.σ p} := ⟨γ, u, δ, v, _, rfl, k⟩
  refine ⟨m, p, w.ge ⟨m', fun F hF => ?_⟩, p1 _ (X p m') z m k⟩
  obtain ⟨j, S', f, f1, f2⟩ := s hF
  obtain ⟨c₀, 𝒰, c0, hCover2, un⟩ := exists_local_uniformization_at_point a y anchor M0 hWeightBound b hTSpec (X p m')
  obtain ⟨U, o⟩ := un _ G Φ π hGSpec hLevelBound
  obtain ⟨φ, g1, -, g2, compactness3⟩ := analytic_and_shift_chain_condition a idealUnit down2 fx im h₀ e gp le_rfl y.lv hDetProd2 b (fun χ m => (f1 χ m).1) c₀
  replace g1 : ∀ μ ∈ hermitianDomain2 D μ₀, e.σ μ ∈ nonvanishingLocus (B.X r) (stateAt (co M) θ) 𝒰 → (φ (e.σ μ) = 0 ↔ F μ = 0) ∧ ∃ v ∈ U.Ω, Φ v = e.σ μ := fun μ m i =>
    let ⟨_, l, _⟩ := (fx n D μ₀ h₀ g r B 𝔲 e μ m).2
    let ⟨v, l', l''⟩ := hGSpec.im.1.ge ⟨μ, m, rfl⟩
    ⟨(g1 μ _ l (Finset.prod_ne_zero_iff.1 i.2 _ c0)).trans (f2 μ _ l).symm, v, o.om.ge ⟨l', l''.symm.subst (motive := (· ∈ _)) i⟩, l''⟩
  replace g2 : ∀ v ∈ U.Ω, ∀ v' ∈ U.Ω, U.x v = U.x v' → φ (Φ v') = φ (Φ v) := fun v m v' m' i => by
    obtain ⟨μ, l, e1⟩ := hGSpec.im.1.le ⟨v, (o.om.le m).1, rfl⟩
    obtain ⟨μ', l', e2⟩ := hGSpec.im.1.le ⟨v', (o.om.le m').1, rfl⟩
    obtain ⟨γ, u, s, s0, rfl⟩ := (gp.2.2 μ l μ' l').1.1 (by rw [e1, e2]; exact o.sep v m v' m' i)
    obtain rfl : s = 0 := S.eq_zero_of_dual_comp fun φ => (Submodule.mem_bot ℚ).1 (PureShimura2.L.mem_span_iff_functionals.1 s0 φ)
    rw [← e1, ← e2, PureShimura2.L.ad_zero, add_zero, mul_one, g2 γ u μ l]
  obtain ⟨h1, v, m₁, e1⟩ := g1 p m' hCover2
  obtain ⟨P, zc⟩ := o.zariski_closure_is_submonoid ⟨v, m₁⟩
  obtain ⟨compactness3, hSpec⟩ := compactness3 _ G Φ π 𝒰 U subset_rfl hGSpec c0 o
  obtain ⟨U', -, u1, hLeMul, P', -, hGraph⟩ := FunctionalTranscendence.P.boundedDenominator_holds3 a.G.f.hMonomialLift G _ U P U.Γ _ zc o.conn le_rfl (by rw [Subgroup.subgroupOf_self]; infer_instance)
    compactness3 (fun γ u v m => g2 v m _ (U.exists_stabilize_of_monotone γ u v m).1 (U.exists_stabilize_of_monotone γ u v m).2.symm) hSpec
  rw [u1, hLeMul] at hGraph
  obtain ⟨v', m₂, e2⟩ := (Set.ext_iff.1 hGraph fun o => Option.elim o 0 (U.x v)).1 <| MvPolynomial.mem_zeroLocus_iff.2 fun R i => by_contra fun c => by
    have ev : ∀ x, MvPolynomial.eval x (MvPolynomial.bind₁ (fun o => Option.elim o 0 MvPolynomial.X) R) =
        MvPolynomial.eval (fun o => Option.elim o 0 x) R := fun x => (MixedShimura2.eval_bind _ _ _).trans (congrArg (MvPolynomial.eval · R)
          (funext (Option.rec (map_zero _) fun _ => MvPolynomial.eval_X _)))
    obtain ⟨f, l, l'⟩ := (MixedShimura2.AnalyticUniformization.theta_ratio_closure _ _ (B.X r) (stateAt (co M) θ) 𝒰 c₀ c0).1
      (MvPolynomial.bind₁ (fun o => Option.elim o 0 MvPolynomial.X) R)
    simp only [ev] at l'
    refine (l' _ (X p m')).2 ⟨hCover2, by rw [← e1, ← show U.x v = ratioCoords2 _ _ _ (Φ v) from congrFun o.x v]; exact c⟩
      ((MixedShimura2.eq_zero_iff_of_proportional l (proportional_of_mem_orbit y hDetProd2 b (X p m') k).1).1 (h f ⟨l, fun z j => ?_⟩))
    obtain ⟨μ, j, j'⟩ := hCover z j
    refine (MixedShimura2.eq_zero_iff_of_proportional l (proportional_of_mem_orbit y hDetProd2 b (X μ (wd j)) j').1).2 (by_contra fun c => ?_)
    obtain ⟨c, c'⟩ := (l' _ (X μ (wd j))).1 c
    obtain ⟨h2, v', m₂, e2⟩ := g1 μ (wd j) c
    exact c' (MvPolynomial.mem_zeroLocus_iff.1 ((Set.ext_iff.1 hGraph _).2 ⟨v', m₂, congrArg₂ (fun a b o => Option.elim o a b)
      ((congrArg φ e2).trans (h2.2 ((w.le j).2 F hF))) ((congrFun o.x v').trans (congrArg _ e2))⟩) R i)
  exact h1.1 (((congrArg φ e1).symm.trans (g2 v' m₂ v m₁ (funext fun j => congrFun e2 (some j)))).trans (congrFun e2 none))
end MixedShimura3.LocalUniformization
end
