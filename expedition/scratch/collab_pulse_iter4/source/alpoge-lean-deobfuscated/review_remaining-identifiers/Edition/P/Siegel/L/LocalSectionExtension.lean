/- Reading edition
Combines analytic uniformization, connectedness of polynomial complements and local
sections to prove that sections over a definable family extend along parameter lines.
-/

import P.Siegel.R.RelationChainsAndLinePolynomials
set_option autoImplicit false
noncomputable section
namespace Siegel2.uniformHeightOrSubspace
open Matrix Complex Filter Topology Metric
open Siegel2.AnalyticUniformization (hNLeMul3 Point3 sym upperTriangularCoords heightSubmodule act5 imagPartMatrix repMatrix conjAction3 StepFiber ParameterFiberPair actFiber IsEquivariantSheetCover upperHalf ackermannBound2 IsCommutatorStable)
open MvPolynomial (eval)

theorem local_section_extension : FiberConnectivityAssembly := by
  intro hCubic hCubicAux hUniformA hUniformB hUniformC g d e _ _ h D S Γ b o hc hH hS hD ho q q' hq hq'
  have hStruct : ApproximableFamily h S := ⟨fun p hp => (hc.mem p hp).1, hCubicAux g d e h S Γ hc⟩
  have hb : eval b h ≠ 0 := hStruct.1 (b, q) hq
  have hD0 : D ≠ 0 := by rintro rfl; simp at ho
  have sec : ∀ p ∈ S, ∃ r > 0, ∃ σ : (d → ℂ) → StepFiber g e, ContinuousOn σ (ball p.1 r) ∧
      (∀ x ∈ ball p.1 r, (x, σ x) ∈ S) ∧ σ p.1 = p.2 ∧ Tendsto (fun x => (x, σ x)) (𝓝 p.1) (𝓝[S] p) ∧
      ∀ᶠ p' in 𝓝[S] p, σ p'.1 = p'.2 := by
    intro p hp
    obtain ⟨r, hr, H⟩ := exists_local_analytic_sections hCubic hc hH (hStruct.1 p hp)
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
  let pointRelation : ParameterFiberPair g d e → StepFiber g e → Prop := fun p cartanForm_map_one =>
    ∀ᶠ p' in 𝓝[S] p, JoinedIn (valuation_condition_algebraic_iff S b (p'.1 - b) Set.univ) (1, p'.2) (0, cartanForm_map_one)
  have A1 : ∀ p ∈ S, ∃ cartanForm_map_one, pointRelation p cartanForm_map_one := by
    intro p hp
    obtain ⟨r, hr, σ, h1, h2, -, -, h5⟩ := sec p hp
    obtain ⟨cartanForm_map_one, hPointRelation⟩ := hUniformC d _ h S b p.1 r σ hStruct hb hr h1 h2
    refine ⟨cartanForm_map_one, ?_⟩
    filter_upwards [h5, (continuousAt_fst.tendsto.mono_left nhdsWithin_le_nhds).eventually hPointRelation] with p' a1 a2
    rwa [a1] at a2
  have hRelatedPointsJoined : ∀ p ∈ S, ∀ cartanForm_map_one complement_mul_add, pointRelation p cartanForm_map_one → pointRelation p complement_mul_add → JoinedIn (valuation_condition_algebraic_iff S b o Set.univ) (0, cartanForm_map_one) (0, complement_mul_add) := by
    intro p hp cartanForm_map_one complement_mul_add a1 a2
    obtain ⟨r, hr, σ, -, -, -, h4, -⟩ := sec p hp
    obtain ⟨x, hx, hx'⟩ := mem_closure_iff_nhds.1 ((hUniformB d D b b 1 hD0).2 p.1) _ (h4.eventually (a1.and a2))
    exact hUniformA d _ h D S b cartanForm_map_one complement_mul_add hStruct hb hD _ _ hx' ho (hx.1.symm.trans hx.2)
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
  refine hS.induction₂ (fun p p' => ∀ cartanForm_map_one complement_mul_add, pointRelation p cartanForm_map_one → pointRelation p' complement_mul_add → JoinedIn (valuation_condition_algebraic_iff S b o Set.univ) (0, cartanForm_map_one) (0, complement_mul_add))
    (fun x hx => ?_) (fun x y z _ hy _ h1 h2 cartanForm_map_one complement_mul_add a1 a2 => ?_) (fun x y _ _ h1 cartanForm_map_one complement_mul_add a1 a2 => (h1 _ _ a2 a1).symm)
    hq hq' q q' (hRelatedAtBase q hq) (hRelatedAtBase q' hq')
  · obtain ⟨q0, h0⟩ := A1 x hx
    filter_upwards [eventually_eventually_nhdsWithin.2 h0, self_mem_nhdsWithin] with y a0 hy cartanForm_map_one complement_mul_add a1 a2
    exact (hRelatedPointsJoined x hx _ _ a1 h0).trans (hRelatedPointsJoined y hy _ _ a0 a2)
  · obtain ⟨q0, h0⟩ := A1 y hy
    exact (h1 _ _ a1 h0).trans (h2 _ _ h0 a2)

end Siegel2.uniformHeightOrSubspace
