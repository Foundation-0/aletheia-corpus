/- Reading edition
Establishes analyticity of polynomial constraints and fibre factors, cancellation of
inverse actions, and propagation of matching along balls, concluding that the matched
locus is a covering family.
-/

import P.PureShimura.A.AnalyticActionAlgebraicCoverFramework
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace PureShimura2.FunctionalTranscendence
open Siegel2.AnalyticUniformization MixedShimura2.AnalyticUniformization

section
variable {g : ActionDatum} {m d e : Type} [Fintype m] [Fintype d] [Fintype e]

private lemma analyticAt_evalConstraint {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : Polynomial (MvPolynomial d ℂ)) {f : E → d → ℂ} {k : E → ℂ} {z : E}
    (hf : AnalyticAt ℂ f z) (hk : AnalyticAt ℂ k z) :
    AnalyticAt ℂ (fun x => polyEvalAt P (f x) (k x)) z := by
  have hcoeff : ∀ a : MvPolynomial d ℂ, AnalyticAt ℂ (fun x => MvPolynomial.eval (f x) a) z := by
    intro a
    induction a using MvPolynomial.induction_on with
    | C c =>
      simp only [MvPolynomial.eval_C]
      exact analyticAt_const
    | add p q hp hq =>
      simp only [map_add]
      exact hp.add hq
    | mul_X p i hp =>
      simp only [map_mul, MvPolynomial.eval_X]
      exact hp.mul ((analyticAt_pi_iff.mp hf) i)
  have hsum : (fun x => polyEvalAt P (f x) (k x)) =
      fun x => ∑ n ∈ P.support, MvPolynomial.eval (f x) (P.coeff n) * k x ^ n := by
    funext x
    simp [polyEvalAt, Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  rw [hsum]
  have := Finset.analyticAt_sum (𝕜 := ℂ) (c := z) P.support
    (f := fun n x => MvPolynomial.eval (f x) (P.coeff n) * k x ^ n)
    (fun n _ => (hcoeff _).mul (hk.pow n))
  rwa [Finset.sum_fn] at this

private lemma analyticAt_fullBoxFactor (hIndexJ : ActionCocycleIdentities) {γ : SubFamily g} {q : StepFiber g e}
    (hd : InDomain γ q.1) : AnalyticAt ℂ (actFiber (e := e) γ) q :=
  (((hIndexJ g q.1).2 γ hd).1.comp analyticAt_fst).prod analyticAt_snd

omit [Fintype e] in
private lemma fullBoxFactor_inv_cancel (hIndexJ : ActionCocycleIdentities) {γ : SubFamily g} {q : StepFiber g e}
    (hd : InDomain γ q.1) : actFiber γ⁻¹ (actFiber γ q) = q := by
  have h := (((hIndexJ g q.1).2 γ hd).2.2.2 γ⁻¹).2
  rw [inv_mul_cancel, (hIndexJ g q.1).1] at h
  exact Prod.ext h.symm rfl

private lemma matched_of_mem_locus {U : Uniform2 g m} {Q : DefiningMatrices d (m ⊕ e)} {p : ParameterFiberPair g d e}
    (hp : p ∈ exists_two_coordinate_family U Q) : MatchedBasic U Q p.1 p.2 := by
  obtain ⟨σ, -, hσ, hEventually28⟩ := hp
  simpa [hσ] using hEventually28.self_of_nhds

omit [Fintype d] [Fintype e] in
private lemma matched_smul {U : Uniform2 g m} {Q : DefiningMatrices d (m ⊕ e)} {w : d → ℂ} {q : StepFiber g e} {γ : SubFamily g}
    (hγ : γ ∈ U.Γ) (hs : MatchedBasic U Q w q) : MatchedBasic U Q w (actFiber γ q) := by
  obtain ⟨hh, hMapsTo8, hP⟩ := hs
  obtain ⟨hActionMem, hx⟩ := U.exists_stabilize_of_monotone γ hγ q.1 hMapsTo8
  exact ⟨hh, hActionMem, fun j => by simpa [actFiber, hx] using hP j⟩

private lemma matched_propagates_on_ball {U : Uniform2 g m} {Q : DefiningMatrices d (m ⊕ e)} {w0 hWidthBound : d → ℂ} {r : ℝ}
    {σ : (d → ℂ) → StepFiber g e} (hσ : AnalyticOnNhd ℂ σ (ball w0 r))
    (hMapsTo8 : ∀ w ∈ ball w0 r, (σ w).1 ∈ U.Ω) (hh : ∀ w ∈ ball w0 r, MvPolynomial.eval w Q.h ≠ 0)
    (hw1 : hWidthBound ∈ ball w0 r) (hEventually28 : ∀ᶠ w in 𝓝 hWidthBound, MatchedBasic U Q w (σ w)) :
    ∀ w ∈ ball w0 r, MatchedBasic U Q w (σ w) := by
  intro w hw
  refine ⟨hh w hw, hMapsTo8 w hw, fun j => ?_⟩
  have han : AnalyticOnNhd ℂ (fun w => polyEvalAt (Q.P j) w (Sum.elim (U.x (σ w).1) (σ w).2 j))
      (ball w0 r) := by
    intro w' hw'
    have hfst : AnalyticAt ℂ (fun w => (σ w).1) w' :=
      (analyticAt_fst (𝕜 := ℂ) (p := σ w')).comp (hσ w' hw')
    have hx : AnalyticAt ℂ (fun w => U.x (σ w).1) w' :=
      (U.hAnalytic2 _ (hMapsTo8 w' hw')).comp (f := fun w => (σ w).1) hfst
    have hsnd : AnalyticAt ℂ (fun w => (σ w).2) w' :=
      (analyticAt_snd (𝕜 := ℂ) (p := σ w')).comp (hσ w' hw')
    refine analyticAt_evalConstraint (Q.P j) analyticAt_id ?_
    cases j with
    | inl i => simpa using (analyticAt_pi_iff.mp hx) i
    | inr i => simpa using (analyticAt_pi_iff.mp hsnd) i
  have hEqOnZero := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball w0 r).isPreconnected
    hw1 (hEventually28.mono fun w hw => hw.2.2 j)
  simpa using hEqOnZero hw

end

theorem matched_locus_is_cover : SolutionCoverFromInputs := by
  intro hIndexJ _ hC g m d e _ _ _ U Q
  refine ⟨Q.ne, fun p hp => ?_, fun γ hγ p hp => ?_, fun w0 hw0 => ?_, fun p hp => ?_⟩
  · have hs := matched_of_mem_locus hp
    exact ⟨hs.1, fun γ hγ => U.boundary_condition_of_approx γ hγ _ hs.2.1⟩
  · have hs := matched_of_mem_locus hp
    obtain ⟨σ, hAnalytic, hσ, hEventually28⟩ := hp
    have hd : InDomain γ (σ p.1).1 := by
      rw [hσ]; exact U.boundary_condition_of_approx γ hγ _ hs.2.1
    exact ⟨fun w => actFiber γ (σ w), (analyticAt_fullBoxFactor hIndexJ hd).comp hAnalytic, by simp [hσ],
      hEventually28.mono fun w hw => matched_smul hγ hw⟩
  · obtain ⟨r, hr, 𝓑, hfin, hball, hb, hcov⟩ := hC g m d e U Q w0 hw0
    refine ⟨r, hr, (fun b => b.1) '' {b ∈ 𝓑 | ∀ w ∈ ball w0 r, MatchedBasic U Q w (b.1 w)},
      (hfin.subset (Set.sep_subset _ _)).image _, ?_, ?_⟩
    · rintro _ ⟨b, ⟨hBallMem4, hBallCondition⟩, rfl⟩
      refine ⟨(hb b hBallMem4).1, fun w hw => ⟨b.1, (hb b hBallMem4).1 w hw, rfl, ?_⟩⟩
      filter_upwards [isOpen_ball.mem_nhds hw] with w' hw' using hBallCondition w' hw'
    · intro p hp hp1
      have hs := matched_of_mem_locus hp
      obtain ⟨γ, hγ, b, hBallMem4, hmem⟩ := hcov p.1 hp1 p.2 hs
      have hBallSpec := (hb b hBallMem4).2.1
      have hLocalUniqueness := fun w hw => ((hb b hBallMem4).2.2 w hw).2
      obtain ⟨σ, hAnalytic, hσ, hEventually28⟩ := hp
      have hd : InDomain γ (σ p.1).1 := by
        rw [hσ]; exact U.boundary_condition_of_approx γ hγ _ hs.2.1
      have hcont : ContinuousAt (fun w => actFiber γ (σ w)) p.1 :=
        ((analyticAt_fullBoxFactor hIndexJ hd).comp hAnalytic).continuousAt
      have hEventuallyActionMem : ∀ᶠ w in 𝓝 p.1, actFiber γ (σ w) ∈ b.2 :=
        hcont.preimage_mem_nhds (hBallSpec.mem_nhds (by simpa [hσ] using hmem))
      have hEventuallyGraph : ∀ᶠ w in 𝓝 p.1, MatchedBasic U Q w (b.1 w) := by
        filter_upwards [hEventuallyActionMem, hEventually28, isOpen_ball.mem_nhds hp1] with w hwb hws hw
        have hsa := matched_smul hγ hws
        rwa [← hLocalUniqueness w hw _ hwb hsa]
      have hLocalAgreement := matched_propagates_on_ball (hb b hBallMem4).1 (fun w hw => ((hb b hBallMem4).2.2 w hw).1) hball hp1 hEventuallyGraph
      refine ⟨γ⁻¹, inv_mem hγ, b.1, ⟨b, ⟨hBallMem4, hLocalAgreement⟩, rfl⟩, ?_⟩
      rw [← hLocalUniqueness p.1 hp1 _ hmem (matched_smul hγ hs), fullBoxFactor_inv_cancel hIndexJ (U.boundary_condition_of_approx γ hγ _ hs.2.1)]
  · have hs := matched_of_mem_locus hp
    obtain ⟨r, hr, 𝓑, -, -, hb, hcov⟩ := hC g m d e U Q p.1 hs.1
    obtain ⟨γ, hγ, b, hBallMem4, hmem⟩ := hcov p.1 (mem_ball_self hr) p.2 hs
    have hcont : ContinuousAt (actFiber γ) p.2 :=
      (analyticAt_fullBoxFactor hIndexJ (U.boundary_condition_of_approx γ hγ _ hs.2.1)).continuousAt
    refine ⟨ball p.1 r ×ˢ (actFiber γ ⁻¹' b.2),
      prod_mem_nhds (ball_mem_nhds _ hr) (hcont.preimage_mem_nhds ((hb b hBallMem4).2.1.mem_nhds hmem)),
      ?_⟩
    rintro ⟨w, q⟩ ⟨hq, hw, hqb⟩ ⟨w', q'⟩ ⟨hq', -, hOtherQMem⟩ hww
    simp only at hww
    subst hww
    have hs1 := matched_of_mem_locus hq
    have hOtherQSpec := matched_of_mem_locus hq'
    have e1 := ((hb b hBallMem4).2.2 w hw).2 _ hqb (matched_smul hγ hs1)
    have e2 := ((hb b hBallMem4).2.2 w hw).2 _ hOtherQMem (matched_smul hγ hOtherQSpec)
    have hQEq : q = q' :=
      calc q = actFiber γ⁻¹ (actFiber γ q) := (fullBoxFactor_inv_cancel hIndexJ (U.boundary_condition_of_approx γ hγ _ hs1.2.1)).symm
        _ = actFiber γ⁻¹ (actFiber γ q') := by rw [e1, e2]
        _ = q' := fullBoxFactor_inv_cancel hIndexJ (U.boundary_condition_of_approx γ hγ _ hOtherQSpec.2.1)
    rw [hQEq]

end PureShimura2.FunctionalTranscendence
