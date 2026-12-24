/- Reading edition
Combines analytic, interpolation and model hypotheses over a polynomial zero locus to
obtain a fibre statement, and assembles many imported inputs into the final branch of the
argument.
-/

import Mathlib
import P.Siegel.F.FrameChartAndUniformizationAssembly
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace Siegel2.AnalyticUniformization
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem zero_locus_fibre_assembly : UniformizationReduction2 := by
  intro hUniformization hAnalyticInput c1 hc1 hModelInput f1 hScaleBound hConstraint g m _ U P hP hDataZ
  set Z := MvPolynomial.zeroLocus ℂ P with hZDef
  have hVanishingIdealEq : MvPolynomial.vanishingIdeal ℂ Z = P := MvPolynomial.IsPrime.vanishingIdeal_zeroLocus P
  have hZNonempty : Z.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro h
    rw [h, MvPolynomial.vanishingIdeal_empty] at hVanishingIdealEq
    exact hP.ne_top hVanishingIdealEq.symm
  obtain ⟨s, hind, halg⟩ := (hUniformization _ m Z id).1 hZNonempty
  let e := s.equivFin.symm
  let i : Fin s.card → m := fun k => (e k).1
  have hProjectionIndependent : isZariskiDenseOn Z fun z => z ∘ i := hind.comp_injective3 e.injective
  have hCoordAlgebraic : ∀ j, isAlgebraicOver Z (fun z => z ∘ i) fun z => z j := fun j =>
    isAlgebraicOver.of_comp_injective2 e.symm.injective (by simpa [i] using halg j)
  choose R hR hRoots13 using hCoordAlgebraic
  obtain ⟨Q, hQ⟩ := hAnalyticInput (Fin s.card) (m ⊕ Empty) (Sum.elim R Empty.elim) (by
    rintro (j | j)
    exacts [hR j, j.elim])
  have heq : ∀ z ∈ Z, ∀ j, polyEvalAt (Q.P (.inl j)) (z ∘ i) (z j) = 0 := fun z hz j => by
    obtain ⟨n, hn, c, hc⟩ := hQ (.inl j)
    have h1 := congrArg (fun A => polyEvalAt A (z ∘ i) (z j)) hc
    have h2 := hRoots13 j z hz
    simp only [polyEvalAt, Polynomial.map_pow, Polynomial.map_mul, Polynomial.eval_pow, Polynomial.eval_mul,
      Sum.elim_inl] at h1 h2 ⊢
    rw [h2, zero_mul] at h1
    exact pow_eq_zero_iff hn.ne' |>.1 h1
  have hdom := f1 m _ Z i ⟨fun j => Q.P (.inl j), Q.h, Q.ne, fun j => Q.lc _, fun j => Q.sep _⟩ hProjectionIndependent heq
  rw [hVanishingIdealEq] at hdom
  have hZClosed : IsClosed Z := by
    have : Z = ⋂ p ∈ P, {x | MvPolynomial.eval x p = 0} := by
      ext x
      simp [hZDef, MvPolynomial.mem_zeroLocus_iff, MvPolynomial.aeval_eq_eval]
    rw [this]
    exact isClosed_biInter fun p _ => isClosed_eq (MvPolynomial.continuous_eval p) continuous_const
  obtain ⟨basePoint, σ, hσ, hEval⟩ := hScaleBound g m _ U Q Z i hZClosed hDataZ heq hdom
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hσ.eventually_analyticAt.and hEval.eventually_nhds)
  have hGraphMem : ∀ w ∈ ball basePoint r, (w, σ w) ∈ exists_two_coordinate_family U Q := fun w hw =>
    ⟨σ, (hball w hw).1, rfl, (hball w hw).2.mono fun _ h => h.1⟩
  have h0 := mem_ball_self (x := basePoint) hr
  obtain ⟨Γ, hΓ, hcov⟩ := hc1 g _ _ Q.h _ U.Γ (c1 g m _ _ U Q) (basePoint, σ basePoint) (hGraphMem _ h0)
  have hgr : ∀ᶠ w in 𝓝 basePoint, (w, σ w) ∈ connectedComponentIn (exists_two_coordinate_family U Q) (basePoint, σ basePoint) := by
    have hc : IsPreconnected ((fun w => (w, σ w)) '' ball basePoint r) := (convex_ball basePoint r).isPreconnected.image _
      (fun w hw => (continuousAt_id.prodMk (hball w hw).1.continuousAt).continuousWithinAt)
    have := hc.subset_connectedComponentIn (x := (basePoint, σ basePoint)) ⟨_, h0, rfl⟩
      (by rintro _ ⟨w, hw, rfl⟩; exact hGraphMem w hw)
    exact Filter.mem_of_superset (ball_mem_nhds _ hr) fun w hw => this ⟨w, hw, rfl⟩
  have hPos22 : ∀ p ∈ connectedComponentIn (exists_two_coordinate_family U Q) (basePoint, σ basePoint), p.2.1 ∈ U.Ω := fun p hp => by
    obtain ⟨s, -, h2, h3⟩ := connectedComponentIn_subset _ _ hp
    have := h3.self_of_nhds.2.1
    rwa [h2] at this
  have hconn := isConnected_connectedComponentIn_iff.2 (hGraphMem _ h0)
  have hx : ∀ p ∈ connectedComponentIn (exists_two_coordinate_family U Q) (basePoint, σ basePoint), ∀ j,
      AnalyticAt ℂ (fun q : ParameterFiberPair g (Fin s.card) Empty => U.x q.2.1 j) p := fun p hp =>
    analyticAt_pi_iff.1 (AnalyticAt.comp (f := fun q : ParameterFiberPair g (Fin s.card) Empty => q.2.1) (U.hAnalytic2 _ (hPos22 p hp))
      (analyticAt_fst.comp analyticAt_snd))
  have hS : ∀ p ∈ connectedComponentIn (exists_two_coordinate_family U Q) (basePoint, σ basePoint),
      p.2.1 ∈ U.Ω ∧ U.x p.2.1 ∈ Z ∧ U.x p.2.1 ∘ i = p.1 := fun p hp => by
    refine ⟨hPos22 p hp, fun f hf => ?_, funext fun k => sub_eq_zero.1 ?_⟩
    · exact hModelInput g _ _ _ _ Γ hcov hconn.isPreconnected (fun q => MvPolynomial.aeval (U.x q.2.1) f)
        (fun q hq => (AnalyticAt.aeval_mvPolynomial (hx q hq) f).restrictScalars)
        ⟨basePoint, σ, hσ.continuousAt, (hgr.and hEval).mono fun w hw => ⟨hw.1, hw.2.2.1 f hf⟩⟩ p hp
    · exact hModelInput g _ _ _ _ Γ hcov hconn.isPreconnected (fun q => U.x q.2.1 (i k) - q.1 k)
        (fun q hq => ((hx q hq _).sub (analyticAt_pi_iff.1 analyticAt_fst k)).restrictScalars)
        ⟨basePoint, σ, hσ.continuousAt, (hgr.and hEval).mono fun w hw =>
          ⟨hw.1, sub_eq_zero.2 (congrFun hw.2.2.2 k)⟩⟩ p hp
  exact ⟨_, i, Q.h, _, Γ, hΓ, hcov, hconn, hS,
    hConstraint g m U _ P i Q.h _ Γ hP hProjectionIndependent (fun j => ⟨R j, hR j, hRoots13 j⟩) hΓ hcov hconn.nonempty hS⟩

theorem final_branch_from_inputs2 : FinalBranchFromInputs := by
  intro gradingRep hSum hStep hCommonInput hRhoInvMul hSpec hWeight hConnectedCover hModelAux mon hConv g
  obtain ⟨M₀, hM0Spec, hM0Bound⟩ := gradingRep g
  refine ⟨M₀, hM0Spec, fun M hM hd W hW => ?_⟩
  obtain ⟨𝒯, hL⟩ := hM0Bound M hM hd
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := id hL
  have hWs : ∀ τ ∈ W, τ ∈ siegelProof g := fun τ h => by
    obtain ⟨T, -, rfl⟩ := hW.1
    exact h.1
  have hLiftSym : ∀ τ ∈ W, sym (upperTriangularCoords τ) = τ ∧ upperTriangularCoords τ ∈ heightSubmodule g := fun τ h => by
    have := (hSum g).1 τ (hWs τ h)
    exact ⟨this, by show sym _ ∈ siegelProof g; rw [this]; exact hWs τ h⟩
  obtain ⟨tauWitness, hτ1⟩ := hW.2.1
  obtain ⟨T, hT, hχ⟩ := hB.ratIndicator tauWitness (hWs _ hτ1)
  obtain ⟨c₀, hc₀⟩ : T.Nonempty := Finset.card_pos.1 (by rw [hB.card T hT]; positivity)
  obtain ⟨U, hΓ, hPos22, hx⟩ := hRhoInvMul g M 𝒯 hL c₀ T hT
  obtain ⟨P, hP, hDataZ, hiff⟩ := hWeight g M 𝒯 hL c₀ T hT W hW ⟨upperTriangularCoords tauWitness, ⟨(hLiftSym _ hτ1).2, by
    rw [(hLiftSym _ hτ1).1]
    exact ⟨Finset.prod_ne_zero_iff.1 hχ c₀ hc₀, hχ⟩⟩, by rw [(hLiftSym _ hτ1).1]; exact hτ1⟩
  obtain ⟨n, i, h, S, Γ, hle, hcov, hconn, hS, hSProp⟩ := hConnectedCover g _ U P hP (by rw [hPos22, hx]; exact hDataZ)
  rw [hPos22, hx] at hS
  rw [hx] at hSProp
  rw [hΓ] at hle
  have hH : ∀ p ∈ S, p.2.1 ∈ heightSubmodule g := fun p hp => (hS p hp).1.1
  obtain ⟨𝔫, hn⟩ := mon g _ _ h S Γ hcov hconn g (PeriodicAnalyticData.identityProjection S Γ hH)
  obtain ⟨F, hF, hF0⟩ := (hSpec g M c₀ T (hB.card T hT)).1 (MvPolynomial.rename i h)
  simp only [MvPolynomial.eval_rename] at hF0
  have hSymMemW : ∀ p ∈ S, sym p.2.1 ∈ W := fun p hp => (hiff _ (hS p hp).1).1 (hS p hp).2.1
  refine ⟨(fun p => sym p.2.1) '' S, F, 𝔫, ?_, hF, ?_, fun τ hτ h0 => ?_, ?_, ?_, fun A hA => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact hSymMemW p hp
  · obtain ⟨p, hp⟩ := hconn.nonempty
    exact ⟨_, hSymMemW p hp, (hF0 _ (hH p hp)).2 ⟨(hS p hp).1, by rw [(hS p hp).2.2]; exact (hcov.mem p hp).1⟩⟩
  · obtain ⟨h1, h2⟩ := hLiftSym τ hτ
    obtain ⟨h3, h4⟩ := (hF0 _ h2).1 (by rwa [h1])
    obtain ⟨p, hp, hpx⟩ := hSProp _ ((hiff _ h3).2 (by rwa [h1])) h4
    have h5 := (hS p hp).1.2.1
    have hSpecRw := h3.2.1
    rw [h1] at hSpecRw
    obtain ⟨γ, hγ, hh⟩ := hB.sep _ (hH p hp) τ (hWs τ hτ)
      ⟨thetaConstantAtLevel M τ c₀ / thetaConstantAtLevel M (sym p.2.1) c₀, div_ne_zero hSpecRw h5, funext fun k => by
        have := congrFun hpx (some k)
        simp only [thetaCoordinates3, Option.elim, valueRatio, h1] at this
        rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, this, div_mul_cancel₀ _ hSpecRw]⟩
    exact ⟨γ, hγ, _, ⟨p, hp, rfl⟩, hh⟩
  · rintro M' _ ⟨k, R, -, -, rfl⟩ _ ⟨k', R', -, -, rfl⟩ h0
    have han : ∀ R : MvPolynomial (LayeredIndex g M') ℂ, ∀ p ∈ S,
        AnalyticAt ℂ (fun q : ParameterFiberPair g (Fin n) Empty => MvPolynomial.eval (thetaConstantAtLevel M' (sym q.2.1)) R) p := fun R p hp =>
      AnalyticAt.aeval_mvPolynomial (fun c => AnalyticAt.comp (f := fun q : ParameterFiberPair g (Fin n) Empty => q.2.1)
        ((hCommonInput g _).1.1 _ (hH p hp)) (analyticAt_fst.comp analyticAt_snd)) R
    refine (hModelAux g _ _ h S Γ hcov hconn.isPreconnected _ _
      fun p hp => ⟨han R p hp, han R' p hp, h0 _ ⟨p, hp, rfl⟩⟩).imp ?_ ?_ <;>
    · rintro hh _ ⟨p, hp, rfl⟩
      exact hh p hp
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨⟨⟨hH p hp, hn.sp, fun A hA => hn.normal _ ⟨p, hp, rfl⟩ _ (Submodule.subset_span ⟨A, hA, rfl⟩)⟩,
      fun 𝔪 hm => hConv g _ _ h S Γ hcov hconn g _ 𝔫 hn p hp 𝔪 (by rw [lower_left_trace_eq_pp] at hm; exact hm)⟩, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨hH q hq, hn.diff _ ⟨q, hq, rfl⟩ _ ⟨p, hp, rfl⟩⟩
  · obtain ⟨s, k, hs, hk⟩ := hn.span A hA
    refine ⟨s.card, fun j => k (s.equivFin.symm j), fun j => s.equivFin.symm j, fun j => ?_, fun Y _ => ?_⟩
    · obtain ⟨δ, hδ⟩ := hs _ (s.equivFin.symm j).2
      have hγ : (s.equivFin.symm j).1 ∈ Γ := hδ ▸ δ.2
      refine ⟨hle hγ, ?_⟩
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨_, hcov.exists_stabilize_of_monotone _ hγ p hp, ((hStep g _).2 _ ((hcov.mem p hp).2 _ hγ)).2.1⟩
    · have := hk Y
      rw [show A.map (Rat.cast : ℚ → ℚ) = A from by ext; simp] at this
      rw [this, ← Finset.sum_coe_sort, ← s.equivFin.symm.sum_comp]
      rfl

end Siegel2.AnalyticUniformization
