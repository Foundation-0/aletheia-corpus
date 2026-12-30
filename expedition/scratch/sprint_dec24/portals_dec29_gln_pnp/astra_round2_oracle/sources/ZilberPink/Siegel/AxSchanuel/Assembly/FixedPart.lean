import Mathlib
import ZilberPink.Siegel.AxSchanuel.Assembly.Theta
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace SiegelZilberPink.AxSchanuelOnArc
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem fixedPartUniformisationOfParts_holds : FixedPartUniformisationOfParts := by
  intro n3a n3b c1 c2a c2c f1 f3 f4 g m _ U P hP hZ
  set Z := MvPolynomial.zeroLocus ℂ P with hZdef
  have hvan : MvPolynomial.vanishingIdeal ℂ Z = P := MvPolynomial.IsPrime.vanishingIdeal_zeroLocus P
  have hne : Z.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro h
    rw [h, MvPolynomial.vanishingIdeal_empty] at hvan
    exact hP.ne_top hvan.symm
  obtain ⟨s, hind, halg⟩ := (n3a _ m Z id).1 hne
  let e := s.equivFin.symm
  let i : Fin s.card → m := fun k => (e k).1
  have hind' : IndOn Z fun z => z ∘ i := hind.comp_inj e.injective
  have halg' : ∀ j, AlgOn Z (fun z => z ∘ i) fun z => z j := fun j =>
    AlgOn.of_comp_inj e.symm.injective (by simpa [i] using halg j)
  choose R hR hR0 using halg'
  obtain ⟨Q, hQ⟩ := n3b (Fin s.card) (m ⊕ Empty) (Sum.elim R Empty.elim) (by
    rintro (j | j)
    exacts [hR j, j.elim])
  have heq : ∀ z ∈ Z, ∀ j, evP (Q.P (.inl j)) (z ∘ i) (z j) = 0 := fun z hz j => by
    obtain ⟨n, hn, c, hc⟩ := hQ (.inl j)
    have h1 := congrArg (fun A => evP A (z ∘ i) (z j)) hc
    have h2 := hR0 j z hz
    simp only [evP, Polynomial.map_pow, Polynomial.map_mul, Polynomial.eval_pow, Polynomial.eval_mul,
      Sum.elim_inl] at h1 h2 ⊢
    rw [h2, zero_mul] at h1
    exact pow_eq_zero_iff hn.ne' |>.1 h1
  have hdom := f1 m _ Z i ⟨fun j => Q.P (.inl j), Q.h, Q.ne, fun j => Q.lc _, fun j => Q.sep _⟩ hind' heq
  rw [hvan] at hdom
  have hcl : IsClosed Z := by
    have : Z = ⋂ p ∈ P, {x | MvPolynomial.eval x p = 0} := by
      ext x
      simp [hZdef, MvPolynomial.mem_zeroLocus_iff, MvPolynomial.aeval_eq_eval]
    rw [this]
    exact isClosed_biInter fun p _ => isClosed_eq (MvPolynomial.continuous_eval p) continuous_const
  obtain ⟨w0, σ, hσ, hev⟩ := f3 g m _ U Q Z i hcl hZ heq hdom
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hσ.eventually_analyticAt.and hev.eventually_nhds)
  have hsh : ∀ w ∈ ball w0 r, (w, σ w) ∈ sheets U Q := fun w hw =>
    ⟨σ, (hball w hw).1, rfl, (hball w hw).2.mono fun _ h => h.1⟩
  have h0 := mem_ball_self (x := w0) hr
  obtain ⟨Γ, hΓ, hcov⟩ := c2a g _ _ Q.h _ U.Γ (c1 g m _ _ U Q) (w0, σ w0) (hsh _ h0)
  have hgr : ∀ᶠ w in 𝓝 w0, (w, σ w) ∈ connectedComponentIn (sheets U Q) (w0, σ w0) := by
    have hc : IsPreconnected ((fun w => (w, σ w)) '' ball w0 r) := (convex_ball w0 r).isPreconnected.image _
      (fun w hw => (continuousAt_id.prodMk (hball w hw).1.continuousAt).continuousWithinAt)
    have := hc.subset_connectedComponentIn (x := (w0, σ w0)) ⟨_, h0, rfl⟩
      (by rintro _ ⟨w, hw, rfl⟩; exact hsh w hw)
    exact Filter.mem_of_superset (ball_mem_nhds _ hr) fun w hw => this ⟨w, hw, rfl⟩
  have hΩ : ∀ p ∈ connectedComponentIn (sheets U Q) (w0, σ w0), p.2.1 ∈ U.Ω := fun p hp => by
    obtain ⟨s, -, h2, h3⟩ := connectedComponentIn_subset _ _ hp
    have := h3.self_of_nhds.2.1
    rwa [h2] at this
  have hconn := isConnected_connectedComponentIn_iff.2 (hsh _ h0)
  have hx : ∀ p ∈ connectedComponentIn (sheets U Q) (w0, σ w0), ∀ j,
      AnalyticAt ℂ (fun q : Tot g (Fin s.card) Empty => U.x q.2.1 j) p := fun p hp =>
    analyticAt_pi_iff.1 (AnalyticAt.comp (f := fun q : Tot g (Fin s.card) Empty => q.2.1) (U.an _ (hΩ p hp))
      (analyticAt_fst.comp analyticAt_snd))
  have hS : ∀ p ∈ connectedComponentIn (sheets U Q) (w0, σ w0),
      p.2.1 ∈ U.Ω ∧ U.x p.2.1 ∈ Z ∧ U.x p.2.1 ∘ i = p.1 := fun p hp => by
    refine ⟨hΩ p hp, fun f hf => ?_, funext fun k => sub_eq_zero.1 ?_⟩
    · exact c2c g _ _ _ _ Γ hcov hconn.isPreconnected (fun q => MvPolynomial.aeval (U.x q.2.1) f)
        (fun q hq => (AnalyticAt.aeval_mvPolynomial (hx q hq) f).restrictScalars)
        ⟨w0, σ, hσ.continuousAt, (hgr.and hev).mono fun w hw => ⟨hw.1, hw.2.2.1 f hf⟩⟩ p hp
    · exact c2c g _ _ _ _ Γ hcov hconn.isPreconnected (fun q => U.x q.2.1 (i k) - q.1 k)
        (fun q hq => ((hx q hq _).sub (analyticAt_pi_iff.1 analyticAt_fst k)).restrictScalars)
        ⟨w0, σ, hσ.continuousAt, (hgr.and hev).mono fun w hw =>
          ⟨hw.1, sub_eq_zero.2 (congrFun hw.2.2.2 k)⟩⟩ p hp
  exact ⟨_, i, Q.h, _, Γ, hΓ, hcov, hconn, hS,
    f4 g m U _ P i Q.h _ Γ hP hind' (fun j => ⟨R j, hR j, hR0 j⟩) hΓ hcov hconn.nonempty hS⟩

theorem FP_of_holds : FP_of := by
  intro lvl j2 j2g m0c m2 f5 f6 fpu c2f mon tight g
  obtain ⟨M₀, hM0, hlev⟩ := lvl g
  refine ⟨M₀, hM0, fun M hM hd W hW => ?_⟩
  obtain ⟨𝒯, hL⟩ := hlev M hM hd
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := id hL
  have hWs : ∀ τ ∈ W, τ ∈ siegel g := fun τ h => by
    obtain ⟨T, -, rfl⟩ := hW.1
    exact h.1
  have hcrd : ∀ τ ∈ W, sym (upperTriangleCoords τ) = τ ∧ upperTriangleCoords τ ∈ HS g := fun τ h => by
    have := (j2 g).1 τ (hWs τ h)
    exact ⟨this, by show sym _ ∈ siegel g; rw [this]; exact hWs τ h⟩
  obtain ⟨τ1, hτ1⟩ := hW.2.1
  obtain ⟨T, hT, hχ⟩ := hB.chi τ1 (hWs _ hτ1)
  obtain ⟨c₀, hc₀⟩ : T.Nonempty := Finset.card_pos.1 (by rw [hB.card T hT]; positivity)
  obtain ⟨U, hΓ, hΩ, hx⟩ := m2 g M 𝒯 hL c₀ T hT
  obtain ⟨P, hP, hZ, hiff⟩ := f6 g M 𝒯 hL c₀ T hT W hW ⟨upperTriangleCoords τ1, ⟨(hcrd _ hτ1).2, by
    rw [(hcrd _ hτ1).1]
    exact ⟨Finset.prod_ne_zero_iff.1 hχ c₀ hc₀, hχ⟩⟩, by rw [(hcrd _ hτ1).1]; exact hτ1⟩
  obtain ⟨n, i, h, S, Γ, hle, hcov, hconn, hS, hfill⟩ := fpu g _ U P hP (by rw [hΩ, hx]; exact hZ)
  rw [hΩ, hx] at hS
  rw [hx] at hfill
  rw [hΓ] at hle
  have hH : ∀ p ∈ S, p.2.1 ∈ HS g := fun p hp => (hS p hp).1.1
  obtain ⟨𝔫, hn⟩ := mon g _ _ h S Γ hcov hconn g (Per.taut S Γ hH)
  obtain ⟨F, hF, hF0⟩ := (f5 g M c₀ T (hB.card T hT)).1 (MvPolynomial.rename i h)
  simp only [MvPolynomial.eval_rename] at hF0
  have hBW : ∀ p ∈ S, sym p.2.1 ∈ W := fun p hp => (hiff _ (hS p hp).1).1 (hS p hp).2.1
  refine ⟨(fun p => sym p.2.1) '' S, F, 𝔫, ?_, hF, ?_, fun τ hτ h0 => ?_, ?_, ?_, fun A hA => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact hBW p hp
  · obtain ⟨p, hp⟩ := hconn.nonempty
    exact ⟨_, hBW p hp, (hF0 _ (hH p hp)).2 ⟨(hS p hp).1, by rw [(hS p hp).2.2]; exact (hcov.mem p hp).1⟩⟩
  · obtain ⟨h1, h2⟩ := hcrd τ hτ
    obtain ⟨h3, h4⟩ := (hF0 _ h2).1 (by rwa [h1])
    obtain ⟨p, hp, hpx⟩ := hfill _ ((hiff _ h3).2 (by rwa [h1])) h4
    have h5 := (hS p hp).1.2.1
    have h6 := h3.2.1
    rw [h1] at h6
    obtain ⟨γ, hγ, hh⟩ := hB.sep _ (hH p hp) τ (hWs τ hτ)
      ⟨thetaNull₂ M τ c₀ / thetaNull₂ M (sym p.2.1) c₀, div_ne_zero h6 h5, funext fun k => by
        have := congrFun hpx (some k)
        simp only [thetaAffineCoord, Option.elim, ratio, h1] at this
        rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, this, div_mul_cancel₀ _ h6]⟩
    exact ⟨γ, hγ, _, ⟨p, hp, rfl⟩, hh⟩
  · rintro M' _ ⟨k, R, -, -, rfl⟩ _ ⟨k', R', -, -, rfl⟩ h0
    have han : ∀ R : MvPolynomial (LevelCharacteristic g M') ℂ, ∀ p ∈ S,
        AnalyticAt ℂ (fun q : Tot g (Fin n) Empty => MvPolynomial.eval (thetaNull₂ M' (sym q.2.1)) R) p := fun R p hp =>
      AnalyticAt.aeval_mvPolynomial (fun c => AnalyticAt.comp (f := fun q : Tot g (Fin n) Empty => q.2.1)
        ((m0c g _).1.1 _ (hH p hp)) (analyticAt_fst.comp analyticAt_snd)) R
    refine (c2f g _ _ h S Γ hcov hconn.isPreconnected _ _
      fun p hp => ⟨han R p hp, han R' p hp, h0 _ ⟨p, hp, rfl⟩⟩).imp ?_ ?_ <;>
    · rintro hh _ ⟨p, hp, rfl⟩
      exact hh p hp
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨⟨⟨hH p hp, hn.sp, fun A hA => hn.normal _ ⟨p, hp, rfl⟩ _ (Submodule.subset_span ⟨A, hA, rfl⟩)⟩,
      fun 𝔪 hm => tight g _ _ h S Γ hcov hconn g _ 𝔫 hn p hp 𝔪 (by rw [anti_eq] at hm; exact hm)⟩, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨hH q hq, hn.diff _ ⟨q, hq, rfl⟩ _ ⟨p, hp, rfl⟩⟩
  · obtain ⟨s, k, hs, hk⟩ := hn.span A hA
    refine ⟨s.card, fun j => k (s.equivFin.symm j), fun j => s.equivFin.symm j, fun j => ?_, fun Y _ => ?_⟩
    · obtain ⟨δ, hδ⟩ := hs _ (s.equivFin.symm j).2
      have hγ : (s.equivFin.symm j).1 ∈ Γ := hδ ▸ δ.2
      refine ⟨hle hγ, ?_⟩
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨_, hcov.stable _ hγ p hp, ((j2g g _).2 _ ((hcov.mem p hp).2 _ hγ)).2.1⟩
    · have := hk Y
      rw [show A.map (Rat.cast : ℚ → ℚ) = A from by ext; simp] at this
      rw [this, ← Finset.sum_coe_sort, ← s.equivFin.symm.sum_comp]
      rfl

end SiegelZilberPink.AxSchanuelOnArc
