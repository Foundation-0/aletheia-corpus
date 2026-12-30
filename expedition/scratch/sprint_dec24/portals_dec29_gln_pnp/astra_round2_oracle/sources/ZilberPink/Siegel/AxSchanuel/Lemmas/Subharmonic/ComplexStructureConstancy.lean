import Mathlib
import ZilberPink.Siegel.AxSchanuel.Statements.Part02

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace SiegelZilberPink.AxSchanuelOnArc

private lemma dual_eq_sum_entries {n : Type} [Fintype n] [DecidableEq n]
    (f : Matrix n n ℝ →ₗ[ℝ] ℝ) (M : Matrix n n ℝ) :
    f M = ∑ i, ∑ j, f (Matrix.single i j 1) * M i j := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single M]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show Matrix.single i j (M i j) = M i j • Matrix.single i j (1 : ℝ) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]

private lemma entry_analyticAt_comp (j3 : J3) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g' : ℕ} (u : E → SymmetricCoordinateSpace g') {v : E} (hu : AnalyticAt ℂ u v) (hv : u v ∈ HS g')
    (i j : NN g') : AnalyticAt ℝ (fun y => SiegelComplexStructureOfCoords (u y) i j) v :=
  ((j3 g').2.1 i j (u v) hv).comp hu.restrictScalars

theorem complexStructureConstancyImplication_holds : ComplexStructureConstancyImplication := by
  intro j3 c2c g d e _ _ h S Γ hcov hpc g' X L ⟨w0, σ, hσ, hev⟩ p hp p' hp'
  by_contra hnot
  obtain ⟨f, hfx, hfL⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
  have hfL' : ∀ a ∈ L, f a = 0 := fun a ha => by
    have hmem : f a ∈ L.map f := Submodule.mem_map_of_mem ha
    rwa [hfL, Submodule.mem_bot] at hmem
  obtain ⟨G, hG⟩ : ∃ G : SymmetricCoordinateSpace g' → ℝ, G = fun v => f (SiegelComplexStructureOfCoords v) := ⟨_, rfl⟩
  have hGe : ∀ v, G v = ∑ i, ∑ j, f (Matrix.single i j 1) * SiegelComplexStructureOfCoords v i j := fun v => by
    rw [hG]; exact dual_eq_sum_entries f _
  have hloc : ∀ᶠ w in 𝓝 w0, (w, σ w) ∈ S ∧ G (X.pr (σ w).1) = G (X.pr (σ w0).1) := by
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hev.and hσ.eventually_analyticAt)
    have hdiff : ∀ w ∈ ball w0 r,
        HasFDerivAt (fun y => G (X.pr (σ y).1)) (0 : (d → ℂ) →L[ℝ] ℝ) w := by
      intro w hw
      obtain ⟨⟨hS, hL⟩, hσw⟩ := hball w hw
      have hτ : AnalyticAt ℂ (fun y => (σ y).1) w :=
        AnalyticAt.comp (f := σ) (g := Prod.fst) analyticAt_fst hσw
      have hpw : AnalyticAt ℂ (fun y => X.pr (σ y).1) w :=
        AnalyticAt.comp (f := fun y => (σ y).1) (g := X.pr) (X.an _ hS).1 hτ
      have hs := HasFDerivAt.sum (u := Finset.univ) fun i _ =>
        HasFDerivAt.sum (u := Finset.univ) fun j _ =>
          ((entry_analyticAt_comp j3 _ hpw (X.an _ hS).2 i j).differentiableAt.hasFDerivAt).const_mul
            (f (Matrix.single i j 1))
      have h0 : (∑ i ∈ Finset.univ, ∑ j ∈ Finset.univ, f (Matrix.single i j 1) •
          fderiv ℝ (fun y => SiegelComplexStructureOfCoords (X.pr (σ y).1) i j) w) = 0 := by
        refine ContinuousLinearMap.ext fun z => ?_
        have hz := hfL' _ (hL z)
        rw [dual_eq_sum_entries] at hz
        simpa [entrywiseDirectionalDeriv] using hz
      rw [h0] at hs
      have hfun : (fun y => G (X.pr (σ y).1)) =
          fun y => ∑ i ∈ Finset.univ, ∑ j ∈ Finset.univ,
            f (Matrix.single i j 1) * SiegelComplexStructureOfCoords (X.pr (σ y).1) i j := funext fun y => hGe _
      rw [hfun]
      convert hs using 1
      ext y
      simp [Finset.sum_apply]
    have hconst : ∀ w ∈ ball w0 r, G (X.pr (σ w).1) = G (X.pr (σ w0).1) := fun w hw =>
      isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball w0 r).isPreconnected
        (fun y hy => (hdiff y hy).differentiableAt.differentiableWithinAt)
        (fun y hy => (hdiff y hy).fderiv) hw (mem_ball_self hr)
    filter_upwards [ball_mem_nhds w0 hr] with w hw
    exact ⟨((hball w hw).1).1, hconst w hw⟩
  have hGan : ∀ q ∈ S, AnalyticAt ℝ (fun q : Tot g d e => G (X.pr q.2.1)) q := by
    intro q hq
    have hfun : (fun q : Tot g d e => G (X.pr q.2.1)) =
        fun q => ∑ i ∈ Finset.univ, ∑ j ∈ Finset.univ,
          f (Matrix.single i j 1) * SiegelComplexStructureOfCoords (X.pr q.2.1) i j := funext fun q => hGe _
    have hpq : AnalyticAt ℂ (fun q : Tot g d e => X.pr q.2.1) q :=
      AnalyticAt.comp (f := fun q : Tot g d e => q.2.1) (g := X.pr) (X.an q hq).1
        (AnalyticAt.comp (f := Prod.snd) (g := Prod.fst) analyticAt_fst analyticAt_snd)
    rw [hfun]
    convert Finset.analyticAt_sum Finset.univ fun i _ => Finset.analyticAt_sum Finset.univ fun j _ =>
      (analyticAt_const (v := f (Matrix.single i j 1))).mul (entry_analyticAt_comp j3 _ hpq (X.an q hq).2 i j) using 1
    ext y
    simp [Finset.sum_apply]
  have key : ∀ q ∈ S, G (X.pr q.2.1) = G (X.pr (σ w0).1) := by
    intro q hq
    have hF := c2c g d e h S Γ hcov hpc
      (fun q => ((G (X.pr q.2.1) - G (X.pr (σ w0).1) : ℝ) : ℂ))
      (fun q hq => (Complex.ofRealCLM.analyticAt _).comp ((hGan q hq).sub analyticAt_const))
      ⟨w0, σ, hσ.continuousAt, hloc.mono fun w hw => ⟨hw.1, by simp [hw.2]⟩⟩ q hq
    exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hF)
  apply hfx
  have hp1 := key p hp
  have hp2 := key p' hp'
  rw [hG] at hp1 hp2
  rw [map_sub]
  simp only at hp1 hp2
  rw [hp1, hp2, sub_self]

end SiegelZilberPink.AxSchanuelOnArc
