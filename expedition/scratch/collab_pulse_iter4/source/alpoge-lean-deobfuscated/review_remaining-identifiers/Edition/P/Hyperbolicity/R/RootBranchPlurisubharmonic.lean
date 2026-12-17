/- Reading edition
Shows a holomorphic root selection lying in a variety locally agrees with analytic
branches, and that composing a suitable weight with this root yields a plurisubharmonic
function, assuming the stated hypotheses.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace ArithmeticCore.Hyperbolic2.RootBranchPlurisubharmonic
open ArithmeticCore.Hyperbolic2
variable {n : ℕ} (Z : PeriodRepresentation n) {Ω : Set (ComplexVec (n + 1))} {root : ComplexVec (n + 1) → ℂ}

private theorem continuous_fin_tail : Continuous fun q : ComplexVec (n + 1) => Fin.tail q :=
  continuous_pi fun i => continuous_apply i.succ

theorem eventually_root_eq_branch (hS : RootMonodromy) (hOmegaOpen5 : IsOpen Ω) (hRootDiff : DifferentiableOn ℂ root Ω)
    (hRootMem12 : ∀ q ∈ Ω, (Fin.tail q, root q) ∈ Z.periodPoints2) {U : Set (ComplexVec n)} {t : ComplexVec n → ℂ} (ht : Z.IsLocalSection U t)
    {q : ComplexVec (n + 1)} (hq : q ∈ Ω) (hTailMem3 : Fin.tail q ∈ U) (hqt : root q = t (Fin.tail q)) :
    ∀ᶠ q' in 𝓝 q, root q' = t (Fin.tail q') := by
  have hp : (Fin.tail q, root q) ∈ Z.periodPoints2 := hRootMem12 q hq
  have h2 := (hS n 0 0 Z Fin.elim0).2.1 _ hp U t ht hTailMem3 hqt.symm
  have hcont : ContinuousAt (fun q' : ComplexVec (n + 1) => (Fin.tail q', root q')) q :=
    continuous_fin_tail.continuousAt.prodMk (hRootDiff.continuousOn.continuousAt (hOmegaOpen5.mem_nhds hq))
  have hT : Tendsto (fun q' : ComplexVec (n + 1) => (Fin.tail q', root q')) (𝓝 q) (𝓝[Z.periodPoints2] (Fin.tail q, root q)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hcont, Filter.eventually_of_mem (hOmegaOpen5.mem_nhds hq) fun q' hq' => hRootMem12 q' hq'⟩
  filter_upwards [hT.eventually h2] with q' h using h.symm

theorem exists_branch_through_point (hS : RootMonodromy) {p : ComplexVec n × ℂ} (hp : p ∈ Z.periodPoints2) :
    ∃ U t, Z.IsLocalSection U t ∧ p.1 ∈ U ∧ t p.1 = p.2 := by
  obtain ⟨a, ha⟩ := ((hS n 0 0 Z Fin.elim0).2.2).exists
  obtain ⟨-, -, t, ht, htp, -⟩ := ha p hp
  refine ⟨_, t, ht, mem_ball_self ?_, htp⟩
  have hd : 0 < ‖MvPolynomial.eval p.1 Z.additional_joint_input_proof‖ := norm_pos_iff.mpr hp.2
  have hn : 0 ≤ normSq2 p.1 := Finset.sum_nonneg fun i _ => by positivity
  unfold PeriodRepresentation.scaledEvalPower
  exact pow_pos (div_pos hd (pow_pos (by linarith) _)) _

private theorem exists_local_section_eventually_eq (hS : RootMonodromy) (hOmegaOpen5 : IsOpen Ω) (hRootDiff : DifferentiableOn ℂ root Ω)
    (hRootMem12 : ∀ q ∈ Ω, (Fin.tail q, root q) ∈ Z.periodPoints2) (w : ComplexVec n × ℂ → ℝ) {q : ComplexVec (n + 1)} (hq : q ∈ Ω) :
    ∃ U t, Z.IsLocalSection U t ∧ Fin.tail q ∈ U ∧
      ∀ᶠ q' in 𝓝 q, w (Fin.tail q', root q') = w (Fin.tail q', t (Fin.tail q')) := by
  obtain ⟨U, t, ht, hU, hUSub⟩ := exists_branch_through_point Z hS (hRootMem12 q hq)
  refine ⟨U, t, ht, hU, ?_⟩
  filter_upwards [eventually_root_eq_branch Z hS hOmegaOpen5 hRootDiff hRootMem12 ht hq hU hUSub.symm] with q' h
  rw [h]

private def affineLine2 (q v : ComplexVec (n + 1)) : ComplexVec 1 → ComplexVec (n + 1) :=
  fun s => q + (ContinuousLinearMap.smulRight (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0) v) s

private theorem joinedRays_apply (q v : ComplexVec (n + 1)) (s : ComplexVec 1) : affineLine2 q v s = q + s 0 • v := rfl

theorem psh_comp_root (hS : RootMonodromy) (hL : leviFormCalculus) (hP : viscosityPshEquivalence) (hOmegaOpen5 : IsOpen Ω)
    (hRootDiff : DifferentiableOn ℂ root Ω) (hRootMem12 : ∀ q ∈ Ω, (Fin.tail q, root q) ∈ Z.periodPoints2) {w : ComplexVec n × ℂ → ℝ}
    (hw : Z.isViscosityPshOnBranches w) : isPlurisubharmonic Ω fun q => w (Fin.tail q, root q) := by
  set W : ComplexVec (n + 1) → ℝ := fun q => w (Fin.tail q, root q) with hCast2
  have hW : IsExpBounded2 Ω W := by
    refine ⟨fun q hq => ?_, fun q hq => ?_⟩
    · obtain ⟨U, t, ht, hU, heq⟩ := exists_local_section_eventually_eq Z hS hOmegaOpen5 hRootDiff hRootMem12 w hq
      have hf : UpperSemicontinuousAt (fun ξ => w (ξ, t ξ)) (Fin.tail q) :=
        fun y hy => by
          have h0 := (hw U t ht).1.1 _ hU y hy
          rwa [nhdsWithin_eq_nhds.mpr (ht.1.mem_nhds hU)] at h0
      have hc : UpperSemicontinuousAt ((fun ξ => w (ξ, t ξ)) ∘ fun q : ComplexVec (n + 1) => Fin.tail q) q :=
        hf.comp continuous_fin_tail.continuousAt
      refine UpperSemicontinuousAt.upperSemicontinuousWithinAt _ ?_
      intro y hy
      have hy' : (fun ξ => w (ξ, t ξ)) (Fin.tail q) < y := by
        have h0 := heq.self_of_nhds
        change w (Fin.tail q, root q) < y at hy
        rw [h0] at hy; exact hy
      filter_upwards [hc y hy', heq] with q' h1 h2
      simp only [Function.comp_apply] at h1
      change w (Fin.tail q', root q') < y
      rw [h2]; exact h1
    · obtain ⟨U, t, ht, hU, heq⟩ := exists_local_section_eventually_eq Z hS hOmegaOpen5 hRootDiff hRootMem12 w hq
      obtain ⟨b, hb⟩ := (hw U t ht).1.2 _ hU
      refine ⟨b, ?_⟩
      filter_upwards [continuous_fin_tail.continuousAt.eventually hb, heq] with q' h1 h2
      rw [hCast2]; dsimp only; rw [h2]; exact h1
  refine (hP (n + 1) Ω W hOmegaOpen5 hW).mp ?_
  intro q hq ψ hψ hmax v
  obtain ⟨U, t, ht, hU, heq⟩ := exists_local_section_eventually_eq Z hS hOmegaOpen5 hRootDiff hRootMem12 w hq
  set f : ComplexVec n → ℝ := fun ξ => w (ξ, t ξ) with hF4
  have hDiscF : isPlurisubharmonic U f := (hP n U f ht.1 (hw U t ht).1).mp (hw U t ht).2
  set ℓ : ComplexVec 1 → ComplexVec n := fun s => Fin.tail q + s 0 • Fin.tail v with hℓ
  have hEllCont : Continuous ℓ := continuous_const.add ((continuous_apply 0).smul continuous_const)
  obtain ⟨ε, hε, hεU⟩ : ∃ ε > 0, ball (0 : ComplexVec 1) ε ⊆ ℓ ⁻¹' U :=
    Metric.isOpen_iff.mp (ht.1.preimage hEllCont) 0 (by simpa [hℓ] using hU)
  set Ω₁ : Set (ComplexVec 1) := ball 0 ε
  set u : ComplexVec 1 → ℝ := f ∘ ℓ with huEq
  have hTailEq : ∀ s, Fin.tail (affineLine2 q v s) = ℓ s := fun s => rfl
  have hLineAdd : ∀ (y₁ v₁ : ComplexVec 1) (ζ : ℂ), ℓ (y₁ + ζ • v₁) = ℓ y₁ + ζ • (v₁ 0 • Fin.tail v) := by
    intro y₁ v₁ ζ; ext i; simp only [hℓ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have huw : IsExpBounded2 Ω₁ u := by
    refine ⟨fun s hs => ?_, fun s hs => ?_⟩
    · have h1 : UpperSemicontinuousWithinAt f U (ℓ s) := hDiscF.1.1 _ (hεU hs)
      intro y hy
      have := (h1 y hy)
      exact (hEllCont.continuousWithinAt.tendsto_nhdsWithin (fun s' hs' => hεU hs')).eventually this
    · obtain ⟨b, hb⟩ := hDiscF.1.2 _ (hεU hs)
      exact ⟨b, hEllCont.continuousAt.eventually hb⟩
  have hDiscU : isPlurisubharmonic Ω₁ u := by
    refine ⟨huw, fun y₁ v₁ hdisc => ?_⟩
    have hInU : ∀ ζ ∈ closedBall (0 : ℂ) 1, ℓ y₁ + ζ • (v₁ 0 • Fin.tail v) ∈ U := by
      intro ζ hζ; rw [← hLineAdd]; exact hεU (hdisc ζ hζ)
    have := hDiscF.2 (ℓ y₁) (v₁ 0 • Fin.tail v) hInU
    simpa only [huEq, Function.comp_apply, hLineAdd] using this
  have hOmega : isViscosityPsh Ω₁ u := (hP 1 Ω₁ u isOpen_ball huw).mpr hDiscU
  have hLc : Continuous (affineLine2 q v) := by
    unfold affineLine2; fun_prop
  have hRayZero : affineLine2 q v 0 = q := by simp [joinedRays_apply]
  have hSmooth : ContDiff ℝ ∞ (ψ ∘ affineLine2 q v) := by
    refine hψ.comp ?_
    unfold affineLine2
    exact contDiff_const.add (ContinuousLinearMap.contDiff ((ContinuousLinearMap.smulRight
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0) v).restrictScalars ℝ))
  have hLocalMax : IsLocalMax (u - ψ ∘ affineLine2 q v) 0 := by
    have h1 : ∀ᶠ s in 𝓝 (0 : ComplexVec 1), (W - ψ) (affineLine2 q v s) ≤ (W - ψ) q := by
      have := hLc.continuousAt (x := 0)
      rw [ContinuousAt, hRayZero] at this
      exact this.eventually hmax
    have h2 : ∀ᶠ s in 𝓝 (0 : ComplexVec 1), W (affineLine2 q v s) = u s := by
      have := hLc.continuousAt (x := 0)
      rw [ContinuousAt, hRayZero] at this
      filter_upwards [this.eventually heq] with s hs
      exact hs
    have hWEq : W q = u 0 := by
      have := heq.self_of_nhds
      simp only [huEq, Function.comp_apply, hℓ, Pi.zero_apply, zero_smul, add_zero]
      exact this
    filter_upwards [h1, h2] with s hs1 hSqrtLe4
    simp only [Pi.sub_apply, Function.comp_apply] at hs1 ⊢
    rw [← hSqrtLe4, ← hWEq, hRayZero]; exact hs1
  have key := hOmega 0 (mem_ball_self hε) (ψ ∘ affineLine2 q v) hSmooth hLocalMax (Pi.single 0 1)
  have hchain := hL.2.1 (ComplexVec 1) (ComplexVec (n + 1)) ψ (affineLine2 q v) 0 (Pi.single 0 1)
    ((hψ.contDiffAt).of_le (by simp)) (by
      unfold affineLine2
      exact analyticAt_const.add (ContinuousLinearMap.analyticAt _ _))
  have hd : fderiv ℂ (affineLine2 q v) 0 (Pi.single 0 1) = v := by
    have : HasFDerivAt (affineLine2 q v) (ContinuousLinearMap.smulRight
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0) v) 0 := by
      unfold affineLine2
      exact (ContinuousLinearMap.hasFDerivAt _).const_add q
    rw [this.fderiv]; simp
  rw [hchain, hRayZero, hd] at key
  exact key

end ArithmeticCore.Hyperbolic2.RootBranchPlurisubharmonic
