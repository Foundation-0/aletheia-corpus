import ReturnDivergence

open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

noncomputable section
namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.CubeTransfer
open scoped Analysis.NormEstimates.FastNormed Analysis.VectorCalculus.FastVector
  Analysis.HeatKernel.FastLp Analysis.Fourier.WeightedSobolev.FastSob FastSpace
open Set Filter Topology _root_.MeasureTheory
open WholeSpace

/-!
# Uniqueness and nonextension in the explicit kernel formulation

Lift any path satisfying the physical equation to the closed subspace E on
a regular interval. The sign and the endpoints in the integral are handled
explicitly. The conclusion forbids every longer path for the same launch,
in the ambient L⁴ formulation.
-/

set_option maxHeartbeats 1500000 in
theorem kernel_identify {f : E} {T : ℝ} {u : ℝ → X4} (pu : KernelPath f.val T u)
    {t : ℝ} (ht : t ∈ Ico 0 T) : u t = (S t f).val := by
  classical
  let w : ℝ → E := fun s => if hs : s ∈ Ico (0:ℝ) T then
    ⟨u s, mem_Esub.mpr ((divergenceFree_iff _).mp (pu.2.2.1 s hs))⟩ else 0
  let I : E →L[ℝ] X4 := Esub.subtypeL
  have rep : EqOn (fun s => (w s).val) u (Icc 0 t) := by
    intro s hs
    simp only [w, dite_eq_left (show s ∈ Ico (0:ℝ) T from ⟨hs.1,hs.2.trans_lt ht.2⟩)]
  have hw : ContinuousOn w (Icc 0 t) := by
    apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    exact (pu.2.1.mono (fun _ hs => ⟨hs.1, hs.2.trans_lt ht.2⟩)).congr rep
  have traj := OAI.Analysis.Volterra.Traj.of_continuousOn hw
  have sol : Solves f t w := by
    refine ⟨traj,?_⟩
    intro a ha
    rcases ha.1.eq_or_lt with he|he
    · subst a
      have h0 : w 0 = f := Subtype.ext ((rep ha).trans pu.1)
      simp only [OAI.Analysis.Volterra.pic, L4.free, OAI.Analysis.Volterra.duhamel_self,
        add_zero, SpaceTheory.heatE_zero, h0]
    obtain ⟨g,k,hg,hk,_,eq⟩ := pu.2.2.2 a ⟨he,ha.2.trans_lt ht.2⟩
    have heat : I (heatE a f) = g := Lp.ext ((gaussian_path he f).trans hg.symm)
    let F : ℝ → E := fun s => L4.kernel a s (L4.flux s (w s))
    have hi : IntervalIntegrable F volume 0 a := L4.intervalIntegrable_kernel_flux traj ha
    have hx : (∫ s in (0:ℝ)..a, I (F s)) = -(∫ s in (0:ℝ)..a, k s) := by
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr_Ioo_of_le he.le
      intro s hs
      have ws : (w s).val = u s := rep ⟨hs.1.le,hs.2.le.trans ha.2⟩
      have sep : I (stokesE (a-s) (outerE (w s) (w s))) = k s := by
        have z := oseen_path (sub_pos.mpr hs.2) (w s)
        rw [ws] at z
        exact Lp.ext (z.trans (hk s hs).symm)
      simpa only [F, L4.kernel, L4.flux, neg_apply, map_neg] using congrArg Neg.neg sep
    apply Subtype.ext
    change I (w a) = I (heatE a f + ∫ s in (0:ℝ)..a, F s)
    rw [map_add, ← I.intervalIntegral_comp_comm hi, heat, hx]
    exact (rep ha).trans (by simpa only [sub_eq_add_neg] using eq)
  exact (rep (right_mem_Icc.mpr ht.1)).symm.trans
    (congrArg I ((L4.maximal sol).2 (right_mem_Icc.mpr ht.1)))

theorem kernel_unique {f : X4} {T R : ℝ} {u v : ℝ → X4}
    (pu : KernelPath f T u) (pv : KernelPath f R v) :
    EqOn u v (Ico 0 (min T R)) := by
  intro t ht
  have hu : t ∈ Ico (0:ℝ) T := ⟨ht.1,(lt_min_iff.mp ht.2).1⟩
  have hv : t ∈ Ico (0:ℝ) R := ⟨ht.1,(lt_min_iff.mp ht.2).2⟩
  have hf : DivergenceFree f := pu.1 ▸ pu.2.2.1 0 ⟨le_rfl,ht.1.trans_lt hu.2⟩
  let g : E := ⟨f, mem_Esub.mpr ((divergenceFree_iff _).mp hf)⟩
  exact (kernel_identify (f := g) pu hu).trans (kernel_identify (f := g) pv hv).symm

theorem no_longer_path {f : X4} {T : ℝ} {u : ℝ → X4} (ht : 0 < T)
    (pu : KernelPath f T u) (blow : Tendsto (fun t => ‖u t‖) (𝓝[<] T) atTop)
    {R : ℝ} {v : ℝ → X4} (pv : KernelPath f R v) : R ≤ T := by
  by_contra! h
  have hc : ContinuousOn (fun s => ‖v s‖) (Icc 0 T) :=
    pv.2.1.norm.mono fun _ hs => ⟨hs.1,hs.2.trans_lt h⟩
  obtain ⟨B,hB⟩ := (isCompact_Icc.image_of_continuousOn hc).bddAbove
  have hu : ∀ᶠ t in 𝓝[<] T, t ∈ Ico 0 T := by
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (le_mem_nhds ht)] with t ht' ht₀
    exact ⟨ht₀, ht'⟩
  obtain ⟨s,hs,hs'⟩ := (hu.and (blow.eventually (eventually_gt_atTop B))).exists
  have he := kernel_unique pu pv
  rw [min_eq_left h.le] at he
  change B < ‖u s‖ at hs'
  rw [he hs] at hs'
  exact (not_le.mpr hs') (hB (mem_image_of_mem _ (show s ∈ Icc (0:ℝ) T from ⟨hs.1,hs.2.le⟩)))

open scoped ContDiff

/-- In this statement every object is expressed in ambient physical
space, and comparison is against any other solution of that equation. -/
def OpenMaximalLoss : Prop :=
  ∃ g : X4, ∃ a : WholeSpace.Space → WholeSpace.Space,
    (g =ᵐ[volume] a) ∧ ContDiff ℝ ∞ a ∧ HasCompactSupport a ∧ DivergenceFree g ∧
    ∃ ε > (0:ℝ), ∀ f : X4, DivergenceFree f → dist f g < ε →
      ∃ T : ℝ, 3/8 < T ∧ T < 5/8 ∧ ∃ u : ℝ → X4,
        KernelPath f T u ∧ Tendsto (fun t => ‖u t‖) (𝓝[<] T) atTop ∧
        ∀ R : ℝ, ∀ v : ℝ → X4, KernelPath f R v → R ≤ T ∧ EqOn u v (Ico 0 R)

theorem maximal_of_smooth (h : SmoothOpenBlowup) : OpenMaximalLoss := by
  obtain ⟨g,a,ae,sm,cs,hg,d,hd,near⟩ := h
  refine ⟨g,a,ae,sm,cs,hg,d,hd,?_⟩
  intro f hf hx
  obtain ⟨T,lo,hi,u,pu,b⟩ := near f hf hx
  refine ⟨T,lo,hi,u,pu,b,?_⟩
  intro R v pv
  have le := no_longer_path (by linarith : 0 < T) pu b pv
  exact ⟨le, by simpa only [min_eq_right le] using kernel_unique pu pv⟩

#print axioms kernel_identify
#print axioms kernel_unique
#print axioms no_longer_path
#print axioms maximal_of_smooth
end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.CubeTransfer
end
