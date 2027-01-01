import PhysicalInput

open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

noncomputable section
namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.CubeTransfer
open scoped Analysis.NormEstimates.FastNormed Analysis.VectorCalculus.FastVector
  Analysis.HeatKernel.FastLp Analysis.Fourier.WeightedSobolev.FastSob FastSpace
open Set Filter Topology _root_.MeasureTheory
open WholeSpace

/-!
# The L⁴ norm tends to infinity on an entire tube of launches

This step starts from a uniform return formulated using the explicit
kernels. The result gives an actual limit at the finite time, without
using a maximal lifespan supremum to define singularity.
-/

theorem zoom_norm (f v : X4) (z : WholeSpace.Space) {r : ℝ} (hr : 0 < r)
    (hf : DivergenceFree f) (hv : v =ᵐ[volume] fun x => r • f (z + r • x)) :
    ‖v‖ = r ^ (1/4 : ℝ) * ‖f‖ := by
  let g : E := ⟨f, mem_Esub.mpr ((divergenceFree_iff _).mp hf)⟩
  have rep : g.val =ᵐ[volume] f := Filter.EventuallyEq.rfl
  have e : (dilate r (translate z g)).val = v := by
    apply Lp.ext
    refine (dilate_rep r (translate_rep z rep)).trans ?_
    refine EventuallyEq.trans ?_ hv.symm
    exact Eventually.of_forall fun x => by dsimp only; rw [add_comm]
  rw [← e]
  change ‖dilate r (translate z g)‖ = r ^ (1/4 : ℝ) * ‖g‖
  rw [norm_dilate hr.le, norm_translate]

/-- All sufficiently small radii occur, so the conclusion holds for
the full time limit. -/
theorem large_values (T m : ℝ) (hm : 0 < m) (U : ℝ → ℝ)
    (hn : ∀ᶠ r in 𝓝[>] (0:ℝ), m ≤ r ^ (1/4 : ℝ) * U (T-r^2/2)) :
    Tendsto U (𝓝[<] T) atTop := by
  let r : ℝ → ℝ := fun t => Real.sqrt (2*(T-t))
  have hc : Continuous r := by unfold r; fun_prop
  have h₀ : Tendsto r (𝓝[<] T) (𝓝 0) := by
    have e : r T = 0 := by simp [r]
    rw [← e]
    exact hc.continuousAt.continuousWithinAt
  have hp : ∀ᶠ t in 𝓝[<] T, 0 < r t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact Real.sqrt_pos.mpr (mul_pos (by norm_num) (sub_pos.mpr ht))
  have hr : Tendsto r (𝓝[<] T) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨h₀, hp⟩
  apply tendsto_atTop.2
  intro C
  have lim := (h₀.rpow_const_nhds_zero (by norm_num : (0:ℝ) < 1/4)).mul_const C
  rw [zero_mul] at lim
  filter_upwards [hr.eventually hn, self_mem_nhdsWithin, hp, lim.eventually (gt_mem_nhds hm)]
    with t ht ht' hr' lt
  have he : T - r t ^ 2 / 2 = t := by
    have hn' : 0 ≤ 2*(T-t) := mul_nonneg (by norm_num) (sub_nonneg.mpr (le_of_lt ht'))
    rw [show r t ^ 2 = 2*(T-t) from Real.sq_sqrt hn']
    ring
  change m ≤ r t ^ (1/4 : ℝ) * U (T-r t ^ 2/2) at ht
  rw [he] at ht
  exact le_of_mul_le_mul_left (le_trans (le_of_lt lt) ht) (Real.rpow_pos_of_pos hr' _)

def BlowupPath (f : X4) : Prop :=
  ∃ T : ℝ, 3/8 < T ∧ T < 5/8 ∧ ∃ u : ℝ → X4,
    KernelPath f T u ∧ Tendsto (fun t => ‖u t‖) (𝓝[<] T) atTop

set_option maxHeartbeats 850000 in
theorem blowup_of_physical {P : Set X4} (h : PhysicalReturn P) :
    ∃ δ > (0:ℝ), ∀ f : X4, DivergenceFree f → Metric.infDist f P ≤ δ → BlowupPath f := by
  obtain ⟨hne,hc,hz,_,δ,hδ,B,_,rate,go⟩ := h
  obtain ⟨y,hy,e⟩ := hc.exists_infDist_eq_dist hne 0
  let m := Metric.infDist (0:X4) P
  have hm : 0 < m := by
    unfold m
    rw [e,dist_zero_left]
    exact norm_pos_iff.mpr (fun h0 => hz (h0 ▸ hy))
  refine ⟨δ,hδ,?_⟩
  intro f hf hd
  obtain ⟨T,z,u,lo,hi,_,path,restart⟩ := go f hf hd
  refine ⟨T,lo,hi,u,path,large_values T (m/2) (half_pos hm) _ ?_⟩
  have limits : ∀ᶠ r in 𝓝[>] (0:ℝ), r ≤ Real.exp (-B) :=
    eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds (Real.exp_pos _))
  filter_upwards [self_mem_nhdsWithin,limits,rate.eventually (gt_mem_nhds (half_pos hm))]
    with r hr hR ht
  have hr' : 0 < r := hr
  obtain ⟨ht₀,v,hv,bound⟩ := restart r hr' hR
  have valid : T-r^2/2 ∈ Ico 0 T := ⟨ht₀, sub_lt_self _ (by positivity)⟩
  have scale := zoom_norm _ _ _ hr' (path.2.2.1 _ valid) hv
  obtain ⟨w,hw,hw'⟩ := hc.exists_infDist_eq_dist hne v
  have low : m ≤ dist (0:X4) w := Metric.infDist_le_dist_of_mem hw
  have tri := low.trans (dist_triangle (0:X4) v w)
  rw [dist_zero_left, ← hw', scale] at tri
  change B * Real.exp (Real.log r / B) < m/2 at ht
  linarith

open scoped ContDiff

/-- A ball with a smooth, compactly supported center. This statement is
about unforced whole-space velocity fields, without a wall or forcing term. -/
def SmoothOpenBlowup : Prop :=
  ∃ g : X4, ∃ a : WholeSpace.Space → WholeSpace.Space,
    (g =ᵐ[volume] a) ∧ ContDiff ℝ ∞ a ∧ HasCompactSupport a ∧ DivergenceFree g ∧
    ∃ ε > (0:ℝ), ∀ f : X4, DivergenceFree f → dist f g < ε → BlowupPath f

theorem smooth_of_physical {P : Set X4} (h : PhysicalReturn P) : SmoothOpenBlowup := by
  obtain ⟨δ,hδ,blowup⟩ := blowup_of_physical h
  obtain ⟨p,hp⟩ := h.1
  let x : E := ⟨p, mem_Esub.mpr ((divergenceFree_iff _).mp (h.2.2.2.1 p hp))⟩
  obtain ⟨_, hclose, ⟨y,hy,rfl⟩⟩ := Metric.dense_iff.mp dense_smooth_launches x
    (δ/2) (half_pos hδ)
  refine ⟨(incl y).val, y.val, incl_ae y, hy.1, hy.2,
    (divergenceFree_iff _).mpr (E.solenoidal _), δ/2, half_pos hδ, ?_⟩
  intro f hf hd
  apply blowup f hf
  apply (Metric.infDist_le_dist_of_mem hp).trans
  have near : dist (incl y).val p < δ/2 := by
    exact hclose
  exact (dist_triangle f (incl y).val p).trans (by linarith)

#print axioms zoom_norm
#print axioms large_values
#print axioms blowup_of_physical
#print axioms smooth_of_physical
end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.CubeTransfer
end
