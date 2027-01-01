import UniformReturn
import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.L4.Local
import OAI.MathematicalPhysics.NavierStokes.WholeSpace.KernelEquation
import OAI.Analysis.HeatKernel.Kernel
import OAI.Analysis.HeatKernel.LebesgueEstimates

open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

noncomputable section
namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.CubeTransfer
open scoped Analysis.NormEstimates.FastNormed Analysis.VectorCalculus.FastVector
  Analysis.HeatKernel.FastLp Analysis.Fourier.WeightedSobolev.FastSob FastSpace
open Set Filter Topology _root_.MeasureTheory
open Analysis.HeatKernel
open WholeSpace

/-!
# A return statement in the ambient real L⁴ space

The conclusion only uses Lp on Euclidean three-space, the weak divergence
test, and the explicit Gaussian and differentiated Oseen kernels of
WholeSpace.Formulation. It contains no class of flow properties, no chosen
solution operator and no stability predicate from the upstream construction.
An integral at a missing endpoint has its usual Bochner meaning.
-/

abbrev X4 := Lp WholeSpace.Space 4 (volume : Measure WholeSpace.Space)

/-- The Duhamel equation with an integrable time integrand, including
the initial trace. h and k take values in the ambient L⁴ space. -/
def KernelPath (f : X4) (T : ℝ) (u : ℝ → X4) : Prop :=
  u 0 = f ∧ ContinuousOn u (Ico 0 T) ∧
  (∀ t ∈ Ico 0 T, DivergenceFree (u t)) ∧
  ∀ t ∈ Ioo 0 T, ∃ h : X4, ∃ k : ℝ → X4,
    (h =ᵐ[volume] fun x => ∫ y, gaussian t y • f (x-y)) ∧
    (∀ s ∈ Ioo 0 t, k s =ᵐ[volume] quadraticConvolution (t-s) (u s)) ∧
    IntervalIntegrable k volume 0 t ∧ u t = h - ∫ s in (0 : ℝ)..t, k s

/-- A uniform return for one family, quantified over every divergence-free
field in its closed metric tube. The radius, rate and starting scale are
independent of the particular field. -/
def PhysicalReturn (P : Set X4) : Prop :=
  P.Nonempty ∧ IsCompact P ∧ (0 : X4) ∉ P ∧
    (∀ f ∈ P, DivergenceFree f) ∧
    ∃ δ > (0 : ℝ), ∃ B ≥ (1 : ℝ),
      Tendsto (fun r : ℝ => B * Real.exp (Real.log r / B)) (𝓝[>] 0) (𝓝 0) ∧
      ∀ f : X4, DivergenceFree f → Metric.infDist f P ≤ δ →
        ∃ T : ℝ, ∃ z : WholeSpace.Space, ∃ u : ℝ → X4,
          3/8 < T ∧ T < 5/8 ∧ ‖z‖ ≤ 1 ∧ KernelPath f T u ∧
          ∀ r : ℝ, 0 < r → r ≤ Real.exp (-B) →
            0 ≤ T - r^2/2 ∧ ∃ v : X4,
              (v =ᵐ[volume] fun x => r • u (T-r^2/2) (z + r • x)) ∧
              Metric.infDist v P ≤ B * Real.exp (Real.log r / B)


theorem gaussian_path {t : ℝ} (ht : 0 < t) (f : E) :
    (heatE t f).val =ᵐ[volume] fun x => ∫ y, gaussian t y • f.val (x-y) := by
  rw [heatE_val ht.le]
  refine (heatLp_ae le_rfl ht f.val).trans ?_
  rw [heat, ite_eq_right ht.ne', gaussian_eq_kernel]
  exact Filter.EventuallyEq.rfl

theorem oseen_path {t : ℝ} (ht : 0 < t) (f : E) :
    (stokesE t (outerE f f)).val =ᵐ[volume] quadraticConvolution t f.val := by
  rw [stokesE_val ht]
  refine (stokesLp_ae (by norm_num : (2 : ENNReal) ≤ 4) ht (outerE f f)).trans ?_
  rw [stokes_congr ht (outerE_ae f f)]
  apply Eventually.of_forall
  intro x
  exact integral_congr_ae (.of_forall fun y => (oseen_quadratic _ y (f.val (x-y))).symm)

set_option maxHeartbeats 1200000 in
theorem kernel_path {f : E} {T : ℝ} (hl : (T : EReal) ≤ life f) :
    KernelPath f.val T (fun t => (S t f).val) := by
  obtain ⟨init, cont, law⟩ := mild_path hl
  let I : E →L[ℝ] X4 := Esub.subtypeL
  refine ⟨congrArg I init, I.continuous.comp_continuousOn cont,
    fun t _ => (divergenceFree_iff _).mpr (S t f).solenoidal, ?_⟩
  intro t ht
  obtain ⟨sol,eq⟩ := law t ht.1.le ht.2
  let k : ℝ → E := fun s => stokesE (t-s) (outerE (S s f) (S s f))
  have hi : IntervalIntegrable (fun s => - k s) volume 0 t := by
    simpa only [L4.kernel, L4.flux, neg_apply, k] using
      L4.intervalIntegrable_kernel_flux sol.toTraj (right_mem_Icc.mpr ht.1.le)
  have hj : IntervalIntegrable k volume 0 t := by
    change IntervalIntegrable (-k) volume 0 t at hi
    simpa only [neg_neg] using hi.neg
  refine ⟨I (heatE t f), fun s => I (k s), gaussian_path ht.1 f,
    fun s hs => oseen_path (sub_pos.mpr hs.2) (S s f),
    ⟨I.integrable_comp hj.1, I.integrable_comp hj.2⟩, ?_⟩
  change I (S t f) = I (heatE t f) - ∫ s in (0 : ℝ)..t, I (k s)
  rw [I.intervalIntegral_comp_comm hj, ← map_sub]
  apply congrArg I
  simpa only [neg_apply, intervalIntegral.integral_neg, sub_eq_add_neg, k]
    using eq

theorem distance_image {K : Set E} (hne : K.Nonempty) (hc : IsCompact K) (f : E) :
    Metric.infDist f.val (Esub.subtypeL '' K) = Metric.infDist f K := by
  apply le_antisymm
  · obtain ⟨y,hy,e⟩ := hc.exists_infDist_eq_dist hne f
    rw [e]
    exact Metric.infDist_le_dist_of_mem (show y.val ∈ Esub.subtypeL '' K from ⟨y,hy,rfl⟩)
  · obtain ⟨_,⟨y,hy,rfl⟩,e⟩ :=
      (hc.image Esub.subtypeL.continuous).exists_infDist_eq_dist (hne.image _) f.val
    rw [e]
    exact Metric.infDist_le_dist_of_mem hy

set_option maxHeartbeats 900000 in
theorem physical_of_uniform {K : Set E} (h : UniformReturn K) :
    PhysicalReturn (Esub.subtypeL '' K) := by
  obtain ⟨hne,hc,hz,δ,hδ,B,hB,rate,g⟩ := h
  refine ⟨hne.image _, hc.image Esub.subtypeL.continuous, ?_, ?_, δ,hδ,B,hB,rate,?_⟩
  · rintro ⟨x,hx,e⟩
    have hx0 : x = 0 := Subtype.ext e
    exact hz (hx0 ▸ hx)
  · rintro _ ⟨x,_,rfl⟩
    exact (divergenceFree_iff _).mpr (E.solenoidal x)
  intro f hf hd
  let x : E := ⟨f, mem_Esub.mpr ((divergenceFree_iff _).mp hf)⟩
  have hg : Metric.infDist x K ≤ δ := by
    rw [← distance_image hne hc]
    exact hd
  obtain ⟨T,z,lo,hi,zle,life_eq,steps⟩ := g x hg
  refine ⟨T,z,fun t => (S t x).val,lo,hi,zle,kernel_path life_eq.ge,?_⟩
  intro r hr hr'
  obtain ⟨ht,hs⟩ := steps r hr hr'
  refine ⟨ht,(restart (T-r^2/2) z r x).val,restart_formula x _ _ _,?_⟩
  rw [distance_image hne hc]
  exact hs

#print axioms gaussian_path
#print axioms oseen_path
#print axioms kernel_path
#print axioms distance_image
#print axioms physical_of_uniform
end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.CubeTransfer
end
