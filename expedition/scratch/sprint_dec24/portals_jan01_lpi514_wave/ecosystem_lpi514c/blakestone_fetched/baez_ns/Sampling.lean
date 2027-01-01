import WallLoss
import CubeFlow
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# The two lists of Gaussian coordinates

There is no projection of the evolution. The first N eigenfunctions
appear only in the initial velocity and the steady force. This file
uses an arbitrary family of modes satisfying the stated linear limits.
-/

open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

noncomputable section
namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.CubeTransfer
open scoped Analysis.NormEstimates.FastNormed Analysis.VectorCalculus.FastVector
  Analysis.HeatKernel.FastLp Analysis.Fourier.WeightedSobolev.FastSob FastSpace
open Set Filter Topology _root_.MeasureTheory

open ProbabilityTheory
variable {V : Submodule ℝ E}

abbrev Coeff (N : ℕ) := Fin N → ℝ
abbrev Draw (N : ℕ) := Coeff N × Coeff N

/-- Finite expansion using the same ordered system for both inputs. -/
def synth (e : ℕ → V) (N : ℕ) : Coeff N →ₗ[ℝ] V where
  toFun z := ∑ i : Fin N, z i • e i.val
  map_add' z w := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c z := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum]

def iid (N : ℕ) : Measure (Coeff N) :=
  Measure.pi (fun _ : Fin N => gaussianReal 0 1)

def twoDraws (N : ℕ) : Measure (Draw N) := (iid N).prod (iid N)

theorem draw_probability (N : ℕ) : IsProbabilityMeasure (twoDraws N) := by
  unfold twoDraws iid
  infer_instance

theorem iid_support (N : ℕ) : (iid N).IsOpenPosMeasure := by
  have one : (gaussianReal 0 1).IsOpenPosMeasure := by
    constructor
    intro U ho hn he
    exact ho.measure_ne_zero volume hn (gaussianReal_absolutelyContinuous' 0 one_ne_zero he)
  exact Measure.pi.isOpenPosMeasure (fun _ : Fin N => gaussianReal 0 1)

theorem draw_support (N : ℕ) : (twoDraws N).IsOpenPosMeasure := by
  have full := iid_support N
  have prob : IsProbabilityMeasure (iid N) := by unfold iid; infer_instance
  exact Measure.prod.instIsOpenPosMeasure (μ := iid N) (ν := iid N)

/-- The two linear approximation properties used for the physical box.
The implant uses only a fixed smooth test in the whole space. -/
structure ModeLimits (P : System V) (e : ℕ → V) : Prop where
  project : ∀ v : V, ∃ x : (N : ℕ) → Coeff N, Tendsto
    (fun N : ℕ => P.linear (synth e N (x N))) atTop (𝓝 (P.linear v))
  implant : ∀ w : H, w.IsTest → ∃ p : ℕ → Frame, ∃ v : ℕ → V,
    (∀ n, (p n).t = 0) ∧ Tendsto (fun n => (p n).ρ) atTop (𝓝 0) ∧
      Tendsto (fun n => (p n).view (P.linear (v n))) atTop (𝓝 (freeHeat (incl w)))

theorem Frame.view_continuous (p : Frame) : Continuous p.view := by
  refine (p.viewL.mkContinuous (p.ρ^(1/4:ℝ)) ?_).continuous
  intro u
  apply (ContinuousMap.norm_le _ (mul_nonneg (Real.rpow_nonneg p.pos.le _) (norm_nonneg _))).mpr
  intro s
  change ‖dilate p.ρ (translate p.x (u (p.time s)))‖ ≤ _
  rw [norm_dilate p.pos.le, norm_translate]
  exact mul_le_mul_of_nonneg_left (u.norm_coe_le_norm _) (Real.rpow_nonneg p.pos.le _)

variable {P : System V} {e : ℕ → V} {K : Set E}

/-- One fixed site and one physical velocity suffice. The index
threshold is chosen after the site and the length. -/
theorem ModeLimits.centers (L : ModeLimits P e) (hk : K.Nonempty)
    (ε η : ℝ) (he : 0 < ε) (ht : 0 < η) :
    ∃ p : Frame, p.t = 0 ∧ p.ρ < ε ∧ ∃ Y ∈ K,
    ∀ᶠ N in atTop, ∃ z : Coeff N,
      dist (p.view (P.linear (synth e N z))) (freeHeat Y) < η := by
  obtain ⟨Y,hY⟩ := hk
  obtain ⟨_,near,⟨w,hw,rfl⟩⟩ := Metric.dense_iff.mp dense_smooth_launches Y
    (η/3) (by positivity)
  obtain ⟨p,v,zero,small,lim⟩ := L.implant w hw
  obtain ⟨n,hn,hd⟩ := ((small.eventually (gt_mem_nhds he)).and
    (Metric.tendsto_nhds.mp lim (η/3) (by positivity))).exists
  refine ⟨p n,zero n,hn,Y,hY,?_⟩
  obtain ⟨x,hx⟩ := L.project (v n)
  have conv := ((p n).view_continuous.tendsto (P.linear (v n))).comp hx
  filter_upwards [Metric.tendsto_nhds.mp conv (η/3) (by positivity)] with N hN
  refine ⟨x N,?_⟩
  refine (dist_triangle _ ((p n).view (P.linear (v n))) _).trans_lt ?_
  have e₁ := dist_triangle ((p n).view (P.linear (v n))) (freeHeat (incl w)) (freeHeat Y)
  have e₂ := freeHeat_dist (incl w) Y
  simp only [Function.comp_apply] at hN
  change dist (incl w) Y < η/3 at near
  linarith only [hN,e₁,e₂,hd,near]

def box (P : System V) (e : ℕ → V) (p : Frame) (Y : E) (ε η : ℝ) (N : ℕ) :
    Set (Draw N) := {z | p.ρ*(1+‖(synth e N z.2).val‖) < ε ∧
      dist (p.view (P.linear (synth e N z.1))) (freeHeat Y) < η}

theorem box_open (P : System V) (e : ℕ → V) (p : Frame) (Y : E) (ε η : ℝ) (N : ℕ) :
    IsOpen (box P e p Y ε η N) := by
  have cv : Continuous fun z : Draw N => (synth e N z.2).val :=
    continuous_subtype_val.comp ((synth e N).continuous_of_finiteDimensional.comp continuous_snd)
  have ca : Continuous fun z : Draw N => p.view (P.linear (synth e N z.1)) :=
    p.view_continuous.comp (((P.linear.comp (synth e N)).continuous_of_finiteDimensional).comp
      continuous_fst)
  exact (isOpen_lt (continuous_const.mul (continuous_const.add cv.norm)) continuous_const).inter
    (isOpen_lt (ca.dist continuous_const) continuous_const)

/-- At each sufficiently large N, an open, positive-probability set of the
two independent lists gives no regular trajectory on the unit interval.
It contains a point whose forcing list is zero. -/
def PositiveFailure (P : System V) (e : ℕ → V) : Prop :=
  ∀ᶠ N in atTop, ∃ U : Set (Draw N), IsOpen U ∧ 0 < twoDraws N U ∧
    (∃ z : Coeff N, (z,0) ∈ U) ∧
    ∀ z ∈ U, ¬P.regular (synth e N z.1) (synth e N z.2)

variable {ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {q : ι → Path4 →ₗ[ℝ] F} {C : ℝ}

set_option maxHeartbeats 1200000 in
theorem failure_from_return (h : UniformReturn K) (J : RestartLaws P)
    (L : WallLaws P.m q C) (M : ModeLimits P e) : PositiveFailure P e := by
  obtain ⟨ε,he,η,ht,fail⟩ := L.no_sustained h
  obtain ⟨p,hp,small,Y,hY,centers⟩ := M.centers h.1 ε η he ht
  unfold PositiveFailure
  filter_upwards [centers] with N hN
  obtain ⟨z,hz⟩ := hN
  let U := box P e p Y ε η N
  have ho : IsOpen U := box_open _ _ _ _ _ _ _
  have hm : (z,0) ∈ U := by
    refine ⟨?_,hz⟩
    simpa only [map_zero, Submodule.coe_zero, norm_zero, add_zero, mul_one] using small
  have := draw_support N
  refine ⟨U,ho,ho.measure_pos _ ⟨_,hm⟩,⟨z,hm⟩,?_⟩
  rintro w ⟨cost,near⟩ reg
  let a : Site V := ⟨p,synth e N w.1,synth e N w.2⟩
  have e₁ : P.m.error a < ε := by rw [J.cost]; exact cost
  have e₂ : P.m.nearPose K η a := by
    refine ⟨Y,hY,?_⟩
    rw [J.initial a hp]
    exact near.le
  exact fail a e₁ e₂ (J.sustained p hp _ _ reg)

/-- Direct negation of the almost-everywhere statement. No measurability
assumption on the set of regular solutions is needed. -/
theorem PositiveFailure.not_ae (h : PositiveFailure P e) :
    ∀ᶠ N in atTop, ¬(∀ᵐ z ∂twoDraws N, P.regular (synth e N z.1) (synth e N z.2)) := by
  unfold PositiveFailure at h
  filter_upwards [h] with N hN
  obtain ⟨U,_,pos,_,bad⟩ := hN
  intro a
  exact pos.ne' (measure_mono_null (fun z hz => bad z hz) (ae_iff.mp a))

theorem PositiveFailure.unforced (h : PositiveFailure P e) :
    ∀ᶠ N in atTop, ∃ U : Set (Coeff N), IsOpen U ∧ 0 < iid N U ∧
      ∀ z ∈ U, ¬P.regular (synth e N z) 0 := by
  unfold PositiveFailure at h
  filter_upwards [h] with N hN
  obtain ⟨U,ho,_,⟨z,hz⟩,bad⟩ := hN
  have full := iid_support N
  let V₀ := (fun x : Coeff N => (x,(0 : Coeff N))) ⁻¹' U
  have op : IsOpen V₀ := ho.preimage (by fun_prop)
  refine ⟨V₀,op,op.measure_pos _ ⟨z,hz⟩,?_⟩
  intro w hw
  simpa only [map_zero] using bad (w,0) hw

theorem failure_of_stable (R : ProfileClass) (h : R.Stable) (J : RestartLaws P)
    (L : WallLaws P.m q C) (M : ModeLimits P e) : PositiveFailure P e :=
  failure_from_return (uniform_of_stable h) J L M

#print axioms PositiveFailure.not_ae
#print axioms PositiveFailure.unforced
#print axioms failure_of_stable
#print axioms iid_support
#print axioms draw_probability
#print axioms draw_support
#print axioms Frame.view_continuous
#print axioms ModeLimits.centers
#print axioms box_open
#print axioms failure_from_return

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.CubeTransfer
end
