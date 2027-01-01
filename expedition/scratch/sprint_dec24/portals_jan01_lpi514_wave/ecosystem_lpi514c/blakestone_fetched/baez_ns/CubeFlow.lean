import WallLaws

/-!
# Physical histories and their rescaled charts

Choose units with unit viscosity and with a centered unit ball in the
fluid domain. Time runs from zero to one. A frame of length l observes
an interval of duration l². The hypotheses in RestartLaws are identities
for arbitrary prescribed stresses, not assertions about solutions.
-/

open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

noncomputable section
namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.CubeTransfer
open scoped Analysis.NormEstimates.FastNormed Analysis.VectorCalculus.FastVector
  Analysis.HeatKernel.FastLp Analysis.Fourier.WeightedSobolev.FastSob FastSpace
open Set Filter Topology _root_.MeasureTheory

/-- Scales, centers, and time windows that are available for comparison. -/
structure Frame where
  ρ : ℝ
  x : R3
  t : ℝ
  pos : 0 < ρ
  spatial : ‖x‖ + 2*ρ ≤ 1
  start : 0 ≤ t
  finish : t + ρ^2 ≤ 1

namespace Frame

def time (p : Frame) (s : Tick) : Tick :=
  ⟨p.t+p.ρ^2*s.val, add_nonneg p.start (mul_nonneg (sq_nonneg _) s.property.1),
    (add_le_add le_rfl (mul_le_of_le_one_right (sq_nonneg p.ρ) s.property.2)).trans p.finish⟩

def view (p : Frame) (u : Path4) : Path4 :=
  ⟨fun s => dilate p.ρ (translate p.x (u (p.time s))), by
    have h : Continuous p.time :=
      Continuous.subtype_mk (by fun_prop : Continuous (fun s : Tick => p.t+p.ρ^2*s.val)) _
    exact (dilate _).continuous.comp ((translate _).continuous.comp
      (u.continuous.comp h))⟩

def viewL (p : Frame) : Path4 →ₗ[ℝ] Path4 where
  toFun := p.view
  map_add' u v := by
    apply ContinuousMap.ext
    intro s
    simp only [view, ContinuousMap.coe_mk, ContinuousMap.add_apply, map_add]
  map_smul' c u := by
    apply ContinuousMap.ext
    intro s
    simp only [view, ContinuousMap.coe_mk, ContinuousMap.smul_apply, map_smul, RingHom.id_apply]

theorem view_bound (p : Frame) (u : Path4) :
    ‖p.view u zeroTick‖ ≤ p.ρ^(1/4:ℝ)*‖u‖ := by
  change ‖dilate p.ρ (translate p.x (u (p.time zeroTick)))‖ ≤ _
  rw [norm_dilate p.pos.le, norm_translate]
  exact mul_le_mul_of_nonneg_left (u.norm_coe_le_norm _) (Real.rpow_nonneg p.pos.le _)

/-- The physical frame following a step. -/
def advance (p : Frame) (d : Step) : Frame where
  ρ := p.ρ*d.r
  x := p.x + p.ρ • d.z
  t := p.t+p.ρ^2*d.τ
  pos := mul_pos p.pos d.pos
  spatial := by
    have h := norm_add_le p.x (p.ρ • d.z)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos p.pos] at h
    have hz := mul_le_of_le_one_right p.pos.le d.center
    have hscale := mul_le_mul_of_nonneg_left d.small p.pos.le
    linarith only [h, hz, hscale, p.pos, p.spatial]
  start := add_nonneg p.start (mul_nonneg (sq_nonneg _) d.nonneg)
  finish := by
    have h : d.τ+d.r^2 ≤ 1 := by nlinarith [d.pos,d.hi,d.small]
    calc
      _ = p.t+p.ρ^2*(d.τ+d.r^2) := by ring
      _ ≤ p.t+p.ρ^2 := add_le_add le_rfl (mul_le_of_le_one_right (sq_nonneg _) h)
      _ ≤ 1 := p.finish

theorem advance_cost (p : Frame) (d : Step) (w : ℝ) (hw : 0 ≤ w) :
    (p.advance d).ρ*w ≤ p.ρ*w :=
  mul_le_mul_of_nonneg_right (mul_le_of_le_one_right p.pos.le
    (d.small.trans (by norm_num))) hw

theorem advance_budget (p : Frame) (d : Step) (u : Path4)
    (hs : d.r^(1/4:ℝ) ≤ 1/20) :
    (p.advance d).ρ^(1/4:ℝ)*‖u‖ ≤ p.ρ^(1/4:ℝ)*‖u‖/2 := by
  change (p.ρ*d.r)^(1/4:ℝ)*‖u‖ ≤ _
  rw [Real.mul_rpow p.pos.le d.pos.le]
  have k := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hs.trans (by norm_num : (1:ℝ)/20 ≤ 1/2))
      (Real.rpow_nonneg p.pos.le (1/4:ℝ))) (norm_nonneg u)
  linarith only [k]

def initial (ρ : ℝ) (hp : 0 < ρ) (hs : ρ ≤ 1/2) : Frame :=
  ⟨ρ,0,0,hp,by rw [norm_zero]; linarith,le_rfl,by nlinarith⟩

end Frame

/-- V is the subspace of physical velocities and forces in divergence-free
L⁴. For the no-slip cube take the zero extensions of the form domain. -/
structure Site (V : Submodule ℝ E) where
  p : Frame
  f : V
  g : V

variable {V : Submodule ℝ E}

/-- Physical operators over a unit time interval and their local versions.
Only the right side of the usual mild equation is data. -/
structure System (V : Submodule ℝ E) where
  linear : V →ₗ[ℝ] Path4
  impulse : V →ₗ[ℝ] Path4
  quadratic : Path4 →ₗ[ℝ] Path4 →ₗ[ℝ] Path4
  m : Charts (Site V)

namespace System

def rhs (P : System V) (f g : V) (x y : Path4) : Path4 :=
  P.linear f + P.impulse g + P.quadratic x y

def regular (P : System V) (f g : V) : Prop :=
  ∃ u : Path4, u zeroTick = f.val ∧ (∀ t, u t ∈ V) ∧ P.rhs f g u u = u

def packet (P : System V) (a : Site V) (d : Step) (x y : Path4) : Path4 :=
  P.m.free a + P.m.force a d.τ + P.m.stress a d.τ (a.p.view x) (a.p.view y)

end System

def site (p : Frame) (g : V) (u : Path4) (hu : ∀ t, u t ∈ V) : Site V :=
  ⟨p,⟨u (p.time zeroTick),hu _⟩,g⟩

/-- For arbitrary prescribed inputs x,y, cut off the force and the
tensor x ⊗ y at the comparison time in the smaller window. Before
the cutoff one obtains the physical output in that frame. After the
cutoff the output at the next scale is precisely a free evolution.

This is an identity of *prescribed* Stokes responses and is required
for unrelated x and y, without a fixed point assumption. -/
structure RestartLaws (P : System V) : Prop where
  cost : ∀ a, P.m.error a = a.p.ρ*(1+‖a.g.val‖)
  initial : ∀ a : Site V, a.p.t = 0 → P.m.free a = a.p.view (P.linear a.f)
  trace : ∀ a : Site V, P.m.free a zeroTick = dilate a.p.ρ (translate a.p.x a.f.val)
  cutoff : ∀ a (d : Step) (x y x' y' : Path4),
    (∀ s : Tick, s.val ≤ d.τ → x s = x' s) →
    (∀ s : Tick, s.val ≤ d.τ → y s = y' s) →
    P.m.stress a d.τ x y = P.m.stress a d.τ x' y'
  propagate : ∀ (f g : V) (x y v : Path4), P.rhs f g x y = v →
    ∀ (hv : ∀ t, v t ∈ V) (p : Frame) (d : Step),
    let a := site p g v hv
    let w := P.packet a d x y
    (∀ s : Tick, s.val ≤ d.τ → w s = p.view v s) ∧
      d.extract w = P.m.free (site (p.advance d) g v hv)

variable {P : System V}

set_option maxHeartbeats 1200000 in
/-- All the required rescaled histories are obtained from one regular
solution of the physical equation. -/
theorem RestartLaws.sustained (J : RestartLaws P) (p₀ : Frame) (hp : p₀.t = 0)
    (f g : V) (h : P.regular f g) :
    P.m.sustained ⟨p₀,f,g⟩ := by
  obtain ⟨u,start,hu,fixed⟩ := h
  let a := fun p : Frame => site p g u hu
  let M := fun b : Site V => b.p.ρ^(1/4:ℝ)*‖u‖
  have start' : (⟨p₀,f,g⟩ : Site V) = a p₀ := by
    have ht : p₀.time zeroTick = zeroTick := by
      apply Subtype.ext
      simp only [Frame.time, zeroTick, hp, mul_zero, add_zero]
    have hv : f = (a p₀).f := Subtype.ext (by
      change f.val = u (p₀.time zeroTick)
      rw [ht,start])
    exact congrArg (fun v => (⟨p₀,v,g⟩ : Site V)) hv
  refine ⟨range a, ⟨p₀,start'.symm⟩,M,?_,?_⟩
  · rintro _ ⟨p,rfl⟩
    rw [J.trace]
    exact p.view_bound u
  rintro _ ⟨p,rfl⟩ d hs
  let w := P.packet (a p) d u u
  obtain ⟨before,after⟩ := J.propagate f g u u u fixed hu p d
  refine ⟨w,?_,a (p.advance d),⟨_,rfl⟩,after.symm,?_,p.advance_budget d u hs⟩
  · have be : ∀ s : Tick, s.val ≤ d.τ → w s = (a p).p.view u s := before
    unfold Charts.solves
    rw [J.cutoff (a p) d _ _ _ _ be be]
    rfl
  · rw [J.cost,J.cost]
    exact p.advance_cost d (1+‖g.val‖) (by positivity)

#print axioms Frame.view_bound
#print axioms Frame.advance_cost
#print axioms Frame.advance_budget
#print axioms RestartLaws.sustained

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.CubeTransfer
end
