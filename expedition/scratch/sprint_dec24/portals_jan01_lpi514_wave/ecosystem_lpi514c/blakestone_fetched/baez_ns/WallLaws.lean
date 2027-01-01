import WallPaths
import WallComparison
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Explicit hypotheses for the abstract no-slip transfer

The only limiting nonlinear flow here is the whole-space flow in the
OpenAI release. The approximation assumptions concern free paths, linear
responses, and bounded bilinear maps tested on arbitrary prescribed paths.
Neither a nonlinear convergence theorem for the approximants, nor any
singular flow on them, occurs in those assumptions.
-/

open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

noncomputable section
namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.CubeTransfer
open scoped Analysis.NormEstimates.FastNormed Analysis.VectorCalculus.FastVector
  Analysis.HeatKernel.FastLp Analysis.Fourier.WeightedSobolev.FastSob FastSpace
open Set Filter Topology _root_.MeasureTheory

open WallComparison

/-- Stage data consist of a free path, the response to the external
force stopped at τ, and the bilinear stress operator stopped at τ.
The dimensionless error controls both the reciprocal distance to the
walls in rescaled coordinates and the size of the rescaled force. -/
structure Charts (A : Type*) where
  error : A → ℝ
  free : A → Path4
  force : A → ℝ → Path4
  stress : A → ℝ → Path4 →ₗ[ℝ] Path4 →ₗ[ℝ] Path4

variable {A : Type*}

namespace Charts

def recedes (m : Charts A) (a : ℕ → A) : Prop :=
  Tendsto (fun n => m.error (a n)) atTop (𝓝 0)

def solves (m : Charts A) (a : A) (τ : ℝ) (u : Path4) : Prop :=
  m.free a + m.force a τ + m.stress a τ u u = u

/-- A bound on the free path, with a named pose. -/
def nearPose (m : Charts A) (K : Set E) (δ : ℝ) (a : A) : Prop :=
  ∃ Y ∈ K, dist (m.free a) (freeHeat Y) ≤ δ

/-- This definition expresses a necessary property of a regular flow on
a full normalized time interval. At each admissible shorter scale, stop
the stress and force at the chosen time, extract the next free path,
and charge its time-zero norm to the new scale. The budget in the cube
is a physical L⁴ bound times the fourth root of the length, divided by
the viscosity. -/
def sustained (m : Charts A) (root : A) : Prop :=
  ∃ S : Set A, root ∈ S ∧ ∃ budget : A → ℝ,
    (∀ a ∈ S, ‖m.free a zeroTick‖ ≤ budget a) ∧
    ∀ a ∈ S, ∀ d : Step, d.r^(1/4:ℝ) ≤ 1/20 →
      ∃ u : Path4, m.solves a d.τ u ∧ ∃ b ∈ S,
        m.free b = d.extract u ∧ m.error b ≤ m.error a ∧ budget b ≤ budget a/2

end Charts

/-- Linear compactness and stress assumptions. q stands for the local
observations (an evaluation at positive time followed by restriction to
a ball, in the application). The last three fields test bilinear maps,
not the solution operators of a nonlinear PDE. -/
structure WallLaws {ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (m : Charts A) (q : ι → Path4 →ₗ[ℝ] F) (C : ℝ) : Prop where
  nonnegative : ∀ a, 0 ≤ m.error a
  Cpos : 0 ≤ C
  tests : ∀ i x, ‖q i x‖ ≤ ‖x‖
  size : ∀ a (d : Step) x y, ‖m.stress a d.τ x y‖ ≤ C * ‖x‖ * ‖y‖
  reweight : ∀ M : ℝ, 0 ≤ M → ∃ D : Path4 ≃L[ℝ] Path4, ∃ c : ℝ, 0 ≤ c ∧ 4*c*M ≤ 1 ∧
    ∀ a (d : Step) x y,
      ‖D (m.stress a d.τ x y)‖ ≤ c * ‖D x‖ * ‖y‖ ∧
      ‖D (m.stress a d.τ x y)‖ ≤ c * ‖x‖ * ‖D y‖
  compact_free : ∀ (a : ℕ → A), m.recedes a → ∀ (Y : E) (δ : ℝ), 0 < δ →
    (∀ n, dist (m.free (a n)) (freeHeat Y) ≤ δ) →
    ∃ f : E, dist f Y ≤ δ ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      LocallyZero q (fun n => m.free (a (φ n)) - freeHeat f)
  source : ∀ (a : ℕ → A), m.recedes a → ∀ d : Step,
    Tendsto (fun n => m.force (a n) d.τ) atTop (𝓝 0)
  fixed : ∀ (a : ℕ → A), m.recedes a → ∀ (d : Step) (o : ℝ → E) (u v : Path4),
    ContinuousOn o (Icc 0 d.τ) →
    (∀ t : Tick, t.val ≤ d.τ → u t = o t.val) → FixedStress d.τ o v →
    Tendsto (fun n => m.stress (a n) d.τ u u) atTop (𝓝 v)
  local_square : ∀ (a : ℕ → A), m.recedes a → ∀ (d : Step) (v : ℕ → Path4),
    (∃ M : ℝ, ∀ n, ‖v n‖ ≤ M) → LocallyZero q v →
    LocallyZero q (fun n => m.stress (a n) d.τ (v n) (v n))
  cross : ∀ (a : ℕ → A), m.recedes a → ∀ (d : Step) (v : ℕ → Path4),
    (∃ M : ℝ, ∀ n, ‖v n‖ ≤ M) → LocallyZero q v → ∀ u : Path4,
    Tendsto (fun n => m.stress (a n) d.τ u (v n)) atTop (𝓝 0) ∧
    Tendsto (fun n => m.stress (a n) d.τ (v n) u) atTop (𝓝 0)

variable {ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {m : Charts A} {q : ι → Path4 →ₗ[ℝ] F} {C : ℝ}

theorem WallLaws.uniqueness (L : WallLaws m q C) (a : A) (d : Step) (x y : Path4)
    (hx : m.solves a d.τ x) (hy : m.solves a d.τ y) : x = y := by
  let M := ‖x‖ + ‖y‖
  obtain ⟨D,c,hc,hs,b⟩ := L.reweight M (by unfold M; positivity)
  have bd := weighted_difference (m.stress a d.τ) D c M hc hs
    (fun v w => (b a d v w).1) (fun v w => (b a d v w).2)
    x y (le_add_of_nonneg_right (norm_nonneg y)) (le_add_of_nonneg_left (norm_nonneg x))
  unfold Charts.solves at hx hy
  have h : m.stress a d.τ x x - m.stress a d.τ y y = x-y := by
    simpa only [add_sub_add_left_eq_sub] using congrArg₂ (· - ·) hx hy
  rw [h] at bd
  have e : D (x-y) = 0 := norm_eq_zero.mp (by linarith [norm_nonneg (D (x-y))])
  exact sub_eq_zero.mp (D.injective (e.trans (map_zero D).symm))

set_option maxHeartbeats 1500000 in
theorem WallLaws.comparison (L : WallLaws m q C)
    (a : ℕ → A) (ha : m.recedes a)
    (δ : ℝ) (hd : 0 < δ) (hs : 12*C*δ ≤ 1/2)
    (f : E) (hr : ∀ n, ‖m.free (a n) - freeHeat f‖ ≤ 3*δ)
    (weak : LocallyZero q (fun n => m.free (a n) - freeHeat f))
    (d : Step) (hl : (d.τ:EReal) < life f) :
    ∀ᶠ n in atTop, ∃ u : Path4, m.solves (a n) d.τ u ∧
      ‖u - stopped f d.τ d.nonneg hl‖ ≤ 7*δ := by
  let U := stopped f d.τ d.nonneg hl
  let B := fun n => m.stress (a n) d.τ
  have co : ContinuousOn (fun s => S s f) (Icc 0 d.τ) := by
    intro s ht
    have h : (s:EReal) < life f := lt_of_le_of_lt (EReal.coe_le_coe ht.2) hl
    exact ((FlowTheory.continuousAt_S h).comp
      (f := fun t : ℝ => (t, f)) (by fun_prop)).continuousWithinAt
  have ini (t : Tick) (ht : t.val ≤ d.τ) : U t = S t.val f := by
    change (if t.val ≤ d.τ then S t.val f else heatE _ _) = _
    rw [ite_eq_left ht]
  have pure := L.fixed a ha d (fun s => S s f) U _ co ini
    (stopped_formula f d.nonneg hl)
  obtain ⟨D,c,hc,small,b⟩ := L.reweight (‖U‖ + 7*δ) (by positivity)
  have limit := WallComparison.transfer q L.tests B (freeHeat f) U
    (fun n => m.force (a n) d.τ) (fun n => m.free (a n) - freeHeat f)
    C δ L.Cpos hd hs (fun n => L.size (a n) d) hr weak
    (fun v hv => L.local_square a ha d v ⟨_, hv⟩)
    (L.source a ha d) pure (fun v hv hw => L.cross a ha d v ⟨_, hv⟩ hw U)
    D (fun n => weighted_difference (B n) D c _ hc small
      (fun x y => (b (a n) d x y).1) (fun x y => (b (a n) d x y).2))
  have hE (n : ℕ) : freeHeat f + (m.free (a n) - freeHeat f) = m.free (a n) := by abel
  simpa only [Charts.solves, B, U, hE] using limit

#print axioms WallLaws.uniqueness
#print axioms WallLaws.comparison

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.CubeTransfer
end
