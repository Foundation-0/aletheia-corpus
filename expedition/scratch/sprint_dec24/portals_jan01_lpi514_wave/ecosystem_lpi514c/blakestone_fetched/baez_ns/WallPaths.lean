import UniformReturn
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Stopping the nonlinear input and extracting the next free path

Use the actual real divergence-free L⁴ space, heat flows, stress kernel
and restarting map in the OpenAI release. A stopped path solves the
equation up to the comparison time and continues linearly thereafter.
-/

open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

noncomputable section
namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.CubeTransfer
open scoped Analysis.NormEstimates.FastNormed Analysis.VectorCalculus.FastVector
  Analysis.HeatKernel.FastLp Analysis.Fourier.WeightedSobolev.FastSob FastSpace
open Set Filter Topology _root_.MeasureTheory

abbrev Tick := Icc (0:ℝ) 1
abbrev Path4 := C(Tick, E)

def zeroTick : Tick := ⟨0, le_rfl, zero_le_one⟩

def freeHeat (f : E) : Path4 :=
  ⟨fun t => heatE t.val f, (continuousOn_heatE_apply f).comp_continuous
    continuous_subtype_val (fun t => t.property.1)⟩

theorem freeHeat_zero (f : E) : freeHeat f zeroTick = f := heatE_zero f

theorem freeHeat_dist (f g : E) : dist (freeHeat f) (freeHeat g) ≤ dist f g := by
  rw [dist_eq_norm, dist_eq_norm]
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro t
  change ‖heatE t.val f - heatE t.val g‖ ≤ _
  rw [← map_sub]
  exact ((heatE t.val).le_opNorm _).trans ((mul_le_mul_of_nonneg_right
    (norm_heatE_le_one t.property.1) (norm_nonneg _)).trans_eq (one_mul _))

/-- A possible zoom from an interior restart. -/
structure Step where
  τ : ℝ
  z : R3
  r : ℝ
  lo : 1/4 ≤ τ
  hi : τ ≤ 3/4
  center : ‖z‖ ≤ 1
  pos : 0 < r
  small : r ≤ 1/4

namespace Step

theorem nonneg (d : Step) : 0 ≤ d.τ := by linarith [d.lo]

def clock (d : Step) (t : Tick) : Tick :=
  ⟨d.τ+d.r^2*t.val, by
    constructor
    · exact add_nonneg d.nonneg (mul_nonneg (sq_nonneg _) t.property.1)
    have e := mul_le_mul_of_nonneg_left t.property.2 (sq_nonneg d.r)
    nlinarith [d.pos, d.small, d.hi]⟩

def extract (d : Step) (u : Path4) : Path4 :=
  ⟨fun t => dilate d.r (translate d.z (u (d.clock t))), by
    have h : Continuous d.clock :=
      Continuous.subtype_mk (by fun_prop : Continuous (fun t : Tick => d.τ+d.r^2*t.val)) _
    exact (dilate d.r).continuous.comp ((translate d.z).continuous.comp
      (u.continuous.comp h))⟩

theorem extract_dist (d : Step) (u v : Path4) :
    dist (d.extract u) (d.extract v) ≤ d.r^(1/4:ℝ) * dist u v := by
  rw [dist_eq_norm, dist_eq_norm]
  apply (ContinuousMap.norm_le _ (mul_nonneg (Real.rpow_nonneg d.pos.le _) (norm_nonneg _))).mpr
  intro t
  change ‖dilate d.r (translate d.z (u (d.clock t))) -
    dilate d.r (translate d.z (v (d.clock t)))‖ ≤ _
  rw [← map_sub, ← map_sub, norm_dilate d.pos.le, norm_translate]
  exact mul_le_mul_of_nonneg_left ((u-v).norm_coe_le_norm (d.clock t))
    (Real.rpow_nonneg d.pos.le _)

end Step

/-- Stop a regular trajectory at τ and let the Stokes heat propagate it. -/
def stopped (f : E) (τ : ℝ) (_ht : 0 ≤ τ) (hl : (τ:EReal) < life f) : Path4 :=
  ⟨fun t => if t.val ≤ τ then S t.val f else heatE (t.val-τ) (S τ f), by
    apply continuous_if_le continuous_subtype_val continuous_const
    · intro t ht
      have e : (t.val:EReal) < life f := lt_of_le_of_lt (EReal.coe_le_coe ht) hl
      exact ((FlowTheory.continuousAt_S e).comp
        (f := fun t : Tick => (t.val, f)) (by fun_prop)).continuousWithinAt
    · exact (continuousOn_heatE_apply (S τ f)).comp
        ((continuous_subtype_val.sub continuous_const).continuousOn)
          (fun x (h : τ ≤ x.val) => (show 0 ≤ x.val-τ from sub_nonneg.mpr h))
    · intro t he
      rw [he, sub_self, heatE_zero]⟩

theorem stopped_eval (f : E) {τ : ℝ} (ht : 0 ≤ τ) (hl : (τ:EReal) < life f) (t : Tick) :
    stopped f τ ht hl t = heatE (t.val-min t.val τ) (S (min t.val τ) f) := by
  change (if t.val ≤ τ then S t.val f else heatE (t.val-τ) (S τ f)) = _
  split
  next h => rw [min_eq_left h, sub_self, heatE_zero]
  next h => rw [min_eq_right (le_of_not_ge h)]

/-- Fixed-path formula used to state the stress convergence hypothesis.
The input o is only used on [0,τ]. -/
def FixedStress (τ : ℝ) (o : ℝ → E) (v : Path4) : Prop :=
  ∀ t : Tick, let b := min t.val τ; v t = heatE (t.val-b) (∫ s in (0:ℝ)..b,
                (-stokesE (b-s)) (outerE (o s) (o s)))

theorem stopped_formula (f : E) {τ : ℝ} (ht : 0 ≤ τ) (hl : (τ:EReal) < life f) :
    FixedStress τ (fun s => S s f) (stopped f τ ht hl - freeHeat f) := by
  intro t
  let b := min t.val τ
  have hb : 0 ≤ b := le_min t.property.1 ht
  have hbl : (b:EReal) < life f :=
    lt_of_le_of_lt (EReal.coe_le_coe (min_le_right _ _)) hl
  have eq : S b f = heatE b f + ∫ s in (0:ℝ)..b,
      (-stokesE (b-s)) (outerE (S s f) (S s f)) := by
    exact (FlowTheory.solves hbl).eqn (right_mem_Icc.mpr hb)
  change stopped f τ ht hl t - heatE t.val f =
    heatE (t.val-b) (∫ s in (0:ℝ)..b, (-stokesE (b-s)) (outerE (S s f) (S s f)))
  rw [stopped_eval, show min t.val τ = b from rfl, eq, map_add,
    heatE_heatE (sub_nonneg.mpr (min_le_left _ _)) hb, sub_add_cancel, add_sub_cancel_left]

theorem extract_stopped (d : Step) (f : E) (hl : (d.τ:EReal) < life f) :
    d.extract (stopped f d.τ d.nonneg hl) = freeHeat (restart d.τ d.z d.r f) := by
  apply ContinuousMap.ext
  intro t
  change dilate d.r (translate d.z (stopped f d.τ d.nonneg hl (d.clock t))) =
    heatE t.val (dilate d.r (translate d.z (S d.τ f)))
  have lo : d.τ ≤ (d.clock t).val :=
    le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) t.property.1)
  have gap : (d.clock t).val-d.τ = d.r^2*t.val := add_sub_cancel_left _ _
  rw [stopped_eval, min_eq_right lo, gap]
  have heat := heatE_action (p := (d.r, 1, 0)) t.property.1 d.pos
    (translate d.z (S d.τ f))
  exact (congrArg (dilate d.r) (heatE_translate
    (mul_nonneg (sq_nonneg _) t.property.1) d.z (S d.τ f)).symm).trans heat.symm

#print axioms freeHeat_dist
#print axioms Step.extract_dist
#print axioms stopped_formula
#print axioms extract_stopped

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.CubeTransfer
end
