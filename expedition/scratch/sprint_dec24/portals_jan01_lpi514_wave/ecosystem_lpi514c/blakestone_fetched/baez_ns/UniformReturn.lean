import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Realization.Basins
import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.TrackingTheory
import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.BasinTheory

/-!
# Uniform return in the coordinates of Hypothesis 1.2

The code uses OpenAI's own E, lifespan, mild flow and restart.  No replacement
flow or opaque predicate for the PDE is introduced. The first lemma works
for any stable class, and the second file supplies a class using Paper V.
-/

open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

noncomputable section
namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles
open scoped Analysis.NormEstimates.FastNormed Analysis.VectorCalculus.FastVector
  Analysis.HeatKernel.FastLp Analysis.Fourier.WeightedSobolev.FastSob FastSpace
open Set Filter Topology _root_.MeasureTheory

namespace CubeTransfer

/-- Two checks on how the ambient space and restart are interpreted. -/
theorem dense_smooth_launches : Dense (incl '' {f : H | f.IsTest}) :=
  denseRange_incl.dense_image incl.continuous dense_test

theorem restart_formula (f : E) (t : ℝ) (z : R3) (r : ℝ) :
    (restart t z r f).val =ᵐ[volume] fun x => r • (S t f).val (z + r • x) := by
  have he : (S t f).val =ᵐ[volume] (S t f).val := Filter.EventuallyEq.rfl
  exact (dilate_rep r (translate_rep z he)).trans
    (Eventually.of_forall fun x => by dsimp only; rw [add_comm])

/-- An actual mild solution from its initial time, on each closed regular
    interval. The Volterra equality is also written out explicitly. -/
theorem mild_path {f : E} {T : ℝ} (hl : (T : EReal) ≤ life f) :
    S 0 f = f ∧ ContinuousOn (fun t => S t f) (Ico 0 T) ∧
    ∀ t : ℝ, 0 ≤ t → t < T → Solves f t (fun s => S s f) ∧
      S t f = heatE t f + ∫ s in (0 : ℝ)..t,
        (-stokesE (t - s)) (outerE (S s f) (S s f)) := by
  refine ⟨FlowTheory.S_zero f, ?_, ?_⟩
  · intro t ht
    exact ((FlowTheory.continuousAt_S ((EReal.coe_lt_coe ht.2).trans_le hl)).comp
      (f := fun x : ℝ => (x, f)) (by fun_prop)).continuousWithinAt
  · intro t ht htT
    have hs := FlowTheory.solves ((EReal.coe_lt_coe htT).trans_le hl)
    exact ⟨hs, hs.eqn (right_mem_Icc.mpr ht)⟩

/-- Quantitative version of Hypothesis 1.2 in the companion paper. -/
def UniformReturn (K : Set E) : Prop :=
  K.Nonempty ∧ IsCompact K ∧ (0 : E) ∉ K ∧
    ∃ δ > (0 : ℝ), ∃ B ≥ (1 : ℝ),
      Tendsto (fun r : ℝ => B * Real.exp (Real.log r / B)) (𝓝[>] 0) (𝓝 0) ∧
      ∀ f : E, Metric.infDist f K ≤ δ →
        ∃ T : ℝ, ∃ z : R3, 3/8 < T ∧ T < 5/8 ∧ ‖z‖ ≤ 1 ∧ life f = (T : EReal) ∧
          ∀ r : ℝ, 0 < r → r ≤ Real.exp (-B) →
            0 ≤ T - r^2/2 ∧
            Metric.infDist (restart (T - r^2/2) z r f) K ≤ B * Real.exp (Real.log r / B)

theorem uniform_of_stable {P : ProfileClass} (stable : P.Stable) : UniformReturn P.poses := by
  refine ⟨P.nonempty, P.compact, fun h => (P.returning h).ne_zero rfl, ?_⟩
  let L : Set Settings := (fun y : E => ((1/2 : ℝ), (0 : R3), y)) '' P.poses
  have hc : IsCompact L := P.compact.image (by fun_prop)
  have hs : L ⊆ P.settings := by
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨by norm_num [mem_Ioi], mem_univ _, hy⟩
  obtain ⟨d, hd, B, fit⟩ := BasinTheory.fit stable hc hs (ε := 1/8) (by norm_num)
  have lift (y : E) (hy : y ∈ P.poses) (f : E) (hf : dist f y < d) :
      f ∈ P.basinE ∧ TracksWith B f (settingsMap f) ∧
        settingsError (settingsMap f) (1/2,0,y) < 1/8 := by
    have mem : ((1/2 : ℝ), (0 : R3), y) ∈ L := ⟨y, hy, rfl⟩
    obtain ⟨hb, ht, he, _⟩ := fit _ mem f
      (by rw [slice_centered (P.returning hy)]; exact Metric.mem_ball.mpr hf)
    exact ⟨hb, ht, he⟩
  obtain ⟨y₀, hy₀⟩ := P.nonempty
  have hB := (lift y₀ hy₀ y₀ (by simpa only [dist_self] using hd)).2.1.one_le
  have pos : 0 < B := zero_lt_one.trans_le hB
  refine ⟨d/2, half_pos hd, B, hB, ?_, ?_⟩
  · have hL := Real.tendsto_exp_atBot.comp (Real.tendsto_log_nhdsGT_zero.atBot_div_const pos)
    simpa only [Function.comp_def, mul_zero] using hL.const_mul B
  intro f hf
  obtain ⟨y, hy, heq⟩ := P.compact.exists_infDist_eq_dist P.nonempty f
  rw [heq] at hf
  obtain ⟨hb, ht, he⟩ := lift y hy f (hf.trans_lt (half_lt_self hd))
  have hp := (P.settingsMap_mem hb).2.2
  have hdpose : 0 ≤ poseDist (settingsMap f).2.2 y :=
    dist_nonneg.trans (dist_le_poseDist ht.pose (P.returning hy))
  change dist (settingsMap f).1 (1/2 : ℝ) + dist (settingsMap f).2.1 0 +
      poseDist (settingsMap f).2.2 y < 1/8 at he
  rw [Real.dist_eq, dist_zero_right] at he
  have habs : |(settingsMap f).1 - 1/2| < 1/8 := by
    linarith [norm_nonneg (settingsMap f).2.1]
  have hz : ‖(settingsMap f).2.1‖ ≤ 1 := by
    linarith [abs_nonneg ((settingsMap f).1 - 1/2)]
  obtain ⟨hl,hu⟩ := abs_lt.mp habs
  refine ⟨(settingsMap f).1,(settingsMap f).2.1,by linarith,by linarith,hz,
    (P.tracks hb).recognize.1,?_⟩
  intro r hr hrB
  have htick : B ≤ -Real.log r := by
    linarith [(Real.log_le_iff_le_exp hr).mpr hrB]
  have start := ht.starts _ htick
  have bound := ht.bound _ htick
  rw [neg_neg,Real.exp_log hr] at start
  refine ⟨start, (Metric.infDist_le_dist_of_mem (P.F_mem hp (-Real.log r))).trans ?_⟩
  simpa only [restart, zoom, neg_neg, Real.exp_log hr] using bound

#print axioms dense_smooth_launches
#print axioms restart_formula
#print axioms mild_path
#print axioms uniform_of_stable
end CubeTransfer
end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles
end
