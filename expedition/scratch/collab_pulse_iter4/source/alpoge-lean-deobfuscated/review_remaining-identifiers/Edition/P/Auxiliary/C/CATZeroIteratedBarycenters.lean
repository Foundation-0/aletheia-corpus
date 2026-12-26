/- Reading edition
Proves complete CAT(0) projection bounds and wraps cube-diagonal, constant-speed
Busemann concavity, and random-walk 1/(n+1) bounds. Shows runningMean stays in convex
sets, commutes with isometries, and obeys distance and Pythagorean r^2/(n+1) bounds.
-/

module

public import P.Auxiliary.C.CATZeroProjectionsAndBarycentersPart2
import P.Auxiliary.C.CATZeroBooleanCubeDiagonalBound
import P.Auxiliary.C.CATZeroRandomBarycenters
import P.Auxiliary.C.CATZeroGeodesicConcavity

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

namespace CompleteCATZeroSpace
variable {X : Type*} [MetricSpace X] [CompleteCATZeroSpace X]

private theorem dist_proj_sq_le_aux {K : Set X} (h : NonemptyClosedConvexSet K) (u y : X) :
    dist u (proj K y) ^ 2 ≤ dist u (proj K u) ^ 2 + dist u y ^ 2 := by
  have four := quadrilateral_inequality u (proj K u) (proj K y) y
  have angle := (proj_mem_and_pythagorean h y).2 _ (proj_mem h u)
  rw [dist_comm (proj K u) y, dist_comm (proj K u) (proj K y), dist_comm (proj K y) y, dist_comm y u] at four
  linarith

theorem cube_diagonal_sum_le_edges (q : ℕ) (x : (Fin q → Bool) → X) :
    ∑ s, dist (x s) (x fun i => !s i) ^ 2 ≤
      ∑ s, ∑ i, dist (x s) (x (Function.update s i (!s i))) ^ 2 := cubeDiagonalSum_le_cubeEdgeSum x
theorem avg_dist_sq_runningMean_proj_le {G : Type} [Group G] [Fintype G] [MulAction G X] [IsIsometricSMul G X] (y : X) (n : ℕ) :
    (∑ g : Fin (n + 1) → G, dist (runningMean (fun k => if h : k < n + 1 then g ⟨k, h⟩ • y else y) n)
      (proj (MulAction.fixedPoints G X) y) ^ 2) / (Fintype.card G : ℝ) ^ (n + 1)
      ≤ dist y (proj (MulAction.fixedPoints G X) y) ^ 2 / (n + 1) := avg_dist_sq_randomWalkMean_le y n
theorem dist_proj_inter_sq_le {r : Type} [DecidableEq r] {K : Finset r → Set X} (h : ProjectionCompatibleFamily K)
    (y : X) (S T : Finset r) :
    dist y (proj (K (S ∩ T)) y) ^ 2 ≤ dist y (proj (K S) y) ^ 2 + dist y (proj (K T) y) ^ 2 := by
  have mem := h.proj_mem S T _ (proj_mem (h.cc T) y)
  exact (pow_le_pow_left₀ dist_nonneg (dist_proj_le (h.cc _) y mem) 2).trans (dist_proj_sq_le_aux (h.cc S) y _)
theorem geodesicConcave_busemannSlope {γ : ℝ≥0 → X} {c : ℝ} (h : isConstSpeedGeodesic γ c) : isGeodesicConcave (busemannSlope γ) :=
    h.geodesicConcave_limit
theorem dist_proj_sq_le {K : Set X} (h : NonemptyClosedConvexSet K) (u y : X) :
    dist u (proj K y) ^ 2 ≤ dist u (proj K u) ^ 2 + dist u y ^ 2 := dist_proj_sq_le_aux h u y
theorem dist_iterMean_le {x y : ℕ → X} {r : ℝ} (n : ℕ) (h : ∀ i ≤ n, dist (x i) (y i) ≤ r) :
    dist (runningMean x n) (runningMean y n) ≤ r := by
  induction n with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    have hα := inv_add_two_mem_Icc n
    have hScaledIH := mul_le_mul_of_nonneg_left (ih fun i hi => h i (hi.trans n.le_succ)) (sub_nonneg.2 hα.2)
    have new := mul_le_mul_of_nonneg_left (h _ le_rfl) hα.1
    refine (dist_geodesic_le _ _ _ _ hα).trans ?_
    linarith
theorem iterMean_mem_convex {K : Set X} (hK : isGeodesicConvex K) {x : ℕ → X} (n : ℕ) (h : ∀ i ≤ n, x i ∈ K) :
    runningMean x n ∈ K := by
  induction n with
  | zero => exact h 0 le_rfl
  | succ n ih => exact hK _ (ih fun i hi => h i (hi.trans n.le_succ)) _ (h _ le_rfl) _ (inv_add_two_mem_Icc n)
theorem isometry_iterMean {Y : Type*} [MetricSpace Y] [CompleteCATZeroSpace Y] {f : X → Y} (hf : Isometry f) (x : ℕ → X) (n : ℕ) :
    f (runningMean x n) = runningMean (fun i => f (x i)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterMean_succ, iterMean_succ, isometry_map_geodesic hf _ _ (inv_add_two_mem_Icc n), ih]
theorem dist_iterMean_sq_le_div {x : ℕ → X} {p : X} {r : ℝ} (n : ℕ) (hr : ∀ i ≤ n, dist (x i) p ≤ r)
    (h : ∀ i < n, dist (runningMean x i) p ^ 2 + dist p (x (i + 1)) ^ 2 ≤ dist (runningMean x i) (x (i + 1)) ^ 2) :
    dist (runningMean x n) p ^ 2 ≤ r ^ 2 / (n + 1) := by
  induction n with
  | zero => simpa [runningMean] using pow_le_pow_left₀ dist_nonneg (hr 0 le_rfl) 2
  | succ n ih =>
    refine recursive_bound_step n (ih (fun i hi => hr i (hi.trans n.le_succ)) fun i hi => h i (hi.trans n.lt_succ_self)) ?_
    refine (dist_geodesic_sq_le (inv_add_two_mem_Icc n) (h n n.lt_succ_self)).trans ?_
    gcongr
    exact hr _ le_rfl
end CompleteCATZeroSpace

end AuxiliaryTheory
