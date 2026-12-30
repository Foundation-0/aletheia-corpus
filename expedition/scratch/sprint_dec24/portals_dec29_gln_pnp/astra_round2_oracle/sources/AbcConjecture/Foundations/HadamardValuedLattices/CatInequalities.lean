module

public import AbcConjecture.Foundations.HadamardValuedLattices.ProjectionLemmas
import AbcConjecture.Foundations.HadamardValuedLattices.CatInequalities.Enflo
import AbcConjecture.Foundations.HadamardValuedLattices.CatInequalities.InductiveMean
import AbcConjecture.Foundations.HadamardValuedLattices.CatInequalities.Busemann

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
universe u

namespace Hadamard
variable {X : Type*} [MetricSpace X] [Hadamard X]

private theorem dist_proj_sq_le_aux {K : Set X} (h : IsClosedConvexNonempty K) (u y : X) :
    dist u (proj K y) ^ 2 ≤ dist u (proj K u) ^ 2 + dist u y ^ 2 := by
  have four := four_point u (proj K u) (proj K y) y
  have angle := (proj_spec h y).2 _ (proj_mem h u)
  rw [dist_comm (proj K u) y, dist_comm (proj K u) (proj K y), dist_comm (proj K y) y, dist_comm y u] at four
  linarith

theorem enflo_cube_inequality (q : ℕ) (x : (Fin q → Bool) → X) :
    ∑ s, dist (x s) (x fun i => !s i) ^ 2 ≤
      ∑ s, ∑ i, dist (x s) (x (Function.update s i (!s i))) ^ 2 := cubeDiag_le_cubeEdge x
theorem sturm {G : Type} [Group G] [Fintype G] [MulAction G X] [IsIsometricSMul G X] (y : X) (n : ℕ) :
    (∑ g : Fin (n + 1) → G, dist (indMean (fun k => if h : k < n + 1 then g ⟨k, h⟩ • y else y) n)
      (proj (MulAction.fixedPoints G X) y) ^ 2) / (Fintype.card G : ℝ) ^ (n + 1)
      ≤ dist y (proj (MulAction.fixedPoints G X) y) ^ 2 / (n + 1) := sum_dist_orbitMean_sq_le y n
theorem efron_stein_inequality {r : Type} [DecidableEq r] {K : Finset r → Set X} (h : Commuting K) (y : X) (S T : Finset r) :
    dist y (proj (K (S ∩ T)) y) ^ 2 ≤ dist y (proj (K S) y) ^ 2 + dist y (proj (K T) y) ^ 2 := by
  have mem := h.proj_mem S T _ (proj_mem (h.cc T) y)
  exact (pow_le_pow_left₀ dist_nonneg (dist_proj_le (h.cc _) y mem) 2).trans (dist_proj_sq_le_aux (h.cc S) y _)
theorem gconcave_busemann {γ : ℝ≥0 → X} {c : ℝ} (h : IsRay γ c) : GConcave (auxiliaryFunction₃ γ) := h.geodesicConcave_busemann
theorem dist_proj_sq_le {K : Set X} (h : IsClosedConvexNonempty K) (u y : X) :
    dist u (proj K y) ^ 2 ≤ dist u (proj K u) ^ 2 + dist u y ^ 2 := dist_proj_sq_le_aux h u y
theorem dist_indMean_le {x y : ℕ → X} {r : ℝ} (n : ℕ) (h : ∀ i ≤ n, dist (x i) (y i) ≤ r) :
    dist (indMean x n) (indMean y n) ≤ r := by
  induction n with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    have hα := meanStep_mem n
    have old := mul_le_mul_of_nonneg_left (ih fun i hi => h i (hi.trans n.le_succ)) (sub_nonneg.2 hα.2)
    have new := mul_le_mul_of_nonneg_left (h _ le_rfl) hα.1
    refine (dist_geo_geo _ _ _ _ hα).trans ?_
    linarith
theorem indMean_mem {K : Set X} (hK : GConvex K) {x : ℕ → X} (n : ℕ) (h : ∀ i ≤ n, x i ∈ K) :
    indMean x n ∈ K := by
  induction n with
  | zero => exact h 0 le_rfl
  | succ n ih => exact hK _ (ih fun i hi => h i (hi.trans n.le_succ)) _ (h _ le_rfl) _ (meanStep_mem n)
theorem map_indMean {Y : Type*} [MetricSpace Y] [Hadamard Y] {f : X → Y} (hf : Isometry f) (x : ℕ → X) (n : ℕ) :
    f (indMean x n) = indMean (fun i => f (x i)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [indMean_succ, indMean_succ, isometry_geo hf _ _ (meanStep_mem n), ih]
theorem indMean_sq_le {x : ℕ → X} {p : X} {r : ℝ} (n : ℕ) (hr : ∀ i ≤ n, dist (x i) p ≤ r)
    (h : ∀ i < n, dist (indMean x i) p ^ 2 + dist p (x (i + 1)) ^ 2 ≤ dist (indMean x i) (x (i + 1)) ^ 2) :
    dist (indMean x n) p ^ 2 ≤ r ^ 2 / (n + 1) := by
  induction n with
  | zero => simpa [indMean] using pow_le_pow_left₀ dist_nonneg (hr 0 le_rfl) 2
  | succ n ih =>
    refine meanStep_bound n (ih (fun i hi => hr i (hi.trans n.le_succ)) fun i hi => h i (hi.trans n.lt_succ_self)) ?_
    refine (dist_geo_sq_le_of_obtuse (meanStep_mem n) (h n n.lt_succ_self)).trans ?_
    gcongr
    exact hr _ le_rfl
end Hadamard

end AbcFoundations
