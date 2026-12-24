/- Reading edition
Unpacks proj_mem_and_pythagorean and barycenter_variance_le from choice and re-exports
MetricProjection lemmas into CompleteCATZeroSpace for projection stability, directed
limits, isometric bounded-orbit fixed points, and finite-orbit barycenters.
-/

module

public import P.Auxiliary.C.CATZeroProjectionsAndBarycenters
import P.Auxiliary.I.IsometricFixedPointsBoundedOrbits

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

namespace CompleteCATZeroSpace
variable {X : Type*} [MetricSpace X] [CompleteCATZeroSpace X]

theorem proj_mem_and_pythagorean {K : Set X} (h : NonemptyClosedConvexSet K) (x : X) :
    proj K x ∈ K ∧ ∀ y ∈ K, dist x (proj K x) ^ 2 + dist (proj K x) y ^ 2 ≤ dist x y ^ 2 :=
  (exists_projection K x).choose_spec h
theorem proj_mem {K : Set X} (h : NonemptyClosedConvexSet K) (x : X) : proj K x ∈ K := (proj_mem_and_pythagorean h x).1
theorem barycenter_variance_le [Nonempty X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h0 : ∀ i ∈ s, 0 ≤ w i)
    (h1 : ∑ i ∈ s, w i = 1) (z : X) : dist z (weightedBarycenter s w x) ^ 2 + ∑ i ∈ s, w i * dist (weightedBarycenter s w x) (x i) ^ 2 ≤
      ∑ i ∈ s, w i * dist z (x i) ^ 2 := (exists_weighted_barycenter s w x).choose_spec h0 h1 z
theorem dist_proj_le {K : Set X} (h : NonemptyClosedConvexSet K) (x : X) {y : X} (hy : y ∈ K) : dist x (proj K x) ≤ dist x y :=
  MetricProjection.dist_proj_le h x hy
theorem eq_proj_of_dist_le {K : Set X} (h : NonemptyClosedConvexSet K) {x p : X} (hp : p ∈ K) (hd : dist x p ≤ dist x (proj K x)) :
    p = proj K x :=
  MetricProjection.eq_proj_of_dist_le h hp hd
theorem proj_eq_self {K : Set X} (h : NonemptyClosedConvexSet K) {x : X} (hx : x ∈ K) : proj K x = x :=
  MetricProjection.proj_eq_self h hx
theorem proj_eq_of_subset_of_proj_mem {K K' : Set X} (h : NonemptyClosedConvexSet K) (h' : NonemptyClosedConvexSet K') (hs : K ⊆ K') {x : X}
    (hx : proj K' x ∈ K) : proj K x = proj K' x :=
  MetricProjection.proj_eq_of_subset_of_proj_mem h h' hs hx
theorem isometry_proj {Y : Type*} [MetricSpace Y] [CompleteCATZeroSpace Y] {f : X → Y} (hf : Isometry f) {K : Set X}
    (h : NonemptyClosedConvexSet K) (x : X) : f (proj K x) = proj (f '' K) (f x) :=
  MetricProjection.isometry_proj hf h x
theorem lipschitz_proj {K : Set X} (h : NonemptyClosedConvexSet K) : LipschitzWith 1 (proj K) :=
  MetricProjection.lipschitz_proj h
theorem exists_fixedPoint_of_bounded_orbit {G : Type*} [Group G] [MulAction G X] [IsIsometricSMul G X] (x : X) (r : ℝ)
    (h : ∀ g : G, dist (g • x) x ≤ r) : ∃ p, (∀ g : G, g • p = p) ∧ dist p x ≤ r :=
  MetricProjection.exists_fixedPoint_of_bounded_orbit x r h
theorem closedConvex_fixedPoints {G : Type*} [Group G] [MulAction G X] [IsIsometricSMul G X]
    (h : (MulAction.fixedPoints G X).Nonempty) : NonemptyClosedConvexSet (MulAction.fixedPoints G X) :=
  MetricProjection.closedConvex_fixedPoints h
theorem tendsto_proj_iInter {ι : Type*} [SemilatticeSup ι] [Nonempty ι] {K : ι → Set X} (h : ∀ n, NonemptyClosedConvexSet (K n))
    (hK : Antitone K) (ne : (⋂ n, K n).Nonempty) (x : X) :
    Tendsto (fun n => proj (K n) x) atTop (𝓝 (proj (⋂ n, K n) x)) :=
  MetricProjection.tendsto_proj_iInter h hK ne x
theorem closedConvex_and_tendsto_proj_closure_iUnion {ι : Type*} [SemilatticeSup ι] [Nonempty ι] {K : ι → Set X} (h : ∀ n, NonemptyClosedConvexSet (K n))
    (hK : Monotone K) (x : X) : NonemptyClosedConvexSet (closure (⋃ n, K n)) ∧
      Tendsto (fun n => proj (K n) x) atTop (𝓝 (proj (closure (⋃ n, K n)) x)) :=
  ⟨MetricProjection.closedConvex_closure_iUnion h hK, MetricProjection.tendsto_proj_closure_iUnion h hK x⟩
theorem exists_fixedPoint_mem_of_orbit_subset {G : Type*} [Group G] [MulAction G X] [IsIsometricSMul G X] {K :
    Set X} (hK : NonemptyClosedConvexSet K)
    (x : X) (r : ℝ) (hx : ∀ g : G, g • x ∈ K) (h : ∀ g : G, dist (g • x) x ≤ r) :
    ∃ p ∈ K, (∀ g : G, g • p = p) ∧ dist p x ≤ r :=
  MetricProjection.exists_fixedPoint_mem_of_orbit_subset hK x r hx h
section WeightedSums
variable [Nonempty X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h0 : ∀ i ∈ s, 0 ≤ w i)
  (h1 : ∑ i ∈ s, w i = 1)
include h0 h1
theorem barycenter_mem {K : Set X} (hK : NonemptyClosedConvexSet K) (hx : ∀ i ∈ s, x i ∈ K) : weightedBarycenter s w x ∈ K :=
  MetricProjection.barycenter_mem s w x h0 h1 hK hx
theorem isometry_barycenter {Y : Type*} [MetricSpace Y] [CompleteCATZeroSpace Y] [Nonempty Y] {f : X → Y} (hf : Isometry f) :
    f (weightedBarycenter s w x) = weightedBarycenter s w fun i => f (x i) :=
  MetricProjection.isometry_barycenter s w x h0 h1 hf
theorem dist_barycenter_le (y : ι → X) : dist (weightedBarycenter s w x) (weightedBarycenter s w y) ≤ ∑ i ∈ s, w i * dist (x i) (y i) :=
  MetricProjection.dist_barycenter_le s w x h0 h1 y
theorem barycenter_reindex {κ : Type*} (t : Finset κ) (e : κ ≃ ι) (he : ∀ k, k ∈ t ↔ e k ∈ s) :
    weightedBarycenter t (fun k => w (e k)) (fun k => x (e k)) = weightedBarycenter s w x :=
  MetricProjection.barycenter_reindex s w x h0 h1 t e he
end WeightedSums
theorem orbit_barycenter_eq_proj_fixedPoints [Nonempty X] {G : Type*} [Group G] [Fintype G] [MulAction G X]
    [IsIsometricSMul G X] (y : X) :
    weightedBarycenter Finset.univ (fun _ : G => (1 / Fintype.card G : ℝ)) (fun g => g • y) =
      proj (MulAction.fixedPoints G X) y :=
  MetricProjection.orbit_barycenter_eq_proj_fixedPoints y
end CompleteCATZeroSpace

end AuxiliaryTheory
