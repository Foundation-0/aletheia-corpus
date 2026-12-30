module

public import AbcConjecture.Foundations.HadamardValuedLattices.Projection
import AbcConjecture.Foundations.HadamardValuedLattices.Barycenters.FixedPoints

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
universe u

namespace Hadamard
variable {X : Type*} [MetricSpace X] [Hadamard X]

theorem proj_spec {K : Set X} (h : IsClosedConvexNonempty K) (x : X) :
    proj K x ∈ K ∧ ∀ y ∈ K, dist x (proj K x) ^ 2 + dist (proj K x) y ^ 2 ≤ dist x y ^ 2 :=
  (exists_proj K x).choose_spec h
theorem proj_mem {K : Set X} (h : IsClosedConvexNonempty K) (x : X) : proj K x ∈ K := (proj_spec h x).1
theorem bary_spec [Nonempty X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h0 : ∀ i ∈ s, 0 ≤ w i)
    (h1 : ∑ i ∈ s, w i = 1) (z : X) : dist z (bary s w x) ^ 2 + ∑ i ∈ s, w i * dist (bary s w x) (x i) ^ 2 ≤
      ∑ i ∈ s, w i * dist z (x i) ^ 2 := (exists_bary s w x).choose_spec h0 h1 z
theorem dist_proj_le {K : Set X} (h : IsClosedConvexNonempty K) (x : X) {y : X} (hy : y ∈ K) : dist x (proj K x) ≤ dist x y :=
  Barycenters.dist_proj_le h x hy
theorem proj_unique {K : Set X} (h : IsClosedConvexNonempty K) {x p : X} (hp : p ∈ K) (hd : dist x p ≤ dist x (proj K x)) :
    p = proj K x :=
  Barycenters.proj_unique h hp hd
theorem proj_eq_self {K : Set X} (h : IsClosedConvexNonempty K) {x : X} (hx : x ∈ K) : proj K x = x :=
  Barycenters.proj_eq_self h hx
theorem proj_eq_of_subset {K K' : Set X} (h : IsClosedConvexNonempty K) (h' : IsClosedConvexNonempty K') (hs : K ⊆ K') {x : X}
    (hx : proj K' x ∈ K) : proj K x = proj K' x :=
  Barycenters.proj_eq_of_subset h h' hs hx
theorem map_proj {Y : Type*} [MetricSpace Y] [Hadamard Y] {f : X → Y} (hf : Isometry f) {K : Set X}
    (h : IsClosedConvexNonempty K) (x : X) : f (proj K x) = proj (f '' K) (f x) :=
  Barycenters.map_proj hf h x
theorem proj_lip {K : Set X} (h : IsClosedConvexNonempty K) : LipschitzWith 1 (proj K) :=
  Barycenters.proj_lip h
theorem exists_fixed {G : Type*} [Group G] [MulAction G X] [IsIsometricSMul G X] (x : X) (r : ℝ)
    (h : ∀ g : G, dist (g • x) x ≤ r) : ∃ p, (∀ g : G, g • p = p) ∧ dist p x ≤ r :=
  Barycenters.exists_fixed x r h
theorem cconv_fixed {G : Type*} [Group G] [MulAction G X] [IsIsometricSMul G X]
    (h : (MulAction.fixedPoints G X).Nonempty) : IsClosedConvexNonempty (MulAction.fixedPoints G X) :=
  Barycenters.cconv_fixed h
theorem tendsto_proj_iInter {ι : Type*} [SemilatticeSup ι] [Nonempty ι] {K : ι → Set X} (h : ∀ n, IsClosedConvexNonempty (K n))
    (hK : Antitone K) (ne : (⋂ n, K n).Nonempty) (x : X) :
    Tendsto (fun n => proj (K n) x) atTop (𝓝 (proj (⋂ n, K n) x)) :=
  Barycenters.tendsto_proj_iInter h hK ne x
theorem tendsto_proj_iUnion {ι : Type*} [SemilatticeSup ι] [Nonempty ι] {K : ι → Set X} (h : ∀ n, IsClosedConvexNonempty (K n))
    (hK : Monotone K) (x : X) : IsClosedConvexNonempty (closure (⋃ n, K n)) ∧
      Tendsto (fun n => proj (K n) x) atTop (𝓝 (proj (closure (⋃ n, K n)) x)) :=
  ⟨Barycenters.cconv_closure_iUnion h hK, Barycenters.tendsto_proj_iUnion h hK x⟩
theorem exists_fixed_mem {G : Type*} [Group G] [MulAction G X] [IsIsometricSMul G X] {K : Set X} (hK : IsClosedConvexNonempty K)
    (x : X) (r : ℝ) (hx : ∀ g : G, g • x ∈ K) (h : ∀ g : G, dist (g • x) x ≤ r) :
    ∃ p ∈ K, (∀ g : G, g • p = p) ∧ dist p x ≤ r :=
  Barycenters.exists_fixed_mem hK x r hx h
section Bary
variable [Nonempty X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h0 : ∀ i ∈ s, 0 ≤ w i)
  (h1 : ∑ i ∈ s, w i = 1)
include h0 h1
theorem bary_mem {K : Set X} (hK : IsClosedConvexNonempty K) (hx : ∀ i ∈ s, x i ∈ K) : bary s w x ∈ K :=
  Barycenters.bary_mem s w x h0 h1 hK hx
theorem map_bary {Y : Type*} [MetricSpace Y] [Hadamard Y] [Nonempty Y] {f : X → Y} (hf : Isometry f) :
    f (bary s w x) = bary s w fun i => f (x i) :=
  Barycenters.map_bary s w x h0 h1 hf
theorem dist_bary_bary (y : ι → X) : dist (bary s w x) (bary s w y) ≤ ∑ i ∈ s, w i * dist (x i) (y i) :=
  Barycenters.dist_bary_bary s w x h0 h1 y
theorem bary_equiv {κ : Type*} (t : Finset κ) (e : κ ≃ ι) (he : ∀ k, k ∈ t ↔ e k ∈ s) :
    bary t (fun k => w (e k)) (fun k => x (e k)) = bary s w x :=
  Barycenters.bary_equiv s w x h0 h1 t e he
end Bary
theorem bary_orbit [Nonempty X] {G : Type*} [Group G] [Fintype G] [MulAction G X] [IsIsometricSMul G X] (y : X) :
    bary Finset.univ (fun _ : G => (1 / Fintype.card G : ℝ)) (fun g => g • y) =
      proj (MulAction.fixedPoints G X) y :=
  Barycenters.bary_orbit y
end Hadamard

end AbcFoundations
