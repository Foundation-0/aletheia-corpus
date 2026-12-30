module

public import AbcConjecture.Foundations.HadamardValuedLattices.Geodesic
import AbcConjecture.Foundations.HadamardValuedLattices.Geodesics.FlatTriangles
import AbcConjecture.Foundations.HadamardValuedLattices.Geodesics.Convex

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
universe u

namespace Hadamard
variable {X : Type*} [MetricSpace X] [Hadamard X]

theorem dist_geo_geo (x y x' y' : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    dist (geo x y t) (geo x' y' t) ≤ (1 - t) * dist x x' + t * dist y y' :=
  Geodesics.dist_geo_geo x y x' y' ht
theorem quad (x x' y y' : X) : dist x y' ^ 2 + dist x' y ^ 2 - dist x y ^ 2 - dist x' y' ^ 2
    ≤ 2 * dist x x' * dist y y' :=
  Geodesics.quad x x' y y'
theorem map_geo {Y : Type*} [MetricSpace Y] [Hadamard Y] {f : X → Y} (hf : LipschitzWith 1 f) {x y : X}
    (h : dist (f x) (f y) = dist x y) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : f (geo x y t) = geo (f x) (f y) t :=
  Geodesics.map_geo hf h ht
theorem dist_geo_left (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : dist x (geo x y t) = t * dist x y :=
  Geodesics.dist_geo_left x y ht
theorem dist_geo_right (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    dist (geo x y t) y = (1 - t) * dist x y :=
  Geodesics.dist_geo_right x y ht
theorem geo_unique {x y p : X} {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (h₁ : dist x p ≤ t * dist x y)
    (h₂ : dist p y ≤ (1 - t) * dist x y) : p = geo x y t :=
  Geodesics.geo_unique ht h₁ h₂
theorem mid_comm (x y : X) : mid x y = mid y x :=
  Geodesics.mid_comm x y
theorem dist_midpoint_sq_le₂ (x y z : X) : dist z (mid x y) ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4 :=
  Geodesics.dist_midpoint_sq_le_average_sub x y z
theorem tendsto_geo {α : Type*} {l : Filter α} {x y : α → X} {t : α → ℝ} {a b : X} {τ : ℝ}
    (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) (ht : Tendsto t l (𝓝 τ)) (h : ∀ i, t i ∈ Set.Icc (0:ℝ) 1)
    (hτ : τ ∈ Set.Icc (0:ℝ) 1) : Tendsto (fun i => geo (x i) (y i) (t i)) l (𝓝 (geo a b τ)) :=
  Geodesics.tendsto_geo hx hy ht h hτ
theorem four_point (a b c d : X) :
    dist a c ^ 2 + dist b d ^ 2 ≤ dist a b ^ 2 + dist b c ^ 2 + dist c d ^ 2 + dist d a ^ 2 :=
  Geodesics.four_point a b c d
theorem flat_triangle {x y z : X} {τ : ℝ} (hτ : τ ∈ Set.Ioo (0:ℝ) 1) (h : dist z (geo x y τ) ^ 2 =
    (1 - τ) * dist z x ^ 2 + τ * dist z y ^ 2 - τ * (1 - τ) * dist x y ^ 2) {s t : ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) : dist (geo z x s) (geo z y t) ^ 2 =
      s ^ 2 * dist z x ^ 2 + t ^ 2 * dist z y ^ 2 - s * t * (dist z x ^ 2 + dist z y ^ 2 - dist x y ^ 2) :=
  Geodesics.flat_triangle hτ h hs ht
theorem isometry_geo {Y : Type*} [MetricSpace Y] [Hadamard Y] {f : X → Y} (hf : Isometry f) (x y : X)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : f (geo x y t) = geo (f x) (f y) t :=
  map_geo hf.lipschitz (hf.dist_eq x y) ht
theorem smul_geo {G : Type*} [SMul G X] [IsIsometricSMul G X] (g : G) (x y : X) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) : g • geo x y t = geo (g • x) (g • y) t := isometry_geo (isometry_smul X g) x y ht
theorem GConvex.closure {K : Set X} (h : GConvex K) : GConvex (closure K) :=
  Geodesics.geodesicallyConvex_closure h
theorem GConvex.iInter {ι : Sort*} {K : ι → Set X} (h : ∀ i, GConvex (K i)) : GConvex (⋂ i, K i) :=
  fun x hx y hy t ht => Set.mem_iInter.2 fun i => h i x (Set.mem_iInter.1 hx i) y (Set.mem_iInter.1 hy i) t ht
theorem GConvex.inter {K K' : Set X} (h : GConvex K) (h' : GConvex K') : GConvex (K ∩ K') :=
  fun x hx y hy t ht => ⟨h x hx.1 y hy.1 t ht, h' x hx.2 y hy.2 t ht⟩
theorem IsClosedConvexNonempty.univ [Nonempty X] : IsClosedConvexNonempty (Set.univ : Set X) := ⟨isClosed_univ, fun _ _ _ _ _ _ => trivial, by simp⟩
theorem IsClosedConvexNonempty.inter {K K' : Set X} (h : IsClosedConvexNonempty K) (h' : IsClosedConvexNonempty K') (ne : (K ∩ K').Nonempty) : IsClosedConvexNonempty (K ∩ K') :=
  ⟨h.closed.inter h'.closed, h.convex.inter h'.convex, ne⟩
theorem IsClosedConvexNonempty.iInter {ι : Sort*} {K : ι → Set X} (h : ∀ i, IsClosedConvexNonempty (K i)) (ne : (⋂ i, K i).Nonempty) :
    IsClosedConvexNonempty (⋂ i, K i) := ⟨isClosed_iInter fun i => (h i).closed, .iInter fun i => (h i).convex, ne⟩
theorem geodesicallyConvex_eqLocus {Y : Type*} [MetricSpace Y] [Hadamard Y] {f g : X → Y} (hf : Isometry f)
    (hg : Isometry g) : GConvex {x | f x = g x} := fun x hx y hy t ht => by
  simp only [Set.mem_setOf_eq] at hx hy ⊢
  rw [isometry_geo hf x y ht, isometry_geo hg x y ht, hx, hy]
theorem cconv_range {Y : Type*} [MetricSpace Y] [Hadamard Y] [Nonempty X] {f : X → Y} (hf : Isometry f) :
    IsClosedConvexNonempty (Set.range f) :=
  Geodesics.cconv_range hf
theorem IsClosedConvexNonempty.hadamard {K : Set X} (h : IsClosedConvexNonempty K) : Hadamard K :=
  Geodesics.hadamard_of_cconv h
theorem IsClosedConvexNonempty.coe_geo {K : Set X} (h : IsClosedConvexNonempty K) (x y : K) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ((haveI := h.hadamard; geo x y t : K) : X) = geo (x : X) y t :=
  haveI := h.hadamard; isometry_geo isometry_subtype_coe x y ht
omit [Hadamard X] in
theorem of_dense [CompleteSpace X] {D : Set X} (hD : Dense D) (h : ∀ x ∈ D, ∀ y ∈ D, ∃ m, ∀ z ∈ D,
    dist z m ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4) : Hadamard X :=
  Geodesics.of_dense hD h
instance (priority := 100) of_innerProductSpace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] : Hadamard E :=
  Geodesics.of_innerProductSpace
end Hadamard

end AbcFoundations
