module

public import AbcConjecture.Foundations.HadamardValuedLattices.Barycenters.NearestPoint
import AbcConjecture.Foundations.HadamardValuedLattices.HadamardProducts

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace AbcFoundations.Hadamard.Barycenters
variable {X : Type*} [MetricSpace X] [Hadamard X]

section Bary
variable [Nonempty X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h0 : ∀ i ∈ s, 0 ≤ w i)
  (h1 : ∑ i ∈ s, w i = 1)
include h0 h1

theorem bary_spec (z : X) : dist z (bary s w x) ^ 2 + ∑ i ∈ s, w i * dist (bary s w x) (x i) ^ 2 ≤
    ∑ i ∈ s, w i * dist z (x i) ^ 2 := (exists_bary s w x).choose_spec h0 h1 z

theorem bary_min (z : X) : ∑ i ∈ s, w i * dist (bary s w x) (x i) ^ 2 ≤ ∑ i ∈ s, w i * dist z (x i) ^ 2 :=
  le_trans (le_add_of_nonneg_left (sq_nonneg _)) (bary_spec s w x h0 h1 z)

theorem bary_unique {b : X}
    (h : ∑ i ∈ s, w i * dist b (x i) ^ 2 ≤ ∑ i ∈ s, w i * dist (bary s w x) (x i) ^ 2) : b = bary s w x :=
  eq_of_dist_sq_nonpos (by linarith [bary_spec s w x h0 h1 b])

theorem bary_mem {K : Set X} (hK : IsClosedConvexNonempty K) (hx : ∀ i ∈ s, x i ∈ K) : bary s w x ∈ K := by
  have h : proj K (bary s w x) = bary s w x := by
    refine bary_unique s w x h0 h1 (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (h0 i hi))
    exact le_trans (le_add_of_nonneg_left (sq_nonneg _)) ((proj_spec hK (bary s w x)).2 _ (hx i hi))
  rw [← h]
  exact proj_mem hK _

theorem map_bary {Y : Type*} [MetricSpace Y] [Hadamard Y] [Nonempty Y] {f : X → Y} (hf : Isometry f) :
    f (bary s w x) = bary s w fun i => f (x i) := by
  obtain ⟨b, hb⟩ := bary_mem s w (fun i => f (x i)) h0 h1 (cconv_range hf) fun i _ => ⟨x i, rfl⟩
  refine bary_unique s w (fun i => f (x i)) h0 h1 ?_
  rw [← hb]
  simp only [hf.dist_eq]
  exact bary_min s w x h0 h1 b

theorem dist_bary_bary (y : ι → X) : dist (bary s w x) (bary s w y) ≤ ∑ i ∈ s, w i * dist (x i) (y i) := by
  set b := bary s w x with hb
  set c := bary s w y with hc
  refine le_of_two_mul_sq_le (Finset.sum_nonneg fun i hi => mul_nonneg (h0 i hi) dist_nonneg) ?_
  have h₁ := bary_spec s w x h0 h1 c
  have h₂ := bary_spec s w y h0 h1 b
  rw [← hb, dist_comm c b] at h₁
  rw [← hc] at h₂
  have h₃ : ∑ i ∈ s, (w i * dist b (y i) ^ 2 + w i * dist c (x i) ^ 2 - w i * dist b (x i) ^ 2 -
      w i * dist c (y i) ^ 2) ≤ ∑ i ∈ s, 2 * dist b c * (w i * dist (x i) (y i)) :=
    Finset.sum_le_sum fun i hi => by linarith [mul_le_mul_of_nonneg_left (quad b c (x i) (y i)) (h0 i hi)]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h₃
  linarith

theorem bary_equiv {κ : Type*} (t : Finset κ) (e : κ ≃ ι) (he : ∀ k, k ∈ t ↔ e k ∈ s) :
    bary t (fun k => w (e k)) (fun k => x (e k)) = bary s w x := by
  have hsum : ∀ F : ι → ℝ, ∑ k ∈ t, F (e k) = ∑ i ∈ s, F i := fun F => Finset.sum_equiv e he fun _ _ => rfl
  refine bary_unique s w x h0 h1 ?_
  have h := bary_min t (fun k => w (e k)) (fun k => x (e k)) (fun k hk => h0 _ ((he k).1 hk))
    ((hsum w).trans h1) (bary s w x)
  rwa [hsum fun i => w i * dist (bary s w x) (x i) ^ 2,
    hsum fun i => w i * dist (bary t (fun k => w (e k)) fun k => x (e k)) (x i) ^ 2] at h

end Bary

end AbcFoundations.Hadamard.Barycenters
