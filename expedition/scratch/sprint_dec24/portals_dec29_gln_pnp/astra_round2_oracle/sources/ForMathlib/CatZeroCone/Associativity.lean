import ForMathlib.CatZeroCone.Basic

open Set Filter Topology NNReal CatZeroCone RealInnerProductSpace

namespace EuclideanCone

variable {X Y : Type*} [CatZeroCone X] [CatZeroCone Y]

theorem dist_self_coneAdd (x y : X) : dist x (x ∔ y) = ‖y‖ := by
  rw [← sq_eq_sq₀ dist_nonneg (norm_nonneg y), dist_sq_eq, norm_coneAdd_sq, inner_self_coneAdd]
  ring

theorem dist_coneAdd_self (x y : X) : dist (x ∔ y) y = ‖x‖ := by
  rw [dist_comm, coneAdd_comm, dist_self_coneAdd]

theorem dist_coneAdd_sq_le (w x y : X) :
    dist w (x ∔ y) ^ 2 ≤ dist w x ^ 2 + ‖y‖ ^ 2 - 2 * (⟪y, w⟫ - ⟪y, x⟫) := by
  rw [dist_sq_eq, dist_sq_eq, norm_coneAdd_sq, inner_comm y, inner_comm y]
  linarith [inner_add_inner_le w x y]

theorem dist_coneAdd_sq_le_of_dist_le {w x y : X} (near : dist w x ≤ ‖y‖) :
    dist w (x ∔ y) ^ 2 ≤ 2 * (⟪y, x⟫ + ‖y‖ ^ 2 - ⟪y, w⟫) := by
  grw [dist_coneAdd_sq_le, near]
  linarith

theorem eq_coneAdd_of_dist_le {w x y : X} (dist_le : dist w x ≤ ‖y‖)
    (gain : ⟪y, x⟫ + ‖y‖ ^ 2 ≤ ⟪y, w⟫) : w = x ∔ y := by
  have dist_sq_nonpos : dist w (x ∔ y) ^ 2 ≤ 0 := by
    linarith [dist_coneAdd_sq_le_of_dist_le dist_le]
  simpa using dist_sq_nonpos

theorem eq_coneAdd_sum_smul {ι : Type*} [Fintype ι] {z : ι → Y} {n : Y} {h h' m : X} {a : ι → ℝ≥0}
    (norm_eq : ‖m‖ = ‖n‖) (dist_le : dist h' h ≤ ∑ i, dist (z i ∔ a i • n) (z i))
    (before : ⟪h, m⟫ ≤ ∑ i, ⟪z i, n⟫) (after : ∑ i, ⟪z i ∔ a i • n, n⟫ ≤ ⟪h', m⟫) :
    h' = h ∔ (∑ i, a i) • m := by
  simp only [dist_comm _ (z _), dist_self_coneAdd, norm_smul, ← Finset.sum_mul] at dist_le
  have gain (i) : ⟪z i, n⟫ + a i * ‖n‖ ^ 2 ≤ ⟪z i ∔ a i • n, n⟫ := by
    grw [inner_comm _ n, inner_comm _ n, ← inner_add_inner_le, inner_smul_right, inner_self]
  have total : ⟪h, m⟫ + (∑ i, a i : ℝ) * ‖n‖ ^ 2 ≤ ⟪h', m⟫ := by
    grw [before, ← after, ← gain, Finset.sum_add_distrib, Finset.sum_mul]
  refine eq_coneAdd_of_dist_le (by simpa [norm_smul, norm_eq] using dist_le) ?_
  simp only [norm_smul, inner_smul_left, inner_comm m, norm_eq, NNReal.coe_sum]
  linear_combination (∑ i, a i : ℝ) * total

section Additive

variable {x y z : X}

theorem coneAdd_smul_coneAdd_coneAdd_smul (h : ⟪z, x ∔ y⟫ ≤ ⟪z, x⟫ + ⟪z, y⟫) (s t : ℝ≥0) :
    (x ∔ s • z) ∔ (y ∔ t • z) = x ∔ y ∔ (s + t) • z := by
  simpa using eq_coneAdd_sum_smul (z := ![x, y]) (a := ![s, t]) rfl
    (dist_le := by simpa using dist_coneAdd_coneAdd_le ..)
    (before := by simpa [inner_comm _ z] using h)
    (after := by simpa [inner_comm _ z] using inner_add_inner_le ..)

theorem inner_coneAdd_smul_coneAdd_smul (h : ⟪z, x ∔ y⟫ = ⟪z, x⟫ + ⟪z, y⟫) (s t : ℝ≥0) :
    ⟪x ∔ s • z, y ∔ t • z⟫ = ⟪x, y⟫ + t * ⟪z, x⟫ + s * ⟪z, y⟫ + s * t * ‖z‖ ^ 2 := by
  have norms : ‖(x ∔ s • z) ∔ (y ∔ t • z)‖ ^ 2 = ‖x ∔ y ∔ (s + t) • z‖ ^ 2 := by
    rw [coneAdd_smul_coneAdd_coneAdd_smul h.le]
  simp only [norm_coneAdd_sq, norm_smul, inner_smul_right, inner_comm _ z, h,
    NNReal.coe_add] at norms
  linarith

theorem coneAdd_assoc_of_additive (h : ⟪z, x ∔ y⟫ ≤ ⟪z, x⟫ + ⟪z, y⟫) : x ∔ y ∔ z = x ∔ (y ∔ z) := by
  simpa [zero_smul] using (coneAdd_smul_coneAdd_coneAdd_smul h 0 1).symm

theorem inner_coneAdd_rotate (h : ⟪z, x ∔ y⟫ = ⟪z, x⟫ + ⟪z, y⟫) : ⟪x, y ∔ z⟫ = ⟪x, y⟫ + ⟪x, z⟫ := by
  simpa [zero_smul, inner_comm z] using inner_coneAdd_smul_coneAdd_smul h 0 1

theorem dist_coneAdd_coneAdd_of_inner_eq (h : ⟪z, x ∔ y⟫ = ⟪z, x⟫ + ⟪z, y⟫) :
    dist (x ∔ z) (y ∔ z) = dist x y := by
  have product : ⟪x ∔ z, y ∔ z⟫ = ⟪x, y⟫ + ⟪x, z⟫ + ⟪y, z⟫ + ‖z‖ ^ 2 := by
    simpa [inner_comm z] using inner_coneAdd_smul_coneAdd_smul h 1 1
  simp only [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_eq, norm_coneAdd_sq, product]
  ring

end Additive

theorem coneAdd_smul_coneAdd_smul (x v : X) (s t : ℝ≥0) : x ∔ s • v ∔ t • v = x ∔ (s + t) • v := by
  simpa using coneAdd_smul_coneAdd_coneAdd_smul (x := x) (y := 0) (by simp) s t

structure IsNormPreservingContraction (f : X → Y) : Prop where
  map_norm x : ‖f x‖ = ‖x‖
  dist_le x y : dist (f x) (f y) ≤ dist x y

namespace IsNormPreservingContraction

variable {f : X → Y} (hf : IsNormPreservingContraction f) (x y : X)
include hf

theorem inner_le_inner_map : ⟪x, y⟫ ≤ ⟪f x, f y⟫ := by
    grw [inner_def (f x), hf.dist_le, hf.map_norm, hf.map_norm, inner_def]

theorem map_smul (c : ℝ≥0) (x : X) : f (c • x) = c • f x :=
  eq_of_norm_sq_add_norm_sq_le_two_mul_inner <| by
  grw [inner_smul_right, ← hf.inner_le_inner_map, inner_smul_left, inner_self, norm_smul,
    hf.map_norm, hf.map_norm, norm_smul]
  linarith

theorem map_zero : f 0 = 0 := by simpa using hf.map_norm 0

theorem dist_map_coneAdd_sq_le :
    dist (f (x ∔ y)) (f x ∔ f y) ^ 2 ≤ dist x y ^ 2 - dist (f x) (f y) ^ 2 := by
  have full : ‖x ∔ y‖ ^ 2 ≤ ⟪f (x ∔ y), f x ∔ f y⟫ := by
    grw [norm_coneAdd_sq_eq_inner_add_inner, hf.inner_le_inner_map, hf.inner_le_inner_map _ y,
      inner_add_inner_le]
  simp only [dist_sq_eq, norm_coneAdd_sq, hf.map_norm] at full ⊢
  linarith

variable {x y} in
theorem map_coneAdd_of_inner_le (h : ⟪f x, f y⟫ ≤ ⟪x, y⟫) : f (x ∔ y) = f x ∔ f y := by
  simpa [dist_sq_eq x, dist_sq_eq (f x), hf.map_norm,
    h.antisymm (hf.inner_le_inner_map x y)] using hf.dist_map_coneAdd_sq_le x y

end IsNormPreservingContraction

structure IsSubcone (K : Set X) : Prop where
  zero_mem : (0 : X) ∈ K
  smul_mem : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K
  coneAdd_mem : ∀ x ∈ K, ∀ y ∈ K, x ∔ y ∈ K

noncomputable def coneSum {ι : Type*} (s : Finset ι) (u : ι → X) : X :=
  (s.toList.map u).foldr (· ∔ ·) 0

@[reducible] def IsSubcone.catZeroCone {K : Set X} (h : IsSubcone K) (closed : IsClosed K) :
    CatZeroCone K where
  toCompleteSpace := closed.completeSpace_coe
  zero := ⟨0, h.zero_mem⟩
  smul c x := ⟨c • x.1, h.smul_mem c _ x.2⟩
  inner x y := ⟪x.1, y.1⟫
  coneAdd x y := ⟨x.1 ∔ y.1, h.coneAdd_mem _ x.2 _ y.2⟩
  one_smul x := Subtype.ext (one_smul _ x.1)
  mul_smul a b x := Subtype.ext (mul_smul a b x.1)
  inner_eq x y := inner_def x.1 y.1
  inner_smul_left a x y := inner_smul_left a x.1 y.1
  dist_midpoint_sq_le w x y := dist_midpoint_sq_le w.1 x.1 y.1

theorem IsSubcone.isConvex {K : Set X} (h : IsSubcone K) : IsConvex K := fun x hx y hy a b _ =>
  h.coneAdd_mem _ (h.smul_mem a x hx) _ (h.smul_mem b y hy)

end EuclideanCone
