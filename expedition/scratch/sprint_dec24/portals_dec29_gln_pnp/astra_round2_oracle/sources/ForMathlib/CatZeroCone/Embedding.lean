import ForMathlib.CatZeroCone.FiniteSum
import ForMathlib.CatZeroCone.Gradient
import ForMathlib.CatZeroCone.Opposite
later_mathlib

open Set CatZeroCone
open scoped NNReal RealInnerProductSpace

namespace EuclideanCone

variable {X Y Z : Type*} [CatZeroCone X] [CatZeroCone Y] [CatZeroCone Z]

structure IsConeEmbedding (j : Y → X) : Prop where
  map_inner y y' : ⟪j y, j y'⟫ = ⟪y, y'⟫

namespace IsConeEmbedding

variable {j : Y → X} (hj : IsConeEmbedding j) (c : ℝ≥0) (x : X) (y y' : Y)
include hj

theorem isometry : Isometry j := .of_dist_eq fun y y' => by
  simp only [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_eq, ← inner_self, hj.map_inner]

theorem norm_map : ‖j y‖ = ‖y‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← inner_self, ← inner_self, hj.map_inner]

theorem isNormPreservingContraction :
    IsNormPreservingContraction j := ⟨hj.norm_map, (hj.isometry.dist_eq · · |>.le)⟩

theorem map_smul : j (c • y) = c • j y := hj.isNormPreservingContraction.map_smul c y

theorem map_zero : j 0 = 0 := hj.isNormPreservingContraction.map_zero

theorem map_coneAdd : j (y ∔ y') = j y ∔ j y' :=
  hj.isNormPreservingContraction.map_coneAdd_of_inner_le (hj.map_inner ..).le

theorem isOpposite {n n' : Y} (h : IsOpposite n n') : IsOpposite (j n) (j n') := by
  rw [IsOpposite, ← hj.map_coneAdd, h, hj.map_zero]

theorem comp {i : Z → Y} (hi : IsConeEmbedding i) : IsConeEmbedding (j ∘ i) :=
  ⟨fun _ _ => (hj.map_inner ..).trans (hi.map_inner ..)⟩

theorem isSubcone_range : IsSubcone (range j) where
  zero_mem := ⟨0, hj.map_zero⟩
  smul_mem c := forall_mem_range.2 fun y => ⟨_, hj.map_smul c y⟩
  coneAdd_mem := forall_mem_range.2 fun y => forall_mem_range.2 fun y' => ⟨_, hj.map_coneAdd y y'⟩

theorem exists_isGradientOn_inner : ∃ p, IsGradientOn univ (⟪x, j ·⟫) p :=
  exists_isGradientOn (continuous_const.coneInner hj.isometry.continuous)
    (fun y => by grw [inner_le_norm_mul_norm, hj.norm_map])
    (fun _ _ => by rw [hj.map_smul, inner_smul_right])
    fun _ _ => by grw [hj.map_coneAdd, inner_add_inner_le]

noncomputable def nearest : Y := (hj.exists_isGradientOn_inner x).choose

theorem isGradientOn_nearest : IsGradientOn univ (⟪x, j ·⟫) (hj.nearest x) := Exists.choose_spec _

theorem inner_le_inner_nearest : ⟪x, j y⟫ ≤ ⟪hj.nearest x, y⟫ :=
  (hj.isGradientOn_nearest x).le_inner y trivial

theorem inner_apply_nearest : ⟪x, j (hj.nearest x)⟫ = ‖hj.nearest x‖ ^ 2 :=
  (hj.isGradientOn_nearest x).apply_self_eq_norm_sq

theorem dist_sq_add_le :
    dist x (j (hj.nearest x)) ^ 2 + dist (hj.nearest x) y ^ 2 ≤ dist x (j y) ^ 2 := by
  simp only [dist_sq_eq, hj.norm_map, hj.inner_apply_nearest]
  linarith [hj.inner_le_inner_nearest x y]

theorem dist_apply_nearest_le : dist x (j (hj.nearest x)) ≤ dist x (j y) :=
  le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans (hj.dist_sq_add_le x y)) dist_nonneg

variable {x y} in
theorem eq_nearest_of_dist_le (near : dist x (j y) ≤ dist x (j (hj.nearest x))) :
    y = hj.nearest x := by
  have pythagoras_sum_of_orthogonal := hj.dist_sq_add_le x y
  grw [near] at pythagoras_sum_of_orthogonal
  simpa [eq_comm] using pythagoras_sum_of_orthogonal

theorem nearest_apply : hj.nearest (j y) = y := (hj.eq_nearest_of_dist_le (by simp)).symm

theorem dist_nearest_le (x' : X) : dist (hj.nearest x) (hj.nearest x') ≤ dist x x' := by
  refine (hj.isGradientOn_nearest x).dist_le_of_lipschitz_sub (hj.isGradientOn_nearest x') ?_
    dist_nonneg
  grw [← hj.isometry.dist_eq, ← inner_sub_sub_add_le_dist_mul_dist]
  exact le_of_eq (by ring)

theorem nearest_smul : hj.nearest (c • x) = c • hj.nearest x :=
  IsGradientOn.unique
    { mem := Set.mem_univ _
      le_inner y _ := by grw [inner_smul_left, inner_smul_left, hj.inner_le_inner_nearest]
      norm_sq_le := by
        rw [hj.map_smul, inner_smul_smul, hj.inner_apply_nearest, norm_smul, mul_pow, sq] }
    (hj.isGradientOn_nearest _)

theorem norm_nearest_le : ‖hj.nearest x‖ ≤ ‖x‖ := by
  have le := hj.dist_nearest_le x (j 0)
  rwa [hj.nearest_apply, hj.map_zero] at le

variable {x y} in
theorem nearest_coneAdd (le : ⟪y, hj.nearest x⟫ ≤ ⟪j y, x⟫) :
    hj.nearest (x ∔ j y) = hj.nearest x ∔ y := by
  apply eq_coneAdd_of_dist_le
  · grw [hj.dist_nearest_le, dist_comm, dist_self_coneAdd, hj.norm_map]
  · calc ⟪y, hj.nearest x⟫ + ‖y‖ ^ 2 ≤ ⟪j y, j y ∔ x⟫ := by
          grw [le, inner_self_coneAdd, hj.norm_map, add_comm]
      _ ≤ ⟪y, hj.nearest (x ∔ j y)⟫ := by
          grw [inner_comm, coneAdd_comm, hj.inner_le_inner_nearest, inner_comm]

theorem nearest_map {X' Y' : Type*} [CatZeroCone X'] [CatZeroCone Y'] {j' : Y' → X'}
    (hj' : IsConeEmbedding j') {f : X → X'} (hf : Isometry f) {g : Y → Y'} (hg : g.Surjective)
    (comm : ∀ y, j' (g y) = f (j y)) : hj'.nearest (f x) = g (hj.nearest x) := by
  obtain ⟨y, eq⟩ := hg (hj'.nearest (f x))
  refine (hj'.eq_nearest_of_dist_le ?_).symm
  simp only [← eq, comm, hf.dist_eq, hj.dist_apply_nearest_le]

end IsConeEmbedding

theorem group_smul_coneAdd {G : Type*} [Monoid G] [MulAction G X] [SMulCommClass G ℝ≥0 X]
    [IsIsometricSMul G X] (g : G) (x y : X) : g • (x ∔ y) = g • x ∔ g • y :=
  IsConeEmbedding.map_coneAdd ⟨inner_group_smul g⟩ x y

end EuclideanCone
