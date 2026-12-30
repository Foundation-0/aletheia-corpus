import ForMathlib.CatZeroCone.Associativity
import ForMathlib.CatZeroCone.Projection

open Set CatZeroCone
open scoped NNReal RealInnerProductSpace

namespace EuclideanCone

variable {X : Type*} [CatZeroCone X] {K : Set X} {f f' : X → ℝ} {b b' : X}

structure IsGradientOn (K : Set X) (f : X → ℝ) (b : X) : Prop where
  mem : b ∈ K
  le_inner : ∀ z ∈ K, f z ≤ ⟪b, z⟫
  norm_sq_le : ‖b‖ ^ 2 ≤ f b

namespace IsGradientOn

variable (hb : IsGradientOn K f b)
include hb

theorem apply_self_eq_norm_sq : f b = ‖b‖ ^ 2 :=
  ((hb.le_inner b hb.mem).trans_eq (inner_self b)).antisymm hb.norm_sq_le

theorem dist_le_of_lipschitz_sub (hb' : IsGradientOn K f' b') {δ : ℝ}
    (lipschitz : f b - f' b - (f b' - f' b') ≤ δ * dist b b') (hδ : 0 ≤ δ) : dist b b' ≤ δ := by
  have sq_le : dist b b' ^ 2 ≤ δ * dist b b' := by
    linarith [dist_sq_eq b b', hb.norm_sq_le, hb'.norm_sq_le, hb.le_inner b' hb'.mem,
      hb'.le_inner b hb.mem, inner_comm b b']
  nlinarith only [sq_le, hδ]

theorem unique (hb' : IsGradientOn K f b') : b' = b :=
  dist_le_zero.1 (hb'.dist_le_of_lipschitz_sub hb (by simp) le_rfl)

end IsGradientOn

theorem exists_isGradientOn (continuous : Continuous f) {C : ℝ} (bound : ∀ x, f x ≤ C * ‖x‖)
    (smul : ∀ (t : ℝ≥0) x, f (t • x) = t * f x) (add : ∀ x y, f x + f y ≤ f (x ∔ y)) :
    ∃ b, IsGradientOn univ f b := by
  let φ (x : X) := ‖x‖ ^ 2 - 2 * f x
  have bounded : -C ^ 2 ∈ lowerBounds (φ '' univ) := forall_mem_image.2 fun x _ => by
    linarith [bound x, two_mul_le_add_sq C ‖x‖]
  have strong (x y) (s t : ℝ≥0) (sum : s + t = 1) :
      φ (s • x ∔ t • y) ≤ s * φ x + t * φ y - s * t * dist x y ^ 2 := by
    simp only [φ, norm_def, dist_comm _ (0 : X)]
    grw [dist_combination_sq_le sum, ← add, smul, smul]
    exact le_of_eq (by ring)
  obtain ⟨b, -, least⟩ : ∃ b ∈ univ, ∀ y ∈ univ, φ b + dist b y ^ 2 ≤ φ y :=
    IsConvex.exists_add_dist_sq_le (by simp [IsConvex]) isClosed_univ univ_nonempty
      (((continuous_id.dist continuous_const).pow 2).sub (continuous.const_mul 2))
        ⟨_, bounded⟩ strong
  refine ⟨b, trivial, fun z _ => ?_, ?_⟩
  · have grows : φ b + ‖z‖ ^ 2 ≤ φ (b ∔ z) := dist_self_coneAdd b z ▸ least _ trivial
    linarith [norm_coneAdd_sq b z, add b z]
  · have grows : φ b + ‖b‖ ^ 2 ≤ φ 0 := least 0 trivial
    have zero : φ 0 = 0 := by simpa [φ] using smul 0 0
    linarith

end EuclideanCone
