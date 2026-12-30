import ForMathlib.Compatibility02.Lemmas

open Set Filter Topology NNReal RealInnerProductSpace

theorem Real.le_mul_of_forall_two_mul_le_sq_add_sq {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (le : ∀ t : ℝ≥0, 2 * (t * c) ≤ (t * a) ^ 2 + b ^ 2) : c ≤ a * b := by
  by_contra! lt
  have nonneg (t : ℝ) : 0 ≤ a ^ 2 * (t * t) + -(2 * c) * t + b ^ 2 := by
    obtain neg | pos := le_total t 0
    · nlinarith [mul_nonneg ha hb, sq_nonneg (a * t)]
    · linarith [show 2 * (t * c) ≤ (t * a) ^ 2 + b ^ 2 from le ⟨t, pos⟩]
  nlinarith [discrim_le_zero nonneg, discrim.eq_1 (a ^ 2) (-(2 * c)) (b ^ 2), mul_nonneg ha hb]

class ConeAdd (X : Type*) where
  coneAdd : X → X → X

@[inherit_doc] scoped[CatZeroCone] infixl:65 " ∔ " => ConeAdd.coneAdd

open CatZeroCone

class CatZeroCone (X : Type*) extends
    MetricSpace X, CompleteSpace X, Zero X, MulAction ℝ≥0 X, Inner ℝ X, ConeAdd X where
  inner_eq : ∀ x y : X, ⟪x, y⟫ = (dist x 0 ^ 2 + dist y 0 ^ 2 - dist x y ^ 2) / 2
  inner_smul_left : ∀ (a : ℝ≥0) (x y : X), ⟪a • x, y⟫ = a * ⟪x, y⟫
  dist_midpoint_sq_le : ∀ w x y : X, dist w ((2⁻¹ : ℝ≥0) • (x ∔ y)) ^ 2 ≤
    (dist w x ^ 2 + dist w y ^ 2) / 2 - dist x y ^ 2 / 4

attribute [instance 100] CatZeroCone.toMetricSpace CatZeroCone.toCompleteSpace CatZeroCone.toInner

namespace EuclideanCone

export CatZeroCone (inner_smul_left)

variable {X : Type*} [CatZeroCone X]

instance (priority := 100) toNorm : Norm X := ⟨fun x => dist x 0⟩

theorem norm_def (x : X) : ‖x‖ = dist x 0 := rfl

theorem norm_nonneg (x : X) : 0 ≤ ‖x‖ := dist_nonneg

@[simp] theorem norm_zero : ‖(0 : X)‖ = 0 := dist_self _

@[simp] theorem norm_eq_zero {x : X} : ‖x‖ = 0 ↔ x = 0 := dist_eq_zero

theorem inner_def (x y : X) : ⟪x, y⟫ = (‖x‖ ^ 2 + ‖y‖ ^ 2 - dist x y ^ 2) / 2 := inner_eq x y

theorem inner_comm (x y : X) : ⟪x, y⟫ = ⟪y, x⟫ := by
  simp only [inner_def, dist_comm, add_comm]

@[simp] theorem inner_zero_left (x : X) : ⟪(0 : X), x⟫ = 0 := by
  simp [inner_def, norm_def, dist_comm]

@[simp] theorem inner_zero_right (x : X) : ⟪x, (0 : X)⟫ = 0 := by
  rw [inner_comm, inner_zero_left]

theorem inner_self (x : X) : ⟪x, x⟫ = ‖x‖ ^ 2 := by
  simp [inner_def]

theorem zero_smul (x : X) : (0 : ℝ≥0) • x = 0 := by
  simpa [inner_self] using inner_smul_left 0 x ((0 : ℝ≥0) • x)

theorem dist_sq_eq (x y : X) : dist x y ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * ⟪x, y⟫ := by
  rw [inner_def]
  ring

theorem eq_of_norm_sq_add_norm_sq_le_two_mul_inner {x y : X} (h : ‖x‖ ^ 2 + ‖y‖ ^ 2 ≤ 2 * ⟪x, y⟫) :
    x = y := by
  have dist_sq_nonpos : dist x y ^ 2 ≤ 0 := by linarith [dist_sq_eq x y]
  simpa using dist_sq_nonpos

theorem inner_smul_right (a : ℝ≥0) (x y : X) : ⟪x, a • y⟫ = a * ⟪x, y⟫ := by
  rw [inner_comm, inner_smul_left, inner_comm]

theorem inner_smul_smul (a b : ℝ≥0) (x y : X) : ⟪a • x, b • y⟫ = a * b * ⟪x, y⟫ := by
  rw [inner_smul_left, inner_smul_right, mul_assoc]

theorem dist_smul_smul (a : ℝ≥0) (x y : X) : dist (a • x) (a • y) = a * dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow]
  simp only [dist_sq_eq, ← inner_self, inner_smul_smul]
  ring

theorem lipschitzWith_smul (a : ℝ≥0) : LipschitzWith a (a • · : X → X) :=
  .of_dist_le_mul fun x y => (dist_smul_smul a x y).le

@[simp] theorem smul_zero (a : ℝ≥0) : a • (0 : X) = 0 := by
  rw [← zero_smul (0 : X), smul_smul, mul_zero]

theorem norm_smul (a : ℝ≥0) (x : X) : ‖a • x‖ = a * ‖x‖ := by
  simpa only [norm_def, smul_zero] using dist_smul_smul a x 0

instance instContinuousSMulNNReal_forMathlib : ContinuousSMul ℝ≥0 X where
  continuous_smul := by
    have dist_eq (a b : ℝ≥0) (x y : X) :
        dist (a • x) (b • y) = √((a * ‖x‖) ^ 2 + (b * ‖y‖) ^ 2 - 2 * (a * b * ⟪x, y⟫)) := by
      rw [← norm_smul, ← norm_smul, ← inner_smul_smul, ← dist_sq_eq, Real.sqrt_sq dist_nonneg]
    rw [continuous_iff_continuous_dist]
    simp only [dist_eq, inner_def, norm_def]
    fun_prop

@[fun_prop] theorem _root_.Continuous.coneInner {α : Type*} [TopologicalSpace α] {u v : α → X}
    (hu : Continuous u) (hv : Continuous v) : Continuous fun a => ⟪u a, v a⟫ := by
  simp only [inner_def, norm_def]
  fun_prop

theorem _root_.Filter.Tendsto.coneInner {α : Type*} {l : Filter α} {u v : α → X} {x y : X}
    (hu : Tendsto u l (𝓝 x)) (hv : Tendsto v l (𝓝 y)) :
    Tendsto (fun i => ⟪u i, v i⟫) l (𝓝 ⟪x, y⟫) :=
  ((continuous_fst.coneInner continuous_snd).tendsto (x, y)).comp (hu.prodMk_nhds hv)

section Action

variable {G : Type*} [Monoid G] [MulAction G X] [SMulCommClass G ℝ≥0 X]

theorem group_smul_zero (g : G) : g • (0 : X) = 0 := by
  simpa only [zero_smul] using smul_comm g (0 : ℝ≥0) (0 : X)

theorem norm_group_smul [IsIsometricSMul G X] (g : G) (x : X) : ‖g • x‖ = ‖x‖ := by
  simpa only [norm_def, group_smul_zero] using dist_smul g x 0

theorem inner_group_smul [IsIsometricSMul G X] (g : G) (x y : X) : ⟪g • x, g • y⟫ = ⟪x, y⟫ := by
  simp only [inner_def, norm_group_smul, dist_smul]

end Action

theorem inner_add_inner_le (z x y : X) : ⟪z, x⟫ + ⟪z, y⟫ ≤ ⟪z, x ∔ y⟫ := by
  refine le_of_sub_nonpos (le_of_not_gt fun pos => ?_)
  obtain ⟨t, large⟩ := exists_lt_nsmul pos ((‖x‖ ^ 2 + ‖y‖ ^ 2 + 2 * ⟪x, y⟫ - ‖x ∔ y‖ ^ 2) / 4)
  have expansion := dist_midpoint_sq_le ((t : ℝ≥0) • z) x y
  simp only [dist_sq_eq, norm_smul, inner_smul_left, inner_smul_right, NNReal.coe_inv,
    NNReal.coe_two, NNReal.coe_natCast] at expansion
  linarith [nsmul_eq_mul t (⟪z, x⟫ + ⟪z, y⟫ - ⟪z, x ∔ y⟫)]

theorem le_inner_coneAdd_coneAdd (x y x' y' : X) :
    ⟪x, x'⟫ + ⟪x, y'⟫ + (⟪y, x'⟫ + ⟪y, y'⟫) ≤ ⟪x ∔ y, x' ∔ y'⟫ := by
  grw [inner_add_inner_le, inner_add_inner_le, inner_comm x, inner_comm y, inner_add_inner_le,
    inner_comm]

theorem norm_coneAdd_sq (x y : X) : ‖x ∔ y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 + 2 * ⟪x, y⟫ := by
  have upper : (2⁻¹ * ‖x ∔ y‖) ^ 2 ≤ (‖x‖ ^ 2 + ‖y‖ ^ 2) / 2 - dist x y ^ 2 / 4 := by
    simpa [dist_comm (0 : X), ← norm_def, norm_smul] using dist_midpoint_sq_le 0 x y
  simp only [dist_sq_eq, mul_pow, ← inner_self] at upper ⊢
  linarith [le_inner_coneAdd_coneAdd x y x y, inner_comm x y]

theorem norm_coneAdd_sq_eq_inner_add_inner (x y : X) :
    ‖x ∔ y‖ ^ 2 = ⟪x ∔ y, x⟫ + ⟪x ∔ y, y⟫ := by
  refine le_antisymm ?_ (inner_self (x ∔ y) ▸ inner_add_inner_le ..)
  grw [inner_comm _ x, inner_comm _ y, ← inner_add_inner_le, ← inner_add_inner_le, norm_coneAdd_sq]
  linarith [inner_self x, inner_self y, inner_comm x y]

theorem inner_self_coneAdd (x y : X) : ⟪x, x ∔ y⟫ = ‖x‖ ^ 2 + ⟪x, y⟫ := by
  have at_x := inner_add_inner_le x x y
  have at_y := inner_add_inner_le y x y
  have at_sum := norm_coneAdd_sq_eq_inner_add_inner x y
  simp only [inner_self, norm_coneAdd_sq, inner_comm (x ∔ y), inner_comm y x] at at_x at_y at_sum
  linarith

theorem eq_coneAdd_of_norm_sq_add_le_inner {s x y : X}
    (le : ‖s‖ ^ 2 + (‖x‖ ^ 2 + ‖y‖ ^ 2 + 2 * ⟪x, y⟫) ≤ 2 * (⟪s, x⟫ + ⟪s, y⟫)) : s = x ∔ y :=
  eq_of_norm_sq_add_norm_sq_le_two_mul_inner (by grw [norm_coneAdd_sq, le, inner_add_inner_le])

theorem coneAdd_comm (x y : X) : x ∔ y = y ∔ x := eq_coneAdd_of_norm_sq_add_le_inner <| by
  linarith [norm_coneAdd_sq x y, norm_coneAdd_sq_eq_inner_add_inner x y, inner_comm x y]

theorem eq_coneAdd_of_inner_eq_add {s x y : X} (at_s : ⟪s, s⟫ = ⟪s, x⟫ + ⟪s, y⟫)
    (at_x : ⟪x, s⟫ = ⟪x, x⟫ + ⟪x, y⟫) (at_y : ⟪y, s⟫ = ⟪y, x⟫ + ⟪y, y⟫) : s = x ∔ y := by
  refine eq_coneAdd_of_norm_sq_add_le_inner ?_
  simp only [← inner_self]
  linarith [inner_comm s x, inner_comm s y, inner_comm x y]

theorem smul_coneAdd (a : ℝ≥0) (x y : X) :
    a • (x ∔ y) = a • x ∔ a • y := eq_coneAdd_of_norm_sq_add_le_inner <| by
  simp only [norm_smul, inner_smul_smul, ← mul_add, ← norm_coneAdd_sq_eq_inner_add_inner, mul_pow,
    norm_coneAdd_sq]
  exact le_of_eq (by ring)

theorem smul_coneAdd_smul (a b : ℝ≥0) (x : X) : a • x ∔ b • x = (a + b) • x :=
  .symm <| eq_coneAdd_of_norm_sq_add_le_inner <| by
    simp only [norm_smul, inner_smul_smul, inner_self, NNReal.coe_add]
    exact le_of_eq (by ring)

@[simp] theorem coneAdd_zero (x : X) : x ∔ 0 = x := by
  simpa [zero_smul] using smul_coneAdd_smul 1 0 x

@[simp] theorem zero_coneAdd (x : X) : 0 ∔ x = x := by
  rw [coneAdd_comm, coneAdd_zero]

theorem dist_coneAdd_coneAdd_sq_le_add (x y x' y' : X) : dist (x ∔ y) (x' ∔ y') ^ 2 ≤
    dist x x' ^ 2 + dist y y' ^ 2 + 2 * (⟪x, y⟫ - ⟪x', y⟫ - ⟪x, y'⟫ + ⟪x', y'⟫) := by
  simp only [dist_sq_eq, norm_coneAdd_sq]
  linarith [le_inner_coneAdd_coneAdd x y x' y', inner_comm y x']

theorem dist_coneAdd_right_le (x y z : X) : dist (x ∔ z) (y ∔ z) ≤ dist x y :=
  le_of_sq_le_sq (by simpa using dist_coneAdd_coneAdd_sq_le_add x z y z) dist_nonneg

theorem dist_coneAdd_coneAdd_le (x y x' y' : X) :
    dist (x ∔ y) (x' ∔ y') ≤ dist x x' + dist y y' := by
  grw [dist_triangle _ (x' ∔ y), dist_coneAdd_right_le, coneAdd_comm x', coneAdd_comm x',
    dist_coneAdd_right_le]

theorem norm_coneAdd_le (x y : X) : ‖x ∔ y‖ ≤ ‖x‖ + ‖y‖ := by
  simpa only [norm_def, coneAdd_zero] using dist_coneAdd_coneAdd_le x y 0 0

@[fun_prop] theorem _root_.Continuous.coneAdd {α : Type*} [TopologicalSpace α] {u v : α → X}
    (hu : Continuous u) (hv : Continuous v) : Continuous fun a => u a ∔ v a :=
  have lipschitz : LipschitzWith 2 fun p : X × X => p.1 ∔ p.2 := .of_dist_le_mul fun p q => by
    grw [dist_coneAdd_coneAdd_le, NNReal.coe_ofNat, two_mul, Prod.dist_eq]
    exact add_le_add (le_max_left ..) (le_max_right ..)
  lipschitz.continuous.comp (hu.prodMk hv)

theorem inner_sub_sub_add_le_dist_mul_dist (x x' y y' : X) :
    ⟪x, y⟫ - ⟪x', y⟫ - ⟪x, y'⟫ + ⟪x', y'⟫ ≤ dist x x' * dist y y' := by
  refine Real.le_mul_of_forall_two_mul_le_sq_add_sq dist_nonneg dist_nonneg fun t => ?_
  have expansion := (sq_nonneg _).trans (dist_coneAdd_coneAdd_sq_le_add (t • x) y' (t • x') y)
  simp only [dist_smul_smul, inner_smul_left, dist_comm y'] at expansion
  linarith

theorem inner_sub_inner_le (x y y' : X) : ⟪x, y⟫ - ⟪x, y'⟫ ≤ ‖x‖ * dist y y' := by
  simpa [norm_def] using inner_sub_sub_add_le_dist_mul_dist x 0 y y'

theorem inner_le_inner_add_of_dist_le {x y : X} {ε : ℝ} (h : dist x y ≤ ε) (u : X) :
    ⟪y, u⟫ ≤ ⟪x, u⟫ + ε * ‖u‖ := by
  have lipschitz := inner_sub_inner_le u y x
  rw [inner_comm u, inner_comm u, dist_comm] at lipschitz
  linarith [mul_le_mul_of_nonneg_left h (norm_nonneg u)]

theorem inner_le_norm_mul_norm (x y : X) : ⟪x, y⟫ ≤ ‖x‖ * ‖y‖ := by
  simpa [norm_def] using inner_sub_inner_le x y 0

end EuclideanCone

namespace CatZeroCone

open EuclideanCone

variable {X : Type*} [CatZeroCone X]

theorem dist_combination_sq_le {a b : ℝ≥0} (hab : a + b = 1) (z x y : X) :
    dist z (a • x ∔ b • y) ^ 2 ≤ a * dist z x ^ 2 + b * dist z y ^ 2 - a * b * dist x y ^ 2 := by
  have superadditive := inner_add_inner_le z (a • x) (b • y)
  simp only [dist_sq_eq, norm_coneAdd_sq, EuclideanCone.norm_smul, inner_smul_smul,
    EuclideanCone.inner_smul_right _ z, show (a : ℝ) = 1 - b from eq_sub_of_add_eq (mod_cast hab)]
    at superadditive ⊢
  linarith

def IsConvex (K : Set X) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, ∀ a b : ℝ≥0, a + b = 1 → a • x ∔ b • y ∈ K

end CatZeroCone
