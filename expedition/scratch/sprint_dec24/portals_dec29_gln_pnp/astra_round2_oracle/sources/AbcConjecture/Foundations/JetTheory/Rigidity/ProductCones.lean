module

public import AbcConjecture.Foundations.JetTheory.Projections
import AbcConjecture.Foundations.HadamardValuedLattices.GradedLimit.ConeRigidity

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.Rigidity
open HCone Hadamard
variable {X : Type} [MetricSpace X] [HCone X] [Hadamard X]

private theorem half : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num

theorem mid_box_of_inner_add {V u u' : X} (h : ip V (u ⊞₂ u') = ip V u + ip V u') :
    mid (u ⊞₂ V) (u' ⊞₂ V) = mid u u' ⊞₂ V := by
  refine (geo_unique half ?_ ?_).symm
  · rw [dist_box_of_inner_add h, ← dist_geo_left u u' half]
    exact (dist_box u V (mid u u') V).trans_eq (by rw [dist_self, add_zero, mid])
  · rw [dist_box_of_inner_add h, ← dist_geo_right u u' half]
    exact (dist_box (mid u u') V u' V).trans_eq (by rw [dist_self, add_zero, mid])

omit [HCone X] in
theorem mid_diagonal {a b c d : X} (h₁ : dist c b ≤ dist (mid a b) (mid d c))
    (h₂ : dist a d ≤ dist (mid a b) (mid d c)) : mid a c = mid (mid a b) (mid d c) := by
  refine geo_unique half ?_ ?_
  · have := dist_geo_geo a b a c half
    rw [dist_self, dist_comm b c] at this
    change dist (geo a b (1 / 2)) (geo a c (1 / 2)) ≤ _
    linarith
  · have := dist_geo_geo a c d c half
    rw [dist_self] at this
    change dist (geo a c (1 / 2)) (geo d c (1 / 2)) ≤ _
    linarith

omit [HCone X] in
theorem le_diagonals {a b c d : X} {β : ℝ} (h₀ : dist (mid a b) (mid d c) = β) (h₁ : dist c b = β)
    (h₂ : dist a d = β) : 2 * (dist a b ^ 2 + β ^ 2) ≤ dist a c ^ 2 + dist b d ^ 2 := by
  have ac : mid a c = mid (mid a b) (mid d c) := mid_diagonal (h₁.trans h₀.symm).le (h₂.trans h₀.symm).le
  have bd : mid b d = mid (mid a b) (mid d c) := by
    rw [mid_comm a b, mid_comm d c] at h₀ ⊢
    exact mid_diagonal ((dist_comm _ _).trans (h₂.trans h₀.symm)).le ((dist_comm _ _).trans (h₁.trans h₀.symm)).le
  have cn := dist_midpoint_sq_le₂ a b (mid (mid a b) (mid d c))
  have e₀ : dist (mid (mid a b) (mid d c)) (mid a b) = 1 / 2 * β := by
    rw [dist_comm, ← h₀]; exact dist_geo_left _ _ half
  have e₁ : dist (mid (mid a b) (mid d c)) a = 1 / 2 * dist a c := by
    rw [dist_comm, ← ac]; exact dist_geo_left _ _ half
  have e₂ : dist (mid (mid a b) (mid d c)) b = 1 / 2 * dist b d := by
    rw [dist_comm, ← bd]; exact dist_geo_left _ _ half
  rw [e₀, e₁, e₂] at cn
  linarith

theorem inner_box_box (x y x' y' : X) : ip x x' + ip x y' + (ip y x' + ip y y') ≤ ip (x ⊞₂ y) (x' ⊞₂ y') := by
  have h := coneInner_box_superadditive (x' ⊞₂ y') x y
  rw [coneInner_comm _ x, coneInner_comm _ y, coneInner_comm _ (x ⊞₂ y)] at h
  linarith [coneInner_box_superadditive x x' y', coneInner_box_superadditive y x' y']

section Prod
variable {𝒦 𝒦' : Set X} (h𝒦 : IsCone 𝒦) (h𝒦' : IsCone 𝒦') (h : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦', ip x y = 0)

include h in
theorem nrm_box_sq_of_orth {x y : X} (hx : x ∈ 𝒦) (hy : y ∈ 𝒦') : nrm (x ⊞₂ y) ^ 2 = nrm x ^ 2 + nrm y ^ 2 := by
  rw [nrm_box_sq, h x hx y hy, mul_zero, add_zero]

include h in
theorem diagonal_le {x x' y y' : X} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ 𝒦') (hy' : y' ∈ 𝒦') :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 ≤ dist x x' ^ 2 + dist y y' ^ 2 := by
  have := inner_box_box x y x' y'
  rw [h x hx y' hy', coneInner_comm y x', h x' hx' y hy] at this
  rw [dist_sq_eq, dist_sq_eq x, dist_sq_eq y, nrm_box_sq_of_orth h hx hy, nrm_box_sq_of_orth h hx' hy']
  linarith

include h𝒦' h in
theorem dist_side {x y y' : X} (hx : x ∈ 𝒦) (hy : y ∈ 𝒦') (hy' : y' ∈ 𝒦') :
    dist (x ⊞₂ y) (x ⊞₂ y') = dist y y' := by
  rw [box_comm x, box_comm x]
  exact dist_box_of_inner_add (by rw [h x hx _ (h𝒦'.box y hy y' hy'), h x hx y hy, h x hx y' hy', add_zero])

include h𝒦 h𝒦' h
theorem prod_dist {x x' y y' : X} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ 𝒦') (hy' : y' ∈ 𝒦') :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 := by
  have add : ∀ z ∈ 𝒦', ip z (x ⊞₂ x') = ip z x + ip z x' := fun z hz => by
    rw [coneInner_comm z, coneInner_comm z, coneInner_comm z, h _ (h𝒦.box x hx x' hx') z hz, h x hx z hz, h x' hx' z hz, add_zero]
  have mem : mid x x' ∈ 𝒦 := by rw [mid_eq_box]; exact h𝒦.smul _ _ (h𝒦.box x hx x' hx')
  have low := le_diagonals (a := x ⊞₂ y) (b := x' ⊞₂ y) (c := x' ⊞₂ y') (d := x ⊞₂ y') (β := dist y y')
    (by rw [mid_box_of_inner_add (add y hy), mid_box_of_inner_add (add y' hy'), dist_side h𝒦' h mem hy hy'])
    (by rw [dist_side h𝒦' h hx' hy' hy, dist_comm]) (dist_side h𝒦' h hx hy hy')
  rw [dist_box_of_inner_add (add y hy)] at low
  have up := diagonal_le h hx' hx hy hy'
  rw [dist_comm x' x] at up
  linarith [diagonal_le h hx hx' hy hy']

theorem inner_box_box_of_orthogonal {x x' y y' : X} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ 𝒦') (hy' : y' ∈ 𝒦') :
    ip (x ⊞₂ y) (x' ⊞₂ y') = ip x x' + ip y y' := by
  rw [ip, prod_dist h𝒦 h𝒦' h hx hx' hy hy', nrm_box_sq_of_orth h hx hy, nrm_box_sq_of_orth h hx' hy', ip, ip]
  ring

theorem prod_box {x x' y y' : X} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ 𝒦') (hy' : y' ∈ 𝒦') :
    (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') := by
  have hxx := h𝒦.box x hx x' hx'
  have hyy := h𝒦'.box y hy y' hy'
  have sq : nrm ((x ⊞₂ y) ⊞₂ (x' ⊞₂ y')) ^ 2 = nrm ((x ⊞₂ x') ⊞₂ (y ⊞₂ y')) ^ 2 := by
    rw [nrm_box_sq_of_orth h hxx hyy, nrm_box_sq, nrm_box_sq x x', nrm_box_sq y y', nrm_box_sq_of_orth h hx hy,
      nrm_box_sq_of_orth h hx' hy', inner_box_box_of_orthogonal h𝒦 h𝒦' h hx hx' hy hy']
    ring
  refine (eq_box ((sq_eq_sq₀ (nrm_nonneg _) (nrm_nonneg _)).1 sq).ge ?_).symm
  rw [sq, inner_box_box_of_orthogonal h𝒦 h𝒦' h hxx hx hyy hy, inner_box_box_of_orthogonal h𝒦 h𝒦' h hxx hx' hyy hy', nrm_box_sq_of_orth h hxx hyy,
    nrm_box_sq x x', nrm_box_sq y y']
  have h₁ := coneInner_box_superadditive x x x'
  have h₂ := coneInner_box_superadditive x' x x'
  have h₃ := coneInner_box_superadditive y y y'
  have h₄ := coneInner_box_superadditive y' y y'
  rw [coneInner_self, coneInner_comm _ (_ ⊞₂ _)] at h₁ h₂ h₃ h₄
  linarith [coneInner_comm x x', coneInner_comm y y']

end Prod

end AbcFoundations.JetTheory.Rigidity
