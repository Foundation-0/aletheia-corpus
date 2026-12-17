/- Reading edition
Uses quadratic truncated exponentials of nilpotent ad E and ad F to build a Weyl-type
torus element, computes its action on short sl2 weight strings, and shows it scales
weight-i vectors by μⁱ.
-/

import Mathlib
import P.PureShimura.P.PadicLieGroupUnipotentApproximationFramework

set_option autoImplicit false
noncomputable section
namespace PureShimura2.PadicLevelBounds
open Matrix

section CharacterEstimates
variable {n : ℕ} {L : LieLattice2 n} {K : Type} [Field K] [CharZero K]

theorem mem_wt_iff3 {h y : Vec2 n K} {i : ℤ} : y ∈ wt L h i ↔ ad L K h *ᵥ y = (i : K) • y :=
  Module.End.mem_eigenspace_iff

theorem ad_mem_wt_add {h y z : Vec2 n K} {i j : ℤ} (hy : y ∈ wt L h i) (hz : z ∈ wt L h j) :
    ad L K z *ᵥ y ∈ wt L h (j + i) := by
  rw [mem_wt_iff3] at hy hz ⊢
  rw [PureShimura2.L.base_scale_input, hz, hy, PureShimura2.L.ad_smul, Matrix.smul_mulVec, Matrix.mulVec_smul, Int.cast_add, add_smul]

theorem eq_zero_of_wt_outside {h y : Vec2 n K} {c : ℕ} {i : ℤ} (hDataZ : residualTerm2 L c h) (hi : i ∉ Set.Icc (-c : ℤ) c)
    (hy : y ∈ wt L h i) : y = 0 := by
  have hd : Disjoint (wt L h i) (⨆ j ∈ Set.Icc (-c : ℤ) c, wt L h j) := by
    have hle : (⨆ j ∈ Set.Icc (-c : ℤ) c, wt L h j) ≤
        ⨆ μ ∈ {μ : K | μ ≠ (i : K)}, Module.End.eigenspace (ad L K h).mulVecLin μ := by
      refine iSup₂_le fun j hj => ?_
      have hJNeI : (j : K) ≠ (i : K) := fun e => hi ((Int.cast_injective e) ▸ hj)
      exact le_iSup₂_of_le (f := fun μ (_ : μ ∈ {μ : K | μ ≠ (i : K)}) =>
        Module.End.eigenspace (ad L K h).mulVecLin μ) (j : K) hJNeI le_rfl
    exact ((Module.End.eigenspaces_iSupIndep _).disjoint_biSup (x := (i : K))
      (y := {μ : K | μ ≠ (i : K)}) (by simp)).mono_right hle
  have hb : wt L h i = ⊥ := by
    have := hd
    unfold residualTerm2 at hDataZ
    rw [hDataZ, disjoint_top] at this
    exact this
  rw [hb] at hy
  exact (Submodule.mem_bot K).1 hy

theorem matrix_ext_on_weights {h : Vec2 n K} {c : ℕ} (hDataZ : residualTerm2 L c h) {A B : SquareMatrix n K}
    (hAB : ∀ i ∈ Set.Icc (-c : ℤ) c, ∀ y ∈ wt L h i, A *ᵥ y = B *ᵥ y) : A = B := by
  have hk : ⊤ ≤ LinearMap.ker (A.mulVecLin - B.mulVecLin) := by
    unfold residualTerm2 at hDataZ
    rw [← hDataZ]
    exact iSup₂_le fun i hi y hy => by simp [sub_eq_zero, hAB i hi y hy]
  refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
  have := hk (Submodule.mem_top (x := v))
  simpa [sub_eq_zero] using this

def quadExp (A : SquareMatrix n K) (c : K) : SquareMatrix n K := 1 + c • A + (2⁻¹ : K) • (c • A) ^ 2

theorem quadExp_mulVec (A : SquareMatrix n K) (c : K) (v : Vec2 n K) :
    quadExp A c *ᵥ v = v + c • (A *ᵥ v) + (2⁻¹ * c ^ 2) • (A *ᵥ A *ᵥ v) := by
  rw [quadExp, smul_pow, add_mulVec, add_mulVec, one_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, pow_two A, ← mulVec_mulVec, smul_smul]

theorem exp_eq_quadExp_of_cube_zero {A : SquareMatrix n K} (h3 : A ^ 3 = 0) (c : K) : IsNilpotent.exp (c • A) = quadExp A c := by
  have hSmulCubeZero : (c • A) ^ 3 = 0 := by rw [smul_pow, h3, smul_zero]
  have hq : ∀ M : SquareMatrix n K, (2⁻¹ : ℚ) • M = (2⁻¹ : K) • M := fun M => by
    ext i j; simp [Rat.smul_def]
  rw [IsNilpotent.exp_eq_sum hSmulCubeZero, quadExp]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, Nat.factorial_zero,
    Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat, inv_one, one_smul, hq]

theorem quadExp_mulVec_of_kernel {A : SquareMatrix n K} {u : Vec2 n K} (h : A *ᵥ u = 0) (c : K) : quadExp A c *ᵥ u = u := by
  rw [quadExp_mulVec, h, mulVec_zero, smul_zero, smul_zero, add_zero, add_zero]

theorem quadExp_mul_of_mul_zero {A Q : SquareMatrix n K} (h : A * Q = 0) (c : K) : quadExp A c * Q = Q := by
  simp only [quadExp, add_mul, one_mul, smul_mul_assoc, smul_pow, pow_two, mul_assoc, h, mul_zero, smul_zero,
    add_zero]

theorem commute_quadExp {P A : SquareMatrix n K} (h : Commute P A) (c : K) : Commute P (quadExp A c) := by
  unfold quadExp
  exact ((Commute.one_right _).add_right (h.smul_right c)).add_right (((h.smul_right c).pow_right 2).smul_right _)

section str
variable {X Y : SquareMatrix n K} {u0 u1 hLeMul3 : Vec2 n K}

theorem quadExp_raise_three_chain (h0 : X *ᵥ u0 = 0) (h1 : X *ᵥ u1 = (2 : K) • u0) (h2 : X *ᵥ hLeMul3 = (2 : K) • u1) (c a b d : K) :
    quadExp X c *ᵥ (a • u0 + b • u1 + d • hLeMul3) = (a + 2 * c * b + 2 * c ^ 2 * d) • u0 + (b + 2 * c * d) • u1 + d • hLeMul3 := by
  rw [quadExp_mulVec]
  simp only [mulVec_add, mulVec_smul, h0, h1, h2, smul_zero, zero_add, add_zero]
  module

theorem quadExp_lower_three_chain (h0 : Y *ᵥ u0 = u1) (h1 : Y *ᵥ u1 = hLeMul3) (h2 : Y *ᵥ hLeMul3 = 0) (c a b d : K) :
    quadExp Y c *ᵥ (a • u0 + b • u1 + d • hLeMul3) = a • u0 + (b + c * a) • u1 + (d + c * b + 2⁻¹ * c ^ 2 * a) • hLeMul3 := by
  rw [quadExp_mulVec]
  simp only [mulVec_add, mulVec_smul, h0, h1, h2, smul_zero, zero_add, add_zero]
  module

theorem quadExp_raise_two_chain (h0 : X *ᵥ u0 = 0) (h1 : X *ᵥ u1 = u0) (c a b : K) :
    quadExp X c *ᵥ (a • u0 + b • u1) = (a + c * b) • u0 + b • u1 := by
  rw [quadExp_mulVec]
  simp only [mulVec_add, mulVec_smul, h0, h1, smul_zero, zero_add, add_zero]
  module

theorem quadExp_lower_two_chain (h0 : Y *ᵥ u0 = u1) (h1 : Y *ᵥ u1 = 0) (c a b : K) :
    quadExp Y c *ᵥ (a • u0 + b • u1) = a • u0 + (b + c * a) • u1 := by
  rw [quadExp_mulVec]
  simp only [mulVec_add, mulVec_smul, h0, h1, smul_zero, zero_add, add_zero]
  module

def sl2TorusElement (X Y : SquareMatrix n K) (μ : K) : SquareMatrix n K :=
  quadExp X μ * quadExp Y (-μ⁻¹) * quadExp X μ * quadExp X (-1) * quadExp Y 1 * quadExp X (-1)

theorem torusElement_three_dim (hXU0 : X *ᵥ u0 = 0) (hX1 : X *ᵥ u1 = (2 : K) • u0) (hX2 : X *ᵥ hLeMul3 = (2 : K) • u1)
    (hYU0 : Y *ᵥ u0 = u1) (hYU1 : Y *ᵥ u1 = hLeMul3) (hYKillsW : Y *ᵥ hLeMul3 = 0) {μ : K} (hμ : μ ≠ 0) (a b d : K) :
    sl2TorusElement X Y μ *ᵥ (a • u0 + b • u1 + d • hLeMul3) = (μ ^ 2 * a) • u0 + b • u1 + (μ⁻¹ ^ 2 * d) • hLeMul3 := by
  simp only [sl2TorusElement, ← mulVec_mulVec, quadExp_raise_three_chain hXU0 hX1 hX2, quadExp_lower_three_chain hYU0 hYU1 hYKillsW]
  match_scalars <;> field_simp <;> ring

theorem torusElement_two_dim (hXU0 : X *ᵥ u0 = 0) (hX1 : X *ᵥ u1 = u0) (hYU0 : Y *ᵥ u0 = u1) (hYU1 : Y *ᵥ u1 = 0)
    {μ : K} (hμ : μ ≠ 0) (a b : K) :
    sl2TorusElement X Y μ *ᵥ (a • u0 + b • u1) = (μ * a) • u0 + (μ⁻¹ * b) • u1 := by
  simp only [sl2TorusElement, ← mulVec_mulVec, quadExp_raise_two_chain hXU0 hX1, quadExp_lower_two_chain hYU0 hYU1]
  match_scalars <;> field_simp <;> ring

theorem torusElement_fix_of_killed {u : Vec2 n K} (hX : X *ᵥ u = 0) (hY : Y *ᵥ u = 0) (μ : K) : sl2TorusElement X Y μ *ᵥ u = u := by
  simp only [sl2TorusElement, ← mulVec_mulVec, quadExp_mulVec_of_kernel hX, quadExp_mulVec_of_kernel hY]
end str

section degree_blockSum_ge
variable {x E F : Vec2 n K} (hDataZ : residualTerm2 L 2 x) (hE : E ∈ wt L x 2) (hF : F ∈ wt L x (-2))
  (hEF : ad L K E *ᵥ F = x)

include hEF in
theorem ad_E_F_commutator (v : Vec2 n K) :
    ad L K E *ᵥ ad L K F *ᵥ v = ad L K F *ᵥ ad L K E *ᵥ v + ad L K x *ᵥ v := by
  rw [PureShimura2.L.base_scale_input, hEF, add_comm]

include hDataZ in
theorem wt_x_eq_zero_of_large {y : Vec2 n K} {i : ℤ} (hi : 2 < i ∨ i < -2) (hy : y ∈ wt L x i) : y = 0 :=
  eq_zero_of_wt_outside hDataZ (fun h => by obtain ⟨h1, h2⟩ := h; push_cast at h1 h2; omega) hy

include hDataZ hE in
theorem ad_E_cube_zero : ad L K E ^ 3 = 0 := matrix_ext_on_weights hDataZ fun i hi y hy => by
  obtain ⟨h1, h2⟩ := hi
  push_cast at h1
  rw [zero_mulVec, pow_three, ← mulVec_mulVec, ← mulVec_mulVec]
  exact wt_x_eq_zero_of_large hDataZ (i := 2 + (2 + (2 + i))) (by omega) (ad_mem_wt_add (ad_mem_wt_add (ad_mem_wt_add hy hE) hE) hE)

include hDataZ hF in
theorem ad_F_cube_zero : ad L K F ^ 3 = 0 := matrix_ext_on_weights hDataZ fun i hi y hy => by
  obtain ⟨h1, h2⟩ := hi
  push_cast at h2
  rw [zero_mulVec, pow_three, ← mulVec_mulVec, ← mulVec_mulVec]
  exact wt_x_eq_zero_of_large hDataZ (i := -2 + (-2 + (-2 + i))) (by omega) (ad_mem_wt_add (ad_mem_wt_add (ad_mem_wt_add hy hF) hF) hF)

include hDataZ hE hF hEF in
theorem sl2_relations_weight_two {u : Vec2 n K} (hu : u ∈ wt L x 2) : ad L K E *ᵥ u = 0 ∧ ad L K E *ᵥ ad L K F *ᵥ u = (2 : K) • u ∧
    ad L K E *ᵥ ad L K F *ᵥ ad L K F *ᵥ u = (2 : K) • ad L K F *ᵥ u ∧ ad L K F *ᵥ ad L K F *ᵥ ad L K F *ᵥ u = 0 := by
  have a : ad L K E *ᵥ u = 0 := wt_x_eq_zero_of_large hDataZ (i := 2 + 2) (by norm_num) (ad_mem_wt_add hu hE)
  have b : ad L K E *ᵥ ad L K F *ᵥ u = (2 : K) • u := by
    rw [ad_E_F_commutator hEF, a, mulVec_zero, zero_add, mem_wt_iff3.1 hu]; norm_num
  refine ⟨a, b, ?_, wt_x_eq_zero_of_large hDataZ (i := -2 + (-2 + (-2 + 2))) (by norm_num)
    (ad_mem_wt_add (ad_mem_wt_add (ad_mem_wt_add hu hF) hF) hF)⟩
  rw [ad_E_F_commutator hEF, b, mulVec_smul, mem_wt_iff3.1 (ad_mem_wt_add hu hF)]; norm_num

include hDataZ hE hF hEF in
theorem sl2_relations_weight_one {u : Vec2 n K} (hu : u ∈ wt L x 1) : ad L K E *ᵥ u = 0 ∧ ad L K E *ᵥ ad L K F *ᵥ u = u ∧
    ad L K F *ᵥ ad L K F *ᵥ u = 0 := by
  have a : ad L K E *ᵥ u = 0 := wt_x_eq_zero_of_large hDataZ (i := 2 + 1) (by norm_num) (ad_mem_wt_add hu hE)
  refine ⟨a, ?_, wt_x_eq_zero_of_large hDataZ (i := -2 + (-2 + 1)) (by norm_num) (ad_mem_wt_add (ad_mem_wt_add hu hF) hF)⟩
  rw [ad_E_F_commutator hEF, a, mulVec_zero, zero_add, mem_wt_iff3.1 hu, Int.cast_one, one_smul]

include hDataZ hF hEF in
theorem eq_zero_of_wt_neg_two_killed {z : Vec2 n K} (hz : z ∈ wt L x (-2)) (hXNe : ad L K E *ᵥ z = 0) : z = 0 := by
  have h0 : ad L K F *ᵥ z = 0 := wt_x_eq_zero_of_large hDataZ (i := -2 + -2) (by norm_num) (ad_mem_wt_add hz hF)
  have h := ad_E_F_commutator hEF z
  rw [h0, mulVec_zero, hXNe, mulVec_zero, zero_add, mem_wt_iff3.1 hz] at h
  have h' := h.symm
  rw [smul_eq_zero] at h'
  exact h'.resolve_left (by norm_num)

include hDataZ hE hF hEF in
theorem torusElement_acts_by_power {μ : K} (hμ : μ ≠ 0) {i : ℤ} (hi : i ∈ Set.Icc (-((2 : ℕ) : ℤ)) ((2 : ℕ) : ℤ)) {y : Vec2 n K}
    (hy : y ∈ wt L x i) : sl2TorusElement (ad L K E) (ad L K F) μ *ᵥ y = μ ^ i • y := by
  obtain ⟨h1, h2⟩ := hi
  push_cast at h1 h2
  interval_cases i
  ·
    have hFKillsY : ad L K F *ᵥ y = 0 := wt_x_eq_zero_of_large hDataZ (i := -2 + -2) (by norm_num) (ad_mem_wt_add hy hF)
    have e1 : ad L K F *ᵥ ad L K E *ᵥ y = (2 : K) • y := by
      have h := ad_E_F_commutator hEF y
      rw [hFKillsY, mulVec_zero, mem_wt_iff3.1 hy] at h
      have h3 := h.symm
      simp only [Int.cast_neg, Int.cast_ofNat, neg_smul, add_neg_eq_zero] at h3
      exact h3
    have hw : ad L K E *ᵥ y ∈ wt L x 0 := by simpa using ad_mem_wt_add hy hE
    have e2 : ad L K F *ᵥ ad L K E *ᵥ ad L K E *ᵥ y = (2 : K) • ad L K E *ᵥ y := by
      have h := ad_E_F_commutator hEF (ad L K E *ᵥ y)
      rw [e1, mem_wt_iff3.1 hw, Int.cast_zero, zero_smul, add_zero, mulVec_smul] at h
      exact h.symm
    obtain ⟨u, hu⟩ : ∃ u, u = (4⁻¹ : K) • ad L K E *ᵥ ad L K E *ᵥ y := ⟨_, rfl⟩
    have hu2 : u ∈ wt L x 2 := by
      rw [hu]; exact Submodule.smul_mem _ _ (by simpa using ad_mem_wt_add (ad_mem_wt_add hy hE) hE)
    have hFFu : ad L K F *ᵥ ad L K F *ᵥ u = y := by
      rw [hu, mulVec_smul, mulVec_smul, e2, mulVec_smul, e1, smul_smul, smul_smul]; norm_num
    obtain ⟨a, b, c, d⟩ := sl2_relations_weight_two hDataZ hE hF hEF hu2
    have := torusElement_three_dim a b c rfl rfl d hμ 0 0 1
    simp only [zero_smul, zero_add, one_smul, mul_one, mul_zero, hFFu] at this
    rw [this]; simp [_root_.zpow_neg, _root_.inv_pow]
  ·
    have hFKillsY : ad L K F *ᵥ y = 0 := wt_x_eq_zero_of_large hDataZ (i := -2 + -1) (by norm_num) (ad_mem_wt_add hy hF)
    have hu1 : ad L K E *ᵥ y ∈ wt L x 1 := by simpa using ad_mem_wt_add hy hE
    have hFFu : ad L K F *ᵥ ad L K E *ᵥ y = y := by
      have h := ad_E_F_commutator hEF y
      rw [hFKillsY, mulVec_zero, mem_wt_iff3.1 hy] at h
      have h3 := h.symm
      simp only [Int.cast_neg, Int.cast_one, neg_smul, one_smul, add_neg_eq_zero] at h3
      exact h3
    obtain ⟨a, b, c⟩ := sl2_relations_weight_one hDataZ hE hF hEF hu1
    have := torusElement_two_dim a b rfl c hμ 0 1
    simp only [zero_smul, zero_add, one_smul, mul_one, mul_zero, hFFu] at this
    rw [this, _root_.zpow_neg_one]
  ·
    have hu2 : (2⁻¹ : K) • ad L K E *ᵥ y ∈ wt L x 2 := Submodule.smul_mem _ _ (by simpa using ad_mem_wt_add hy hE)
    obtain ⟨u, hu⟩ : ∃ u, u = (2⁻¹ : K) • ad L K E *ᵥ y := ⟨_, rfl⟩
    rw [← hu] at hu2
    obtain ⟨a, b, c, d⟩ := sl2_relations_weight_two hDataZ hE hF hEF hu2
    obtain ⟨r, hr⟩ : ∃ r, r = y - ad L K F *ᵥ u := ⟨_, rfl⟩
    have hr0 : r ∈ wt L x 0 := by
      rw [hr]; exact sub_mem hy (by simpa using ad_mem_wt_add hu2 hF)
    have hAdEZero : ad L K E *ᵥ r = 0 := by
      rw [hr, mulVec_sub, b, hu, smul_smul]; norm_num
    have hAdFZero : ad L K F *ᵥ r = 0 := by
      refine eq_zero_of_wt_neg_two_killed hDataZ hF hEF (by simpa using ad_mem_wt_add hr0 hF) ?_
      rw [ad_E_F_commutator hEF, hAdEZero, mulVec_zero, mem_wt_iff3.1 hr0, Int.cast_zero, zero_smul, add_zero]
    have hYDecomp : y = ad L K F *ᵥ u + r := by rw [hr]; abel
    have := torusElement_three_dim a b c rfl rfl d hμ 0 1 0
    simp only [zero_smul, zero_add, add_zero, one_smul, mul_zero] at this
    rw [hYDecomp, mulVec_add, this, torusElement_fix_of_killed hAdEZero hAdFZero, _root_.zpow_zero, one_smul]
  ·
    obtain ⟨a, b, c⟩ := sl2_relations_weight_one hDataZ hE hF hEF hy
    have := torusElement_two_dim a b rfl c hμ 1 0
    simp only [zero_smul, add_zero, one_smul, mul_one, mul_zero] at this
    rw [this, _root_.zpow_one]
  ·
    obtain ⟨a, b, c, d⟩ := sl2_relations_weight_two hDataZ hE hF hEF hy
    have := torusElement_three_dim a b c rfl rfl d hμ 1 0 0
    simp only [zero_smul, add_zero, one_smul, mul_one, mul_zero] at this
    rw [this]; norm_num
end degree_blockSum_ge

theorem ad_mul_central_fix {E : Vec2 n K} {Z : SquareMatrix n K} (hz : Z ∈ lieCenter L K) (hZFixesE : Z *ᵥ E = E) :
    ad L K E * Z = ad L K E := by
  refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
  simp only [Matrix.toLin'_apply, ← mulVec_mulVec]
  have h1 : ad L K E * Z = Z * ad L K E := (hz E).symm
  have h2 : ad L K E *ᵥ v = Z *ᵥ ad L K E *ᵥ v := by
    calc ad L K E *ᵥ v = -(ad L K v *ᵥ E) := PureShimura2.L.ad_mul_vec_antisymm E v
      _ = -(ad L K v *ᵥ Z *ᵥ E) := by rw [hZFixesE]
      _ = -(Z *ᵥ ad L K v *ᵥ E) := by rw [mulVec_mulVec, ← hz v, ← mulVec_mulVec]
      _ = Z *ᵥ ad L K E *ᵥ v := by rw [PureShimura2.L.ad_mul_vec_antisymm E v, mulVec_neg]
  rw [mulVec_mulVec, h1, ← mulVec_mulVec, ← h2]
end CharacterEstimates

theorem sl2_case_of_exp_estimates (hProjBound3 : NilpotentExpEstimates) : Sl2CaseConjugateInverse := by
  intro c
  obtain ⟨C, hC⟩ := hProjBound3 c
  refine ⟨0, fun _ _ => ⟨0, ?_⟩⟩
  intro n L l _inst a β B δ w t d hB
  obtain ⟨fieldWitness, -, hex⟩ := hC n L ℚ_[l] (padicVal l) (l ^ β) d.ok.1
  have ty := d.ty.1
  obtain ⟨-, hZCondition, hNormSq, hEF, -⟩ := ty.two hB
  obtain ⟨-, hZ2, -, hApprox, hCard⟩ := ty.isBounded_iff2
  have hl : (l : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  obtain ⟨μ, hMuEqPow⟩ : ∃ μ : ℚ_[l], μ = (l : ℚ_[l]) ^ a := ⟨_, rfl⟩
  have hμ : μ ≠ 0 := by rw [hMuEqPow]; exact pow_ne_zero _ hl
  have hZAux := ad_E_cube_zero hZ2 hZCondition
  have hZNormSq := ad_F_cube_zero hZ2 hNormSq
  have hExistsGroupE : ∀ c : ℚ_[l], ∃ g : GL (Fin n) ℚ_[l], g.1 = quadExp (ad L ℚ_[l] d.E) c ∧ ExponentVector L (c • d.E) g := fun c => by
    have hn : IsNilpotent (ad L ℚ_[l] (c • d.E)) := ⟨3, by rw [PureShimura2.L.ad_smul, smul_pow, hZAux, smul_zero]⟩
    obtain ⟨g, hg, -⟩ := hex _ hn
    exact ⟨g, by rw [hg.2, PureShimura2.L.ad_smul, exp_eq_quadExp_of_cube_zero hZAux], hg⟩
  have hExistsGroupF : ∀ c : ℚ_[l], ∃ g : GL (Fin n) ℚ_[l], g.1 = quadExp (ad L ℚ_[l] d.F) c ∧ ExponentVector L (c • d.F) g := fun c => by
    have hn : IsNilpotent (ad L ℚ_[l] (c • d.F)) := ⟨3, by rw [PureShimura2.L.ad_smul, smul_pow, hZNormSq, smul_zero]⟩
    obtain ⟨g, hg, -⟩ := hex _ hn
    exact ⟨g, by rw [hg.2, PureShimura2.L.ad_smul, exp_eq_quadExp_of_cube_zero hZNormSq], hg⟩
  choose hInvariant2 hGEq9 using hExistsGroupE
  choose hGenerator hGen11 using hExistsGroupF
  have hGroupEVal : ∀ c, (hInvariant2 c).1 = quadExp (ad L ℚ_[l] d.E) c := fun c => (hGEq9 c).1
  have hGroupFVal : ∀ c, (hGenerator c).1 = quadExp (ad L ℚ_[l] d.F) c := fun c => (hGen11 c).1
  have hGroupEMemClosure : ∀ c, hInvariant2 c ∈ generatedGroup L ℚ_[l] := fun c => Subgroup.subset_closure ⟨_, (hGEq9 c).2⟩
  have mF : ∀ c, hGenerator c ∈ generatedGroup L ℚ_[l] := fun c => Subgroup.subset_closure ⟨_, (hGen11 c).2⟩
  have hT : d.t₀ = hInvariant2 μ * hGenerator (-μ⁻¹) * hInvariant2 μ * hInvariant2 (-1) * hGenerator 1 * hInvariant2 (-1) := by
    refine Units.ext ?_
    simp only [Units.val_mul, hGroupEVal, hGroupFVal]
    refine matrix_ext_on_weights hZ2 fun i hi y hy => ?_
    rw [d.tt.2.2 i y hy]
    change _ = sl2TorusElement (ad L _ d.E) (ad L _ d.F) μ *ᵥ y
    rw [torusElement_acts_by_power hZ2 hZCondition hNormSq hEF hμ hi hy, hMuEqPow, ← _root_.zpow_natCast, ← _root_.zpow_mul]
  have hTMemClosure : t ∈ generatedGroup L ℚ_[l] := by
    rw [d.tt.2.1 hB, hT]
    exact mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (hGroupEMemClosure _) (mF _)) (hGroupEMemClosure _)) (hGroupEMemClosure _)) (mF _)) (hGroupEMemClosure _)
  obtain ⟨s, hs⟩ : ∃ s, s = hInvariant2 1 * hGenerator (-1) * hInvariant2 1 := ⟨_, rfl⟩
  have hsG : s ∈ G L ℚ_[l] := fieldWitness (by rw [hs]; exact mul_mem (mul_mem (hGroupEMemClosure _) (mF _)) (hGroupEMemClosure _))
  have hSValProduct : s.1 = quadExp (ad L ℚ_[l] d.E) 1 * quadExp (ad L ℚ_[l] d.F) (-1) * quadExp (ad L ℚ_[l] d.E) 1 := by
    rw [hs]; simp only [Units.val_mul, hGroupEVal, hGroupFVal]
  have hAdEXEqNegTwoE : ad L ℚ_[l] d.E *ᵥ d.x = -((2 : ℚ_[l]) • d.E) := by
    rw [PureShimura2.L.ad_mul_vec_antisymm, mem_wt_iff3.1 hZCondition]; norm_num
  have hXE : ad L ℚ_[l] d.E *ᵥ d.E = 0 := PureShimura2.L.ad_mulVec_self _
  have hAdFXEqTwoF : ad L ℚ_[l] d.F *ᵥ d.x = (2 : ℚ_[l]) • d.F := by
    rw [PureShimura2.L.ad_mul_vec_antisymm, mem_wt_iff3.1 hNormSq]; norm_num
  have hYE : ad L ℚ_[l] d.F *ᵥ d.E = -d.x := by rw [PureShimura2.L.ad_mul_vec_antisymm, hEF]
  have hAdFFZero : ad L ℚ_[l] d.F *ᵥ d.F = 0 := PureShimura2.L.ad_mulVec_self _
  have hsx : s.1 *ᵥ d.x = -d.x := by
    have s1 : quadExp (ad L ℚ_[l] d.E) 1 *ᵥ d.x = d.x - (2 : ℚ_[l]) • d.E := by
      rw [quadExp_mulVec]; simp only [hAdEXEqNegTwoE, hXE, mulVec_neg, mulVec_smul, smul_zero, neg_zero]; module
    have s2 : quadExp (ad L ℚ_[l] d.F) (-1) *ᵥ (d.x - (2 : ℚ_[l]) • d.E) = -d.x - (2 : ℚ_[l]) • d.E := by
      rw [quadExp_mulVec]; simp only [mulVec_sub, mulVec_add, mulVec_neg, mulVec_smul, hAdFXEqTwoF, hYE, hAdFFZero, smul_zero]; module
    have hAdEAction : quadExp (ad L ℚ_[l] d.E) 1 *ᵥ (-d.x - (2 : ℚ_[l]) • d.E) = -d.x := by
      rw [quadExp_mulVec]; simp only [mulVec_sub, mulVec_neg, mulVec_smul, hAdEXEqNegTwoE, hXE, smul_zero, neg_zero, sub_zero]; module
    rw [hSValProduct, ← mulVec_mulVec, ← mulVec_mulVec, s1, s2, hAdEAction]
  have hHs : PureShimura2.L.harm L s.1 := hsG.1.1
  have hSReversesWeight : ∀ {i : ℤ} {y : Vec2 n ℚ_[l]}, y ∈ wt L d.x i → s.1 *ᵥ y ∈ wt L d.x (-i) := fun {i y} hy => by
    have e := congrArg (· *ᵥ y) (hHs d.x)
    simp only [← mulVec_mulVec, hsx, PureShimura2.L.ad_neg, neg_mulVec, mem_wt_iff3.1 hy, mulVec_smul] at e
    rw [mem_wt_iff3, Int.cast_neg, neg_smul, e, neg_neg]
  have hAdEKillsH : ad L ℚ_[l] d.E *ᵥ d.h = 0 := by rw [PureShimura2.L.ad_mul_vec_antisymm, mem_wt_iff3.1 hApprox]; simp
  have hAdFKillsH : ad L ℚ_[l] d.F *ᵥ d.h = 0 := by rw [PureShimura2.L.ad_mul_vec_antisymm, mem_wt_iff3.1 hCard]; simp
  have hSFixesH : s.1 *ᵥ d.h = d.h := by
    rw [hSValProduct, ← mulVec_mulVec, ← mulVec_mulVec, quadExp_mulVec_of_kernel hAdEKillsH, quadExp_mulVec_of_kernel hAdFKillsH, quadExp_mulVec_of_kernel hAdEKillsH]
  have hSMemStabilizer : s ∈ vecStabilizer d.h := ⟨hSFixesH, by
    change (s⁻¹).1 *ᵥ d.h = d.h
    conv_lhs => rw [← hSFixesH]
    rw [mulVec_mulVec, Units.inv_mul, one_mulVec]⟩
  have hProjFixesE : d.e₁ *ᵥ d.E = d.E := by
    rw [← ty.mem.2.1, mulVec_mulVec, d.cut.2.2.1]
  have hProjFixesF : d.e₁ *ᵥ d.F = d.F := by
    rw [← ty.mem.2.2.1, mulVec_mulVec, d.cut.2.2.1]
  have hXe : ad L ℚ_[l] d.E * (1 - d.e₁) = 0 := by
    rw [mul_sub, mul_one, ad_mul_central_fix d.cut.1 hProjFixesE, sub_self]
  have hAdFKillsComplement : ad L ℚ_[l] d.F * (1 - d.e₁) = 0 := by
    rw [mul_sub, mul_one, ad_mul_central_fix d.cut.1 hProjFixesF, sub_self]
  have hSFixesComplement : s.1 * (1 - d.e₁) = 1 - d.e₁ := by
    rw [hSValProduct, mul_assoc, mul_assoc, quadExp_mul_of_mul_zero hXe, quadExp_mul_of_mul_zero hAdFKillsComplement, quadExp_mul_of_mul_zero hXe]
  have hsδ : s ∈ genericFiberMap {δ.1} := (d.ww.2.2 s hsG).1 hSFixesComplement hSMemStabilizer
  have hWPreservesBracket : PureShimura2.L.harm L w.1 := d.ww.1.1.1
  have hWFixesE : w.1 *ᵥ d.E = d.E := by rw [← ty.mem.2.1, mulVec_mulVec, d.ww.2.1]
  have hWFixesF : w.1 *ᵥ d.F = d.F := by rw [← ty.mem.2.2.1, mulVec_mulVec, d.ww.2.1]
  have hWCommutesAdE : Commute w.1 (ad L ℚ_[l] d.E) := by
    show w.1 * ad L ℚ_[l] d.E = ad L ℚ_[l] d.E * w.1
    rw [hWPreservesBracket d.E, hWFixesE]
  have hWCommutesAdF : Commute w.1 (ad L ℚ_[l] d.F) := by
    show w.1 * ad L ℚ_[l] d.F = ad L ℚ_[l] d.F * w.1
    rw [hWPreservesBracket d.F, hWFixesF]
  have hws : Commute w.1 s.1 := by
    rw [hSValProduct]; exact ((commute_quadExp hWCommutesAdE 1).mul_right (commute_quadExp hWCommutesAdF (-1))).mul_right (commute_quadExp hWCommutesAdE 1)
  have hSMemPairCentralizer : s ∈ genericFiberMap {δ.1, w.1} := by
    obtain ⟨h1, h2⟩ := hsδ
    have hSMemDeltaCentralizer : (s : SquareMatrix n ℚ_[l]) ∈ Submonoid.centralizer {δ.1} := h1
    have h2' : ((s⁻¹ : GL (Fin n) ℚ_[l]) : SquareMatrix n ℚ_[l]) ∈ Submonoid.centralizer {δ.1} := h2
    refine ⟨show (s : SquareMatrix n ℚ_[l]) ∈ Submonoid.centralizer {δ.1, w.1} from
      Submonoid.mem_centralizer_iff.2 fun g hg => ?_,
      show ((s⁻¹ : GL (Fin n) ℚ_[l]) : SquareMatrix n ℚ_[l]) ∈ Submonoid.centralizer {δ.1, w.1} from
      Submonoid.mem_centralizer_iff.2 fun g hg => ?_⟩
    · rcases hg with rfl | rfl
      · exact Submonoid.mem_centralizer_iff.1 hSMemDeltaCentralizer _ (Set.mem_singleton _)
      · exact hws.eq
    · rcases hg with rfl | rfl
      · exact Submonoid.mem_centralizer_iff.1 h2' _ (Set.mem_singleton _)
      · exact hws.units_inv_right.eq
  refine ⟨hTMemClosure, s, ⟨hsG, hSMemPairCentralizer⟩, ?_⟩
  rw [d.tt.2.1 hB, mul_inv_eq_iff_eq_mul, eq_inv_mul_iff_mul_eq]
  refine Units.ext ?_
  simp only [Units.val_mul]
  refine matrix_ext_on_weights hZ2 fun i _ y hy => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, d.tt.2.2 i y hy, mulVec_smul, mulVec_smul, d.tt.2.2 (-i) _ (hSReversesWeight hy),
    smul_smul, ← _root_.zpow_add₀ hl, show (a : ℤ) * i + a * -i = 0 by ring, _root_.zpow_zero, one_smul]

theorem sl2_case_conj_inverse (hProjBound3 : NilpotentExpEstimates) : Sl2CaseConjugateInverse := sl2_case_of_exp_estimates hProjBound3

end PureShimura2.PadicLevelBounds
