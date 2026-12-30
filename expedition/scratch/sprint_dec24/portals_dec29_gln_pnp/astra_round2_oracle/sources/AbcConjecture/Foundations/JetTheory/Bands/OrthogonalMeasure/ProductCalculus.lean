module

public import AbcConjecture.Foundations.JetTheory.Bands.Order

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.OrthogonalMeasure
open HCone Hadamard Member
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FiniteLengthSystem.{0} K} {a : Act (FinitaryGL p) M}
variable {A B C W X Y Z : Member a}

theorem memberInner_comm (A B : Member a) : ipL A B = ipL B A := coneInner_comm _ _
theorem memberInner_self (A : Member a) : ipL A A = nrm (A.f 0) ^ 2 := coneInner_self _
theorem memberInner_self_nonneg (A : Member a) : 0 ≤ ipL A A := by rw [memberInner_self]; positivity
theorem memberInner_smul_left (c : ℝ≥0) (A B : Member a) : ipL (c • A) B = c * ipL A B := coneInner_smul_left c _ _
theorem memberInner_smul_right (c : ℝ≥0) (A B : Member a) : ipL A (c • B) = c * ipL A B := coneInner_smul_right c _ _
theorem memberInner_congr {A' B' : Member a} (h : Eqv A A') (h' : Eqv B B') : ipL A B = ipL A' B' := by
  rw [ipL, h.1, h'.1]
theorem eqv_refl (A : Member a) : Eqv A A := ⟨rfl, rfl⟩
theorem eqv_symm (h : Eqv A B) : Eqv B A := ⟨h.1.symm, h.2.symm⟩
theorem eqv_trans (h : Eqv A B) (h' : Eqv B C) : Eqv A C := ⟨h.1.trans h'.1, h.2.trans h'.2⟩
theorem eqv_smul (h : Eqv A B) (c : ℝ≥0) : Eqv (c • A) (c • B) := ⟨congrArg (c • ·) h.1, congrArg (c • ·) h.2⟩
theorem sum_unique {Z' : Member a} (h : IsSum X Y Z) (h' : IsSum X Y Z') : Eqv Z Z' :=
  ⟨h.2.1.trans h'.2.1.symm, h.2.2.trans h'.2.2.symm⟩
theorem compatible_smul_left (h : Compat A B) (c : ℝ≥0) : Compat (c • A) B := by
  simpa only [Member.one_smul] using h.smul c 1
theorem compatible_smul_right (h : Compat A B) (c : ℝ≥0) : Compat A (c • B) := (compatible_smul_left h.symm c).symm
theorem memberInner_sum_right (h : IsSum X Y Z) (hX : Compat X W) (hY : Compat Y W) : ipL W Z = ipL W X + ipL W Y := by
  rw [memberInner_comm W, memberInner_comm W, memberInner_comm W, h.ipL hX hY]
theorem sum_compatible_left (h : IsSum X Y Z) : Compat Z X := h.compat (compatible_self X) h.1.symm
theorem sum_compatible_right (h : IsSum X Y Z) : Compat Z Y := h.compat h.1 (compatible_self Y)

theorem dist_f_sq (A B : Member a) : dist (A.f 0) (B.f 0) ^ 2 = ipL A A + ipL B B - 2 * ipL A B := by
  rw [dist_sq_eq, memberInner_self, memberInner_self]
theorem dist_h (h : Compat A B) : dist (A.h 0) (B.h 0) = dist (A.f 0) (B.f 0) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_eq, dist_sq_eq, A.nrm_H (finForm_eStar 0),
    B.nrm_H (finForm_eStar 0), h.inner_hyperplane_hyperplane (finForm_eStar 0)]
theorem eqv_of_memberInner_dist_nonpos (h : Compat A B) (h0 : ipL A A + ipL B B - 2 * ipL A B ≤ 0) : Eqv A B := by
  have hf : dist (A.f 0) (B.f 0) = 0 := by
    rw [← dist_f_sq] at h0
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h0 (sq_nonneg _))
  exact ⟨dist_eq_zero.1 hf, dist_eq_zero.1 ((dist_h h).trans hf)⟩
theorem isSum_congr {X' Y' Z' : Member a} (h : IsSum X Y Z) (hX : Eqv X X') (hY : Eqv Y Y') (hZ : Eqv Z Z') :
    IsSum X' Y' Z' :=
  ⟨h.1.congr hX hY, by rw [← hX.1, ← hY.1, ← hZ.1, h.2.1], by rw [← hX.2, ← hY.2, ← hZ.2, h.2.2]⟩
theorem isSum_of_memberInner (hAB : Compat A B) (hAC : Compat A C) (hBC : Compat B C) (h₁ : ipL C A = ipL A A + ipL B A)
    (h₂ : ipL C B = ipL A B + ipL B B) (h₃ : ipL C C = ipL A C + ipL B C) : IsSum A B C := by
  have hs := isSum_box hAB
  refine isSum_congr hs (eqv_refl _) (eqv_refl _) (eqv_of_memberInner_dist_nonpos (hs.compat hAC hBC) ?_)
  rw [hs.ipL hAC hBC, hs.ipL (sum_compatible_left hs).symm (sum_compatible_right hs).symm,
    memberInner_sum_right hs (compatible_self A) hAB.symm, memberInner_sum_right hs hAB (compatible_self B)]
  linarith [memberInner_comm A C, memberInner_comm B C]
theorem isSum_zero (h : Compat A B) : IsSum A ((0 : ℝ≥0) • B) A :=
  ⟨compatible_smul_right h 0, by simp, by simp⟩
theorem eqv_zero (h : Compat A B) (h0 : ipL A A ≤ 0) : Eqv A ((0 : ℝ≥0) • B) :=
  eqv_of_memberInner_dist_nonpos (compatible_smul_right h 0) (by simpa [memberInner_smul_left, memberInner_smul_right] using h0)
theorem isSum_cancel {P D D' V R R' : Member a} (h : IsSum P D R) (h' : IsSum P D' R') (hV : IsSum R V R') :
    IsSum D V D' := by
  have hRR := (sum_compatible_left hV).symm
  have hP : ∀ {W}, Compat P W → Compat R W → Compat R' W → Compat D W ∧ Compat V W ∧ Compat D' W ∧
      ipL D' W = ipL D W + ipL V W := fun {W} h₁ h₂ h₃ => by
    have hD := h.compat_of_isSum_right h₁ h₂
    have hV' := hV.compat_of_isSum_right h₂ h₃
    have hD' := h'.compat_of_isSum_right h₁ h₃
    refine ⟨hD, hV', hD', ?_⟩
    linarith [h.ipL h₁ hD, hV.ipL h₂ hV', h'.ipL h₁ hD']
  have a₁ := hP (compatible_self P) (sum_compatible_left h) (sum_compatible_left h')
  have a₂ := hP (sum_compatible_left h).symm (compatible_self R) hRR.symm
  have a₃ := hP (sum_compatible_left h').symm hRR (compatible_self R')
  have b₁ := hP a₁.1.symm a₂.1.symm a₃.1.symm
  have b₂ := hP a₁.2.1.symm a₂.2.1.symm a₃.2.1.symm
  have b₃ := hP a₁.2.2.1.symm a₂.2.2.1.symm a₃.2.2.1.symm
  exact isSum_of_memberInner b₂.1 b₃.1 b₃.2.1 b₁.2.2.2 b₂.2.2.2 b₃.2.2.2

private theorem tendsto_inner_cone {E : Type*} [MetricSpace E] [HCone E] {x y : ℕ → E} {x' y' : E}
    (hx : Tendsto x atTop (𝓝 x')) (hy : Tendsto y atTop (𝓝 y')) :
    Tendsto (fun n => ip (x n) (y n)) atTop (𝓝 (ip x' y')) := by
  simpa only [Function.comp_def] using (continuous_coneInner.tendsto (x', y')).comp (hx.prodMk_nhds hy)
private theorem tendsto_box {E : Type*} [MetricSpace E] [HCone E] [Hadamard E] {x y : ℕ → E} {x' y' : E}
    (hx : Tendsto x atTop (𝓝 x')) (hy : Tendsto y atTop (𝓝 y')) :
    Tendsto (fun n => x n ⊞₂ y n) atTop (𝓝 (x' ⊞₂ y')) := by
  simpa only [Function.comp_def] using (continuous_box.tendsto (x', y')).comp (hx.prodMk_nhds hy)
def Lim (A : ℕ → Member a) (B : Member a) : Prop :=
  Tendsto (fun n => (A n).f 0) atTop (𝓝 (B.f 0)) ∧ Tendsto (fun n => (A n).h 0) atTop (𝓝 (B.h 0))
theorem lim_const (B : Member a) : Lim (fun _ => B) B := ⟨tendsto_const_nhds, tendsto_const_nhds⟩
theorem Lim.ipL {A : ℕ → Member a} (h : Lim A B) (W : Member a) :
    Tendsto (fun n => ipL (A n) W) atTop (𝓝 (ipL B W)) :=
  tendsto_inner_cone h.1 tendsto_const_nhds
theorem Lim.tendsto_memberInner_self {A : ℕ → Member a} (h : Lim A B) :
    Tendsto (fun n => Member.ipL (A n) (A n)) atTop (𝓝 (Member.ipL B B)) :=
  tendsto_inner_cone h.1 h.1
theorem Lim.shift {A : ℕ → Member a} (h : Lim A B) (k : ℕ) : Lim (fun n => A (n + k)) B :=
  ⟨h.1.comp (tendsto_add_atTop_nat k), h.2.comp (tendsto_add_atTop_nat k)⟩
theorem lim_smul {c : ℕ → ℝ≥0} {c' : ℝ≥0} {A : ℕ → Member a} (hc : Tendsto c atTop (𝓝 c')) (h : Lim A B) :
    Lim (fun n => c n • A n) (c' • B) :=
  ⟨(HCone.continuous_smul.tendsto (c', B.f 0)).comp (hc.prodMk_nhds h.1),
    (HCone.continuous_smul.tendsto (c', B.h 0)).comp (hc.prodMk_nhds h.2)⟩
theorem lim_sum {X Y Z : ℕ → Member a} {X' Y' Z' : Member a} (h : ∀ n, IsSum (X n) (Y n) (Z n))
    (h' : IsSum X' Y' Z') (hX : Lim X X') (hY : Lim Y Y') : Lim Z Z' := by
  constructor
  · simp only [(h _).2.1, h'.2.1]
    exact tendsto_box hX.1 hY.1
  · simp only [(h _).2.2, h'.2.2]
    exact tendsto_box hX.2 hY.2
theorem le_of_lim {X Y : ℕ → Member a} {X' Y' : Member a} (h : ∀ᶠ n in atTop, MemberLe (X n) (Y n))
    (hXX : ∀ m n, Compat (X m) (X n)) (hXY : ∀ m n, Compat (X m) (Y n)) (hYY : ∀ m n, Compat (Y m) (Y n))
    (hX : Lim X X') (hY : Lim Y Y') : MemberLe X' Y' := by
  obtain ⟨k, hk⟩ := eventually_atTop.1 h
  exact MemberLe.of_tendsto (fun n => hk (n + k) (Nat.le_add_left k n)) (fun _ _ => hXX _ _) (fun _ _ => hXY _ _)
    (fun _ _ => hYY _ _) (hX.shift k) (hY.shift k)

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
theorem NW_le_half_sub_add {R D π : Member a} (hX : IsSum R D X) (hA : IsSum R C A) (hXA : Compat X A) (hR : Compat R π)
    (hXπ : Compat X π) (hAπ : Compat A π) : MemberDifferenceFunctional X A π ≤ (ipL X π - ipL A π) / 2 + ipL C π := by
  have hD := hX.compat_of_isSum_right hR hXπ
  have hC := hA.compat_of_isSum_right hR hAπ
  have hXR := sum_compatible_left hX
  have hXC := (hA.compat_of_isSum_right hXR.symm hXA.symm).symm
  have h := NW_subadditive_left (isSum_zero (compatible_self X)) hA hXR hXC (compatible_smul_left hXR 0) (compatible_smul_left hXC 0) π
  rw [NW_eq_half_ipL_of_isSum hX hD, NW_swap _ C, NW_eq_half_ipL_of_isSum (isSum_zero hXC.symm).symm hC] at h
  linarith [hX.ipL hR hD, hA.ipL hR hC]
theorem S_sq_of_unstable (h : A.Unstable) : A.S ^ 2 = (p - 1) ^ 2 * ipL A A / 2 := by
  classical
  have h₁ := (compatible_self A).inner_leg_leg_eq_ite OnePoint.infty OnePoint.infty
  rw [ite_eq_left rfl, coneInner_self] at h₁
  rw [S, h, mul_pow, h₁]
  ring
theorem rounding_one [IsAlgClosed K] (hM : M.mass = 1) {P R : Member a} (hP : P.Unstable) (hR : R.Unstable)
    (h : Compat P R) : (p + 1) * ipL P R ≤ p * ipL P P + ipL R R := by
  have h₁ := S_le_gap hM P hR
  have h₂ : P.S ^ 2 ≤ gap P R ^ 2 := pow_le_pow_left₀ (nrm_nonneg _) h₁ 2
  rw [S_sq_of_unstable hP, gap_sq h, ← memberInner_self, ← memberInner_self] at h₂
  linarith

end AbcFoundations.JetTheory.OrthogonalMeasure
