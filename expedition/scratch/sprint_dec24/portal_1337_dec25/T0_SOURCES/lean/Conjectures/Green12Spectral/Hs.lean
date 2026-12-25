import Conjectures.Green12Spectral.Setting
import Conjectures.Green12Spectral.Tri

/-!
# The Hilbert–Schmidt estimate for the two-factor term
-/

open Finset
open scoped BigOperators

namespace Green12Spectral

set_option linter.unusedSectionVars false

namespace Host

variable {X Y : Type*} [Fintype X] [Fintype Y] (H : Host X Y)

/-- The constant `M` of the Hilbert–Schmidt bound. -/
noncomputable def Mc (s : ℝ) : ℝ :=
  if H.C ≤ 2 then 1 else (H.C - 1) * (1 + (H.C - 2) * s)

theorem C_ge_one : 1 ≤ H.C := by
  have hX : Nonempty X := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := H.he1
    simp at this
  obtain ⟨x⟩ := hX
  have h1 := H.hrow x
  have h2 : ∑ y, H.f y ^ 2 * H.W x y ≤ ∑ y, H.f y ^ 2 * H.C :=
    Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (H.hWC x y) (sq_nonneg _))
  rw [← Finset.sum_mul, H.hf1] at h2
  linarith

theorem gh_sq_le (c : X) (b : Y) :
    H.gh c b ^ 2 ≤ H.e c ^ 2 * H.f b ^ 2 * (1 + (H.C - 2) * H.W c b) := by
  unfold gh
  have h0 := H.hW0 c b
  have hC := H.hWC c b
  have : (H.W c b - 1) ^ 2 ≤ 1 + (H.C - 2) * H.W c b := by nlinarith
  calc (H.e c * H.f b * (H.W c b - 1)) ^ 2 = H.e c ^ 2 * H.f b ^ 2 * (H.W c b - 1) ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)

theorem gh_sq_le_small (hC : H.C ≤ 2) (c : X) (b : Y) :
    H.gh c b ^ 2 ≤ H.e c ^ 2 * H.f b ^ 2 := by
  unfold gh
  have h0 := H.hW0 c b
  have h1 := H.hWC c b
  have : (H.W c b - 1) ^ 2 ≤ 1 := by nlinarith
  calc (H.e c * H.f b * (H.W c b - 1)) ^ 2 = H.e c ^ 2 * H.f b ^ 2 * (H.W c b - 1) ^ 2 := by ring
    _ ≤ H.e c ^ 2 * H.f b ^ 2 * 1 := mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := mul_one _

theorem row_sq_le (a : X) : ∑ b, H.gh a b ^ 2 ≤ H.e a ^ 2 * (H.C - 1) := by
  calc ∑ b, H.gh a b ^ 2 ≤ ∑ b, H.e a ^ 2 * (H.f b ^ 2 * (1 + (H.C - 2) * H.W a b)) :=
        Finset.sum_le_sum (fun b _ => by
          have := H.gh_sq_le a b
          calc _ ≤ _ := this
            _ = _ := by ring)
    _ = H.e a ^ 2 * (1 + (H.C - 2) * 1) := by
        rw [← Finset.mul_sum]
        congr 1
        have : ∀ b, H.f b ^ 2 * (1 + (H.C - 2) * H.W a b) =
            H.f b ^ 2 + (H.C - 2) * (H.f b ^ 2 * H.W a b) := fun b => by ring
        simp_rw [this]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, H.hf1, H.hrow a]
    _ = _ := by ring

theorem col_sq_le (d : Y) : ∑ c, H.gh c d ^ 2 ≤ H.f d ^ 2 * (H.C - 1) := by
  calc ∑ c, H.gh c d ^ 2 ≤ ∑ c, H.f d ^ 2 * (H.e c ^ 2 * (1 + (H.C - 2) * H.W c d)) :=
        Finset.sum_le_sum (fun c _ => by
          have := H.gh_sq_le c d
          calc _ ≤ _ := this
            _ = _ := by ring)
    _ = H.f d ^ 2 * (1 + (H.C - 2) * 1) := by
        rw [← Finset.mul_sum]
        congr 1
        have : ∀ c, H.e c ^ 2 * (1 + (H.C - 2) * H.W c d) =
            H.e c ^ 2 + (H.C - 2) * (H.e c ^ 2 * H.W c d) := fun c => by ring
        simp_rw [this]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, H.he1, H.hcol d]
    _ = _ := by ring

/-- The inner sum of the Hilbert–Schmidt computation. -/
noncomputable def Iab (a : X) (d : Y) : ℝ := ∑ b, ∑ c, H.W a b * H.W c d * H.gh c b ^ 2

theorem Iab_le_small (hC : H.C ≤ 2) (a : X) (d : Y) : H.Iab a d ≤ 1 := by
  unfold Iab
  calc ∑ b, ∑ c, H.W a b * H.W c d * H.gh c b ^ 2
      ≤ ∑ b, ∑ c, (H.f b ^ 2 * H.W a b) * (H.e c ^ 2 * H.W c d) := by
        refine Finset.sum_le_sum (fun b _ => Finset.sum_le_sum (fun c _ => ?_))
        have := H.gh_sq_le_small hC c b
        have h1 := H.hW0 a b
        have h2 := H.hW0 c d
        calc H.W a b * H.W c d * H.gh c b ^ 2
            ≤ H.W a b * H.W c d * (H.e c ^ 2 * H.f b ^ 2) :=
              mul_le_mul_of_nonneg_left this (mul_nonneg h1 h2)
          _ = _ := by ring
    _ = 1 := by
        rw [← Finset.sum_mul_sum, H.hrow a, H.hcol d]; norm_num

/-- The three-edge path kernel. -/
noncomputable def Pad (a : X) (d : Y) : ℝ :=
  ∑ b, ∑ c, H.f b ^ 2 * H.W a b * (H.e c ^ 2 * H.W c b) * H.W c d

theorem G_col (y : Y) : ∑ c, H.e c ^ 2 * (H.W c y - 1) = 0 := by
  have : ∀ c, H.e c ^ 2 * (H.W c y - 1) = H.e c ^ 2 * H.W c y - H.e c ^ 2 := fun c => by ring
  simp_rw [this]
  rw [Finset.sum_sub_distrib, H.hcol y, H.he1]; ring

theorem G_row (x : X) : ∑ b, H.f b ^ 2 * (H.W x b - 1) = 0 := by
  have : ∀ b, H.f b ^ 2 * (H.W x b - 1) = H.f b ^ 2 * H.W x b - H.f b ^ 2 := fun b => by ring
  simp_rw [this]
  rw [Finset.sum_sub_distrib, H.hrow x, H.hf1]; ring

theorem Pad_eq (a : X) (d : Y) :
    H.Pad a d = 1 + ∑ b, ∑ c, H.f b ^ 2 * H.e c ^ 2 * (H.W a b - 1) * (H.W c b - 1) *
      (H.W c d - 1) := by
  set Tb : Y → ℝ := fun b => ∑ c, H.e c ^ 2 * (H.W c b - 1) * (H.W c d - 1) with hTb
  have step1 : ∀ b, ∑ c, H.e c ^ 2 * (1 + (H.W c b - 1)) * (1 + (H.W c d - 1)) = 1 + Tb b := by
    intro b
    have : ∀ c, H.e c ^ 2 * (1 + (H.W c b - 1)) * (1 + (H.W c d - 1)) =
        H.e c ^ 2 + H.e c ^ 2 * (H.W c b - 1) + H.e c ^ 2 * (H.W c d - 1) +
          H.e c ^ 2 * (H.W c b - 1) * (H.W c d - 1) := fun c => by ring
    simp_rw [this]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, H.he1,
      H.G_col b, H.G_col d]
    simp only [hTb]; ring
  have step2 : H.Pad a d = ∑ b, H.f b ^ 2 * (1 + (H.W a b - 1)) * (1 + Tb b) := by
    unfold Pad
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [← step1 b, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    ring
  have hTT : ∑ b, H.f b ^ 2 * Tb b = 0 := by
    simp only [hTb]
    have : ∀ b, H.f b ^ 2 * ∑ c, H.e c ^ 2 * (H.W c b - 1) * (H.W c d - 1) =
        ∑ c, H.e c ^ 2 * (H.W c d - 1) * (H.f b ^ 2 * (H.W c b - 1)) := by
      intro b; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun c _ => by ring)
    simp_rw [this]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun c _ => ?_)
    rw [← Finset.mul_sum, H.G_row c, mul_zero]
  have step3 : ∀ b, H.f b ^ 2 * (1 + (H.W a b - 1)) * (1 + Tb b) =
      H.f b ^ 2 + H.f b ^ 2 * (H.W a b - 1) + H.f b ^ 2 * Tb b +
        ∑ c, H.f b ^ 2 * H.e c ^ 2 * (H.W a b - 1) * (H.W c b - 1) * (H.W c d - 1) := by
    intro b
    have : ∑ c, H.f b ^ 2 * H.e c ^ 2 * (H.W a b - 1) * (H.W c b - 1) * (H.W c d - 1) =
        H.f b ^ 2 * (H.W a b - 1) * Tb b := by
      simp only [hTb]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun c _ => by ring)
    rw [this]; ring
  rw [step2]
  simp_rw [step3]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, H.hf1,
    H.G_row a, hTT]
  ring

theorem Pad_le {s : ℝ} (hs : 0 ≤ s) (hT : OpT H.gh s) (a : X) (d : Y) :
    H.Pad a d ≤ 1 + (H.C - 1) * s := by
  rw [H.Pad_eq]
  set R' : ℝ := ∑ b, ∑ c, H.f b ^ 2 * H.e c ^ 2 * (H.W a b - 1) * (H.W c b - 1) *
      (H.W c d - 1) with hR'
  set v : Y → ℝ := fun b => ∑ c, H.gh c b * H.gh c d with hv
  have hR : ∑ b, H.gh a b * v b = H.e a * H.f d * R' := by
    simp only [hv, hR']
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    unfold gh; ring
  have hCS : (∑ b, H.gh a b * v b) ^ 2 ≤ (∑ b, H.gh a b ^ 2) * ∑ b, v b ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hv2 : ∑ b, v b ^ 2 ≤ s ^ 2 * ∑ c, H.gh c d ^ 2 := by
    have := hT (fun c => H.gh c d)
    simpa [hv] using this
  have hC1 : 0 ≤ H.C - 1 := by linarith [H.C_ge_one]
  have hrow := H.row_sq_le a
  have hcol := H.col_sq_le d
  have hea := H.he a
  have hfd := H.hf d
  have hsum0 : 0 ≤ ∑ b, H.gh a b ^ 2 := Finset.sum_nonneg (fun b _ => sq_nonneg _)
  have hsum1 : 0 ≤ ∑ b, v b ^ 2 := Finset.sum_nonneg (fun b _ => sq_nonneg _)
  have h1 : (H.e a * H.f d * R') ^ 2 ≤ (H.e a * H.f d * ((H.C - 1) * s)) ^ 2 := by
    rw [← hR]
    calc (∑ b, H.gh a b * v b) ^ 2 ≤ (∑ b, H.gh a b ^ 2) * ∑ b, v b ^ 2 := hCS
      _ ≤ (H.e a ^ 2 * (H.C - 1)) * (s ^ 2 * (H.f d ^ 2 * (H.C - 1))) := by
          refine mul_le_mul hrow (hv2.trans ?_) hsum1 (by positivity)
          exact mul_le_mul_of_nonneg_left hcol (sq_nonneg s)
      _ = _ := by ring
  have hpos : 0 < H.e a * H.f d := mul_pos hea hfd
  have h2 : R' ^ 2 ≤ ((H.C - 1) * s) ^ 2 := by
    have : (H.e a * H.f d) ^ 2 * R' ^ 2 ≤ (H.e a * H.f d) ^ 2 * ((H.C - 1) * s) ^ 2 := by
      nlinarith [h1]
    exact le_of_mul_le_mul_left this (by positivity)
  have h3 : R' ≤ (H.C - 1) * s := by
    have := abs_le_of_sq_le_sq' h2 (mul_nonneg hC1 hs)
    exact this.2
  linarith

theorem Iab_le_big (a : X) (d : Y) : H.Iab a d ≤ 1 + (H.C - 2) * H.Pad a d := by
  unfold Iab Pad
  have hC := H.C_ge_one
  calc ∑ b, ∑ c, H.W a b * H.W c d * H.gh c b ^ 2
      ≤ ∑ b, ∑ c, ((H.f b ^ 2 * H.W a b) * (H.e c ^ 2 * H.W c d) +
          (H.C - 2) * (H.f b ^ 2 * H.W a b * (H.e c ^ 2 * H.W c b) * H.W c d)) := by
        refine Finset.sum_le_sum (fun b _ => Finset.sum_le_sum (fun c _ => ?_))
        have := H.gh_sq_le c b
        have h1 := H.hW0 a b
        have h2 := H.hW0 c d
        calc H.W a b * H.W c d * H.gh c b ^ 2
            ≤ H.W a b * H.W c d * (H.e c ^ 2 * H.f b ^ 2 * (1 + (H.C - 2) * H.W c b)) :=
              mul_le_mul_of_nonneg_left this (mul_nonneg h1 h2)
          _ = _ := by ring
    _ = 1 + (H.C - 2) * ∑ b, ∑ c, H.f b ^ 2 * H.W a b * (H.e c ^ 2 * H.W c b) * H.W c d := by
        simp_rw [Finset.sum_add_distrib]
        rw [← Finset.sum_mul_sum, H.hrow a, H.hcol d, one_mul]
        congr 1
        simp_rw [← Finset.mul_sum]
    _ = _ := rfl

theorem Mc_nonneg (s : ℝ) (hs : 0 ≤ s) : 0 ≤ H.Mc s := by
  have hC := H.C_ge_one
  unfold Mc
  split_ifs with h
  · norm_num
  · push Not at h
    have : 0 ≤ H.C - 1 := by linarith
    have : 0 ≤ 1 + (H.C - 2) * s := by nlinarith
    positivity

theorem Iab_le_Mc {s : ℝ} (hs : 0 ≤ s) (hT : OpT H.gh s) (a : X) (d : Y) :
    H.Iab a d ≤ H.Mc s := by
  by_cases hC : H.C ≤ 2
  · have := H.Iab_le_small hC a d
    simp only [Mc, hC, ite_true]
    exact this
  · push Not at hC
    have h1 := H.Iab_le_big a d
    have h2 := H.Pad_le hs hT a d
    have h3 : (H.C - 2) * H.Pad a d ≤ (H.C - 2) * (1 + (H.C - 1) * s) :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    simp only [Mc, not_le.mpr hC, ite_false]
    nlinarith

/-- Hilbert–Schmidt bound for the two-factor kernel. -/
theorem hs_bound {s : ℝ} (hs : 0 ≤ s) (hT : OpT H.gh s) (Hm : X → Y → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, H.W a b * H.W c d * Hm a d ^ 2 * H.gh c b ^ 2 ≤
      H.Mc s * ∑ a, ∑ d, Hm a d ^ 2 := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, H.W a b * H.W c d * Hm a d ^ 2 * H.gh c b ^ 2 =
      ∑ a, ∑ d, Hm a d ^ 2 * H.Iab a d := by
    refine Finset.sum_congr rfl (fun a _ => ?_)
    calc ∑ b, ∑ c, ∑ d, H.W a b * H.W c d * Hm a d ^ 2 * H.gh c b ^ 2
        = ∑ b, ∑ d, ∑ c, H.W a b * H.W c d * Hm a d ^ 2 * H.gh c b ^ 2 :=
          Finset.sum_congr rfl (fun b _ => Finset.sum_comm)
      _ = ∑ d, ∑ b, ∑ c, H.W a b * H.W c d * Hm a d ^ 2 * H.gh c b ^ 2 := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl (fun d _ => ?_)
          unfold Iab
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun b _ => ?_)
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun c _ => by ring)
  rw [h1, Finset.mul_sum]
  refine Finset.sum_le_sum (fun a _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun d _ => ?_)
  calc Hm a d ^ 2 * H.Iab a d ≤ Hm a d ^ 2 * H.Mc s :=
        mul_le_mul_of_nonneg_left (H.Iab_le_Mc hs hT a d) (sq_nonneg _)
    _ = _ := by ring

end Host

end Green12Spectral
