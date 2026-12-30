module

public import AbcConjecture.Foundations.Spectral.ArrayDefs

@[expose] public section

open Finset

namespace AbcFoundations.SpectralArray.SitePlacesCoordinates

noncomputable def pt (i : Fin 2) (x y : ℝ) : E2 := WithLp.toLp 2 fun j => if j = i then x else y

theorem abs_pt_le (i : Fin 2) {x y : ℝ} (hx : |x| ≤ 2) (hy : |y| ≤ 2) (j : Fin 2) : |pt i x y j| ≤ 2 := by
  simp only [pt]
  split_ifs <;> assumption

theorem l1_pt (i : Fin 2) (x x' y : ℝ) :
    |pt i x y 0 - pt i x' y 0| + |pt i x y 1 - pt i x' y 1| = |x - x'| := by
  fin_cases i <;> simp [pt]

theorem dist_pt (i : Fin 2) (x y x' y' : ℝ) :
    dist (pt i x y) (pt i x' y') = √((x - x') ^ 2 + (y - y') ^ 2) := by
  fin_cases i <;> simp [pt, EuclideanSpace.dist_eq, Real.dist_eq, add_comm]

theorem le_dist_pt (i : Fin 2) (x y x' y' : ℝ) : |x - x'| ≤ dist (pt i x y) (pt i x' y') := by
  rw [dist_pt]
  exact Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

theorem dist_pt_le (i : Fin 2) (x y x' y' : ℝ) : dist (pt i x y) (pt i x' y') ≤ |x - x'| + |y - y'| := by
  rw [dist_pt, Real.sqrt_le_left (by positivity), add_sq, sq_abs, sq_abs]
  linarith [mul_nonneg (abs_nonneg (x - x')) (abs_nonneg (y - y'))]

theorem dist_pt_le_sq (i : Fin 2) {x x' : ℝ} (y y' : ℝ) (hx : 1 / 2 ≤ |x - x'|) :
    dist (pt i x y) (pt i x' y') ≤ |x - x'| + (y - y') ^ 2 := by
  rw [dist_pt, Real.sqrt_le_left (by positivity), add_sq, sq_abs]
  nlinarith [sq_nonneg (y - y'), sq_nonneg ((y - y') ^ 2)]

variable {g m h : ℕ}

noncomputable def wall (g n : ℕ) : ℝ := -1 + 2 * (n : ℝ) / g

noncomputable def mid (g n : ℕ) : ℝ := -1 + (2 * (n : ℝ) + 1) / g

theorem abs_wall_le {n : ℕ} (hn : n ≤ g) : |wall g n| ≤ 2 := by
  have h0 : 0 ≤ 2 * (n : ℝ) / g := by positivity
  have h1 : 2 * (n : ℝ) / g ≤ 2 := by
    refine div_le_of_le_mul₀ (by positivity) zero_le_two ?_
    gcongr
  rw [wall, abs_le]
  constructor <;> linarith

theorem abs_mid_le (n : Fin g) : |mid g n| ≤ 2 := by
  have h0 : 0 ≤ (2 * (n : ℝ) + 1) / g := by positivity
  have h1 : (2 * (n : ℝ) + 1) / g ≤ 2 := by
    refine div_le_of_le_mul₀ (by positivity) zero_le_two ?_
    have : (n : ℝ) + 1 ≤ g := by exact_mod_cast n.2
    linarith
  rw [mid, abs_le]
  constructor <;> linarith

theorem mid_sub_wall (g n : ℕ) : mid g n - wall g n = 1 / g := by
  rw [mid, wall]; ring

theorem mid_sub_wall_succ (g n : ℕ) : mid g n - wall g (n + 1) = -(1 / g) := by
  rw [mid, wall]; push_cast; ring

theorem wall_mul (hh : 0 < h) (a : ℕ) : wall (2 * m * h) (a * h) = a / m - 1 := by
  have : (h : ℝ) ≠ 0 := by positivity
  rw [wall]; push_cast
  rcases eq_or_ne (m : ℝ) 0 with hm | hm
  · simp [hm]
  · field_simp; ring

theorem mid_sub_cell (n : Fin (2 * m * h)) :
    mid (2 * m * h) n - ((n.divNat : ℕ) / m - 1) ∈ Set.Icc (0 : ℝ) (1 / m) := by
  have hg : 0 < 2 * m * h := n.pos
  have hh : 0 < h := Nat.pos_of_mul_pos_left hg
  have hm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by nlinarith [Nat.pos_of_mul_pos_right hg])
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have hn : (n : ℝ) = h * (n.divNat : ℕ) + (n % h : ℕ) := by exact_mod_cast (Nat.div_add_mod n h).symm
  have hk : ((n % h : ℕ) : ℝ) + 1 ≤ h := by exact_mod_cast Nat.mod_lt n hh
  have e : mid (2 * m * h) n - ((n.divNat : ℕ) / m - 1) = (2 * (n % h : ℕ) + 1) / (2 * m * h) := by
    rw [mid, hn]; push_cast; field_simp; ring
  rw [e]
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) hm]
  nlinarith

def site (i : Fin 2) (x r : Fin g) : Site g := fun j => if j = i then x else r

@[simp] theorem site_self (i : Fin 2) (x r : Fin g) : site i x r i = x := ite_eq_left rfl

@[simp] theorem site_rev (i : Fin 2) (x r : Fin g) : site i x r i.rev = r := by
  fin_cases i <;> rfl

theorem cell_site {a : ℕ} (i : Fin 2) (x r : Fin (a * h)) : cell (site i x r) = site i x.divNat r.divNat := by
  funext j
  simp only [cell, site]
  split_ifs <;> rfl

theorem sum_site (i : Fin 2) (f : Site g → ℝ) : ∑ s, f s = ∑ r, ∑ x, f (site i x r) := by
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv ⟨fun s => (s i.rev, s i), fun p => site i p.2 p.1, fun s => ?_, fun p => ?_⟩ _ _
    fun s => congrArg f ?_
  · funext j; fin_cases i <;> fin_cases j <;> rfl
  · simp
  · funext j; fin_cases i <;> fin_cases j <;> rfl

theorem sitePos_eq (s : Site g) (i : Fin 2) : sitePos s = pt i (mid g (s i)) (mid g (s i.rev)) := by
  ext j; fin_cases i <;> fin_cases j <;> rfl

theorem jointPos_eq (e : Joint g) : jointPos e = pt e.1 (wall g e.2.1) (mid g e.2.2) := rfl

theorem jointPos_arm_eq (s : Site g) (i : Fin 2) (b : Bool) :
    jointPos (arm s (i, b)) = pt i (wall g (if b then s i + 1 else s i)) (mid g (s i.rev)) := by
  cases b <;> rfl

theorem abs_sitePos_le (s : Site g) (j : Fin 2) : |sitePos s j| ≤ 2 := abs_mid_le (s j)

theorem abs_jointPos_le (e : Joint g) (j : Fin 2) : |jointPos e j| ≤ 2 :=
  abs_pt_le _ (abs_wall_le (Nat.lt_succ_iff.1 e.2.1.2)) (abs_mid_le _) j

theorem gridPos_target (α : Site (2 * m)) (i : Fin 2) (b : Bool) : gridPos (target α (i, b)) =
    pt i ((α i : ℕ) / m - 1 + if b then 1 else -1) ((α i.rev : ℕ) / m - 1) := by
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by have := (α i).pos; omega)
  ext j
  fin_cases i <;> fin_cases j <;> cases b <;> simp [gridPos, target, pt] <;> field_simp <;> ring

theorem gridPos_home_eq (e : End (2 * m)) :
    gridPos (home e) = pt e.1 (if e.2.1 then 1 else -1) ((e.2.2 : ℕ) / m - 1) := by
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by have := e.2.2.pos; omega)
  obtain ⟨i, b, r⟩ := e
  ext j
  fin_cases i <;> fin_cases j <;> cases b <;> simp [gridPos, home, pt] <;> field_simp <;> ring

theorem jointPos_endJoint (e : End g) : jointPos (port e) = pt e.1 (if e.2.1 then 1 else -1) (mid g e.2.2) := by
  have hg : (g : ℝ) ≠ 0 := by exact_mod_cast e.2.2.pos.ne'
  obtain ⟨i, b, r⟩ := e
  rw [jointPos_eq]
  cases b
  · simp [port, wall]
  · simp only [port, wall, ite_true, Fin.val_last, mul_div_cancel_right₀ _ hg]
    norm_num

theorem dist_endJoint_gridPos_le (e : End (2 * m * h)) : dist (jointPos (port e)) (gridPos (home (coarse e))) ≤ 1 / m := by
  have hv := mid_sub_cell e.2.2
  have hyp417 : gridPos (home (coarse e)) = pt e.1 (if e.2.1 then 1 else -1) ((e.2.2.divNat : ℕ) / m - 1) :=
    gridPos_home_eq _
  rw [jointPos_endJoint, hyp417]
  refine (dist_pt_le ..).trans ?_
  rw [sub_self, abs_zero, zero_add, abs_of_nonneg hv.1]
  exact hv.2

theorem dist_site_target (s : Site (2 * m * h)) (l : Leg) :
    |dist (sitePos s) (gridPos (target (cell s) l)) - 1| ≤ 2 / m := by
  obtain ⟨i, b⟩ := l
  have hu := mid_sub_cell (s i)
  have hv := mid_sub_cell (s i.rev)
  rw [sitePos_eq s i, gridPos_target]
  simp only [cell]
  generalize mid _ (s i) = x at *
  generalize mid _ (s i.rev) = y at *
  generalize (((s i).divNat : ℕ) : ℝ) / m - 1 = a at *
  generalize (((s i.rev).divNat : ℕ) : ℝ) / m - 1 = β at *
  have hb : |(if b then 1 else -1 : ℝ)| = 1 := by cases b <;> simp
  generalize (if b then 1 else -1 : ℝ) = σ at *
  have h1 := le_dist_pt i x y (a + σ) β
  have h2 := dist_pt_le i x y (a + σ) β
  have h3 : |(|x - (a + σ)| - 1)| ≤ x - a := by
    rw [← hb, abs_sub_comm x]
    refine (abs_abs_sub_abs_le _ _).trans_eq ?_
    rw [show a + σ - x - σ = -(x - a) by ring, abs_neg, abs_of_nonneg hu.1]
  rw [abs_of_nonneg hv.1] at h2
  rw [abs_le] at h3 ⊢
  have h4 : (2 : ℝ) / m = 1 / m + 1 / m := by ring
  constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]

theorem dist_walls_target (hm : 2 ≤ m) (i : Fin 2) (b : Bool) (a : Fin (2 * m)) (r : Fin (2 * m * h)) :
    1 / m - 1 / m ^ 2 ≤ (if b then 1 else -1 : ℝ) *
      (dist (pt i (wall (2 * m * h) (a * h)) (mid (2 * m * h) r)) (gridPos (target (site i a r.divNat) (i, b))) -
        dist (pt i (wall (2 * m * h) ((a + 1) * h)) (mid (2 * m * h) r))
          (gridPos (target (site i a r.divNat) (i, b)))) := by
  have hh : 0 < h := Nat.pos_of_mul_pos_left r.pos
  have hv := mid_sub_cell r
  have hm0 : (0 : ℝ) ≤ 1 / m := by positivity
  have hm2 : (1 : ℝ) / m ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by exact_mod_cast hm)
  rw [gridPos_target, wall_mul hh, wall_mul hh, site_self, site_rev, Nat.cast_succ, add_div, ← one_div_pow]
  generalize mid _ r = y at *
  generalize ((r.divNat : ℕ) : ℝ) / m - 1 = β at *
  generalize ((a : ℕ) : ℝ) / m = x
  generalize (1 : ℝ) / m = μ at *
  have hsq : (y - β) ^ 2 ≤ μ ^ 2 := pow_le_pow_left₀ hv.1 hv.2 2
  cases b
  · have e₁ : |x - 1 - (x - 1 + -1)| = 1 := by norm_num
    have e₂ : |x + μ - 1 - (x - 1 + -1)| = 1 + μ := by rw [abs_of_nonneg] <;> linarith
    have h₁ := dist_pt_le_sq i y β ((by norm_num : (1 : ℝ) / 2 ≤ 1).trans e₁.ge)
    have h₂ := le_dist_pt i (x + μ - 1) y (x - 1 + -1) β
    simp only [Bool.false_eq_true, ite_false]
    linarith
  · have e₁ : |x - 1 - (x - 1 + 1)| = 1 := by norm_num
    have e₂ : |x + μ - 1 - (x - 1 + 1)| = 1 - μ := by rw [abs_of_nonpos] <;> linarith
    have h₁ := le_dist_pt i (x - 1) y (x - 1 + 1) β
    have h₂ := dist_pt_le_sq i y β ((by linarith : (1 : ℝ) / 2 ≤ 1 - μ).trans e₂.ge)
    simp only [ite_true]
    linarith

end AbcFoundations.SpectralArray.SitePlacesCoordinates
