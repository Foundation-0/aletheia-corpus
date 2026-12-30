module

public import AbcConjecture.Foundations.Spectral.Strain.Places
public import AbcConjecture.Foundations.Spectral.PlacedFunctional

@[expose] public section

open Finset

namespace AbcFoundations.SpectralArray.SitePlacesCoordinates

theorem sum_telescope {n h : ℕ} (φ : Fin n → ℕ → ℝ) :
    ∑ x : Fin (n * h), (φ x.divNat x - φ x.divNat (x + 1)) = ∑ a : Fin n, (φ a (a * h) - φ a ((a + 1) * h)) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  have hdiv : ∀ k : Fin h, (finProdFinEquiv (a, k)).divNat = a := fun k =>
    congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (a, k))
  have := sum_range_sub' (fun k => φ a (k + h * a)) h
  rw [sum_range, zero_add] at this
  simp only [hdiv, finProdFinEquiv_apply_val, add_right_comm _ (h * a) 1, this]
  congr 2 <;> ring

variable {P : Type} (F : PFun P) {g m h : ℕ} {κ : ℝ} (ι : Grid m → P) (Φ : E2 → P)

def Short : Prop :=
  ∀ a a' : E2, (∀ i, |a i| ≤ 2) → (∀ i, |a' i| ≤ 2) → F.d (Φ a) (Φ a') ≤ |a 0 - a' 0| + |a 1 - a' 1|

def Near (κ : ℝ) : Prop := ∀ a : E2, (∀ i, |a i| ≤ 2) → ∀ p, |F.d (Φ a) (ι p) - dist a (gridPos p)| ≤ κ

noncomputable def slack (s : Site (2 * m * h)) (l : Leg) : ℝ :=
  1 / (2 * m * h : ℕ) -
    (F.d (Φ (sitePos s)) (ι (target (cell s) l)) - F.d (Φ (jointPos (arm s l))) (ι (target (cell s) l)))

variable {F Φ}

theorem Short.d_sitePos_jointPos_arm_le (hΦ : Short F Φ) (s : Site g) (l : Leg) :
    F.d (Φ (sitePos s)) (Φ (jointPos (arm s l))) ≤ 1 / g := by
  obtain ⟨i, b⟩ := l
  refine (hΦ _ _ (abs_sitePos_le s) (abs_jointPos_le _)).trans_eq ?_
  have hg : (0 : ℝ) ≤ 1 / g := by positivity
  rw [sitePos_eq s i, jointPos_arm_eq, l1_pt]
  cases b
  · simp only [Bool.false_eq_true, ite_false, mid_sub_wall, abs_of_nonneg hg]
  · simp only [ite_true, mid_sub_wall_succ, abs_neg, abs_of_nonneg hg]

theorem Short.slack_le (hΦ : Short F Φ) (s : Site (2 * m * h)) (i : Fin 2) (b : Bool) :
    slack F ι Φ s (i, b) ≤ 2 / (2 * m * h : ℕ) - (if b then 1 else -1) *
      (F.d (Φ (pt i (wall (2 * m * h) (s i)) (mid (2 * m * h) (s i.rev)))) (ι (target (cell s) (i, b))) -
        F.d (Φ (pt i (wall (2 * m * h) (s i + 1)) (mid (2 * m * h) (s i.rev)))) (ι (target (cell s) (i, b)))) := by
  have h₁ := F.d_triangle (Φ (jointPos (arm s (i, !b)))) (Φ (sitePos s)) (ι (target (cell s) (i, b)))
  have h₂ := hΦ.d_sitePos_jointPos_arm_le s (i, !b)
  have h₃ : (2 : ℝ) / (2 * m * h : ℕ) = 1 / (2 * m * h : ℕ) + 1 / (2 * m * h : ℕ) := by ring
  rw [F.d_comm] at h₂
  rw [slack]
  rw [jointPos_arm_eq] at h₁ h₂ ⊢
  cases b <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, Bool.not_false, Bool.not_true] at h₁ h₂ ⊢ <;> linarith

variable {ι}

theorem Short.sum_slack_line (hΦ : Short F Φ) (hι : Near F ι Φ κ) (hm : 2 ≤ m) (i : Fin 2) (b : Bool)
    (r : Fin (2 * m * h)) : ∑ x, slack F ι Φ (site i x r) (i, b) ≤ 2 * m * (1 / m ^ 2 + 2 * κ) := by
  have hg : ((2 * m * h : ℕ) : ℝ) ≠ 0 := by exact_mod_cast r.pos.ne'
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  set φ : Fin (2 * m) → ℕ → ℝ := fun a n =>
    F.d (Φ (pt i (wall (2 * m * h) n) (mid (2 * m * h) r))) (ι (target (site i a r.divNat) (i, b))) with hφ
  have hcell : ∀ a : Fin (2 * m),
      1 / m - 1 / m ^ 2 - 2 * κ ≤ (if b then 1 else -1 : ℝ) * (φ a (a * h) - φ a ((a + 1) * h)) := fun a => by
    have hE := dist_walls_target hm i b a r
    have h₁ := abs_le.1 (hι _ (abs_pt_le i (abs_wall_le (Nat.mul_le_mul_right h a.2.le)) (abs_mid_le r))
      (target (site i a r.divNat) (i, b)))
    have h₂ := abs_le.1 (hι _ (abs_pt_le i (abs_wall_le (Nat.mul_le_mul_right h (Nat.succ_le_of_lt a.2)))
      (abs_mid_le r)) (target (site i a r.divNat) (i, b)))
    simp only [hφ]
    cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hE ⊢ <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  calc ∑ x, slack F ι Φ (site i x r) (i, b)
      ≤ ∑ x : Fin (2 * m * h), (2 / (2 * m * h : ℕ) - (if b then 1 else -1 : ℝ) *
          (φ x.divNat x - φ x.divNat (x + 1))) := sum_le_sum fun x _ => by
        simpa only [site_self, site_rev, cell_site] using hΦ.slack_le ι (site i x r) i b
    _ = 2 - ∑ a : Fin (2 * m), (if b then 1 else -1 : ℝ) * (φ a (a * h) - φ a ((a + 1) * h)) := by
        rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_telescope, sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_div_cancel₀ _ hg]
    _ ≤ 2 - ∑ _a : Fin (2 * m), (1 / m - 1 / m ^ 2 - 2 * κ) := sub_le_sub_left (sum_le_sum fun a _ => hcell a) _
    _ = 2 * m * (1 / m ^ 2 + 2 * κ) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        field_simp
        ring

theorem Short.sum_slack (hΦ : Short F Φ) (hι : Near F ι Φ κ) (hm : 2 ≤ m) :
    ∑ s : Site (2 * m * h), ∑ l, slack F ι Φ s l ≤ 4 * ((2 * m * h : ℕ) * (2 * m * (1 / m ^ 2 + 2 * κ))) := by
  rw [sum_comm]
  refine (sum_le_card_nsmul _ _ ((2 * m * h : ℕ) * (2 * m * (1 / m ^ 2 + 2 * κ))) fun l _ => ?_).trans_eq
    (by simp)
  rw [sum_site l.1]
  exact (sum_le_card_nsmul _ _ _ fun r _ => hΦ.sum_slack_line hι hm l.1 l.2 r).trans_eq (by simp)

theorem Near.d_site_target (hι : Near F ι Φ κ) (s : Site (2 * m * h)) (l : Leg) :
    |F.d (Φ (sitePos s)) (ι (target (cell s) l)) - 1| ≤ κ + 2 / m :=
  (abs_sub_le ..).trans (add_le_add (hι _ (abs_sitePos_le s) _) (dist_site_target s l))

theorem Near.flatDist_endJoint_le (hι : Near F ι Φ κ) (e : End (2 * m * h)) :
    F.d (Φ (jointPos (port e))) (ι (home (coarse e))) ≤ κ + 1 / m := by
  have := (abs_le.1 (hι _ (abs_jointPos_le (port e)) (home (coarse e)))).2
  linarith [dist_endJoint_gridPos_le e]

end AbcFoundations.SpectralArray.SitePlacesCoordinates
