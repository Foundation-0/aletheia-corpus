import AbcConjecture.NumberFields.Calculus.Templates

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.BlockC.Claim

section Pow
variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] {S S' W Z : Submodule K A}

theorem sup_pow_le (h : S ≤ W) (h' : S' ≤ W) (a b : ℕ) : (S ⊔ S') ^ (a + b) ≤ S ^ a * W ^ b ⊔ S' ^ b * W ^ a := by
  have hW : S ⊔ S' ≤ W := sup_le h h'
  induction a generalizing b with
  | zero =>
    rw [zero_add, pow_zero, one_mul]
    exact le_sup_of_le_left (pow_le_pow_left' hW b)
  | succ a iha =>
    induction b with
    | zero =>
      rw [add_zero, pow_zero S', one_mul]
      exact le_sup_of_le_right (pow_le_pow_left' hW _)
    | succ b ihb =>
      rw [← add_assoc, pow_succ', Submodule.sup_mul]
      refine sup_le ?_ ?_
      · rw [show a + 1 + b = a + (b + 1) by omega]
        refine (mul_le_mul' le_rfl (iha (b + 1))).trans ?_
        rw [Submodule.mul_sup]
        refine sup_le_sup (le_of_eq (by ring)) ((mul_le_mul' h le_rfl).trans (le_of_eq (by ring)))
      · refine (mul_le_mul' le_rfl ihb).trans ?_
        rw [Submodule.mul_sup]
        refine sup_le_sup ((mul_le_mul' h' le_rfl).trans (le_of_eq (by ring))) (le_of_eq (by ring))

theorem prod_mem_pow {m : ℕ} {P : Fin m → A} (h : ∀ a, P a ∈ S) : ∏ a, P a ∈ S ^ m := by
  induction m with
  | zero => simp [Submodule.one_le.1 le_rfl]
  | succ m ih =>
    rw [Fin.prod_univ_succ, pow_succ']
    exact Submodule.mul_mem_mul (h 0) (ih fun a => h _)

theorem pow_le_of_prod {m : ℕ} (h : ∀ P : Fin m → A, (∀ a, P a ∈ S) → ∏ a, P a ∈ Z) : S ^ m ≤ Z := by
  induction m generalizing Z with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simpa using h (fun _ => 0) fun a => a.elim0
  | succ m ih =>
    rw [pow_succ', Submodule.mul_le]
    intro x hx y hy
    refine ih (Z := Z.comap (LinearMap.mulLeft K x)) (fun P hP => ?_) hy
    have := h (Fin.cons x P) (Fin.cases hx hP)
    rwa [Fin.prod_univ_succ] at this
end Pow

section Num
variable {k s : ℕ} (hk : 1 ≤ k)
include hk

theorem qC_pos : 0 < qC k := by
  have : (0 : ℝ) < k := Nat.cast_pos.2 hk
  unfold qC; positivity

theorem ratio : 0 < eC k / (k : ℝ) ^ 2 ∧ eC k / (k : ℝ) ^ 2 ≤ 1 / 12 := by
  have h : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ h
  unfold eC
  refine ⟨by positivity, ?_⟩
  rw [div_div]
  exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)

theorem cC_pos (j : ℕ) : 0 < cC k s (j + 1) := by
  have := qC_pos hk
  have := (ratio hk).1
  rw [cC, if_neg (Nat.succ_ne_zero j)]
  positivity

theorem cC_step {j : ℕ} (hj : j < s) : 12 * cC k s j ≤ cC k s (j + 1) := by
  cases j with
  | zero => rw [cC, if_pos rfl, mul_zero]; exact (cC_pos hk 0).le
  | succ j =>
    have e : cC k s (j + 1) = cC k s (j + 1 + 1) * (eC k / (k : ℝ) ^ 2) := by
      rw [cC, cC, if_neg (Nat.succ_ne_zero _), if_neg (Nat.succ_ne_zero _),
        show s - (j + 1) = s - (j + 1 + 1) + 1 by omega, pow_succ, mul_assoc]
    have := mul_le_mul_of_nonneg_left (ratio hk).2 (cC_pos (s := s) hk (j + 1)).le
    linarith

theorem cC_sum {j : ℕ} (hj : j ≤ s) : ∑ i ∈ Finset.range j, cC k s (i + 1) ≤ 2 * cC k s j := by
  induction j with
  | zero => simp [cC]
  | succ j ih =>
    have h1 := ih (by omega)
    have h2 := cC_step hk (show j < s by omega)
    have h3 := cC_pos (s := s) hk j
    rw [Finset.sum_range_succ]
    linarith

theorem q_cC (j : ℕ) : qC k * cC k s j ≤ 1 / 4 := by
  have hq := qC_pos hk
  rw [cC]
  split_ifs
  · norm_num
  · have h1 : (eC k / (k : ℝ) ^ 2) ^ (s - j) ≤ 1 := pow_le_one₀ (ratio hk).1.le (by linarith [(ratio hk).2])
    have e : qC k * (1 / (4 * qC k) * (eC k / (k : ℝ) ^ 2) ^ (s - j)) = 1 / 4 * (eC k / (k : ℝ) ^ 2) ^ (s - j) := by
      field_simp
    rw [e]
    linarith

theorem th_eq : thC k s = cC k s 1 * (eC k / (k : ℝ) ^ 2) / 20 := by
  rw [thC]; ring

theorem th_pos : 0 < thC k s := by
  have := cC_pos (s := s) hk 0
  have := (ratio hk).1
  rw [th_eq hk]; positivity

theorem th_le {j : ℕ} (hj : j < s) : 240 * thC k s ≤ cC k s (j + 1) := by
  induction j with
  | zero =>
    have := mul_le_mul_of_nonneg_left (ratio hk).2 (cC_pos (s := s) hk 0).le
    rw [th_eq hk]
    linarith
  | succ j ih =>
    have h1 := ih (by omega)
    have h2 := cC_step hk hj
    have h3 := cC_pos (s := s) hk j
    linarith

omit hk in
theorem nu_step {j : ℕ} (hj : j < s) : nuC k s j = nuC k s (j + 1) + qC k * cC k s (j + 1) := by
  have e : Finset.Ioc j s = insert (j + 1) (Finset.Ioc (j + 1) s) := by
    ext i; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
  rw [nuC, nuC, e, Finset.sum_insert (by simp)]
  ring

theorem nu_anti {i j : ℕ} (h : i ≤ j) (hj : j ≤ s) : nuC k s j ≤ nuC k s i := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have := nu_step (k := k) (show j < s by omega)
    have := mul_pos (qC_pos hk) (cC_pos (s := s) hk j)
    linarith [ih (by omega)]

theorem nu_le (hs : 0 < s) {j : ℕ} (hj : j ≤ s) : nuC k s j ≤ 2 / 3 := by
  refine (nu_anti hk (Nat.zero_le j) hj).trans ?_
  have e : ∑ i ∈ Finset.Ioc 0 s, cC k s i = ∑ i ∈ Finset.range s, cC k s (i + 1) := by
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (cC k s) 0 s 1]
    rfl
  have h1 := mul_le_mul_of_nonneg_left (cC_sum hk (le_refl s)) (qC_pos hk).le
  have h2 := q_cC (s := s) hk s
  have h3 := th_le hk hs
  have h4 := q_cC (s := s) hk (0 + 1)
  have h5 : 1 ≤ qC k := by
    have h : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
    unfold qC; nlinarith
  have h6 := le_mul_of_one_le_left (cC_pos (s := s) hk 0).le h5
  rw [nuC, e]
  linarith

theorem mu_step {i j : ℕ} (h : i < j) (hj : j ≤ s) : muC k s j + 2 * thC k s ≤ muC k s i := by
  have h1 : ((s - j : ℕ) : ℝ) + 1 ≤ (s - i : ℕ) := by exact_mod_cast (show s - j + 1 ≤ s - i by omega)
  have := mul_le_mul_of_nonneg_right h1 (th_pos (s := s) hk).le
  unfold muC
  linarith

theorem th_big (hs : s ≤ k) : 3 ≤ thC k s * szC k := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have e : thC k s = 1 / ((960 * (k ^ 2 + k) * k ^ 4 * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) := by
    have e1 : eC k / (k : ℝ) ^ 2 = 1 / (12 * (k : ℝ) ^ 4) := by rw [eC]; field_simp
    rw [th_eq hk, cC, if_neg one_ne_zero, e1, qC, one_div_pow]
    push_cast
    field_simp
    ring
  have ha : k < 2 ^ k := Nat.lt_two_pow_self
  have key : 3 * (960 * (k ^ 2 + k) * k ^ 4 * (12 * k ^ 4) ^ (s - 1)) ≤ szC k := by
    obtain ⟨a, hb⟩ : ∃ a, a = 2 ^ k := ⟨_, rfl⟩
    have h4 : k ^ 4 ≤ a ^ 4 := Nat.pow_le_pow_left (hb ▸ ha.le) 4
    have h2 : k ^ 2 + k ≤ 2 * a ^ 2 := by rw [← hb] at ha; nlinarith
    have h5 : (12 * k ^ 4) ^ (s - 1) ≤ (16 * a ^ 4) ^ k :=
      (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by rw [hb]; positivity) (by omega))
    have h6 : 3 * (960 * (k ^ 2 + k) * k ^ 4 * (12 * k ^ 4) ^ (s - 1)) ≤ 4096 * (2 * a ^ 2) * a ^ 4 * (16 * a ^ 4) ^ k := by
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) h2) h4) h5
    have h7 : 4096 * (2 * a ^ 2) * a ^ 4 * (16 * a ^ 4) ^ k = 2 ^ (13 + k * 2 + k * 4 + (4 + k * 4) * k) := by
      rw [pow_add, pow_add, pow_add, pow_mul, pow_mul, pow_mul, pow_add, pow_mul, ← hb]
      ring
    refine h6.trans (h7.le.trans (Nat.pow_le_pow_right two_pos ?_))
    have h8 : 2 ^ (k * 2 + 5) ≤ 2 ^ 2 ^ (k + 4) := Nat.pow_le_pow_right two_pos (by rw [pow_add]; omega)
    refine le_trans ?_ h8
    rw [pow_add, pow_mul, ← hb]
    rw [← hb] at ha
    nlinarith
  rw [e, one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  exact_mod_cast key
end Num

end AbcNumberFields.BlockC.Claim
