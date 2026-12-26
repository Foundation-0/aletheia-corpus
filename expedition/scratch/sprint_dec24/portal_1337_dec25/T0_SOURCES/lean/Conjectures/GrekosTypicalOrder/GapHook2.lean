import Conjectures.GrekosTypicalOrder.GapHook1

/-!
# Lower bounds and mates
-/

namespace GrekosTypicalOrder

namespace GapForms

noncomputable section

open Classical Pointwise

variable (O : Finset ℕ) (b c q : ℕ)

theorem Rset_inv {h : RL} (hh : h ∈ Rset O b c q) :
    (∃ a ∈ Dy O b, h = RL.y a) ∨ h = RL.z ∨ (∃ a ∈ Ysel O b c q, h = RL.u a) ∨
      (∃ a ∈ Ysel O b c q, h = RL.v a) ∨ (∃ i < ell O b c q, h = RL.t i) := by
  unfold Rset Gset at hh
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton, Finset.mem_range] at hh
  rcases hh with (((⟨a, ha, rfl⟩ | rfl) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨i, hi, rfl⟩
  · exact Or.inl ⟨a, ha, rfl⟩
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl ⟨a, ha, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a, ha, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨i, hi, rfl⟩)))

theorem Rset_low {xv : Var → ℕ} {J K W : ℕ} (hw : Win O b c q xv J K W) {h : RL}
    (hh : h ∈ Rset O b c q) :
    (ordO O b c q h : ℤ) * xv Var.n ≤
      (denF O b c q : ℤ) * evalV xv (h.form b) + (denF O b c q : ℤ) * (E0 O b q K + Sg O b c q xv) := by
  have hD := denF_pos O b c q
  have hDz : (0 : ℤ) ≤ denF O b c q := by positivity
  have e0 := E0_ge O b q K
  have hSg : (0 : ℤ) ≤ Sg O b c q xv := by positivity
  have hE1 : (1 : ℤ) ≤ E0 O b q K := by exact_mod_cast e0.2.2.2
  have hnn := Rset_val O b c q hw hh
  have hDE : (0 : ℤ) ≤ denF O b c q * (E0 O b q K + Sg O b c q xv) := by positivity
  have zero_case : ordO O b c q h = 0 → (ordO O b c q h : ℤ) * xv Var.n ≤
      (denF O b c q : ℤ) * evalV xv (h.form b) + (denF O b c q : ℤ) * (E0 O b q K + Sg O b c q xv) := by
    intro h0
    rw [h0]
    have := mul_nonneg hDz hnn.1
    simp only [Nat.cast_zero, zero_mul]
    linarith
  rcases Rset_inv O b c q hh with ⟨a, _, rfl⟩ | rfl | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨i, _, rfl⟩
  · exact zero_case rfl
  · exact zero_case rfl
  · obtain ⟨u1, u2, u3, u4⟩ := u_facts O b c q hw ha
    have u2' : (numF O b c q (Var.u a) : ℤ) * xv Var.n ≤ denF O b c q * xv (Var.u a) + denF O b c q := by
      exact_mod_cast u2
    simp only [RL.form, evalV_var, ordO]
    have : (denF O b c q : ℤ) ≤ denF O b c q * (E0 O b q K + Sg O b c q xv) := by
      nlinarith
    linarith
  · obtain ⟨u1, u2, u3, u4⟩ := u_facts O b c q hw ha
    have haD : a ∈ Dy O b := (Finset.mem_filter.1 ha).1
    obtain ⟨y1, y2, y3⟩ := Yval O b c q hw haD
    have u1' : (denF O b c q : ℤ) * xv (Var.u a) ≤ (numF O b c q (Var.u a) : ℤ) * xv Var.n +
        denF O b c q * (q * (K + 1)) := by exact_mod_cast u1
    have hnum := numF_le O b c q ha
    have hsub : ((denF O b c q - numF O b c q (Var.u a) : ℕ) : ℤ) =
        (denF O b c q : ℤ) - numF O b c q (Var.u a) := by
      rw [Nat.cast_sub (by omega)]
    have h3 : (q * (K + 1) : ℤ) ≤ E0 O b q K := by exact_mod_cast e0.1
    have h4 : (b : ℤ) ≤ E0 O b q K := by exact_mod_cast e0.2.2.1
    have h5 : (Mx O : ℤ) ≤ E0 O b q K := by exact_mod_cast e0.2.1
    simp only [RL.form, evalV_sub, evalV_var, evalV_const, ordO]
    rw [hsub]
    have : (denF O b c q : ℤ) * (q * (K + 1) + b + (Mx O + Sg O b c q xv)) ≤
        denF O b c q * (E0 O b q K + Sg O b c q xv) := by
      apply mul_le_mul_of_nonneg_left _ hDz
      have hE : (E0 O b q K : ℤ) = q * (K + 1) + Mx O + b + 1 := by unfold E0; push_cast; ring
      linarith
    have hy := mul_le_mul_of_nonneg_left y2 hDz
    nlinarith
  · exact zero_case rfl

theorem Rset_u {a : Y} (h : RL.u a ∈ Rset O b c q) : a ∈ Ysel O b c q := by
  rcases Rset_inv O b c q h with ⟨_, _, e⟩ | e | ⟨a', ha, e⟩ | ⟨a', _, e⟩ | ⟨_, _, e⟩
  · cases e
  · cases e
  · cases e; exact ha
  · cases e
  · cases e

theorem Rset_v {a : Y} (h : RL.v a ∈ Rset O b c q) : a ∈ Ysel O b c q := by
  rcases Rset_inv O b c q h with ⟨_, _, e⟩ | e | ⟨a', _, e⟩ | ⟨a', ha, e⟩ | ⟨_, _, e⟩
  · cases e
  · cases e
  · cases e
  · cases e; exact ha
  · cases e

theorem numF_pos {a : Y} (_ha : a ∈ Ysel O b c q) : 0 < numF O b c q (Var.u a) := by
  simp only [numF, KK]; omega

theorem numF_lt {a : Y} (ha : a ∈ Ysel O b c q) : 2 * numF O b c q (Var.u a) < denF O b c q := by
  have h1 : idxU O b c q a < (Ysel O b c q).card := by
    unfold idxU
    have := List.idxOf_lt_length_iff.2 (Finset.mem_toList.2 ha)
    simpa using this
  simp only [numF, denF, KK]; omega

/-- Order sums at most `denF` are below it, or come from mates. -/
theorem ordO_cases {h1 h2 : RL} (m1 : h1 ∈ Rset O b c q) (m2 : h2 ∈ Rset O b c q)
    (hle : ordO O b c q h1 + ordO O b c q h2 ≤ denF O b c q) :
    ordO O b c q h1 + ordO O b c q h2 < denF O b c q ∨
      ∃ a ∈ Ysel O b c q, (h1 = RL.u a ∧ h2 = RL.v a) ∨ (h1 = RL.v a ∧ h2 = RL.u a) := by
  have hD := denF_pos O b c q
  have key : ∀ a a' : Y, a ∈ Ysel O b c q → a' ∈ Ysel O b c q →
      numF O b c q (Var.u a) = numF O b c q (Var.u a') → a = a' := fun a a' ha ha' e =>
    numF_inj O b c q ha ha' e
  have P : ∀ a ∈ Ysel O b c q, 0 < numF O b c q (Var.u a) ∧ 2 * numF O b c q (Var.u a) < denF O b c q :=
    fun a ha => ⟨numF_pos O b c q ha, numF_lt O b c q ha⟩
  rcases hle.lt_or_eq with hlt | heq
  · exact Or.inl hlt
  · right
    rcases Rset_inv O b c q m1 with ⟨a, _, rfl⟩ | rfl | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨i, _, rfl⟩ <;>
    rcases Rset_inv O b c q m2 with ⟨a', _, rfl⟩ | rfl | ⟨a', ha', rfl⟩ | ⟨a', ha', rfl⟩ | ⟨i', _, rfl⟩ <;>
    simp only [ordO] at heq <;>
    (try have pa := P a ha) <;> (try have pa' := P a' ha') <;>
    first
    | (exfalso; omega)
    | (have e := key a a' ha ha' (by omega); subst e; exact ⟨a, ha, by simp⟩)

end

end GapForms

end GrekosTypicalOrder
