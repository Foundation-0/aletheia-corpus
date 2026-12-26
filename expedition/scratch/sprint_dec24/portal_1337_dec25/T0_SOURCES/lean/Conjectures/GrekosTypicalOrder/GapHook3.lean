import Conjectures.GrekosTypicalOrder.GapHook2

/-!
# Representations of `n - y`
-/

namespace GrekosTypicalOrder

namespace GapForms

noncomputable section

open Classical Pointwise

variable (O : Finset ℕ) (b c q : ℕ)

/-- Value of an item (as a natural number). -/
def val (xv : Var → ℕ) (e : FItem) : ℕ := (evalV xv (e.form b)).toNat

theorem val_mem (xv : Var → ℕ) {e : FItem} (he : e ∈ Isel O b c q) : val b xv e ∈ Fnat O b c q xv :=
  Finset.mem_image.2 ⟨e, he, rfl⟩

theorem val_cast {xv : Var → ℕ} (hnn : ∀ e ∈ Isel O b c q, 0 ≤ evalV xv (e.form b)) {e : FItem}
    (he : e ∈ Isel O b c q) : (val b xv e : ℤ) = evalV xv (e.form b) :=
  Int.toNat_of_nonneg (hnn e he)

theorem Rset_Isel {h : RL} (hh : h ∈ Rset O b c q) : FItem.r (Sum.inl h) ∈ Isel O b c q := by
  unfold Isel
  refine Finset.mem_filter.2 ⟨?_, trivial⟩
  unfold FIall
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨h, hh, rfl⟩))

theorem k_Isel {i : ℕ} (hi : i < ell O b c q) : FItem.k i ∈ Isel O b c q := by
  unfold Isel
  refine Finset.mem_filter.2 ⟨?_, trivial⟩
  unfold FIall
  exact Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, rfl⟩))

theorem Rset_y {a : Y} (ha : a ∈ Dy O b) : RL.y a ∈ Rset O b c q := by
  unfold Rset Gset
  simp only [Finset.mem_union, Finset.mem_image]
  exact Or.inl (Or.inl (Or.inl (Or.inl ⟨a, ha, rfl⟩)))

theorem Rset_u' {a : Y} (ha : a ∈ Ysel O b c q) : RL.u a ∈ Rset O b c q := by
  unfold Rset Gset
  simp only [Finset.mem_union, Finset.mem_image]
  exact Or.inl (Or.inl (Or.inr ⟨a, ha, rfl⟩))

theorem Rset_v' {a : Y} (ha : a ∈ Ysel O b c q) : RL.v a ∈ Rset O b c q := by
  unfold Rset Gset
  simp only [Finset.mem_union, Finset.mem_image]
  exact Or.inl (Or.inr ⟨a, ha, rfl⟩)

theorem Rset_z : RL.z ∈ Rset O b c q := by
  unfold Rset Gset
  simp

theorem Rset_t {i : ℕ} (hi : i < ell O b c q) : RL.t i ∈ Rset O b c q := by
  unfold Rset
  simp only [Finset.mem_union, Finset.mem_image]
  exact Or.inr ⟨i, Finset.mem_range.2 hi, rfl⟩

theorem n_minus {C : Finset ℕ} {T : Set ℕ} {M : ℕ} (hI : GapInput O C T M b q c) {xv : Var → ℕ}
    (hnn : ∀ e ∈ Isel O b c q, 0 ≤ evalV xv (e.form b)) {h : RL} (hh : h ∈ Rset O b c q)
    (hne : h ≠ RL.y (Sum.inl b)) (hcl : ¬ clsR b c q h ≡ (c : ℤ) [ZMOD (q : ℤ)]) :
    ∃ x ∈ Fnat O b c q xv, ∃ y ∈ Fnat O b c q xv, ∃ z ∈ Fnat O b c q xv,
      (x : ℤ) + y + z + evalV xv (h.form b) = xv Var.n := by
  have hbO : b ∈ O := hI.hCO hI.hbC
  have hb : b ∈ Fnat O b c q xv := by
    have hy : RL.y (Sum.inl b) ∈ Rset O b c q := Rset_y O b c q (by simp [Dy, hbO])
    have := val_mem O b c q xv (Rset_Isel O b c q hy)
    have e : val b xv (FItem.r (Sum.inl (RL.y (Sum.inl b)))) = b := by
      simp [val, FItem.form, Item.form, RL.form, Y.form, evalV_const]
    rwa [e] at this
  have it : ∀ {e : FItem}, e ∈ Isel O b c q → ∃ x ∈ Fnat O b c q xv, (x : ℤ) = evalV xv (e.form b) :=
    fun he => ⟨_, val_mem O b c q xv he, val_cast O b c q hnn he⟩
  have hell := ell_ge (O := O) (b := b) (c := c) (q := q)
  have hRi : ∀ {h' : RL}, h' ∈ Rset O b c q → ∃ x ∈ Fnat O b c q xv, (x : ℤ) = evalV xv (h'.form b) :=
    fun hh' => by
      obtain ⟨x, hx, e⟩ := it (Rset_Isel O b c q hh')
      exact ⟨x, hx, by simpa [FItem.form, Item.form] using e⟩
  rcases Rset_inv O b c q hh with ⟨a, ha, rfl⟩ | rfl | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨i, hi, rfl⟩
  · -- y a
    have haY : a ∈ Ysel O b c q := by
      unfold Ysel
      refine Finset.mem_filter.2 ⟨ha, ?_, ?_⟩
      · intro e; exact hne (by rw [e])
      · intro hc; apply hcl
        simp only [clsR]
        exact Int.natCast_modEq_iff.2 hc
    obtain ⟨x2, hx2, e2⟩ := hRi (Rset_u' O b c q haY)
    obtain ⟨x3, hx3, e3⟩ := hRi (Rset_v' O b c q haY)
    refine ⟨b, hb, x2, hx2, x3, hx3, ?_⟩
    rw [e2, e3]
    simp [RL.form, evalV_sub, evalV_var, evalV_const]
    ring
  · obtain ⟨x2, hx2, e2⟩ := it (k_Isel O b c q (show 0 < ell O b c q by omega))
    obtain ⟨x3, hx3, e3⟩ := hRi (Rset_t O b c q (show 0 < ell O b c q by omega))
    refine ⟨b, hb, x2, hx2, x3, hx3, ?_⟩
    rw [e2, e3]
    simp [FItem.form, kForm, RL.form, evalV_sub, evalV_var, evalV_const]
    ring
  · have haD : a ∈ Dy O b := (Finset.mem_filter.1 ha).1
    obtain ⟨x2, hx2, e2⟩ := hRi (Rset_y O b c q haD)
    obtain ⟨x3, hx3, e3⟩ := hRi (Rset_v' O b c q ha)
    refine ⟨b, hb, x2, hx2, x3, hx3, ?_⟩
    rw [e2, e3]
    simp [RL.form, evalV_sub, evalV_var, evalV_const]
    ring
  · have haD : a ∈ Dy O b := (Finset.mem_filter.1 ha).1
    obtain ⟨x2, hx2, e2⟩ := hRi (Rset_y O b c q haD)
    obtain ⟨x3, hx3, e3⟩ := hRi (Rset_u' O b c q ha)
    refine ⟨b, hb, x2, hx2, x3, hx3, ?_⟩
    rw [e2, e3]
    simp [RL.form, evalV_sub, evalV_var, evalV_const]
  · obtain ⟨x2, hx2, e2⟩ := it (k_Isel O b c q hi)
    obtain ⟨x3, hx3, e3⟩ := hRi (Rset_z O b c q)
    refine ⟨b, hb, x2, hx2, x3, hx3, ?_⟩
    rw [e2, e3]
    simp [FItem.form, kForm, RL.form, evalV_sub, evalV_var, evalV_const]
    ring

end

end GapForms

end GrekosTypicalOrder
