import Conjectures.GrekosTypicalOrder.GapFinal3

/-!
# Residue classes of the items of `Isel`
-/

namespace GrekosTypicalOrder

namespace GapForms

noncomputable section

open Classical Pointwise

variable (O : Finset ℕ) (b c q : ℕ)

theorem ResOK_n {xv : Var → ℕ} (hR : ResOK O b c q xv) :
    (xv Var.n : ℤ) ≡ (b + 3 * c : ℤ) [ZMOD (q : ℤ)] := by
  have := Int.natCast_modEq_iff.2 (hR Var.n (by simp))
  simpa [resF] using this

theorem ResOK_t {xv : Var → ℕ} (hR : ResOK O b c q xv) {i : ℕ} (hi : i < ell O b c q) :
    (xv (Var.t i) : ℤ) ≡ (rres q b c : ℤ) [ZMOD (q : ℤ)] := by
  have := Int.natCast_modEq_iff.2 (hR (Var.t i) (by
    simp only [smallsL, List.mem_append, List.mem_map, List.mem_cons, List.mem_range]
    exact Or.inl (Or.inr (Or.inr ⟨i, hi, rfl⟩))))
  simpa [resF] using this

theorem ResOK_z {xv : Var → ℕ} (hqpos : 0 < q) (hR : ResOK O b c q xv) :
    (xv Var.z : ℤ) ≡ (2 * c - rres q b c : ℤ) [ZMOD (q : ℤ)] := by
  have := ResOK_R O b c q hqpos hR (h := RL.z) (by simp [Rset, Gset])
  simpa [RL.form, evalV_var, clsR] using this

/-- `k_i ≡ c`. -/
theorem k_cls {xv : Var → ℕ} (hqpos : 0 < q) (hR : ResOK O b c q xv) {i : ℕ}
    (hi : i < ell O b c q) :
    evalV xv ((FItem.k i).form b) ≡ (c : ℤ) [ZMOD (q : ℤ)] := by
  have h1 := ResOK_n O b c q hR
  have h2 := ResOK_z O b c q hqpos hR
  have h3 := ResOK_t O b c q hR hi
  simp only [FItem.form, kForm, evalV_sub, evalV_var, evalV_const]
  have := ((h1.sub (Int.ModEq.refl (b : ℤ))).sub h2).sub h3
  have e : ((b + 3 * c : ℤ) - b - (2 * c - rres q b c) - rres q b c) = c := by ring
  rw [e] at this; exact this

/-- Structure of the selected `l`-items. -/
theorem Isel_l {h1 h2 : RL} {i j : ℕ} (he : FItem.l h1 h2 i j ∈ Isel O b c q) :
    selP O b c q h1 h2 ∧ (i, j) = QfC (ell O b c q) h1 h2 := by
  unfold Isel at he
  obtain ⟨hF, hsel⟩ := Finset.mem_filter.1 he
  have hs : selP O b c q h1 h2 := hsel
  refine ⟨hs, ?_⟩
  unfold FIall at hF
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product] at hF
  rcases hF with (⟨_, _, e⟩ | ⟨_, _, e⟩) | ⟨⟨g1, g2⟩, _, e⟩
  · cases e
  · cases e
  · simp only [FItem.l.injEq] at e
    obtain ⟨rfl, rfl, rfl, rfl⟩ := e
    rfl

/-- `l_P ≡ c` for selected pairs. -/
theorem l_cls {xv : Var → ℕ} (hqpos : 0 < q) (hqodd : Odd q) (hR : ResOK O b c q xv)
    {h1 h2 : RL} {i j : ℕ} (he : FItem.l h1 h2 i j ∈ Isel O b c q) :
    evalV xv ((FItem.l h1 h2 i j).form b) ≡ (c : ℤ) [ZMOD (q : ℤ)] := by
  obtain ⟨hs, hij⟩ := Isel_l O b c q he
  obtain ⟨m1, m2, _, _, hc, _⟩ := hs
  have hlt := Qf_lt m1 m2
  rw [← hij] at hlt
  have a1 := ResOK_R O b c q hqpos hR m1
  have a2 := ResOK_R O b c q hqpos hR m2
  have t1 := ResOK_t O b c q hR hlt.1
  have t2 := ResOK_t O b c q hR hlt.2
  have hn := ResOK_n O b c q hR
  have hr2 : (2 * (rres q b c : ℤ)) ≡ (b + c : ℤ) [ZMOD (q : ℤ)] := by
    have := Int.natCast_modEq_iff.2 (rres_spec hqodd b c)
    push_cast at this; exact this
  simp only [FItem.form, lForm, Pr.sum, evalV_sub, evalV_add, evalV_var, evalV_const]
  have := (((hn.add (Int.ModEq.refl (b : ℤ))).sub (a1.add a2)).sub (t1.add t2))
  have h3 : (b + 3 * c : ℤ) + b - (clsR b c q h1 + clsR b c q h2) - (rres q b c + rres q b c)
      ≡ (b + 3 * c : ℤ) + b - (b + c) - (b + c) [ZMOD (q : ℤ)] :=
    (((Int.ModEq.refl _).sub hc).sub (by rw [← two_mul]; exact hr2))
  have e : (b + 3 * c : ℤ) + b - (b + c) - (b + c) = c := by ring
  rw [e] at h3
  exact this.trans h3

set_option linter.deprecated false in
theorem rhoF_spec (hq : 7 ≤ q) (a : Y) :
    ¬ rhoF b c q a ≡ b [MOD q] ∧ ¬ rhoF b c q a ≡ c [MOD q] ∧
      ¬ rhoF b c q a ≡ rres q b c [MOD q] ∧
      ¬ rhoF b c q a + yc a + b ≡ 3 * c [MOD q] ∧ ¬ rhoF b c q a + yc a + c ≡ 3 * c [MOD q] ∧
      ¬ rhoF b c q a + yc a + rres q b c ≡ 3 * c [MOD q] := by
  unfold rhoF
  rw [dif_pos hq]
  exact Classical.choose_spec (rho_exists hq b c (rres q b c) (yc a))

theorem Rset_notb {O : Finset ℕ} {C : Finset ℕ} {T : Set ℕ} {M : ℕ}
    (hI : GapInput O C T M b q c) (hq7 : 7 ≤ q) {h : RL} (hh : h ∈ Rset O b c q)
    (hb : clsR b c q h ≡ (b : ℤ) [ZMOD (q : ℤ)]) : h = RL.y (Sum.inl b) := by
  have hbc : ¬ (b : ℤ) ≡ c [ZMOD (q : ℤ)] := fun h' =>
    (hI.hmarks b hI.hbC).1 (Int.natCast_modEq_iff.1 h')
  have hodd : Odd q := by
    have := hI.hq6
    rcases Nat.even_or_odd q with he | ho
    · exfalso
      have h2 : 2 ∣ q := even_iff_two_dvd.1 he
      have := Nat.Coprime.coprime_dvd_right (by decide : (2 : ℕ) ∣ 6) this
      have := Nat.Coprime.coprime_dvd_left h2 this
      simp at this
    · exact ho
  have hr2 : (2 * (rres q b c : ℤ)) ≡ (b + c : ℤ) [ZMOD (q : ℤ)] := by
    have := Int.natCast_modEq_iff.2 (rres_spec hodd b c)
    push_cast at this; exact this
  have toN : ∀ x y : ℕ, (x : ℤ) ≡ y [ZMOD (q : ℤ)] → x ≡ y [MOD q] :=
    fun x y h => Int.natCast_modEq_iff.1 h
  unfold Rset Gset at hh
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hh
  rcases hh with (((⟨a, ha, rfl⟩ | rfl) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨i, hi, rfl⟩
  · unfold Dy at ha
    rcases Finset.mem_union.1 ha with h | h
    · obtain ⟨o, ho, rfl⟩ := Finset.mem_image.1 h
      have : o ≡ b [MOD q] := toN _ _ hb
      rw [hI.hOb o ho this]
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 h
      have hp' := Finset.mem_erase.1 hp
      have : p ≡ b [MOD q] := toN _ _ hb
      exact absurd (hI.hOb p hp'.2 this) hp'.1
  · exfalso
    simp only [clsR] at hb
    have h3 : (q : ℤ) ∣ 3 * ((c : ℤ) - b) := by
      have h4 : (2 * (2 * c - rres q b c : ℤ)) ≡ 2 * b [ZMOD (q : ℤ)] := hb.mul_left 2
      have h5 : (2 * (2 * c - rres q b c : ℤ)) ≡ 3 * c - b [ZMOD (q : ℤ)] := by
        have := (Int.ModEq.refl (4 * (c : ℤ))).sub hr2
        have e : (4 * (c : ℤ)) - (b + c) = 3 * c - b := by ring
        rw [e] at this
        have e2 : (2 * (2 * c - rres q b c : ℤ)) = 4 * c - 2 * rres q b c := by ring
        rw [e2]; exact this
      have := (h5.symm.trans h4)
      have h6 := (Int.modEq_iff_dvd.1 this)
      have e3 : (2 * (b : ℤ) - (3 * c - b)) = 3 * (b - c) := by ring
      rw [e3] at h6
      have : (q : ℤ) ∣ -(3 * ((b:ℤ) - c)) := (dvd_neg).2 h6
      have e4 : -(3 * ((b:ℤ) - c)) = 3 * (c - b) := by ring
      rwa [e4] at this
    have hc3 : IsCoprime (q : ℤ) 3 := by
      have : Nat.Coprime q 3 := Nat.Coprime.coprime_dvd_right (by decide : (3 : ℕ) ∣ 6) hI.hq6
      exact_mod_cast Nat.isCoprime_iff_coprime.2 this
    exact hbc (Int.modEq_iff_dvd.2 (hc3.dvd_of_dvd_mul_left h3))
  · exfalso
    have hay := (Finset.mem_filter.1 ha)
    have := (rhoF_spec b c q hq7 a).1
    exact this (toN _ _ hb)
  · exfalso
    have hay := (Finset.mem_filter.1 ha)
    have := (rhoF_spec b c q hq7 a).2.2.2.1
    apply this
    simp only [clsR] at hb
    have h7 : (rhoF b c q a + yc a + b : ℤ) ≡ 3 * c [ZMOD (q : ℤ)] := by
      have := hb.add_left ((rhoF b c q a : ℤ) + yc a)
      have e : (rhoF b c q a : ℤ) + yc a + (3 * c - yc a - rhoF b c q a) = 3 * c := by ring
      rw [e] at this
      exact this.symm
    exact toN _ _ (by exact_mod_cast h7)
  · exfalso
    simp only [clsR] at hb
    have h8 := hr2.symm.trans (hb.mul_left 2)
    rw [two_mul] at h8
    exact hbc (Int.ModEq.add_left_cancel' (b : ℤ) h8).symm

theorem Isel_cases {e : FItem} (he : e ∈ Isel O b c q) :
    (∃ h ∈ Rset O b c q, e = FItem.r (Sum.inl h)) ∨ (∃ i < ell O b c q, e = FItem.k i) ∨
      (∃ h1 h2 i j, e = FItem.l h1 h2 i j) := by
  have hF := (Finset.mem_filter.1 he).1
  unfold FIall at hF
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range] at hF
  rcases hF with (⟨h, hh, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨⟨g1, g2⟩, _, rfl⟩
  · exact Or.inl ⟨h, hh, rfl⟩
  · exact Or.inr (Or.inl ⟨i, hi, rfl⟩)
  · exact Or.inr (Or.inr ⟨_, _, _, _, rfl⟩)

/-- `b` is alone in its class in `Fnat`. -/
theorem Fnat_b_alone {C : Finset ℕ} {T : Set ℕ} {M : ℕ} (hI : GapInput O C T M b q c)
    (xv : Var → ℕ) (hR : ResOK O b c q xv)
    (hnn : ∀ e ∈ Isel O b c q, 0 ≤ evalV xv (e.form b)) :
    ∀ f ∈ Fnat O b c q xv, f ≡ b [MOD q] → f = b := by
  have hq7 : 7 ≤ q := by have := hI.hq24; omega
  have hodd : Odd q := by
    have := hI.hq6
    rcases Nat.even_or_odd q with he | ho
    · exfalso
      have h2 : 2 ∣ q := even_iff_two_dvd.1 he
      have := Nat.Coprime.coprime_dvd_right (by decide : (2 : ℕ) ∣ 6) this
      have := Nat.Coprime.coprime_dvd_left h2 this
      simp at this
    · exact ho
  have hbc : ¬ (b : ℤ) ≡ c [ZMOD (q : ℤ)] := fun h' =>
    (hI.hmarks b hI.hbC).1 (Int.natCast_modEq_iff.1 h')
  intro f hf hfb
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hf
  have hv := Int.toNat_of_nonneg (hnn e he)
  have hfb' : (evalV xv (e.form b)) ≡ (b : ℤ) [ZMOD (q : ℤ)] := by
    rw [← hv]
    exact Int.natCast_modEq_iff.2 hfb
  rcases Isel_cases O b c q he with ⟨h, hh, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨h1, h2, i, j, rfl⟩
  · have h1 := ResOK_R O b c q (by omega) hR hh
    have := Rset_notb b c q hI hq7 hh (h1.symm.trans hfb')
    subst this
    simp [FItem.form, Item.form, RL.form, Y.form, evalV_const]
  · exfalso
    exact hbc ((hfb'.symm.trans (k_cls O b c q (by omega) hR hi)))
  · exfalso
    exact hbc ((hfb'.symm.trans (l_cls O b c q (by omega) hodd hR he)))

end

end GapForms

end GrekosTypicalOrder
