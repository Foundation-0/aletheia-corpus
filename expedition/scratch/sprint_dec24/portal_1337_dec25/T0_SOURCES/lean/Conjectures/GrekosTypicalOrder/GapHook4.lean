import Conjectures.GrekosTypicalOrder.GapHook3

/-!
# The hook: reduction to `r`-items
-/

namespace GrekosTypicalOrder

namespace GapForms

noncomputable section

open Classical Pointwise

variable (O : Finset ℕ) (b c q : ℕ)

theorem odd_of_cop {q : ℕ} (h : Nat.Coprime q 6) : Odd q := by
  rcases Nat.even_or_odd q with he | ho
  · exfalso
    have h2 : 2 ∣ q := even_iff_two_dvd.1 he
    have := Nat.Coprime.coprime_dvd_right (by decide : (2 : ℕ) ∣ 6) h
    have := Nat.Coprime.coprime_dvd_left h2 this
    simp at this
  · exact ho

/-- A pair of elements of `F`, not `b`, with sum in class `b + c`, comes from `r`-items. -/
theorem Fnat_r {C : Finset ℕ} {T : Set ℕ} {M : ℕ} (hI : GapInput O C T M b q c) {xv : Var → ℕ}
    (hR : ResOK O b c q xv) (hnn : ∀ e ∈ Isel O b c q, 0 ≤ evalV xv (e.form b))
    {f f' : ℕ} (hf : f ∈ Fnat O b c q xv) (hf' : f' ∈ Fnat O b c q xv) (hfb : f ≠ b) (hfb' : f' ≠ b)
    (hs : f + f' ≡ b + c [MOD q]) :
    ∃ h1 ∈ Rset O b c q, ∃ h2 ∈ Rset O b c q, h1 ≠ RL.y (Sum.inl b) ∧ h2 ≠ RL.y (Sum.inl b) ∧
      (f : ℤ) = evalV xv (h1.form b) ∧ (f' : ℤ) = evalV xv (h2.form b) ∧
      ¬ clsR b c q h1 ≡ (c : ℤ) [ZMOD (q : ℤ)] ∧ ¬ clsR b c q h2 ≡ (c : ℤ) [ZMOD (q : ℤ)] ∧
      clsR b c q h1 + clsR b c q h2 ≡ (b + c : ℤ) [ZMOD (q : ℤ)] := by
  have hq0 := hI.hq0
  have hodd := odd_of_cop hI.hq6
  have balone := Fnat_b_alone O b c q hI xv hR hnn
  have hs' : (f : ℤ) + f' ≡ (b + c : ℤ) [ZMOD (q : ℤ)] := by
    have := (Int.natCast_modEq_iff.2 hs); push_cast at this; exact this
  -- if f ≡ c then f' = b
  have noc : ∀ x y : ℕ, y ∈ Fnat O b c q xv → y ≠ b → (x : ℤ) + y ≡ (b + c : ℤ) [ZMOD (q : ℤ)] →
      ¬ (x : ℤ) ≡ c [ZMOD (q : ℤ)] := by
    intro x y hy hyb hxy hxc
    apply hyb
    apply balone y hy
    have : (y : ℤ) ≡ b [ZMOD (q : ℤ)] := by
      have h1 := hxy.sub hxc
      simpa using h1
    exact Int.natCast_modEq_iff.1 this
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hf
  obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 hf'
  have v1 := val_cast O b c q hnn he
  have v2 := val_cast O b c q hnn he'
  have hcls : ∀ {e : FItem}, e ∈ Isel O b c q → (∀ h ∈ Rset O b c q, e ≠ FItem.r (Sum.inl h)) →
      evalV xv (e.form b) ≡ (c : ℤ) [ZMOD (q : ℤ)] := by
    intro e he hne
    rcases Isel_cases O b c q he with ⟨h, hh, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨h1, h2, i, j, rfl⟩
    · exact absurd rfl (hne h hh)
    · exact k_cls O b c q hq0 hR hi
    · exact l_cls O b c q hq0 hodd hR he
  have hsum : ((val b xv e : ℕ) : ℤ) + (val b xv e' : ℕ) ≡ (b + c : ℤ) [ZMOD (q : ℤ)] := hs'
  have hr : ∀ {e : FItem}, e ∈ Isel O b c q → ∀ {y : ℕ}, y ∈ Fnat O b c q xv → y ≠ b →
      ((val b xv e : ℕ) : ℤ) + y ≡ (b + c : ℤ) [ZMOD (q : ℤ)] → ∃ h ∈ Rset O b c q, e = FItem.r (Sum.inl h) := by
    intro e0 he0 y hy hyb hsum0
    by_contra hcon
    push Not at hcon
    have := hcls he0 hcon
    rw [← val_cast O b c q hnn he0] at this
    exact noc _ _ hy hyb hsum0 this
  obtain ⟨h1, hh1, rfl⟩ := hr he hf' hfb' hsum
  obtain ⟨h2, hh2, rfl⟩ := hr he' hf hfb (by rw [add_comm]; exact hsum)
  have w1 : ((val b xv (FItem.r (Sum.inl h1)) : ℕ) : ℤ) = evalV xv (h1.form b) := by
    rw [v1]; simp [FItem.form, Item.form]
  have w2 : ((val b xv (FItem.r (Sum.inl h2)) : ℕ) : ℤ) = evalV xv (h2.form b) := by
    rw [v2]; simp [FItem.form, Item.form]
  have c1 := ResOK_R O b c q hq0 hR hh1
  have c2 := ResOK_R O b c q hq0 hR hh2
  refine ⟨h1, hh1, h2, hh2, ?_, ?_, w1, w2, ?_, ?_, ?_⟩
  · intro hbe
    apply hfb
    have : (val b xv (FItem.r (Sum.inl h1)) : ℤ) = b := by
      rw [w1, hbe]; simp [RL.form, Y.form, evalV_const]
    exact_mod_cast this
  · intro hbe
    apply hfb'
    have : (val b xv (FItem.r (Sum.inl h2)) : ℤ) = b := by
      rw [w2, hbe]; simp [RL.form, Y.form, evalV_const]
    exact_mod_cast this
  · intro hc1
    apply noc _ _ hf' hfb' hsum
    rw [w1]; exact c1.trans hc1
  · intro hc2
    apply noc _ _ hf hfb (by rw [add_comm]; exact hsum)
    rw [w2]; exact c2.trans hc2
  · rw [w1, w2] at hsum
    exact (c1.symm.add c2.symm).trans hsum

end

end GapForms

end GrekosTypicalOrder
