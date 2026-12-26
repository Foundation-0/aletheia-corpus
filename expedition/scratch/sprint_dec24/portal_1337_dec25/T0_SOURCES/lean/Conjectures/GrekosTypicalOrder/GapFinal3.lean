import Conjectures.GrekosTypicalOrder.GapFinal2
import Conjectures.GrekosTypicalOrder.GapClass

/-!
# Numeric uniqueness and omission for `Fnat ∪ T_J`
-/

namespace GrekosTypicalOrder

namespace GapForms

noncomputable section

open Classical Pointwise

variable (O C : Finset ℕ) (b c q : ℕ)

theorem mem_TJfin {T : Set ℕ} {J t : ℕ} : t ∈ TJfin T J ↔ t ∈ T ∧ t ≤ J := by
  unfold TJfin
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h2, by omega⟩
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h1⟩

/-- The numerical set `F ∪ T_J`. -/
def Bset (xv : Var → ℕ) (T : Set ℕ) (J : ℕ) : Set ℕ :=
  (Fnat O b c q xv : Set ℕ) ∪ {t | t ∈ T ∧ t ≤ J}

/-- Every element of `Bset` is the value of an item of `Iall` satisfying `okT`. -/
theorem Bset_item {T : Set ℕ} {J : ℕ} (xv : Var → ℕ) (hqodd : Odd q)
    (hnn : ∀ e ∈ Isel O b c q, 0 ≤ evalV xv (e.form b))
    {a : ℕ} (ha : a ∈ Bset O b c q xv T J) :
    ∃ e ∈ Iall O b c q T J, (a : ℤ) = evalV xv (e.form b) ∧
      e.okT (SelC (ell O b c q) (ClsF b c q ((O : Set ℕ) ∪ {t | t ∈ T ∧ t ≤ J})))
        (QfC (ell O b c q)) ((O : Set ℕ) ∪ {t | t ∈ T ∧ t ≤ J}) b := by
  rcases ha with ha | ha
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ha)
    refine ⟨e, Finset.mem_union_left _ he, ?_, okT_Isel O b c q (Set.subset_union_left) hqodd he⟩
    exact Int.toNat_of_nonneg (hnn e he)
  · refine ⟨FItem.r (Sum.inr a), Finset.mem_union_right _
      (Finset.mem_image.2 ⟨a, mem_TJfin.2 ha, rfl⟩), ?_, ?_⟩
    · simp [FItem.form, Item.form, evalV_const]
    · exact okT_const b (Or.inr ha) _ _

/-- `ok` follows from `okT` for items that do not evaluate to `b`. -/
theorem ok_of_okT {S : Set ℕ} {Sel : RL → RL → Prop} {Qf : RL → RL → ℕ × ℕ} {e : FItem}
    {xv : Var → ℕ} (h : e.okT Sel Qf S b) (hb : evalV xv (e.form b) ≠ b) : e.ok S b := by
  obtain ⟨hu, _⟩ := h
  cases e with
  | r e =>
    refine ⟨hu, ?_⟩
    intro hB
    apply hb
    rcases hB with rfl | rfl <;> simp [FItem.form, Item.form, RL.form, Y.form, evalV_const]
  | k i => trivial
  | l h1 h2 i j => exact hu

theorem Bset_unique {T : Set ℕ} {J M : ℕ} (hI : GapInput O C T M b q c) (xv : Var → ℕ)
    (hqodd : Odd q) (hnn : ∀ e ∈ Isel O b c q, 0 ≤ evalV xv (e.form b))
    (hgen : ∀ f ∈ FamOf O C b c q (TJfin T J), evalV xv f = 0 → f = 0)
    (hx : ∀ x ∈ C, UniqueAt ((O : Set ℕ) ∪ {t | t ∈ T ∧ t ≤ J}) x)
    (hbU : UniqueAt ((O : Set ℕ) ∪ {t | t ∈ T ∧ t ≤ J}) b) (hbO : b ∈ O) :
    ∀ x ∈ C, UniqueAt (Bset O b c q xv T J) x := by
  intro x hxC a ha u hu v hv e
  obtain ⟨ea, hea, va, oa⟩ := Bset_item O b c q xv hqodd hnn ha
  obtain ⟨eu, heu, vu, ou⟩ := Bset_item O b c q xv hqodd hnn hu
  obtain ⟨ev, hev, vv, ov⟩ := Bset_item O b c q xv hqodd hnn hv
  have hr2 : (2 * (rres q b c : ℤ)) ≡ (b + c : ℤ) [ZMOD (q : ℤ)] := by
    have := Int.natCast_modEq_iff.2 (rres_spec hqodd b c)
    push_cast at this; exact this
  have hrx := hrx_of hI (ClsF b c q ((O : Set ℕ) ∪ {t | t ∈ T ∧ t ≤ J}))
    (fun o ho => by
      have h1 := ho.1
      simp only [clsR, yc] at h1
      have h3 : (2 * o : ℤ) ≡ b + c [ZMOD (q : ℤ)] := by
        have := h1.mul_left 2
        exact (by simpa [two_mul] using this : (2 * (o:ℤ)) ≡ 2 * (rres q b c) [ZMOD q]).trans hr2
      exact_mod_cast (Int.natCast_modEq_iff.1 (by exact_mod_cast h3 : ((2 * o : ℕ) : ℤ) ≡ ((b + c : ℕ) : ℤ) [ZMOD (q : ℤ)]))) x hxC
  have key := unique_transfer O C b c q (TJfin T J) _ x (hx x hxC) hbU (Or.inl (Finset.mem_coe.2 hbO))
    (Or.inl (Finset.mem_coe.2 (hI.hCO hxC))) hxC _ _ _
    (ltab_C (ell O b c q) (by have := ell_ge (O := O) (b := b) (c := c) (q := q); omega) _)
    hrx (fun f' hf' => hf'.2) xv hgen ea eu ev (Iall_sub O b c q T J hea) (Iall_sub O b c q T J heu)
    (Iall_sub O b c q T J hev) oa ou ov (by rw [← va, ← vu, ← vv]; exact_mod_cast e)
  rcases key with k | k
  · left; rw [← vu] at k; exact_mod_cast k.symm
  · right; rw [← vv] at k; exact_mod_cast k.symm

theorem Bset_omit {T : Set ℕ} {J : ℕ} (xv : Var → ℕ) (hqodd : Odd q)
    (hnn : ∀ e ∈ Isel O b c q, 0 ≤ evalV xv (e.form b))
    (hgen : ∀ f ∈ FamOf O C b c q (TJfin T J), evalV xv f = 0 → f = 0)
    (hbU : UniqueAt ((O : Set ℕ) ∪ {t | t ∈ T ∧ t ≤ J}) b) :
    xv Var.n ∉ 4 • (Bset O b c q xv T J \ {b}) := by
  intro hmem
  obtain ⟨a1, h1, a2, h2, a3, h3, a4, h4, hs⟩ := mem_four.1 hmem
  have go : ∀ a, a ∈ Bset O b c q xv T J \ {b} → ∃ e ∈ Iall O b c q T J, (a : ℤ) = evalV xv (e.form b) ∧
      e.ok ((O : Set ℕ) ∪ {t | t ∈ T ∧ t ≤ J}) b := by
    intro a ha
    obtain ⟨e, he, v, o⟩ := Bset_item O b c q xv hqodd hnn ha.1
    refine ⟨e, he, v, ok_of_okT b (xv := xv) o ?_⟩
    rw [← v]
    intro h; exact ha.2 (by simpa using (by exact_mod_cast h : a = b))
  obtain ⟨e1, i1, v1, o1⟩ := go _ h1
  obtain ⟨e2, i2, v2, o2⟩ := go _ h2
  obtain ⟨e3, i3, v3, o3⟩ := go _ h3
  obtain ⟨e4, i4, v4, o4⟩ := go _ h4
  refine omit_transfer O C b c q (TJfin T J) _ hbU xv hgen e1 e2 e3 e4 (Iall_sub O b c q T J i1)
    (Iall_sub O b c q T J i2) (Iall_sub O b c q T J i3) (Iall_sub O b c q T J i4) o1 o2 o3 o4 ?_
  rw [← v1, ← v2, ← v3, ← v4]
  exact_mod_cast hs

end

end GapForms

end GrekosTypicalOrder
