import Conjectures.GrekosTypicalOrder.GapFinal

/-!
# Uniqueness and omission for the realized set `F`
-/

namespace GrekosTypicalOrder

namespace GapForms

noncomputable section

open Classical Pointwise

variable (O C : Finset ℕ) (b c q : ℕ)

/-- `T ∩ [0, J]` as a finite set. -/
def TJfin (T : Set ℕ) (J : ℕ) : Finset ℕ := (Finset.range (J + 1)).filter (fun t => t ∈ T)

/-- The numerical set `F`. -/
def Fnat (xv : Var → ℕ) : Finset ℕ :=
  (Isel O b c q).image (fun e => (evalV xv (e.form b)).toNat)

/-- All items used, including the constants of `T_J`. -/
def Iall (T : Set ℕ) (J : ℕ) : Finset FItem :=
  Isel O b c q ∪ (TJfin T J).image (fun t => FItem.r (Sum.inr t))

theorem Iall_sub (T : Set ℕ) (J : ℕ) : Iall O b c q T J ⊆ itemsJ O b c q (TJfin T J) := by
  intro e he
  unfold Iall at he
  unfold itemsJ
  rcases Finset.mem_union.1 he with h | h
  · exact Finset.mem_union_left _ (Isel_sub O b c q h)
  · exact Finset.mem_union_right _ h

theorem okT_Isel {S : Set ℕ} (hOS : (O : Set ℕ) ⊆ S) (hqodd : Odd q) {e : FItem}
    (he : e ∈ Isel O b c q) :
    e.okT (SelC (ell O b c q) (ClsF b c q S)) (QfC (ell O b c q)) S b := by
  unfold Isel at he
  obtain ⟨hF, hsel⟩ := Finset.mem_filter.1 he
  unfold FIall at hF
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product] at hF
  rcases hF with (⟨h, hh, rfl⟩ | ⟨i, _, rfl⟩) | ⟨⟨h1, h2⟩, ⟨m1, m2⟩, rfl⟩
  · exact ⟨Rset_valid O b c q hOS hh, fun h1 h2 i j e => by cases e⟩
  · exact ⟨trivial, fun h1 h2 i j e => by cases e⟩
  · have hs : selP O b c q h1 h2 := hsel
    obtain ⟨_, _, n1, n2, _⟩ := id hs
    refine ⟨⟨Rset_valid O b c q hOS m1, Rset_valid O b c q hOS m2, ?_, ?_⟩, ?_⟩
    · rintro (e | e)
      · exact n1 (Sum.inl.inj e)
      · cases e
    · rintro (e | e)
      · exact n2 (Sum.inl.inj e)
      · cases e
    · intro g1 g2 i j e
      simp only [FItem.l.injEq] at e
      obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      exact ⟨selP_SelC O b c q hOS hqodd hs, rfl⟩

theorem okT_const {S : Set ℕ} {t : ℕ} (ht : t ∈ S) (Sel : RL → RL → Prop)
    (Qf : RL → RL → ℕ × ℕ) : (FItem.r (Sum.inr t)).okT Sel Qf S b :=
  ⟨ht, fun h1 h2 i j e => by cases e⟩

end

end GapForms

end GrekosTypicalOrder
