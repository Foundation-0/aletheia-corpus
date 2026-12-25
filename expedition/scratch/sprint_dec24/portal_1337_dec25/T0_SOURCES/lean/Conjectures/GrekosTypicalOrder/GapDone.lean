import Conjectures.GrekosTypicalOrder.GapHook6
import Conjectures.GrekosTypicalOrder.Conditional

/-!
# The finite labels exist: `GapLabelsStatement` and `S 3 = 5`
-/

namespace GrekosTypicalOrder

open Classical Pointwise

theorem GapForms.Dy_inl {O : Finset ℕ} {b o : ℕ} (h : Sum.inl o ∈ GapForms.Dy O b) : o ∈ O := by
  unfold GapForms.Dy at h
  rcases Finset.mem_union.1 h with h | h
  · obtain ⟨o', ho, e⟩ := Finset.mem_image.1 h
    cases e; exact ho
  · obtain ⟨p, _, e⟩ := Finset.mem_image.1 h
    cases e

open GapForms in
theorem gapLabelsExist_of_input {O C : Finset ℕ} {T : Set ℕ} {M b q c : ℕ}
    (hI : GapInput O C T M b q c) : GapLabelsExist O C T b q c := by
  refine ⟨(FIall O b c q).card, fun J Lc Λ => ?_⟩
  have hodd := odd_of_cop hI.hq6
  have hbO : b ∈ O := hI.hCO hI.hbC
  set TJ := TJfin T J with hTJ
  set K := (FamOf2 O C b c q TJ).card with hK
  set W := 4 * E0 O b q K + 2 * J + 20 + Lc + 1 + Λ with hWdef
  obtain ⟨xv, hres, hs, hn, hu, hgen⟩ :=
    bundle_realize2 O C b c q hI.hq0 TJ (resF b c q) J (denF O b c q * W) (denF O b c q) (numF O b c q)
  have hw : Win O b c q xv J K W := ⟨hs, hn, hu, by omega⟩
  have hR : ResOK O b c q xv := hres
  have hnn : ∀ e ∈ Isel O b c q, 0 ≤ evalV xv (e.form b) := fun e he => (Isel_val O b c q hw he).1
  have hgenF : ∀ f ∈ FamOf O C b c q TJ, evalV xv f = 0 → f = 0 :=
    fun f hf => hgen f (Finset.mem_union_left _ hf)
  have hgenH : ∀ f ∈ HookF O b c q, evalV xv f = 0 → f = 0 :=
    fun f hf => hgen f (Finset.mem_union_right _ hf)
  have h3 : ∀ f ∈ Fnat O b c q xv, f ∈ O ∨ J < f := by
    intro f hf
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hf
    have hv := Isel_val O b c q hw he
    have hc := val_cast O b c q hnn he
    rcases Isel_cases O b c q he with ⟨h, hh, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨h1, h2, i, j, rfl⟩
    · by_cases hex : ∃ o, h = RL.y (Sum.inl o)
      · obtain ⟨o, rfl⟩ := hex
        left
        have : o ∈ O := by
          rcases Rset_inv O b c q hh with ⟨a, ha, e⟩ | e | ⟨_, _, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩
          · cases e; exact Dy_inl ha
          · cases e
          · cases e
          · cases e
          · cases e
        have e2 : (evalV xv (FItem.form b (FItem.r (Sum.inl (RL.y (Sum.inl o)))))).toNat = o := by
          simp [FItem.form, Item.form, RL.form, Y.form, evalV_const]
        rwa [e2]
      · right
        have := hv.2 (fun o ho => hex ⟨o, by cases ho; rfl⟩)
        rw [← hc] at this
        exact_mod_cast this
    · right
      have := hv.2 (fun o ho => by cases ho)
      rw [← hc] at this
      exact_mod_cast this
    · right
      have := hv.2 (fun o ho => by cases ho)
      rw [← hc] at this
      exact_mod_cast this
  refine ⟨Fnat O b c q xv, xv Var.n, fun o ho => O_sub_Fnat O b c q xv ho,
    (Fnat_card O b c q xv), h3, ?_, ?_, Fnat_b_alone O b c q hI xv hR hnn, ?_, ?_, ?_, ?_⟩
  · have := hn
    have h1 : denF O b c q * W ≤ denF O b c q * W * (1 + ((smallsL O b c q).map xv).sum) :=
      Nat.le_mul_of_pos_right _ (by omega)
    have h2 : W ≤ denF O b c q * W := Nat.le_mul_of_pos_left _ (by have := denF_pos O b c q; omega)
    omega
  · have := hres Var.n (by simp)
    simpa [resF] using this
  · intro f hf hfT
    rcases h3 f hf with h | h
    · exact absurd h (hI.hTO f hfT)
    · exact h
  · intro x hx
    exact Bset_unique O C b c q hI xv hodd hnn hgenF
      (fun x hx => (hI.hun x hx).mono (Set.union_subset_union_right _ (fun t ht => ht.1)))
      ((hI.hun b hI.hbC).mono (Set.union_subset_union_right _ (fun t ht => ht.1))) hbO x hx
  · exact Bset_omit O C b c q xv hodd hnn hgenF
      ((hI.hun b hI.hbC).mono (Set.union_subset_union_right _ (fun t ht => ht.1)))
  · exact hook_main O b c q hI hw hR hgenH (by omega)

theorem gapLabelsStatement : GapLabelsStatement :=
  fun _ _ _ _ _ _ _ hI => gapLabelsExist_of_input hI

theorem S_three_eq_five : S 3 = 5 ∧ ∃ A : Set ℕ, order A ≤ 3 ∧ typicalOrder A = 5 :=
  S_three_eq_five_of_labels gapLabelsStatement

end GrekosTypicalOrder
