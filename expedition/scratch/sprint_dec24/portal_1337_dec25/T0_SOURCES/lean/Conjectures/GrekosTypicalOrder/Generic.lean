import Conjectures.GrekosTypicalOrder.PairCount

/-!
# Generic valuations (the "formal identity" principle of `gap.md`)

An *affine form* in the variables `x 0, x 1, …` is a pair `(a, c)` of a coefficient function
`a : ℕ → ℤ` and a constant `c : ℤ`; its value at `x` over the first `n` variables is
`∑ i < n, a i * x i + c`.  `generic_exists` chooses the variables one after another, each in a
prescribed residue class modulo `q` and in a window (which may depend on the earlier variables),
so that every form of a given finite family that vanishes at the chosen point is the zero form.
In the language of `gap.md`: all equalities between the finitely many compared sums hold iff they
are formal identities, regardless of the order of magnitude of the variables.
-/

namespace GrekosTypicalOrder

open Finset

/-- Value of the affine form `(a, c)` on the first `n` variables. -/
def evalForm (n : ℕ) (x : ℕ → ℕ) (f : (ℕ → ℤ) × ℤ) : ℤ :=
  ∑ i ∈ range n, f.1 i * (x i : ℤ) + f.2

theorem generic_exists (n : ℕ) (F : Finset ((ℕ → ℤ) × ℤ)) (hsupp : ∀ f ∈ F, ∀ j ≥ n, f.1 j = 0)
    (q : ℕ) (hq : 0 < q) (r : ℕ → ℕ)
    (win : ℕ → (ℕ → ℕ) → ℕ)
    (hwin : ∀ i (x y : ℕ → ℕ), (∀ j < i, x j = y j) → win i x = win i y) :
    ∃ x : ℕ → ℕ, (∀ i < n, x i ≡ r i [MOD q] ∧ win i x ≤ x i ∧
        x i < win i x + q * (F.card + 1)) ∧
      ∀ f ∈ F, evalForm n x f = 0 → (∀ i < n, f.1 i = 0) ∧ f.2 = 0 := by
  have key : ∀ i ≤ n, ∃ x : ℕ → ℕ, (∀ j < i, x j ≡ r j [MOD q] ∧ win j x ≤ x j ∧
        x j < win j x + q * (F.card + 1)) ∧
      ∀ f ∈ F, (∀ j ≥ i, f.1 j = 0) → evalForm i x f = 0 → (∀ j < i, f.1 j = 0) ∧ f.2 = 0 := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨fun _ => 0, by simp, ?_⟩
      intro f _ hf h
      simp only [evalForm, range_zero, sum_empty, zero_add] at h
      exact ⟨by simp, h⟩
    | succ i ih =>
      intro hi
      obtain ⟨x, hx1, hx2⟩ := ih (by omega)
      -- candidates for the new variable
      set S : Finset ℕ := (Ico (win i x) (win i x + q * (F.card + 1))).filter
        (fun y => y ≡ r i [MOD q]) with hS
      have hSc : F.card + 1 ≤ S.card := by
        have := le_card_Ico_modEq hq (r i) (win i x) (F.card + 1)
        simpa [mul_comm, hS] using this
      -- forbidden values
      set Bad : Finset ℕ := F.biUnion (fun f => S.filter (fun y =>
        f.1 i ≠ 0 ∧ f.1 i * (y : ℤ) + (∑ j ∈ range i, f.1 j * (x j : ℤ) + f.2) = 0)) with hBad
      have hBc : Bad.card ≤ F.card := by
        refine (card_biUnion_le).trans ?_
        calc _ ≤ ∑ f ∈ F, 1 := sum_le_sum (fun f _ => ?_)
          _ = F.card := by simp
        rw [card_le_one]
        intro y hy y' hy'
        simp only [mem_filter] at hy hy'
        have h1 := hy.2.2
        have h2 := hy'.2.2
        have h3 : f.1 i * (y : ℤ) = f.1 i * (y' : ℤ) := by linarith
        have := mul_left_cancel₀ hy.2.1 h3
        exact_mod_cast this
      obtain ⟨y, hyS, hyB⟩ : ∃ y ∈ S, y ∉ Bad := by
        by_contra hcon
        have : S ⊆ Bad := fun y hy => by
          by_contra h; exact hcon ⟨y, hy, h⟩
        have := card_le_card this
        omega
      refine ⟨Function.update x i y, ?_, ?_⟩
      · intro j hj
        have hxj : ∀ k < i, Function.update x i y k = x k := fun k hk =>
          Function.update_of_ne (by omega) _ _
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · have hw : win j (Function.update x i y) = win j x := hwin j _ _ (fun k hk =>
            hxj k (by omega))
          rw [hw, hxj j hj]
          exact hx1 j hj
        · have hw : win j (Function.update x j y) = win j x := hwin j _ _ (fun k hk =>
            hxj k hk)
          rw [hw, Function.update_self]
          simp only [hS, mem_filter, mem_Ico] at hyS
          exact ⟨hyS.2, hyS.1.1, hyS.1.2⟩
      · intro f hf hsupp hev
        have hxj : ∀ k < i, Function.update x i y k = x k := fun k hk =>
          Function.update_of_ne (by omega) _ _
        have hev' : f.1 i * (y : ℤ) + (∑ j ∈ range i, f.1 j * (x j : ℤ) + f.2) = 0 := by
          simp only [evalForm, sum_range_succ, Function.update_self] at hev
          rw [sum_congr rfl (fun k hk => by rw [hxj k (mem_range.1 hk)])] at hev
          linarith
        by_cases hai : f.1 i = 0
        · have h2 := hx2 f hf (fun j hj => by
            rcases Nat.eq_or_lt_of_le hj with rfl | hj'
            · exact hai
            · exact hsupp j hj') (by
            simp only [evalForm, sum_range_succ, Function.update_self] at hev ⊢
            rw [sum_congr rfl (fun k hk => by rw [hxj k (mem_range.1 hk)])] at hev
            rw [hai] at hev
            linarith)
          refine ⟨fun j hj => ?_, h2.2⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
          · exact h2.1 j hj
          · exact hai
        · exfalso
          apply hyB
          rw [hBad, mem_biUnion]
          exact ⟨f, hf, mem_filter.2 ⟨hyS, hai, hev'⟩⟩
  obtain ⟨x, hx1, hx2⟩ := key n le_rfl
  exact ⟨x, hx1, fun f hf h => hx2 f hf (hsupp f hf) h⟩

end GrekosTypicalOrder
