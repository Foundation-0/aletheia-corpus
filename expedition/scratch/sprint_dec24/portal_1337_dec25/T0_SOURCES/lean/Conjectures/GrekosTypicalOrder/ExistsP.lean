import Conjectures.GrekosTypicalOrder.RichTag

/-!
# The finite part `P` of the change of modulus (`pairs.md`)

`P = E ∪ (V ∩ [0, J₀]) ∪ (one member of `V` in each class modulo `q` missing so far)`.
-/

namespace GrekosTypicalOrder

open Finset Classical

theorem exists_P {E V : Finset ℕ} {M J0 q Rq b : ℕ} (hq : 0 < q) (hMq : M < q) (hJq : J0 < q)
    (hEM : ∀ e ∈ E, e ≤ M) (hb : b ∈ E)
    (hDense : ∀ r, ∃ v ∈ V, v ≡ r [MOD q] ∧ v ≤ Rq) :
    ∃ P : Finset ℕ, E ⊆ P ∧ P ⊆ E ∪ V ∧ (∀ v ∈ V, v ≤ J0 → v ∈ P) ∧
      (∀ r, ∃ o ∈ P, o ≡ r [MOD q]) ∧ (∀ o ∈ P, o ≤ max (max M J0) Rq) ∧
      (∀ o ∈ P, o ≡ b [MOD q] → o = b) := by
  set S : Finset ℕ := E ∪ V.filter (fun v => v ≤ J0) with hS
  set Miss : Finset ℕ := (range q).filter (fun r => ¬ ∃ o ∈ S, o ≡ r [MOD q]) with hMiss
  choose! rep hrep using hDense
  refine ⟨S ∪ Miss.image rep, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he; exact mem_union_left _ (mem_union_left _ he)
  · intro o ho
    rcases mem_union.1 ho with h | h
    · rcases mem_union.1 h with h | h
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_filter.1 h).1
    · obtain ⟨r, _, rfl⟩ := mem_image.1 h
      exact mem_union_right _ (hrep r).1
  · intro v hv hvJ
    exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hv, hvJ⟩))
  · intro r
    by_cases hr : ∃ o ∈ S, o ≡ r [MOD q]
    · obtain ⟨o, ho, hor⟩ := hr
      exact ⟨o, mem_union_left _ ho, hor⟩
    · have hr' : r % q ∈ Miss := by
        simp only [hMiss, mem_filter, mem_range]
        refine ⟨Nat.mod_lt _ hq, fun ⟨o, ho, hor⟩ => hr ⟨o, ho, ?_⟩⟩
        exact hor.trans (Nat.mod_modEq r q)
      exact ⟨rep (r % q), mem_union_right _ (mem_image_of_mem _ hr'),
        (hrep (r % q)).2.1.trans (Nat.mod_modEq r q)⟩
  · intro o ho
    rcases mem_union.1 ho with h | h
    · rcases mem_union.1 h with h | h
      · exact (hEM o h).trans ((le_max_left _ _).trans (le_max_left _ _))
      · exact (mem_filter.1 h).2.trans ((le_max_right _ _).trans (le_max_left _ _))
    · obtain ⟨r, _, rfl⟩ := mem_image.1 h
      exact (hrep r).2.2.trans (le_max_right _ _)
  · intro o ho hob
    rcases mem_union.1 ho with h | h
    · have hbS : b ∈ S := mem_union_left _ hb
      have hoM : o < q := by
        rcases mem_union.1 h with h | h
        · exact lt_of_le_of_lt (hEM o h) hMq
        · exact lt_of_le_of_lt (mem_filter.1 h).2 hJq
      have hbM : b < q := lt_of_le_of_lt (hEM b hb) hMq
      unfold Nat.ModEq at hob
      rwa [Nat.mod_eq_of_lt hoM, Nat.mod_eq_of_lt hbM] at hob
    · obtain ⟨r, hr, rfl⟩ := mem_image.1 h
      exfalso
      have hr1 := (mem_filter.1 hr).2
      exact hr1 ⟨b, mem_union_left _ hb, ((hrep r).2.1.symm.trans hob).symm⟩

end GrekosTypicalOrder
