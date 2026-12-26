import Conjectures.GrekosTypicalOrder.Choice
import Conjectures.GrekosTypicalOrder.RichTag
import Conjectures.GrekosTypicalOrder.ThinRichInf

/-!
# Residue choices for the gap step (`pairs.md`, changing the modulus)

The finite residue data used in the call of the change of modulus: the class `c` modulo `p`
and the allowed residue sets `Ap` (modulo `p`) and `A` (modulo `m`).
-/

namespace GrekosTypicalOrder

open Finset Classical

theorem add_modEq_of_reflect {m a x e : ℕ} (hm : 0 < m)
    (h : a + x ≡ e [MOD m]) : a ≡ e + (m - 1) * x [MOD m] := by
  have h1 : a + x + (m - 1) * x ≡ e + (m - 1) * x [MOD m] := h.add_right _
  have h2 : a + x + (m - 1) * x = a + m * x := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  rw [h2] at h1
  have h3 : a + m * x ≡ a [MOD m] := by
    simp [Nat.ModEq, Nat.add_mul_mod_self_left]
  exact h3.symm.trans h1

/-- Residues modulo `m` avoiding `d`, the marks, and the reflections `2d - x`. -/
theorem exists_A_mod {C : Finset ℕ} {m d : ℕ} (hm : 4 * C.card + 2 < m) :
    ∃ A : Finset ℕ, (∀ a ∈ A, a < m) ∧ m < 2 * A.card ∧
      ∀ a ∈ A, ¬ a ≡ d [MOD m] ∧ ∀ x ∈ C, ¬ a ≡ x [MOD m] ∧ ¬ a + x ≡ 2 * d [MOD m] := by
  have hcard : ({d} ∪ C ∪ C.image (fun x => 2 * d + (m - 1) * x)).card ≤ 1 + 2 * C.card := by
    calc _ ≤ ({d} ∪ C).card + (C.image (fun x => 2 * d + (m - 1) * x)).card := card_union_le _ _
      _ ≤ (({d} : Finset ℕ).card + C.card) + C.card :=
          Nat.add_le_add (card_union_le _ _) card_image_le
      _ = 1 + 2 * C.card := by simp; ring
  obtain ⟨A, hA1, hA2, hA3⟩ := exists_allowed m ({d} ∪ C ∪ C.image (fun x => 2 * d + (m - 1) * x))
    (by omega)
  refine ⟨A, hA1, hA2, fun a ha => ⟨?_, fun x hx => ⟨?_, fun h => ?_⟩⟩⟩
  · exact hA3 a ha d (by simp)
  · exact hA3 a ha x (by simp [hx])
  · exact hA3 a ha _ (by
      simp only [mem_union, mem_singleton, mem_image]
      exact Or.inr ⟨x, hx, rfl⟩) (add_modEq_of_reflect (by omega) h)

/-- The class `c` modulo `p` together with the allowed residues `Ap ⊆ Al` modulo `p`. -/
theorem exists_c_Ap {C Al : Finset ℕ} {b p : ℕ} (hp : 8 * C.card + 4 < p)
    (hcompC : ∀ x < p, x ∉ Al → ∃ y ∈ C, y % p = x) :
    ∃ c : ℕ, (∀ x ∈ C, ¬ c ≡ x [MOD p] ∧ ¬ c + b ≡ 2 * x [MOD p]) ∧
      ∃ Ap : Finset ℕ, (∀ a ∈ Ap, a < p) ∧ p < 2 * Ap.card ∧ (∀ a ∈ Ap, a ∈ Al) ∧
        ∀ a ∈ Ap, ∀ x ∈ C, ¬ a ≡ x [MOD p] ∧ ¬ a + x ≡ 2 * c [MOD p] := by
  obtain ⟨c, hc⟩ := exists_class_for_marks C b p (by omega)
  have hcomp : ((range p).filter (fun a => a ∉ Al)).card ≤ C.card := by
    refine (card_le_card (t := C.image (· % p)) ?_).trans card_image_le
    intro x hx
    simp only [mem_filter, mem_range] at hx
    obtain ⟨y, hy, rfl⟩ := hcompC x hx.1 hx.2
    exact mem_image_of_mem _ hy
  set Bad := C ∪ C.image (fun x => 2 * c + (p - 1) * x) ∪ (range p).filter (fun a => a ∉ Al)
    with hBad
  have hcard : Bad.card ≤ 3 * C.card := by
    have := card_image_le (s := C) (f := fun x => 2 * c + (p - 1) * x)
    calc Bad.card ≤ (C ∪ C.image (fun x => 2 * c + (p - 1) * x)).card +
          ((range p).filter (fun a => a ∉ Al)).card := card_union_le _ _
      _ ≤ (C.card + (C.image (fun x => 2 * c + (p - 1) * x)).card) + C.card :=
          Nat.add_le_add (card_union_le _ _) hcomp
      _ ≤ 3 * C.card := by omega
  obtain ⟨Ap, hA1, hA2, hA3⟩ := exists_allowed p Bad (by omega)
  refine ⟨c, hc, Ap, hA1, hA2, fun a ha => ?_, fun a ha x hx => ⟨?_, fun h => ?_⟩⟩
  · by_contra hna
    exact hA3 a ha a (by
      simp only [hBad, mem_union, mem_filter, mem_range]
      exact Or.inr ⟨hA1 a ha, hna⟩) rfl
  · exact hA3 a ha x (by simp [hBad, hx])
  · exact hA3 a ha _ (by
      simp only [hBad, mem_union, mem_image]
      exact Or.inl (Or.inr ⟨x, hx, rfl⟩)) (add_modEq_of_reflect (by omega) h)

/-- The finite set `P` of the change of modulus, for an infinite tail `V` with explicit
control of the class of `b`. -/
theorem exists_P2 {E : Finset ℕ} {V : Set ℕ} {Em J0 q b R : ℕ} (hq : 0 < q) (hb : b ∈ E)
    (hEM : ∀ e ∈ E, e ≤ Em)
    (hbone : ∀ o, (o ∈ E ∨ (o ∈ V ∧ o ≤ J0)) → o ≡ b [MOD q] → o = b)
    (hcl : ∀ r, (∃ e ∈ E, e ≡ r [MOD q]) ∨ ∃ v ∈ V, v ≡ r [MOD q] ∧ v ≤ R) :
    ∃ P : Finset ℕ, E ⊆ P ∧ (P : Set ℕ) ⊆ (E : Set ℕ) ∪ V ∧ (∀ v ∈ V, v ≤ J0 → v ∈ P) ∧
      (∀ r, ∃ o ∈ P, o ≡ r [MOD q]) ∧ (∀ o ∈ P, o ≤ max (max Em J0) R) ∧
      (∀ o ∈ P, o ≡ b [MOD q] → o = b) := by
  set S : Finset ℕ := E ∪ (tr V J0) with hS
  have hSmem : ∀ o, o ∈ S ↔ o ∈ E ∨ (o ∈ V ∧ o ≤ J0) := by
    intro o; simp only [hS, mem_union, mem_tr]; constructor
    · rintro (h | ⟨h1, h2⟩)
      · exact Or.inl h
      · exact Or.inr ⟨h2, h1⟩
    · rintro (h | ⟨h1, h2⟩)
      · exact Or.inl h
      · exact Or.inr ⟨h2, h1⟩
  set Miss : Finset ℕ := (range q).filter (fun r => ¬ ∃ o ∈ S, o ≡ r [MOD q]) with hMiss
  have hrep : ∀ r ∈ Miss, ∃ v ∈ V, v ≡ r [MOD q] ∧ v ≤ R := by
    intro r hr
    simp only [hMiss, mem_filter, mem_range] at hr
    rcases hcl r with ⟨e, he, her⟩ | h
    · exact absurd ⟨e, (hSmem e).2 (Or.inl he), her⟩ hr.2
    · exact h
  choose! rep hrep using hrep
  refine ⟨S ∪ Miss.image rep, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he; exact mem_union_left _ (mem_union_left _ he)
  · intro o ho
    rcases mem_union.1 ho with h | h
    · rcases (hSmem o).1 h with h | h
      · exact Or.inl h
      · exact Or.inr h.1
    · obtain ⟨r, hr, rfl⟩ := mem_image.1 h
      exact Or.inr (hrep r hr).1
  · intro v hv hvJ
    exact mem_union_left _ ((hSmem v).2 (Or.inr ⟨hv, hvJ⟩))
  · intro r
    by_cases hr : ∃ o ∈ S, o ≡ r [MOD q]
    · obtain ⟨o, ho, hor⟩ := hr
      exact ⟨o, mem_union_left _ ho, hor⟩
    · have hr' : r % q ∈ Miss := by
        simp only [hMiss, mem_filter, mem_range]
        refine ⟨Nat.mod_lt _ hq, fun ⟨o, ho, hor⟩ => hr ⟨o, ho, ?_⟩⟩
        exact hor.trans (Nat.mod_modEq r q)
      exact ⟨rep (r % q), mem_union_right _ (mem_image_of_mem _ hr'),
        (hrep _ hr').2.1.trans (Nat.mod_modEq r q)⟩
  · intro o ho
    rcases mem_union.1 ho with h | h
    · rcases (hSmem o).1 h with h | h
      · exact (hEM o h).trans ((le_max_left _ _).trans (le_max_left _ _))
      · exact h.2.trans ((le_max_right _ _).trans (le_max_left _ _))
    · obtain ⟨r, hr, rfl⟩ := mem_image.1 h
      exact (hrep r hr).2.2.trans (le_max_right _ _)
  · intro o ho hob
    rcases mem_union.1 ho with h | h
    · exact hbone o ((hSmem o).1 h) hob
    · obtain ⟨r, hr, rfl⟩ := mem_image.1 h
      exfalso
      have hr1 := (mem_filter.1 hr).2
      exact hr1 ⟨b, (hSmem b).2 (Or.inl hb), ((hrep r hr).2.1.symm.trans hob).symm⟩

end GrekosTypicalOrder
