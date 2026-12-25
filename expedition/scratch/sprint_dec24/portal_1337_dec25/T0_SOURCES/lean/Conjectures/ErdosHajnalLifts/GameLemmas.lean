import Conjectures.ErdosHajnalLifts.GameDefs

/-!
# Basic lemmas on the abstract game
-/

namespace EHLifts

namespace Pos

theorem erase_erase (p : Pos) (S : Finset ℕ) : (p.erase S).erase S = p.erase S := by
  refine Pos.ext rfl (fun _ _ => Iff.rfl) (fun u v => ?_) (fun _ => rfl)
  show (p.blue u v ∧ ¬ (u ∈ S ∧ v ∈ S)) ∧ ¬ (u ∈ S ∧ v ∈ S) ↔ p.blue u v ∧ ¬ (u ∈ S ∧ v ∈ S)
  tauto

theorem restrict_move_insert (q : Pos) (U St S : Finset ℕ) (x : ℕ) (a : ℕ → Bool) (c : ℕ)
    (hx : x ∉ q.V) (hS : St ∩ U = S) :
    (q.move St x a c).restrict (insert x U) = (q.restrict U).move S x a c := by
  have hxv : ∀ u, u ∈ q.V → u ≠ x := fun u hu h => hx (h ▸ hu)
  have hSU : ∀ v, v ∈ U → (v ∈ St ↔ v ∈ S) := by
    intro v hv
    rw [← hS]; simp [hv]
  have hSU' : ∀ v, v ∈ S → v ∈ U := by
    intro v hv; rw [← hS] at hv; exact (Finset.mem_inter.mp hv).2
  refine Pos.ext ?_ ?_ ?_ ?_
  · ext u
    simp [restrict, move, addv, erase]
    tauto
  · intro u v
    simp only [restrict, move, addv, erase, Finset.mem_insert, Finset.mem_inter]
    constructor
    · rintro ⟨h | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩, hu, hv⟩
      · refine Or.inl ⟨h, ?_, ?_⟩
        · rcases hu with hu | hu
          · exact absurd hu (hxv u (q.red_V u v h).1)
          · exact hu
        · rcases hv with hv | hv
          · exact absurd hv (hxv v (q.red_V u v h).2)
          · exact hv
      · refine Or.inr (Or.inl ⟨h1, ⟨h2, ?_⟩, ?_, h4⟩)
        · rcases hv with hv | hv
          · exact absurd hv (hxv v h2)
          · exact hv
        · intro hvS
          exact h3 ((hSU v (by rcases hv with hv | hv; exact absurd hv (hxv v h2); exact hv)).mpr hvS)
      · refine Or.inr (Or.inr ⟨h1, ⟨h2, ?_⟩, ?_, h4⟩)
        · rcases hu with hu | hu
          · exact absurd hu (hxv u h2)
          · exact hu
        · intro huS
          exact h3 ((hSU u (by rcases hu with hu | hu; exact absurd hu (hxv u h2); exact hu)).mpr huS)
    · rintro (⟨h, hu, hv⟩ | ⟨h1, ⟨h2, h2'⟩, h3, h4⟩ | ⟨h1, ⟨h2, h2'⟩, h3, h4⟩)
      · exact ⟨Or.inl h, Or.inr hu, Or.inr hv⟩
      · refine ⟨Or.inr (Or.inl ⟨h1, h2, ?_, h4⟩), Or.inl h1, Or.inr h2'⟩
        intro hh; exact h3 ((hSU v h2').mp hh)
      · refine ⟨Or.inr (Or.inr ⟨h1, h2, ?_, h4⟩), Or.inr h2', Or.inl h1⟩
        intro hh; exact h3 ((hSU u h2').mp hh)
  · intro u v
    simp only [restrict, move, addv, erase, Finset.mem_insert, Finset.mem_inter]
    constructor
    · rintro ⟨h | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩, hu, hv⟩
      · obtain ⟨h, hn⟩ := h
        refine Or.inl ⟨⟨h, ?_, ?_⟩, ?_⟩
        · rcases hu with hu | hu
          · exact absurd hu (hxv u (q.blue_V u v h).1)
          · exact hu
        · rcases hv with hv | hv
          · exact absurd hv (hxv v (q.blue_V u v h).2)
          · exact hv
        · rintro ⟨hu', hv'⟩
          exact hn ⟨(hSU u (by rcases hu with hu | hu; exact absurd hu (hxv u (q.blue_V u v h).1); exact hu)).mpr hu',
            (hSU v (by rcases hv with hv | hv; exact absurd hv (hxv v (q.blue_V u v h).2); exact hv)).mpr hv'⟩
      · refine Or.inr (Or.inl ⟨h1, ⟨h2, ?_⟩, ?_, h4⟩)
        · rcases hv with hv | hv
          · exact absurd hv (hxv v h2)
          · exact hv
        · intro hvS
          exact h3 ((hSU v (by rcases hv with hv | hv; exact absurd hv (hxv v h2); exact hv)).mpr hvS)
      · refine Or.inr (Or.inr ⟨h1, ⟨h2, ?_⟩, ?_, h4⟩)
        · rcases hu with hu | hu
          · exact absurd hu (hxv u h2)
          · exact hu
        · intro huS
          exact h3 ((hSU u (by rcases hu with hu | hu; exact absurd hu (hxv u h2); exact hu)).mpr huS)
    · rintro (⟨⟨h, hu, hv⟩, hn⟩ | ⟨h1, ⟨h2, h2'⟩, h3, h4⟩ | ⟨h1, ⟨h2, h2'⟩, h3, h4⟩)
      · refine ⟨Or.inl ⟨h, ?_⟩, Or.inr hu, Or.inr hv⟩
        rintro ⟨hu', hv'⟩
        exact hn ⟨(hSU u hu).mp hu', (hSU v hv).mp hv'⟩
      · refine ⟨Or.inr (Or.inl ⟨h1, h2, ?_, h4⟩), Or.inl h1, Or.inr h2'⟩
        intro hh; exact h3 ((hSU v h2').mp hh)
      · refine ⟨Or.inr (Or.inr ⟨h1, h2, ?_, h4⟩), Or.inr h2', Or.inl h1⟩
        intro hh; exact h3 ((hSU u h2').mp hh)
  · intro u
    simp only [restrict, move, addv, erase, Finset.mem_insert, Finset.mem_inter]
    by_cases hu : u = x
    · simp [hu]
    · simp [hu]

end Pos

end EHLifts
