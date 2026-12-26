import Conjectures.ErdosHajnalLifts.GameWins

/-!
# The auxiliary observation: monochromatic outcomes with `r` vertex colors
-/

namespace EHLifts

open Pos

theorem Pos.restrict_empty (q : Pos) : q.restrict ∅ = Pos.empty := by
  refine Pos.ext ?_ ?_ ?_ ?_
  · simp [restrict, Pos.empty]
  · intro u v; simp [restrict, Pos.empty]
  · intro u v; simp [restrict, Pos.empty]
  · intro u; simp [restrict, Pos.empty]

theorem Pos.empty_restrict (U : Finset ℕ) : Pos.empty.restrict U = Pos.empty := by
  refine Pos.ext ?_ ?_ ?_ ?_
  · simp [restrict, Pos.empty]
  · intro u v; simp [restrict, Pos.empty]
  · intro u v; simp [restrict, Pos.empty]
  · intro u; simp [restrict, Pos.empty]

theorem Pos.colorSet_restrict (q : Pos) (B : Finset ℕ) (c : ℕ) :
    (q.restrict B).colorSet c = q.colorSet c ∩ B := by
  ext u
  by_cases h1 : u ∈ q.V <;> by_cases h2 : u ∈ B <;> simp [mem_colorSet, restrict, h1, h2]

theorem monoGoal_restrict (g : Pos → Prop) (hg : Mono g) (q : Pos) (B : Finset ℕ) :
    monoGoal g (q.restrict B) → monoGoal g q := by
  rintro ⟨c, h⟩
  refine ⟨c, hg _ B ?_⟩
  have : (q.restrict B).restrictColor c = (q.restrictColor c).restrict B := by
    unfold restrictColor
    rw [colorSet_restrict, restrict_restrict, restrict_restrict]
    congr 1
    ext u; simp only [Finset.mem_inter]; tauto
  rw [← this]; exact h

theorem aux_inner (g : Pos → Prop) (hg : Mono g) (c0 : ℕ) (K' : Finset ℕ) (hc0 : c0 ∉ K')
    (p : Pos) (S : Finset ℕ) (hS : S ⊆ p.V)
    (ih : ∀ x, x ∉ p.V → ∀ a : ℕ → Bool, ∀ q' : Pos, q'.restrictColor c0 = p.move S x a c0 →
      Wins (insert c0 K') (monoGoal g) q') :
    ∀ (q : Pos) (B : Finset ℕ), B ⊆ q.V → (∀ u ∈ B, q.vc u ∈ K') →
      (q.restrictColor c0).erase S = p.erase S →
      Wins K' (monoGoal g) (q.restrict B) → Wins (insert c0 K') (monoGoal g) q := by
  intro q B hB hBc hinv hW
  generalize hP : q.restrict B = P at hW
  induction hW generalizing q B with
  | done h =>
    subst hP
    exact Wins.done (monoGoal_restrict g hg q B h)
  | @step P' S_f hSf hchild ih2 =>
    subst hP
    have hV : (q.restrictColor c0).V = p.V := by
      have := congrArg Pos.V hinv
      exact this
    have hSp : S ⊆ q.V ∩ q.colorSet c0 := by
      intro u hu
      have : u ∈ p.V := hS hu
      rw [← hV] at this
      exact this
    have hSf' : S_f ⊆ q.V ∩ B := hSf
    have hBU : ∀ u ∈ B, u ∉ q.colorSet c0 := by
      intro u hu hu'
      apply hc0
      have := hBc u hu
      rw [(mem_colorSet.mp hu').2] at this
      exact this
    have hSB : (S ∪ S_f) ∩ q.colorSet c0 = S := by
      ext u
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hu | hu, hu0⟩
        · exact hu
        · exact absurd hu0 (hBU u (Finset.mem_inter.mp (hSf' hu)).2)
      · intro hu
        exact ⟨Or.inl hu, (Finset.mem_inter.mp (hSp hu)).2⟩
    have hSB' : (S ∪ S_f) ∩ B = S_f := by
      ext u
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hu | hu, hub⟩
        · exact absurd (Finset.mem_inter.mp (hSp hu)).2 (hBU u hub)
        · exact hu
      · intro hu
        exact ⟨Or.inr hu, (Finset.mem_inter.mp (hSf' hu)).2⟩
    refine Wins.step (S ∪ S_f) ?_ ?_
    · intro u hu
      rcases Finset.mem_union.mp hu with hu | hu
      · exact (Finset.mem_inter.mp (hSp hu)).1
      · exact (Finset.mem_inter.mp (hSf' hu)).1
    · intro x hx a c hc
      by_cases hcc : c = c0
      · subst hcc
        refine ih x ?_ a _ ?_
        · intro hxp
          apply hx
          rw [← hV] at hxp
          exact (Finset.mem_inter.mp hxp).1
        · show (q.move _ x a c).restrict ((q.move _ x a c).colorSet c) = _
          have h1 := colorSet_move q (S ∪ S_f) x a c c hx
          simp only [↓reduceIte] at h1
          rw [h1, restrict_move_insert q (q.colorSet c) (S ∪ S_f) S x a c hx hSB]
          show ((q.restrictColor c).erase S).addv S x a c = (p.erase S).addv S x a c
          rw [hinv]
      · have hcK : c ∈ K' := (Finset.mem_insert.mp hc).resolve_left hcc
        have hx' : x ∉ (q.restrict B).V := fun h => hx (Finset.mem_inter.mp h).1
        have hch := hchild x hx' a c hcK
        have hEq := restrict_move_insert q B (S ∪ S_f) S_f x a c hx hSB'
        refine ih2 x hx' a c hcK (q.move (S ∪ S_f) x a c) (insert x B) ?_ ?_ ?_ hEq
        · intro u hu
          simp only [Finset.mem_insert] at hu
          show u ∈ insert x q.V
          rcases hu with hu | hu
          · exact hu ▸ Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (hB hu)
        · intro u hu
          simp only [Finset.mem_insert] at hu
          show (if u = x then c else q.vc u) ∈ K'
          rcases hu with hu | hu
          · simp [hu, hcK]
          · have : u ≠ x := fun h => hx (h ▸ hB hu)
            simp [this, hBc u hu]
        · have h1 := colorSet_move q (S ∪ S_f) x a c c0 hx
          simp only [hcc, ↓reduceIte] at h1
          have h2 : (q.move (S ∪ S_f) x a c).restrictColor c0 = (q.restrictColor c0).erase S := by
            unfold restrictColor
            rw [h1]
            exact restrict_move_not_mem q (q.colorSet c0) (S ∪ S_f) S x a c
              (fun h => hx (Finset.mem_filter.mp h).1) hSB
          rw [h2, erase_erase, hinv]

theorem restrictColor_empty (c : ℕ) : Pos.empty.restrictColor c = Pos.empty :=
  Pos.empty_restrict _

theorem aux_outer (g : Pos → Prop) (hg : Mono g) (c0 : ℕ) (K' : Finset ℕ) (hc0 : c0 ∉ K')
    (hfresh : Wins K' (monoGoal g) Pos.empty) :
    ∀ p : Pos, Wins {c0} g p → ∀ q : Pos, q.restrictColor c0 = p →
      Wins (insert c0 K') (monoGoal g) q := by
  intro p hp
  induction hp with
  | done h =>
    intro q hq
    subst hq
    exact Wins.done ⟨c0, h⟩
  | @step p S hS hchild ih =>
    intro q hq
    refine aux_inner g hg c0 K' hc0 p S hS ?_ q ∅ (Finset.empty_subset _) (by simp)
      (by rw [hq]) ?_
    · intro x hx a q' hq'
      exact ih x hx a c0 (Finset.mem_singleton_self _) q' hq'
    · rw [Pos.restrict_empty]; exact hfresh

/-- **Auxiliary observation.** A strategy for a color-blind goal `g` yields a strategy against
an adversary coloring the vertices with colors from `K`, with a monochromatic outcome. -/
theorem aux (g : Pos → Prop) (hg : Mono g) (hσ : ∀ c, Wins {c} g Pos.empty) :
    ∀ K : Finset ℕ, Wins K (monoGoal g) Pos.empty := by
  intro K
  induction K using Finset.induction_on with
  | empty =>
    exact Wins.step ∅ (Finset.empty_subset _) (fun x _ a c hc => absurd hc (by simp))
  | insert c0 K' hc0 ih =>
    exact aux_outer g hg c0 K' hc0 ih Pos.empty (hσ c0) Pos.empty (restrictColor_empty c0)

end EHLifts
