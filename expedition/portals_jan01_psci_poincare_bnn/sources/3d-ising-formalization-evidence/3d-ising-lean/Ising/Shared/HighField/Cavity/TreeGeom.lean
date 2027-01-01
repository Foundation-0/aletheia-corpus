import Ising.Shared.HighField.Cavity.Limit

/-!
# The cavity equations on `T₆`: balls, cones and branches of the tree (stage K4a, part 5)

Geometry of the Cayley graph of the free group on three generators, in terms of reduced words
(`FreeGroup.toWord`; a letter is an element `s : Fin 3 × Bool`, with group element
`FreeGroup.mk [s]` and inverse letter `(s.1, !s.2)`):

* `blockEq_cav_tree_ball m`: the elements of word length at most `m`;
* `blockEq_cav_tree_cone u m`: those whose reduced word does not start with the letter `u` (the
  component of `1` in the ball after removing the edge `{1, u}`);
* `blockEq_cav_tree_branch s m`: the elements of word length at most `m + 1` whose reduced word
  starts with `s`.

Facts: the ball of radius `m + 1` minus the root is the disjoint union of the six branches, the
cone of `u` minus the root that of the five branches `s ≠ u`
(`blockEq_cav_tree_mem_ball_succ`, `blockEq_cav_tree_mem_cone_succ`); the branch of `s` is the
left translate by `s` of the cone of `s⁻¹` (`blockEq_cav_tree_mem_branch_iff`); there is no edge
between different branches (`blockEq_cav_tree_not_adj`); the only neighbour of the root in the
branch of `s` is `s` (`blockEq_cav_tree_adj_one`); the ball of word length `m` contains the
graph ball of radius `m` (`blockEq_cav_tree_ball_sup`).
-/

namespace Ising3D

noncomputable section

open Classical

/-- There are finitely many elements of word length at most `m`. -/
theorem blockEq_cav_tree_ball_finite (m : ℕ) :
    {g : FreeGroup (Fin 3) | g.toWord.length ≤ m}.Finite :=
  (List.finite_length_le (Fin 3 × Bool) m).preimage FreeGroup.toWord_injective.injOn

/-- The ball of the tree: the elements of word length at most `m`. -/
def blockEq_cav_tree_ball (m : ℕ) : Finset (FreeGroup (Fin 3)) :=
  (blockEq_cav_tree_ball_finite m).toFinset

/-- The cone of the letter `u`: the elements of word length at most `m` whose reduced word does
not start with `u`. -/
def blockEq_cav_tree_cone (u : Fin 3 × Bool) (m : ℕ) : Finset (FreeGroup (Fin 3)) :=
  (blockEq_cav_tree_ball m).filter fun g ↦ g.toWord.head? ≠ some u

/-- The branch of the letter `s`: the elements of word length at most `m + 1` whose reduced word
starts with `s`. -/
def blockEq_cav_tree_branch (s : Fin 3 × Bool) (m : ℕ) : Finset (FreeGroup (Fin 3)) :=
  (blockEq_cav_tree_ball (m + 1)).filter fun g ↦ g.toWord.head? = some s

/-- Membership in the ball. -/
theorem blockEq_cav_tree_mem_ball {m : ℕ} {g : FreeGroup (Fin 3)} :
    g ∈ blockEq_cav_tree_ball m ↔ g.toWord.length ≤ m := by
  simp [blockEq_cav_tree_ball]

/-- Membership in a cone. -/
theorem blockEq_cav_tree_mem_cone {u : Fin 3 × Bool} {m : ℕ} {g : FreeGroup (Fin 3)} :
    g ∈ blockEq_cav_tree_cone u m ↔ g.toWord.length ≤ m ∧ g.toWord.head? ≠ some u := by
  simp [blockEq_cav_tree_cone, blockEq_cav_tree_mem_ball]

/-- Membership in a branch. -/
theorem blockEq_cav_tree_mem_branch {s : Fin 3 × Bool} {m : ℕ} {g : FreeGroup (Fin 3)} :
    g ∈ blockEq_cav_tree_branch s m ↔ g.toWord.length ≤ m + 1 ∧ g.toWord.head? = some s := by
  simp [blockEq_cav_tree_branch, blockEq_cav_tree_mem_ball]

/-- The cone of depth `0` is the root alone. -/
theorem blockEq_cav_tree_mem_cone_zero {u : Fin 3 × Bool} {g : FreeGroup (Fin 3)} :
    g ∈ blockEq_cav_tree_cone u 0 ↔ g = 1 := by
  rw [blockEq_cav_tree_mem_cone]
  constructor
  · rintro ⟨h, -⟩
    exact FreeGroup.toWord_eq_nil_iff.mp (List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h))
  · rintro rfl
    simp

/-- The ball of radius `m + 1` is the root together with the six branches. -/
theorem blockEq_cav_tree_mem_ball_succ (m : ℕ) (g : FreeGroup (Fin 3)) :
    g ∈ blockEq_cav_tree_ball (m + 1) ↔ g = 1 ∨ ∃ s, g ∈ blockEq_cav_tree_branch s m := by
  simp only [blockEq_cav_tree_mem_ball, blockEq_cav_tree_mem_branch]
  constructor
  · intro h
    by_cases h1 : g = 1
    · exact Or.inl h1
    · right
      have hne : g.toWord ≠ [] := fun h' ↦ h1 (FreeGroup.toWord_eq_nil_iff.mp h')
      obtain ⟨s, w, hw⟩ := List.exists_cons_of_ne_nil hne
      exact ⟨s, h, by rw [hw]; rfl⟩
  · rintro (rfl | ⟨s, h, -⟩)
    · simp
    · exact h

/-- The cone of the letter `u` of depth `m + 1` is the root together with the five branches of
the letters `s ≠ u`. -/
theorem blockEq_cav_tree_mem_cone_succ (u : Fin 3 × Bool) (m : ℕ) (g : FreeGroup (Fin 3)) :
    g ∈ blockEq_cav_tree_cone u (m + 1) ↔
      g = 1 ∨ ∃ s : {s : Fin 3 × Bool // s ≠ u}, g ∈ blockEq_cav_tree_branch s.1 m := by
  simp only [blockEq_cav_tree_mem_cone, blockEq_cav_tree_mem_branch]
  constructor
  · rintro ⟨h, hu⟩
    by_cases h1 : g = 1
    · exact Or.inl h1
    · right
      have hne : g.toWord ≠ [] := fun h' ↦ h1 (FreeGroup.toWord_eq_nil_iff.mp h')
      obtain ⟨s, w, hw⟩ := List.exists_cons_of_ne_nil hne
      have hs : g.toWord.head? = some s := by rw [hw]; rfl
      refine ⟨⟨s, ?_⟩, h, hs⟩
      rintro rfl
      exact hu hs
  · rintro (rfl | ⟨s, h, hs⟩)
    · simp
    · refine ⟨h, ?_⟩
      rw [hs]
      exact fun h' ↦ s.2 (Option.some.inj h')

/-- The branch of the letter `s` is the left translate by `s` of the cone of the inverse
letter. -/
theorem blockEq_cav_tree_mem_branch_iff (s : Fin 3 × Bool) (m : ℕ) (g : FreeGroup (Fin 3)) :
    g ∈ blockEq_cav_tree_branch s m ↔
      ∃ h ∈ blockEq_cav_tree_cone (s.1, !s.2) m, FreeGroup.mk [s] * h = g := by
  obtain ⟨a, b⟩ := s
  constructor
  · intro hg
    obtain ⟨hlen, hhead⟩ := blockEq_cav_tree_mem_branch.mp hg
    obtain ⟨w, hw⟩ := List.head?_eq_some_iff.mp hhead
    have hinv : (FreeGroup.mk [(a, b)])⁻¹ = FreeGroup.mk [(a, !b)] := by
      rw [FreeGroup.inv_mk]
      rfl
    have hword : ((FreeGroup.mk [(a, b)])⁻¹ * g).toWord = w := by
      rw [hinv, FreeGroup.toWord_mk_mul_eq, hw]
      simp
    refine ⟨(FreeGroup.mk [(a, b)])⁻¹ * g, ?_, mul_inv_cancel_left _ _⟩
    rw [blockEq_cav_tree_mem_cone, hword]
    rw [hw] at hlen
    refine ⟨by simpa using hlen, ?_⟩
    intro hh
    obtain ⟨w', hw'⟩ := List.head?_eq_some_iff.mp hh
    have hred : FreeGroup.IsReduced g.toWord := FreeGroup.isReduced_toWord
    rw [hw, hw', FreeGroup.isReduced_cons_cons] at hred
    have := hred.1 rfl
    simp at this
  · rintro ⟨h, hh, rfl⟩
    rw [blockEq_cav_tree_mem_cone] at hh
    have hword : (FreeGroup.mk [(a, b)] * h).toWord = (a, b) :: h.toWord := by
      rw [FreeGroup.toWord_mk_mul_eq]
      simp only [hh.2, ↓reduceIte]
    rw [blockEq_cav_tree_mem_branch, hword]
    exact ⟨by simpa using hh.1, rfl⟩

/-- Right multiplication by a letter keeps the first letter of a reduced word, unless it
cancels the whole word. -/
theorem blockEq_cav_tree_head_mul {x : FreeGroup (Fin 3)} {s : Fin 3 × Bool}
    (hx : x.toWord.head? = some s) (c : Fin 3 × Bool) :
    x * FreeGroup.mk [c] = 1 ∨ (x * FreeGroup.mk [c]).toWord.head? = some s := by
  obtain ⟨w, hw⟩ := List.head?_eq_some_iff.mp hx
  obtain ⟨a, b⟩ := c
  rw [← FreeGroup.toWord_eq_nil_iff, FreeGroup.toWord_mul_mk_eq, hw]
  split_ifs with h
  · cases w with
    | nil => exact Or.inl rfl
    | cons c w' => exact Or.inr (by simp)
  · exact Or.inr (by simp)

/-- An edge of the tree from an element whose reduced word starts with `s` leads to the root or
to an element whose reduced word starts with `s`. -/
theorem blockEq_cav_tree_head_adj {x y : FreeGroup (Fin 3)} {s : Fin 3 × Bool}
    (hx : x.toWord.head? = some s) (h : blockRed_treeGraph.Adj x y) :
    y = 1 ∨ y.toWord.head? = some s := by
  obtain ⟨-, ⟨i, rfl⟩ | ⟨i, rfl⟩⟩ := (blockEq_local_tree_adj x y).mp h
  · exact blockEq_cav_tree_head_mul hx (i, true)
  · have h1 := blockEq_cav_tree_head_mul hx (i, false)
    have h2 : FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ := by
      rw [FreeGroup.of, FreeGroup.inv_mk]
      rfl
    rw [h2, mul_inv_cancel_right] at h1
    exact h1

/-- There is no edge between elements whose reduced words start with different letters. -/
theorem blockEq_cav_tree_not_adj {s s' : Fin 3 × Bool} (hs : s ≠ s') {x y : FreeGroup (Fin 3)}
    (hx : x.toWord.head? = some s) (hy : y.toWord.head? = some s') :
    ¬blockRed_treeGraph.Adj x y := by
  intro h
  rcases blockEq_cav_tree_head_adj hx h with h1 | h1
  · rw [h1] at hy
    simp at hy
  · rw [h1] at hy
    exact hs (Option.some.inj hy)

/-- The reduced word of the group element of a letter. -/
theorem blockEq_cav_tree_toWord_mk (s : Fin 3 × Bool) : (FreeGroup.mk [s]).toWord = [s] := by
  rw [FreeGroup.toWord_mk, FreeGroup.reduce_singleton]

/-- The only neighbour of the root whose reduced word starts with `s` is the letter `s`. -/
theorem blockEq_cav_tree_adj_one {s : Fin 3 × Bool} {v : FreeGroup (Fin 3)}
    (hv : v.toWord.head? = some s) : blockRed_treeGraph.Adj 1 v ↔ v = FreeGroup.mk [s] := by
  have hinv : ∀ i : Fin 3, (FreeGroup.of i)⁻¹ = FreeGroup.mk [(i, false)] := by
    intro i
    rw [FreeGroup.of, FreeGroup.inv_mk]
    rfl
  constructor
  · intro h
    obtain ⟨-, ⟨i, hi⟩ | ⟨i, hi⟩⟩ := (blockEq_local_tree_adj 1 v).mp h
    · rw [one_mul] at hi
      have hi' : v = FreeGroup.mk [(i, true)] := hi
      rw [hi', blockEq_cav_tree_toWord_mk] at hv
      rw [hi', ← Option.some.inj hv]
    · have hi' : v = FreeGroup.mk [(i, false)] := by
        rw [← hinv]
        exact eq_inv_of_mul_eq_one_left hi.symm
      rw [hi', blockEq_cav_tree_toWord_mk] at hv
      rw [hi', ← Option.some.inj hv]
  · rintro rfl
    rw [blockEq_local_tree_adj]
    refine ⟨fun h ↦ ?_, ?_⟩
    · have h1 := congrArg FreeGroup.toWord h
      rw [blockEq_cav_tree_toWord_mk, FreeGroup.toWord_one] at h1
      exact List.cons_ne_nil _ _ h1.symm
    · obtain ⟨i, b⟩ := s
      cases b with
      | false =>
        right
        exact ⟨i, by rw [← hinv, inv_mul_cancel]⟩
      | true =>
        left
        exact ⟨i, by rw [one_mul]; rfl⟩

/-- Adjacent elements of the tree have word lengths differing by at most `1`. -/
theorem blockEq_cav_tree_norm_adj {x y : FreeGroup (Fin 3)} (h : blockRed_treeGraph.Adj x y) :
    y.norm ≤ x.norm + 1 := by
  obtain ⟨-, ⟨i, rfl⟩ | ⟨i, rfl⟩⟩ := (blockEq_local_tree_adj x y).mp h
  · exact (FreeGroup.norm_mul_le _ _).trans (by rw [FreeGroup.norm_of])
  · have h1 := FreeGroup.norm_mul_le (y * FreeGroup.of i) (FreeGroup.of i)⁻¹
    rw [mul_inv_cancel_right, FreeGroup.norm_inv_eq, FreeGroup.norm_of] at h1
    exact h1

/-- A walk of length `ℓ` in the tree increases the word length by at most `ℓ`. -/
theorem blockEq_cav_tree_norm_walk {x y : FreeGroup (Fin 3)} (p : blockRed_treeGraph.Walk x y) :
    y.norm ≤ x.norm + p.length := by
  induction p with
  | nil => simp
  | @cons u v w h p ih =>
    rw [SimpleGraph.Walk.length_cons]
    have h1 := blockEq_cav_tree_norm_adj h
    omega

/-- The ball of word length `m` contains the graph ball of radius `m` around the root. -/
theorem blockEq_cav_tree_ball_sup (m : ℕ) (v : FreeGroup (Fin 3))
    (hr : blockRed_treeGraph.Reachable 1 v) (hd : blockRed_treeGraph.dist 1 v ≤ m) :
    v ∈ blockEq_cav_tree_ball m := by
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  have h1 := blockEq_cav_tree_norm_walk p
  rw [FreeGroup.norm_one] at h1
  rw [blockEq_cav_tree_mem_ball]
  change v.norm ≤ m
  omega

end

end Ising3D
