import Ising.Shared.Strips.LeadingCoefficients.Definitions

/-!
# Translations of hop histories

`hopLead_shiftSet t A` and `hopLead_shiftPath t ms` are the translates by `t : ℤ × ℤ` of a state
and of a move sequence. Translation maps hard-core paths to hard-core paths, commutes with the
final state and with the site set `hopLead_visited`, and leaves the direction word, the tree
amplitudes `hopLead_treePoly` and the path weight `hopLead_pathPoly` unchanged
(`hopLead_pathPoly_shift`). The trees of `A + t` are the translates of the trees of `A`
(`hopLead_sum_trees_shift`).
-/

open Finset

namespace Ising3D

/-- The translate `A + t` of a state. -/
def hopLead_shiftSet (t : ℤ × ℤ) (A : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  A.image (· + t)

/-- The translate of a state is its image under `p ↦ p + t` (true by definition; the form used
by the translation lemmas of the hop identity). -/
theorem hopLead_shiftSet_eq_image (t : ℤ × ℤ) (A : Finset (ℤ × ℤ)) :
    hopLead_shiftSet t A = A.image (· + t) :=
  rfl

/-- The translate of a move sequence: every move starts at the translated site. -/
def hopLead_shiftPath (t : ℤ × ℤ) (ms : List ((ℤ × ℤ) × HopDir)) : List ((ℤ × ℤ) × HopDir) :=
  ms.map fun m ↦ (m.1 + t, m.2)

/-- Membership in a translate. -/
theorem hopLead_add_mem_shiftSet {t p : ℤ × ℤ} {A : Finset (ℤ × ℤ)} :
    p + t ∈ hopLead_shiftSet t A ↔ p ∈ A := by
  rw [hopLead_shiftSet, Finset.mem_image]
  exact ⟨fun ⟨q, hq, h⟩ ↦ add_right_cancel h ▸ hq, fun h ↦ ⟨p, h, rfl⟩⟩

/-- Membership in a translate. -/
theorem hopLead_mem_shiftSet {t p : ℤ × ℤ} {A : Finset (ℤ × ℤ)} :
    p ∈ hopLead_shiftSet t A ↔ p - t ∈ A := by
  rw [hopLead_shiftSet, Finset.mem_image]
  exact ⟨fun ⟨q, hq, h⟩ ↦ by rw [← h, add_sub_cancel_right]; exact hq,
    fun h ↦ ⟨p - t, h, sub_add_cancel p t⟩⟩

/-- Translating by `0` does nothing. -/
theorem hopLead_shiftSet_zero (A : Finset (ℤ × ℤ)) : hopLead_shiftSet 0 A = A := by
  simp [hopLead_shiftSet]

/-- Translating twice is translating by the sum. -/
theorem hopLead_shiftSet_shiftSet (t t' : ℤ × ℤ) (A : Finset (ℤ × ℤ)) :
    hopLead_shiftSet t' (hopLead_shiftSet t A) = hopLead_shiftSet (t + t') A := by
  rw [hopLead_shiftSet, hopLead_shiftSet, hopLead_shiftSet, Finset.image_image]
  exact Finset.image_congr fun p _ ↦ add_assoc p t t'

/-- A translate has the same number of points. -/
theorem hopLead_card_shiftSet (t : ℤ × ℤ) (A : Finset (ℤ × ℤ)) :
    (hopLead_shiftSet t A).card = A.card :=
  Finset.card_image_of_injective _ (add_left_injective t)

/-- Translating a path by `0` does nothing. -/
theorem hopLead_shiftPath_zero (ms : List ((ℤ × ℤ) × HopDir)) : hopLead_shiftPath 0 ms = ms := by
  simp [hopLead_shiftPath]

/-- Translating a path twice is translating by the sum. -/
theorem hopLead_shiftPath_shiftPath (t t' : ℤ × ℤ) (ms : List ((ℤ × ℤ) × HopDir)) :
    hopLead_shiftPath t' (hopLead_shiftPath t ms) = hopLead_shiftPath (t + t') ms := by
  simp [hopLead_shiftPath, Function.comp_def, add_assoc]

/-- The translate of a path has the same length. -/
theorem hopLead_length_shiftPath (t : ℤ × ℤ) (ms : List ((ℤ × ℤ) × HopDir)) :
    (hopLead_shiftPath t ms).length = ms.length :=
  List.length_map _

/-- The translate of a path has the same direction word. -/
theorem hopLead_map_snd_shiftPath (t : ℤ × ℤ) (ms : List ((ℤ × ℤ) × HopDir)) :
    (hopLead_shiftPath t ms).map Prod.snd = ms.map Prod.snd := by
  simp [hopLead_shiftPath, Function.comp_def]

/-- One move commutes with translation. -/
theorem hopLead_step_shift (t : ℤ × ℤ) (A : Finset (ℤ × ℤ)) (m : (ℤ × ℤ) × HopDir) :
    hopHardStep (hopLead_shiftSet t A) (m.1 + t, m.2) =
      hopLead_shiftSet t (hopHardStep A m) := by
  simp only [hopHardStep, hopLead_shiftSet, Finset.image_insert,
    Finset.image_erase (add_left_injective t), add_right_comm]

/-- Translates of hard-core paths are hard-core paths. -/
theorem hopLead_ok_shift (t : ℤ × ℤ) {A : Finset (ℤ × ℤ)} {ms : List ((ℤ × ℤ) × HopDir)}
    (h : hopHardOK A ms) : hopHardOK (hopLead_shiftSet t A) (hopLead_shiftPath t ms) := by
  induction ms generalizing A with
  | nil => trivial
  | cons m ms ih =>
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨hopLead_add_mem_shiftSet.mpr h1, ?_, ?_⟩
    · show m.1 + t + hopDirVec m.2 ∉ hopLead_shiftSet t A
      rw [add_right_comm, hopLead_add_mem_shiftSet]
      exact h2
    · show hopHardOK (hopHardStep (hopLead_shiftSet t A) (m.1 + t, m.2)) (hopLead_shiftPath t ms)
      rw [hopLead_step_shift]
      exact ih h3

/-- Translates of the hard-core paths of length `n` from `A` are such paths from `A + t`. -/
theorem hopLead_mem_paths_shift (t : ℤ × ℤ) {n : ℕ} {A : Finset (ℤ × ℤ)}
    {ms : List ((ℤ × ℤ) × HopDir)} (h : ms ∈ hopHardPaths n A) :
    hopLead_shiftPath t ms ∈ hopHardPaths n (hopLead_shiftSet t A) := by
  rw [hopLead_mem_paths] at h ⊢
  exact ⟨(hopLead_length_shiftPath t ms).trans h.1, hopLead_ok_shift t h.2⟩

/-- The final state commutes with translation. -/
theorem hopLead_end_shift (t : ℤ × ℤ) (A : Finset (ℤ × ℤ)) (ms : List ((ℤ × ℤ) × HopDir)) :
    hopHardEnd (hopLead_shiftSet t A) (hopLead_shiftPath t ms) =
      hopLead_shiftSet t (hopHardEnd A ms) := by
  induction ms generalizing A with
  | nil => rfl
  | cons m ms ih =>
    show hopHardEnd (hopHardStep (hopLead_shiftSet t A) (m.1 + t, m.2)) (hopLead_shiftPath t ms) = _
    rw [hopLead_step_shift, ih, hopLead_end_cons]

/-- The site set of a history commutes with translation. -/
theorem hopLead_visited_shift (t : ℤ × ℤ) (A : Finset (ℤ × ℤ))
    (ms : List ((ℤ × ℤ) × HopDir)) :
    hopLead_visited (hopLead_shiftSet t A) (hopLead_shiftPath t ms) =
      hopLead_shiftSet t (hopLead_visited A ms) := by
  induction ms generalizing A with
  | nil => rfl
  | cons m ms ih =>
    show hopLead_shiftSet t A ∪ hopLead_visited
      (hopHardStep (hopLead_shiftSet t A) (m.1 + t, m.2)) (hopLead_shiftPath t ms) = _
    rw [hopLead_step_shift, ih]
    exact (Finset.image_union _ _).symm

/-! ### Trees -/

/-- The lift of a translate is the translate of the lift. -/
theorem hopLead_map_shiftSet (t : ℤ × ℤ) (A : Finset (ℤ × ℤ)) :
    (hopLead_shiftSet t A).map hopLead_lift = (A.map hopLead_lift).image (· + hopLead_lift t) := by
  rw [hopLead_shiftSet, Finset.map_eq_image, Finset.map_eq_image, Finset.image_image,
    Finset.image_image]
  exact Finset.image_congr fun p _ ↦ hopLead_lift_add p t

/-- Translates of the trees of `A` are trees of `A + t`. -/
theorem hopLead_shift_mem_trees (t : ℤ × ℤ) {A : Finset (ℤ × ℤ)} {J : Finset Bond}
    (hJ : J ∈ hopLead_trees A) :
    shift (hopLead_lift t) J ∈ hopLead_trees (hopLead_shiftSet t A) := by
  rw [hopLead_mem_trees] at hJ ⊢
  rw [hopLead_map_shiftSet]
  exact isOddSpanTree_shift _ hJ

/-- The lift of the opposite translation. -/
theorem hopLead_lift_neg (t : ℤ × ℤ) : hopLead_lift (-t) = -hopLead_lift t := by
  have h0 := hopLead_lift_add t (-t)
  rw [add_neg_cancel] at h0
  have hz : hopLead_lift 0 = 0 := by
    ext i
    fin_cases i <;> rfl
  rw [hz] at h0
  exact eq_neg_of_add_eq_zero_right h0.symm

/-- A sum over the trees of the translate `A + t` is a sum over the translates of the trees of
`A`. -/
theorem hopLead_sum_trees_shift {M : Type*} [AddCommMonoid M] (t : ℤ × ℤ)
    (A : Finset (ℤ × ℤ)) (f : Finset Bond → M) :
    ∑ J ∈ hopLead_trees (hopLead_shiftSet t A), f J =
      ∑ J ∈ hopLead_trees A, f (shift (hopLead_lift t) J) := by
  symm
  refine Finset.sum_nbij' (shift (hopLead_lift t)) (shift (-hopLead_lift t))
    (fun J hJ ↦ hopLead_shift_mem_trees t hJ) (fun J hJ ↦ ?_) (fun J _ ↦ ?_) (fun J _ ↦ ?_)
    (fun J _ ↦ rfl)
  · have h := hopLead_shift_mem_trees (-t) hJ
    rwa [hopLead_shiftSet_shiftSet, add_neg_cancel, hopLead_shiftSet_zero, hopLead_lift_neg]
      at h
  · rw [shift_shift, add_neg_cancel, shift_zero]
  · rw [shift_shift, neg_add_cancel, shift_zero]

/-- The graded tree amplitudes are translation invariant. -/
theorem hopLead_treePoly_shift (z : ℂ) (t : ℤ × ℤ) (A : Finset (ℤ × ℤ)) :
    hopLead_treePoly z (hopLead_shiftSet t A) = hopLead_treePoly z A := by
  rw [hopLead_treePoly, hopLead_treePoly, hopLead_sum_trees_shift]
  exact Finset.sum_congr rfl fun J _ ↦ by rw [bondAmp_shift, dirCount_shift]

/-- The path weight is translation invariant. -/
theorem hopLead_pathPoly_shift (z : ℂ) (t : ℤ × ℤ) (A : Finset (ℤ × ℤ))
    (ms : List ((ℤ × ℤ) × HopDir)) :
    hopLead_pathPoly z (hopLead_shiftSet t A) (hopLead_shiftPath t ms) =
      hopLead_pathPoly z A ms := by
  rw [hopLead_pathPoly, hopLead_pathPoly, hopLead_end_shift, hopLead_treePoly_shift,
    hopLead_treePoly_shift, hopLead_map_snd_shiftPath]

end Ising3D
