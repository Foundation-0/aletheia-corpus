import Ising.PaperII.Numerics.WalkRecursion.Series

/-!
# Stage SawT: the six lattice steps, the bonds at a site and the balls

Lattice facts used by the correctness proof of the self-avoiding-walk tree recursion
(`SawTDefs.lean`, `evidence/compnote_2026_12_03/ANCHOR.md`).

* `sawT_dirs_nodup`, `sawT_mem_dirs`, `sawT_dirs_count`: the six steps of `sawT_dirs` are
  pairwise distinct and are exactly the vectors `±e_i`; `v - x ∈ sawT_dirs` says that `v` is a
  lattice neighbour of `x` (`sawT_sub_mem_dirs`), i.e. `x + e_i = v` or `v + e_i = x`.
* `sawT_bonds_card`, `sawT_bonds_insert`: the number of bonds of a set as a double sum, and the
  counting fact behind the split at a site: for `x ∉ S`,
  `e(S ∪ {x}) = e(S) + #(neighbours of x in S)`.
* `sawT_ball_step`, `sawT_nbr_mem_ball`: `ball(u + δ, r) ⊆ ball(u, r + 1)` for a step `δ`.
-/

set_option autoImplicit false

open Polynomial
open scoped PowerSeries

namespace Ising3D

noncomputable section

/-! ### The six steps -/

/-- The six lattice steps are pairwise distinct. -/
theorem sawT_dirs_nodup : sawT_dirs.Nodup := by decide

/-- The lattice steps are the vectors `e_i` and `-e_i`. -/
theorem sawT_mem_dirs {w : Site} : w ∈ sawT_dirs ↔ ∃ i : Fin 3, w = unitVec i ∨ w = -unitVec i := by
  simp only [sawT_dirs, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (h | h | h | h | h | h)
    exacts [⟨0, Or.inl h⟩, ⟨0, Or.inr h⟩, ⟨1, Or.inl h⟩, ⟨1, Or.inr h⟩, ⟨2, Or.inl h⟩,
      ⟨2, Or.inr h⟩]
  · rintro ⟨i, h | h⟩ <;> fin_cases i <;> simp [h]

/-- The opposite of a lattice step is a lattice step. -/
theorem sawT_neg_mem_dirs {w : Site} (hw : w ∈ sawT_dirs) : -w ∈ sawT_dirs := by
  obtain ⟨i, rfl | rfl⟩ := sawT_mem_dirs.1 hw
  · exact sawT_mem_dirs.2 ⟨i, Or.inr rfl⟩
  · exact sawT_mem_dirs.2 ⟨i, Or.inl (neg_neg _)⟩

/-- The zero vector is not a lattice step. -/
theorem sawT_zero_not_mem_dirs : (0 : Site) ∉ sawT_dirs := by decide

/-- A lattice step moves every site. -/
theorem sawT_add_dir_ne (u : Site) {δ : Site} (hδ : δ ∈ sawT_dirs) : u + δ ≠ u := by
  intro h
  have h0 : δ = 0 := by simpa using h
  exact sawT_zero_not_mem_dirs (h0 ▸ hδ)

/-- The number of occurrences of a vector in the list of lattice steps, as a sum over the three
axes. -/
theorem sawT_dirs_count (w : Site) : sawT_dirs.count w =
    ∑ i : Fin 3, ((if w = unitVec i then 1 else 0) + (if w = -unitVec i then 1 else 0)) := by
  simp only [sawT_dirs, List.count_cons, List.count_nil, beq_iff_eq, Fin.sum_univ_three,
    eq_comm (a := w)]
  ring

/-- A vector occurs once in the list of lattice steps if it is one, and not at all otherwise. -/
theorem sawT_dirs_count_eq (w : Site) : sawT_dirs.count w = if w ∈ sawT_dirs then 1 else 0 := by
  by_cases h : w ∈ sawT_dirs
  · simp only [h, ↓reduceIte]
    exact List.count_eq_one_of_mem sawT_dirs_nodup h
  · simp only [h, ↓reduceIte]
    exact List.count_eq_zero_of_not_mem h

/-- `v - x` is a lattice step exactly when `v` and `x` are the two ends of a bond:
`x + e_i = v` or `v + e_i = x` for some axis `i`. -/
theorem sawT_sub_mem_dirs {x v : Site} :
    v - x ∈ sawT_dirs ↔ ∃ i : Fin 3, x + unitVec i = v ∨ v + unitVec i = x := by
  rw [sawT_mem_dirs]
  refine exists_congr fun i ↦ or_congr ?_ ?_
  · rw [sub_eq_iff_eq_add', eq_comm]
  · rw [sub_eq_iff_eq_add', ← sub_eq_add_neg, eq_sub_iff_add_eq, eq_comm]

/-! ### Bonds -/

/-- The number of bonds of `S` as a double sum over the sites of `S` and the three axes. -/
theorem sawT_bonds_card (S : Finset Site) :
    (bonds S).card = ∑ a ∈ S, ∑ i : Fin 3, if a + unitVec i ∈ S then 1 else 0 := by
  rw [bonds, Finset.card_filter, Finset.sum_product]

/-- **Bonds at a new site.** For `x ∉ S` the set `S ∪ {x}` has the bonds of `S` and one bond
for every lattice neighbour of `x` in `S`:
`e(S ∪ {x}) = e(S) + Σ_{v ∈ S} #{δ ∈ sawT_dirs : v - x = δ}`. -/
theorem sawT_bonds_insert (S : Finset Site) (x : Site) (hx : x ∉ S) :
    (bonds (insert x S)).card = (bonds S).card + ∑ v ∈ S, sawT_dirs.count (v - x) := by
  have hunit : ∀ i : Fin 3, x + unitVec i ≠ x := by
    intro i h
    have h0 : unitVec i = 0 := by simpa using h
    have h1 := congrFun h0 i
    simp [unitVec] at h1
  have hA : ∀ i : Fin 3, (if x + unitVec i ∈ insert x S then 1 else 0) =
      ∑ v ∈ S, if v = x + unitVec i then 1 else 0 := by
    intro i
    rw [Finset.sum_ite_eq' S (x + unitVec i) fun _ ↦ 1]
    simp only [Finset.mem_insert, hunit i, false_or]
  have hB : ∀ a ∈ S, ∀ i : Fin 3, (if a + unitVec i ∈ insert x S then 1 else 0) =
      (if a + unitVec i ∈ S then 1 else 0) + if a + unitVec i = x then 1 else 0 := by
    intro a _ i
    by_cases h1 : a + unitVec i = x
    · have h2 : a + unitVec i ∉ S := h1 ▸ hx
      simp [h1, hx]
    · simp [h1]
  have hC : ∀ v : Site, sawT_dirs.count (v - x) =
      ∑ i : Fin 3, ((if v = x + unitVec i then 1 else 0) + if v + unitVec i = x then 1 else 0) := by
    intro v
    rw [sawT_dirs_count]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have e1 : v - x = unitVec i ↔ v = x + unitVec i := sub_eq_iff_eq_add'
    have e2 : v - x = -unitVec i ↔ v + unitVec i = x := by
      rw [sub_eq_iff_eq_add', ← sub_eq_add_neg, eq_sub_iff_add_eq]
    simp only [e1, e2]
  rw [sawT_bonds_card, sawT_bonds_card, Finset.sum_insert hx,
    Finset.sum_congr rfl fun i _ ↦ hA i,
    Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun i _ ↦ hB a ha i,
    Finset.sum_congr rfl fun v _ ↦ hC v]
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := S)]
  ring

/-! ### Balls -/

/-- A ball of radius `r` about a neighbour `u + δ` of `u` lies in the ball of radius `r + 1`
about `u`. -/
theorem sawT_ball_step (u : Site) {δ : Site} (hδ : δ ∈ sawT_dirs) (r : ℕ) :
    exAH_ball (u + δ) r ⊆ exAH_ball u (r + 1) := by
  intro x hx
  rw [exAH_mem_ball] at hx ⊢
  obtain ⟨i, hi⟩ := sawT_mem_dirs.1 hδ
  obtain ⟨ε, hε, hδε⟩ : ∃ ε : ℤ, |ε| ≤ 1 ∧ δ = ε • unitVec i := by
    rcases hi with h | h
    · exact ⟨1, by simp, by rw [h, one_smul]⟩
    · exact ⟨-1, by simp, by rw [h, neg_smul, one_smul]⟩
  have h1 := exAH_dist_step u (x - δ) i ε hε
  have h2 : x - δ + ε • unitVec i = x := by rw [← hδε, sub_add_cancel]
  have h3 : ∀ j : Fin 3, (x - δ) j - u j = x j - (u + δ) j := by
    intro j
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  rw [h2] at h1
  simp only [h3] at h1
  push_cast
  linarith

/-- A neighbour `u + δ` of `u` lies in every ball of positive radius about `u`. -/
theorem sawT_nbr_mem_ball (u : Site) {δ : Site} (hδ : δ ∈ sawT_dirs) (r : ℕ) :
    u + δ ∈ exAH_ball u (r + 1) :=
  sawT_ball_step u hδ r (exAH_self_mem_ball (u + δ) r)

end

end Ising3D
