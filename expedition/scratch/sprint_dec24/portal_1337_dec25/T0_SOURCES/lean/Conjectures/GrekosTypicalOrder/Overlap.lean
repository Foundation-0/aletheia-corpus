import Conjectures.GrekosTypicalOrder.Modular

/-!
# The overlap table of `pairs.md` ("Overlap of the two infinite sets")

`P` is the finite part, `W` the retained part of the old tail (class `d` modulo `m`,
avoiding the classes `x` and `2c - x` modulo `p`) and `T` the new tail (class `c` modulo `p`,
avoiding the classes `x` and `2d - x` modulo `m`).  The theorem `uniqueAt_union` shows that
uniqueness at the mark `x` survives in `P ∪ W ∪ T`, provided it already holds in `P ∪ W`,
`T` lies above `2 max P`, and no two elements of `W ∪ T` with at least one in `T` differ by
a nonzero difference `x - e`, `e ∈ P` (these are the "edges" that the thinning removes).
-/

namespace GrekosTypicalOrder

private lemma modeq_of_eq {n x a u v ra ru rv : ℕ} (heq : x + a = u + v)
    (ha : a ≡ ra [MOD n]) (hu : u ≡ ru [MOD n]) (hv : v ≡ rv [MOD n]) :
    x + ra ≡ ru + rv [MOD n] := by
  have h : x + a ≡ u + v [MOD n] := by unfold Nat.ModEq; rw [heq]
  exact (Nat.ModEq.add_left x ha).symm.trans (h.trans (hu.add hv))

private lemma c1 {n x t r : ℕ} (h : x + r ≡ r + t [MOD n]) : x ≡ t [MOD n] := by
  rw [add_comm r t] at h; exact Nat.ModEq.add_right_cancel' r h

private lemma c2 {n x t r : ℕ} (h : x + r ≡ t + r [MOD n]) : x ≡ t [MOD n] :=
  Nat.ModEq.add_right_cancel' r h

private lemma c3 {n x r s : ℕ} (h : x + r ≡ s + s [MOD n]) (hr : r ≡ s [MOD n]) :
    x ≡ s [MOD n] := by
  have : x + r ≡ x + s [MOD n] := Nat.ModEq.add_left x hr
  exact Nat.ModEq.add_right_cancel' s (this.symm.trans h)

/-- The eight pure residue cases of the overlap table: no equality `x + a = u + v` with all
three terms in `W ∪ T`. -/
theorem overlap_residues {W T : Set ℕ} {x p m c d : ℕ}
    (hx1 : ¬ x ≡ d [MOD m]) (hx2 : ¬ x ≡ c [MOD p])
    (hW1 : ∀ w ∈ W, w ≡ d [MOD m]) (hW2 : ∀ w ∈ W, ¬ w ≡ x [MOD p])
    (hW3 : ∀ w ∈ W, ¬ w + x ≡ 2 * c [MOD p])
    (hT1 : ∀ t ∈ T, t ≡ c [MOD p]) (hT2 : ∀ t ∈ T, ¬ t ≡ x [MOD m])
    (hT3 : ∀ t ∈ T, ¬ t + x ≡ 2 * d [MOD m])
    {a u v : ℕ} (ha : a ∈ W ∪ T) (hu : u ∈ W ∪ T) (hv : v ∈ W ∪ T) :
    x + a ≠ u + v := by
  intro heq
  rcases ha with ha | ha <;> rcases hu with hu | hu <;> rcases hv with hv | hv
  · -- W W W : x + d ≡ d + d
    have e := modeq_of_eq heq (hW1 a ha) (hW1 u hu) (hW1 v hv)
    exact hx1 (c3 (by simpa [two_mul] using e) (Nat.ModEq.refl d))
  · -- W W T : x + d ≡ d + t
    have e := modeq_of_eq heq (hW1 a ha) (hW1 u hu) (Nat.ModEq.refl v)
    exact hT2 v hv (c1 e).symm
  · -- W T W : x + d ≡ t + d
    have e := modeq_of_eq heq (hW1 a ha) (Nat.ModEq.refl u) (hW1 v hv)
    exact hT2 u hu (c2 e).symm
  · -- W T T : x + w ≡ c + c
    have e := modeq_of_eq heq (Nat.ModEq.refl a) (hT1 u hu) (hT1 v hv)
    exact hW3 a ha (by rw [add_comm]; simpa [two_mul] using e)
  · -- T W W : x + t ≡ d + d
    have e := modeq_of_eq heq (Nat.ModEq.refl a) (hW1 u hu) (hW1 v hv)
    exact hT3 a ha (by rw [add_comm]; simpa [two_mul] using e)
  · -- T W T : x + c ≡ w + c
    have e := modeq_of_eq heq (hT1 a ha) (Nat.ModEq.refl u) (hT1 v hv)
    exact hW2 u hu (c2 e).symm
  · -- T T W : x + c ≡ c + w
    have e := modeq_of_eq heq (hT1 a ha) (hT1 u hu) (Nat.ModEq.refl v)
    exact hW2 v hv (c1 e).symm
  · -- T T T : x + c ≡ c + c
    have e := modeq_of_eq heq (hT1 a ha) (hT1 u hu) (hT1 v hv)
    exact hx2 (c3 (by simpa [two_mul] using e) (Nat.ModEq.refl c))

/-- **Overlap table.**  Uniqueness at the mark `x ∈ P` passes from `P ∪ W` to `P ∪ W ∪ T`.

* `hPb`: `P` is bounded by `Mx` (and `x ∈ P`), `hTb`: `T` lies above `2 * Mx`;
* `hEW`, `hET`: for `e ∈ P`, either `e = x` or no element of `T` differs from an element of
  `W` (respectively `T`) by `x - e` (the edges removed by the thinning). -/
theorem uniqueAt_union {P W T : Set ℕ} {x p m c d Mx : ℕ}
    (hUP : UniqueAt (P ∪ W) x) (hxP : x ∈ P)
    (hx1 : ¬ x ≡ d [MOD m]) (hx2 : ¬ x ≡ c [MOD p])
    (hW1 : ∀ w ∈ W, w ≡ d [MOD m]) (hW2 : ∀ w ∈ W, ¬ w ≡ x [MOD p])
    (hW3 : ∀ w ∈ W, ¬ w + x ≡ 2 * c [MOD p])
    (hT1 : ∀ t ∈ T, t ≡ c [MOD p]) (hT2 : ∀ t ∈ T, ¬ t ≡ x [MOD m])
    (hT3 : ∀ t ∈ T, ¬ t + x ≡ 2 * d [MOD m])
    (hPb : ∀ e ∈ P, e ≤ Mx) (hTb : ∀ t ∈ T, 2 * Mx < t)
    (hEW : ∀ t ∈ T, ∀ w ∈ W, ∀ e ∈ P,
      e = x ∨ ((t : ℤ) - w ≠ (x : ℤ) - e ∧ (w : ℤ) - t ≠ (x : ℤ) - e))
    (hET : ∀ t ∈ T, ∀ t' ∈ T, ∀ e ∈ P,
      e = x ∨ ((t' : ℤ) - t ≠ (x : ℤ) - e)) :
    UniqueAt (P ∪ W ∪ T) x := by
  intro a ha u hu v hv heq
  have hxb := hPb x hxP
  have ha' := ha; have hu' := hu; have hv' := hv
  rcases ha with (ha | ha) | ha <;> rcases hu with (hu | hu) | hu <;>
    rcases hv with (hv | hv) | hv
  all_goals first
    | exact hUP a (Or.inl ha) u (Or.inl hu) v (Or.inl hv) heq
    | exact hUP a (Or.inl ha) u (Or.inl hu) v (Or.inr hv) heq
    | exact hUP a (Or.inl ha) u (Or.inr hu) v (Or.inl hv) heq
    | exact hUP a (Or.inl ha) u (Or.inr hu) v (Or.inr hv) heq
    | exact hUP a (Or.inr ha) u (Or.inl hu) v (Or.inl hv) heq
    | exact hUP a (Or.inr ha) u (Or.inl hu) v (Or.inr hv) heq
    | exact hUP a (Or.inr ha) u (Or.inr hu) v (Or.inl hv) heq
    | exact hUP a (Or.inr ha) u (Or.inr hu) v (Or.inr hv) heq
    | exact (overlap_residues hx1 hx2 hW1 hW2 hW3 hT1 hT2 hT3
        (by first | exact Or.inl ha | exact Or.inr ha)
        (by first | exact Or.inl hu | exact Or.inr hu)
        (by first | exact Or.inl hv | exact Or.inr hv) heq).elim
    | (try have := hPb _ ha
       try have := hPb _ hu
       try have := hPb _ hv
       try have := hTb _ ha
       try have := hTb _ hu
       try have := hTb _ hv
       try have := hEW _ ha _ hu _ hv
       try have := hEW _ ha _ hv _ hu
       try have := hEW _ hu _ ha _ hv
       try have := hEW _ hu _ hv _ ha
       try have := hEW _ hv _ ha _ hu
       try have := hEW _ hv _ hu _ ha
       try have := hET _ ha _ hu _ hv
       try have := hET _ ha _ hv _ hu
       try have := hET _ hu _ ha _ hv
       try have := hET _ hu _ hv _ ha
       try have := hET _ hv _ ha _ hu
       try have := hET _ hv _ hu _ ha
       omega)

end GrekosTypicalOrder
