import Continuum.ShiftClosed

namespace CanonicalContinuum.Flat.Shift
noncomputable section
open UniversalDet UniversalDet.Iteration UniversalDet.Iteration.Frame ZFSet Order
local notation "Ord" => UniversalDet.Ord

variable {i j k : Ord}

theorem next_block (i : Ord) : 3 * (i + 1) = 3 * i + 1 + 1 + 1 := by
  rw [← succ_eq_add_one, Ordinal.mul_succ, add_assoc, add_assoc]
  congr 1
  rw [← add_assoc]
  exact (Nat.cast_succ (R := Ord) 2).trans
    (congrArg (fun x : Ord => x + 1) (by simpa only [Nat.cast_one] using (Nat.cast_succ (R := Ord) 1)))

theorem zero_boundary : Boundary 0 := ⟨0, (mul_zero _).symm⟩

theorem Boundary.next (h : Boundary i) : Boundary (i + 1 + 1 + 1) := by
  obtain ⟨j,rfl⟩ := h
  exact ⟨j+1,(next_block j).symm⟩

theorem boundary_le (p : Boundary i) (q : Boundary j) (lt : i < j) :
    i+1+1+1 ≤ j := by
  obtain ⟨x,rfl⟩ := p
  obtain ⟨y,rfl⟩ := q
  rw [← next_block]
  apply mul_le_mul_right
  apply succ_le_iff.mpr
  by_contra! h
  exact lt.not_ge (mul_le_mul_right h _)

theorem splits (i : Ord) :
    ∃ j, Boundary j ∧ (i = j ∨ i = j + 1 ∨ i = j + 1 + 1) := by
  let j : Ord := 3 * (i / 3)
  have h : i < j + 1 + 1 + 1 := by
    rw [show j = 3 * (i / 3) from rfl, ← next_block]
    exact Ordinal.lt_mul_succ_div i (NeZero.ne 3)
  refine ⟨j, ⟨_, rfl⟩, ?_⟩
  rcases (Ordinal.mul_div_le i 3).eq_or_lt with e|l
  · exact .inl e.symm
  rcases (show j + 1 ≤ i from succ_le_iff.mpr l).eq_or_lt with e|l
  · exact .inr (.inl e.symm)
  exact .inr (.inr (le_antisymm (lt_succ_iff.mp h) (succ_le_iff.mpr l)))

theorem limit_boundary (h : IsSuccLimit i) : Boundary i := by
  obtain ⟨j,b,rfl|rfl|rfl⟩ := splits i
  · exact b
  · exact (lt_irrefl _ (h.succ_lt (lt_succ j))).elim
  · exact (lt_irrefl _ (h.succ_lt (lt_succ (j+1)))).elim

theorem later (h : IsSuccLimit i) (l : j < i) :
    ∃ b < i, Boundary b ∧ j ≤ b := by
  obtain ⟨k,b,rfl|rfl|rfl⟩ := splits j
  · exact ⟨_,l,b,le_rfl⟩
  · exact ⟨_,h.succ_lt (h.succ_lt l),b.next,(lt_succ _).le.trans (lt_succ _).le⟩
  · exact ⟨_,h.succ_lt l,b.next,(lt_succ _).le⟩

end
end CanonicalContinuum.Flat.Shift
