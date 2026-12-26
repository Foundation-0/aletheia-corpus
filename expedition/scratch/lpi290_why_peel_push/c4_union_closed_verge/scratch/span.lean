/-- Every listed set is a union of generators: L' lies in the span of L. -/
def spanned (L L' : List Nat) : Bool :=
  L'.all fun m => L.any fun l => L.any fun l' => L.any fun l'' => m == l ||| l' ||| l''
theorem span_family {L L' : List Nat} {N : Nat} {F : Nat → Nat → Bool} (h : Family L N F)
    (hs : spanned L L' = true) : Family L' N F := by
  refine ⟨h.supp, h.uc, fun m hm => ?_⟩
  have := List.all_eq_true.mp hs m hm
  simp only [List.any_eq_true, beq_iff_eq] at this
  obtain ⟨l, hl, l', hl', l'', hl'', rfl⟩ := this
  have := h.uc 0 0 _ _ (h.uc 0 0 _ _ (h.mem l hl) (h.mem l' hl')) (h.mem l'' hl'')
  simpa using this

