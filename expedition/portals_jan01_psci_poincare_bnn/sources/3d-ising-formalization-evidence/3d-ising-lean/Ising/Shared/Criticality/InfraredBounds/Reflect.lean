import Ising.Shared.Criticality.InfraredBounds.Torus

/-!
# Infrared bound, stage IR-C: the torus `(ℤ/2m)³` is a mirror graph

For every direction `i`, the torus `(ℤ/2m)³` with the reflection `θ = infraRefl (2m) i`
(`x_i ↦ -1 - x_i`) is a mirror graph in the sense of `ReflectionGraph.lean`: the half
`infraHalf m i = {0 ≤ x_i < m}`, its mirror image `{m ≤ x_i < 2m}`, the bonds
`infraHalfEdges m i` inside the half, their mirror images, and the crossing bonds `s(x, θ x)`
for `x ∈ infraCross m i` (the sites of the half with `x_i ∈ {0, m - 1}`).

* `infraRefl_involutive`, `infraRefl_mem_infraHalf_iff` (`θ` swaps the halves),
  `infraHalf_union_image`.
* `infraEdges_mirror`: the bonds of the torus are the bonds inside the half, their mirror
  images and the crossing bonds.
* `infraRefl_of_val_eq`: `θ x = x + e_i` on the crossing plane `x_i = m - 1`.
-/

namespace Ising3D

noncomputable section

variable (m : ℕ) [NeZero m]

/-- The reflection of the torus is an involution. -/
theorem infraRefl_involutive (L : ℕ) (i : Fin 3) : Function.Involutive (infraRefl L i) := by
  intro x
  funext j
  by_cases hj : j = i
  · subst hj
    simp [infraRefl]
  · simp [infraRefl, hj]

/-- In `ZMod (2m)`, `(-1 - t).val = 2m - 1 - t.val`. -/
theorem infra_val_neg_one_sub (t : ZMod (2 * m)) : (-1 - t).val = 2 * m - 1 - t.val := by
  have hm := NeZero.ne m
  have ht := ZMod.val_lt t
  have : (-1 - t : ZMod (2 * m)) = ((2 * m - 1 - t.val : ℕ) : ZMod (2 * m)) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, ZMod.natCast_val, ZMod.cast_id', id]
    have h0 : ((2 * m : ℕ) : ZMod (2 * m)) = 0 := ZMod.natCast_self _
    push_cast at h0
    linear_combination -h0
  rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

/-- In `ZMod (2m)`, `(t + 1).val` is `t.val + 1`, or `0` if `t.val = 2m - 1`. -/
theorem infra_val_add_one (t : ZMod (2 * m)) :
    (t + 1).val = if t.val + 1 < 2 * m then t.val + 1 else 0 := by
  have hm := NeZero.ne m
  have ht := ZMod.val_lt t
  have h1 : (1 : ZMod (2 * m)).val = 1 := by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
  rw [ZMod.val_add, h1]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have : t.val + 1 = 2 * m := by omega
    rw [this, Nat.mod_self]

/-- Membership in the half `0 ≤ x_i < m`. -/
theorem infraHalf_mem_iff {i : Fin 3} {x : InfraSite (2 * m)} :
    x ∈ infraHalf m i ↔ (x i).val < m := by
  simp [infraHalf]

/-- Membership in the set of sites of the half on the crossing planes. -/
theorem infraCross_mem_iff {i : Fin 3} {x : InfraSite (2 * m)} :
    x ∈ infraCross m i ↔ (x i).val = 0 ∨ (x i).val = m - 1 := by
  have hm := NeZero.ne m
  rw [infraCross, Finset.mem_filter, infraHalf_mem_iff]
  constructor
  · exact fun h ↦ h.2
  · intro h
    exact ⟨by omega, h⟩

/-- The sites on the crossing planes belong to the half. -/
theorem infraCross_subset (i : Fin 3) : infraCross m i ⊆ infraHalf m i :=
  Finset.filter_subset _ _

/-- The bonds inside the half have both ends in the half. -/
theorem infraHalfEdges_mem (i : Fin 3) :
    ∀ e ∈ infraHalfEdges m i, ∀ v ∈ e, v ∈ infraHalf m i :=
  fun _ he ↦ (Finset.mem_filter.1 he).2

omit [NeZero m] in
/-- A reflection reverses the unit steps in its own direction. -/
theorem infraRefl_add_infraUnit_self (i : Fin 3) (x : InfraSite (2 * m)) :
    infraRefl (2 * m) i (x + infraUnit (2 * m) i) =
      infraRefl (2 * m) i x - infraUnit (2 * m) i := by
  funext k
  by_cases hk : k = i
  · subst hk
    simp [infraRefl, infraUnit]
    ring
  · simp [infraRefl, infraUnit, hk]

omit [NeZero m] in
/-- A reflection commutes with the unit steps in the other directions. -/
theorem infraRefl_add_infraUnit_ne {i j : Fin 3} (hj : j ≠ i) (x : InfraSite (2 * m)) :
    infraRefl (2 * m) i (x + infraUnit (2 * m) j) =
      infraRefl (2 * m) i x + infraUnit (2 * m) j := by
  funext k
  by_cases hk : k = i
  · subst hk
    simp [infraRefl, infraUnit, Ne.symm hj]
  · simp [infraRefl, infraUnit, hk]

/-- The reflection maps bonds of the torus to bonds of the torus. -/
theorem infraRefl_map_mem (i : Fin 3) {e : Sym2 (InfraSite (2 * m))}
    (he : e ∈ infraEdges (2 * m)) : Sym2.map (infraRefl (2 * m) i) e ∈ infraEdges (2 * m) := by
  obtain ⟨⟨x, j⟩, -, rfl⟩ := Finset.mem_image.1 he
  rw [Sym2.map_mk]
  by_cases hj : j = i
  · subst hj
    rw [infraRefl_add_infraUnit_self, Sym2.eq_swap]
    have h := infraEdges_mk_add_mem (2 * m) (infraRefl (2 * m) j x - infraUnit (2 * m) j) j
    rwa [sub_add_cancel] at h
  · rw [infraRefl_add_infraUnit_ne m hj]
    exact infraEdges_mk_add_mem (2 * m) _ _

/-- The reflection swaps the two halves. -/
theorem infraRefl_mem_infraHalf_iff (i : Fin 3) (x : InfraSite (2 * m)) :
    infraRefl (2 * m) i x ∈ infraHalf m i ↔ x ∉ infraHalf m i := by
  have ht := ZMod.val_lt (x i)
  simp only [infraHalf, Finset.mem_filter, Finset.mem_univ, true_and, infraRefl,
    Function.update_self, infra_val_neg_one_sub]
  omega

/-- The mirror image of a site of the half is not in the half. -/
theorem infraRefl_notMem_infraHalf (i : Fin 3) :
    ∀ x ∈ infraHalf m i, infraRefl (2 * m) i x ∉ infraHalf m i :=
  fun x hx h ↦ (infraRefl_mem_infraHalf_iff m i x).1 h hx

/-- The torus is the union of the half and its mirror image. -/
theorem infraHalf_union_image (i : Fin 3) :
    infraHalf m i ∪ (infraHalf m i).image (infraRefl (2 * m) i) = Finset.univ := by
  ext x
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, iff_true]
  by_cases hx : x ∈ infraHalf m i
  · exact Or.inl hx
  · exact Or.inr ⟨infraRefl (2 * m) i x, (infraRefl_mem_infraHalf_iff m i x).2 hx,
      infraRefl_involutive (2 * m) i x⟩

/-- On the crossing plane `x_i = m - 1` the reflection is the unit step in direction `i`. -/
theorem infraRefl_of_val_eq (i : Fin 3) {x : InfraSite (2 * m)} (hx : (x i).val = m - 1) :
    infraRefl (2 * m) i x = x + infraUnit (2 * m) i := by
  have hm := NeZero.ne m
  funext k
  by_cases hk : k = i
  · subst hk
    simp only [Pi.add_apply, infraUnit_apply_self, infraRefl, Function.update_self]
    have h0 : ((2 * m : ℕ) : ZMod (2 * m)) = 0 := ZMod.natCast_self _
    have hx' : (x k) = ((m - 1 : ℕ) : ZMod (2 * m)) := by
      rw [← hx, ZMod.natCast_val, ZMod.cast_id', id]
    rw [hx', Nat.cast_sub (by omega)]
    push_cast at h0 ⊢
    linear_combination -h0
  · simp [infraRefl, infraUnit, hk]

/-- On the crossing plane `x_i = 2m - 1` the reflection is the unit step in direction `i`
(across the seam). -/
theorem infraRefl_of_val_eq_pred (i : Fin 3) {x : InfraSite (2 * m)}
    (hx : (x i).val = 2 * m - 1) : infraRefl (2 * m) i x = x + infraUnit (2 * m) i := by
  have hm := NeZero.ne m
  funext k
  by_cases hk : k = i
  · subst hk
    simp only [Pi.add_apply, infraUnit_apply_self, infraRefl, Function.update_self]
    have h0 : ((2 * m : ℕ) : ZMod (2 * m)) = 0 := ZMod.natCast_self _
    have hx' : (x k) = ((2 * m - 1 : ℕ) : ZMod (2 * m)) := by
      rw [← hx, ZMod.natCast_val, ZMod.cast_id', id]
    rw [hx', Nat.cast_sub (by omega)]
    push_cast at h0 ⊢
    linear_combination -2 * h0
  · simp [infraRefl, infraUnit, hk]

/-- A bond with exactly one end in the half is a crossing bond `s(y, θ y)` with `y` on a
crossing plane of the half. -/
theorem infra_crossing_of_mem (i : Fin 3) (x : InfraSite (2 * m)) (j : Fin 3)
    (hx : x ∈ infraHalf m i ↔ x + infraUnit (2 * m) j ∉ infraHalf m i) :
    (x ∈ infraCross m i ∧ x + infraUnit (2 * m) j = infraRefl (2 * m) i x) ∨
      (x + infraUnit (2 * m) j ∈ infraCross m i ∧
        infraRefl (2 * m) i (x + infraUnit (2 * m) j) = x) := by
  have hm := NeZero.ne m
  by_cases hj : j = i
  · subst hj
    have ht := ZMod.val_lt (x j)
    have hv := infra_val_add_one m (x j)
    simp only [infraHalf_mem_iff, Pi.add_apply, infraUnit_apply_self] at hx
    rw [hv] at hx
    by_cases hc : (x j).val + 1 < 2 * m
    · simp only [hc, ↓reduceIte] at hx
      have hval : (x j).val = m - 1 := by omega
      exact Or.inl ⟨(infraCross_mem_iff m).2 (Or.inr hval), (infraRefl_of_val_eq m j hval).symm⟩
    · simp only [hc, ↓reduceIte] at hx
      have hval : (x j).val = 2 * m - 1 := by omega
      right
      have h0 : ((x + infraUnit (2 * m) j) j).val = 0 := by
        rw [Pi.add_apply, infraUnit_apply_self, hv]
        simp only [hc, ↓reduceIte]
      refine ⟨(infraCross_mem_iff m).2 (Or.inl h0), ?_⟩
      rw [← infraRefl_of_val_eq_pred m j hval, infraRefl_involutive]
  · exfalso
    have : (x + infraUnit (2 * m) j) i = x i := by
      simp [infraUnit, Ne.symm hj]
    simp only [infraHalf_mem_iff, this] at hx
    tauto

/-- **The torus `(ℤ/2m)³` is a mirror graph** (IR-C): its bonds are the bonds inside the half
`0 ≤ x_i < m`, their mirror images under `θ = infraRefl (2m) i`, and the crossing bonds
`s(x, θ x)` for `x` in the half with `x_i ∈ {0, m - 1}`. -/
theorem infraEdges_mirror (i : Fin 3) :
    infraEdges (2 * m) = infraHalfEdges m i ∪
      (infraHalfEdges m i).image (Sym2.map (infraRefl (2 * m) i)) ∪
      (infraCross m i).image fun x ↦ s(x, infraRefl (2 * m) i x) := by
  have hm := NeZero.ne m
  ext e
  simp only [Finset.mem_union, Finset.mem_image]
  constructor
  · intro he
    obtain ⟨⟨x, j⟩, -, rfl⟩ := Finset.mem_image.1 he
    simp only
    by_cases h1 : x ∈ infraHalf m i <;> by_cases h2 : x + infraUnit (2 * m) j ∈ infraHalf m i
    · -- both ends in the half
      refine Or.inl (Or.inl (Finset.mem_filter.2 ⟨he, fun v hv ↦ ?_⟩))
      rcases Sym2.mem_iff.1 hv with rfl | rfl
      · exact h1
      · exact h2
    · -- crossing
      rcases infra_crossing_of_mem m i x j (by tauto) with ⟨hc, hθ⟩ | ⟨hc, hθ⟩
      · exact Or.inr ⟨x, hc, by rw [hθ]⟩
      · exact Or.inr ⟨x + infraUnit (2 * m) j, hc, by rw [hθ, Sym2.eq_swap]⟩
    · -- crossing
      rcases infra_crossing_of_mem m i x j (by tauto) with ⟨hc, hθ⟩ | ⟨hc, hθ⟩
      · exact Or.inr ⟨x, hc, by rw [hθ]⟩
      · exact Or.inr ⟨x + infraUnit (2 * m) j, hc, by rw [hθ, Sym2.eq_swap]⟩
    · -- both ends in the mirror image of the half
      refine Or.inl (Or.inr ⟨Sym2.map (infraRefl (2 * m) i) s(x, x + infraUnit (2 * m) j),
        Finset.mem_filter.2 ⟨infraRefl_map_mem m i he, fun v hv ↦ ?_⟩, ?_⟩)
      · rw [Sym2.map_mk] at hv
        rcases Sym2.mem_iff.1 hv with rfl | rfl
        · exact (infraRefl_mem_infraHalf_iff m i x).2 h1
        · exact (infraRefl_mem_infraHalf_iff m i _).2 h2
      · rw [Sym2.map_map, (infraRefl_involutive (2 * m) i).comp_self, Sym2.map_id, id]
  · rintro ((he | ⟨e', he', rfl⟩) | ⟨x, hx, rfl⟩)
    · exact (Finset.mem_filter.1 he).1
    · exact infraRefl_map_mem m i (Finset.mem_filter.1 he').1
    · rcases (infraCross_mem_iff m).1 hx with h0 | h1
      · -- `x_i = 0`: `θ x = x - e_i`
        have hθ : (infraRefl (2 * m) i x) + infraUnit (2 * m) i = x := by
          have hv : ((infraRefl (2 * m) i x) i).val = 2 * m - 1 := by
            simp only [infraRefl, Function.update_self, infra_val_neg_one_sub, h0]
            omega
          rw [← infraRefl_of_val_eq_pred m i hv, infraRefl_involutive]
        rw [Sym2.eq_swap]
        have h := infraEdges_mk_add_mem (2 * m) (infraRefl (2 * m) i x) i
        rwa [hθ] at h
      · rw [infraRefl_of_val_eq m i h1]
        exact infraEdges_mk_add_mem (2 * m) x i

end

end Ising3D
