import Ising.Shared.Lattice.Series.TorusHtCount

/-!
# Boxes inside the periodic box `(ℤ/n₀) × (ℤ/n₁) × (ℤ/n₂)`

The periodic box with sides `n : Fin 3 → ℕ` has the sites `combR_gtor_Site n` and the bonds
`s(x, x + e_i)` (`combR_gtor_bond`). A box `box m` of `ℤ³` with sides `m d ≤ n d` embeds in it by
reduction modulo the sides followed by a translation by `a` (`combR_gtor_boxMap`); the image of
its lattice graph is `combR_gtor_boxEdges n a m`.

* `combR_gtor_bond_injective`: for sides `n i ≥ 3` an oriented bond is determined by its ends;
* `combR_gtor_boxMap_injOn`: the embedding is injective on the box;
* `combR_gtor_graphLog_boxEdges`: the embedded box has the even-subgraph series of the box;
* `combR_gtor_boxEdges_subset`: its edges are bonds of the periodic box;
* `combR_gtor_bond_mem_boxEdges`: the bond `{x, x + e_i}` lies in the box embedded at `a` iff
  `(x_d - a_d) mod n_d + [i = d] < m d` in every direction `d`.
-/

namespace Ising3D

/-- The sites of the periodic box `(ℤ/n₀) × (ℤ/n₁) × (ℤ/n₂)`. -/
abbrev combR_gtor_Site (n : Fin 3 → ℕ) : Type := (i : Fin 3) → ZMod (n i)

/-- The bond `{x, x + e_i}` of the periodic box with base point `x` and direction `i`. -/
def combR_gtor_bond (n : Fin 3 → ℕ) (p : combR_gtor_Site n × Fin 3) :
    Sym2 (combR_gtor_Site n) :=
  s(p.1, p.1 + Pi.single p.2 1)

/-- Reduction modulo the sides followed by the translation by `a`. -/
def combR_gtor_boxMap (n : Fin 3 → ℕ) (a : combR_gtor_Site n) (x : Site) :
    combR_gtor_Site n :=
  (fun i ↦ ((x i : ℤ) : ZMod (n i))) + a

/-- The lattice graph of the box `box m`, embedded in the periodic box by
`combR_gtor_boxMap n a`. -/
def combR_gtor_boxEdges (n : Fin 3 → ℕ) (a : combR_gtor_Site n) (m : Fin 3 → ℕ) :
    Finset (Sym2 (combR_gtor_Site n)) :=
  (latticeEdges (box m)).image (Sym2.map (combR_gtor_boxMap n a))

/-- The `d`-th coordinate of `x + e_i` is `x_d + [i = d]`. -/
theorem combR_gtor_add_single_apply (n : Fin 3 → ℕ) (x : combR_gtor_Site n) (i d : Fin 3) :
    (x + (Pi.single i 1 : combR_gtor_Site n)) d = x d + if i = d then 1 else 0 := by
  by_cases h : i = d
  · subst h
    simp
  · simp [h]

/-- For sides `n i ≥ 3` an oriented bond of the periodic box is determined by its unordered pair
of ends. -/
theorem combR_gtor_bond_injective (n : Fin 3 → ℕ) (hn : ∀ i, 3 ≤ n i) :
    Function.Injective (combR_gtor_bond n) := by
  rintro ⟨x, i⟩ ⟨y, j⟩ h
  rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only at h1 h2
    subst h1
    have hu : (Pi.single i 1 : combR_gtor_Site n) = Pi.single j 1 := add_left_cancel h2
    have hij : i = j := by
      by_contra hne
      have h3 := congrFun hu i
      rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at h3
      exact infra_one_ne_zero (by have := hn i; omega) h3
    rw [hij]
  · exfalso
    simp only at h1 h2
    have h3 : (Pi.single i 1 : combR_gtor_Site n) + Pi.single j 1 = 0 := by
      have : y + ((Pi.single i 1 : combR_gtor_Site n) + Pi.single j 1) = y := by
        rw [add_comm (Pi.single i 1), ← add_assoc, ← h1, h2]
      exact add_eq_left.mp this
    have h4 := congrFun h3 i
    rw [Pi.add_apply, Pi.single_eq_same, Pi.zero_apply] at h4
    by_cases hij : i = j
    · subst hij
      rw [Pi.single_eq_same] at h4
      exact infra_two_ne_zero (hn i) h4
    · rw [Pi.single_eq_of_ne hij, add_zero] at h4
      exact infra_one_ne_zero (by have := hn i; omega) h4

/-- The embedding of a box with sides `m d ≤ n d` in the periodic box is injective. -/
theorem combR_gtor_boxMap_injOn {n : Fin 3 → ℕ} (a : combR_gtor_Site n) {m : Fin 3 → ℕ}
    (hm : ∀ d, m d ≤ n d) : Set.InjOn (combR_gtor_boxMap n a) (box m : Set Site) := by
  intro x hx y hy h
  rw [Finset.mem_coe, mem_box] at hx hy
  have h' := add_right_cancel h
  funext i
  have h1 : ((x i : ℤ) : ZMod (n i)) = ((y i : ℤ) : ZMod (n i)) := congrFun h' i
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h1
  have hxi := hx i
  have hyi := hy i
  have hni := hm i
  have h2 : |y i - x i| < (n i : ℤ) := by
    rw [abs_lt]
    constructor <;> omega
  have h3 := Int.eq_zero_of_abs_lt_dvd h1 h2
  omega

/-- The embedded box has the same logarithmic even-subgraph series as the box. -/
theorem combR_gtor_graphLog_boxEdges {n : Fin 3 → ℕ} (a : combR_gtor_Site n) {m : Fin 3 → ℕ}
    (hm : ∀ d, m d ≤ n d) :
    torusHtGraphLog (combR_gtor_boxEdges n a m) = torusHtGraphLog (latticeEdges (box m)) :=
  torusHtGraphLog_image _ _ fun e he e' he' u hu v hv h ↦
    combR_gtor_boxMap_injOn a hm ((latticeEdges_valid _ e he).2 u hu)
      ((latticeEdges_valid _ e' he').2 v hv) h

/-- The embedding maps the lattice bond `{y, y + e_i}` to the bond of the periodic box based at
the image of `y`. -/
theorem combR_gtor_map_bond (n : Fin 3 → ℕ) (a : combR_gtor_Site n) (y : Site) (i : Fin 3) :
    Sym2.map (combR_gtor_boxMap n a) s(y, y + unitVec i) =
      combR_gtor_bond n (combR_gtor_boxMap n a y, i) := by
  have h : combR_gtor_boxMap n a (y + unitVec i) = combR_gtor_boxMap n a y + Pi.single i 1 := by
    funext d
    have hu : unitVec i d = if i = d then 1 else 0 := by
      simp [unitVec, Pi.single_apply, eq_comm]
    rw [combR_gtor_add_single_apply]
    simp only [combR_gtor_boxMap, Pi.add_apply, hu]
    split_ifs <;> push_cast <;> ring
  simp only [Sym2.map_mk, combR_gtor_bond, h]

/-- The edges of an embedded box are bonds of the periodic box. -/
theorem combR_gtor_boxEdges_subset (n : Fin 3 → ℕ) [∀ i, NeZero (n i)] (a : combR_gtor_Site n)
    (m : Fin 3 → ℕ) :
    combR_gtor_boxEdges n a m ⊆ Finset.univ.image (combR_gtor_bond n) := by
  intro e he
  obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 he
  obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 he'
  rw [combR_gtor_map_bond]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

/-- **Bonds of an embedded box.** For sides `n d ≥ 3` and `m d ≤ n d`, the bond `{x, x + e_i}`
of the periodic box lies in the box embedded at `a` iff `(x_d - a_d) mod n_d + [i = d] < m d`
for every direction `d`. -/
theorem combR_gtor_bond_mem_boxEdges {n : Fin 3 → ℕ} [∀ i, NeZero (n i)] (hn : ∀ i, 3 ≤ n i)
    (a : combR_gtor_Site n) {m : Fin 3 → ℕ} (hm : ∀ d, m d ≤ n d)
    (p : combR_gtor_Site n × Fin 3) :
    combR_gtor_bond n p ∈ combR_gtor_boxEdges n a m ↔
      ∀ d, (p.1 d - a d).val + (if p.2 = d then 1 else 0) < m d := by
  constructor
  · intro h
    obtain ⟨e, he, hep⟩ := Finset.mem_image.1 h
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 he
    rw [mem_bonds_iff] at hb
    rw [combR_gtor_map_bond] at hep
    have hp : (combR_gtor_boxMap n a b.1, b.2) = p := combR_gtor_bond_injective n hn hep
    subst hp
    intro d
    have h1 := mem_box.1 hb.1 d
    have h2 := mem_box.1 hb.2 d
    rw [add_unitVec_apply] at h2
    have hni := hm d
    have hval : ((combR_gtor_boxMap n a b.1 d - a d).val : ℤ) = b.1 d := by
      have h3 : combR_gtor_boxMap n a b.1 d - a d = ((b.1 d : ℤ) : ZMod (n d)) := by
        simp [combR_gtor_boxMap]
      rw [h3, ZMod.val_intCast, Int.emod_eq_of_lt h1.1 (by omega)]
    dsimp only
    by_cases hd : b.2 = d
    · simp only [hd, ↓reduceIte] at h2 ⊢
      omega
    · simp only [hd, ↓reduceIte] at h2 ⊢
      omega
  · intro h
    let y : Site := fun d ↦ ((p.1 d - a d).val : ℤ)
    have hy : combR_gtor_boxMap n a y = p.1 := by
      funext d
      simp [combR_gtor_boxMap, y]
    have hmem : (y, p.2) ∈ bonds (box m) := by
      rw [mem_bonds_iff]
      refine ⟨mem_box.2 fun d ↦ ?_, mem_box.2 fun d ↦ ?_⟩
      · have h1 := h d
        dsimp only [y]
        split_ifs at h1 <;> omega
      · have h1 := h d
        rw [add_unitVec_apply]
        dsimp only [y]
        split_ifs at h1 ⊢ <;> omega
    refine Finset.mem_image.2 ⟨s(y, y + unitVec p.2),
      Finset.mem_image.2 ⟨(y, p.2), hmem, rfl⟩, ?_⟩
    rw [combR_gtor_map_bond, hy]

end Ising3D
