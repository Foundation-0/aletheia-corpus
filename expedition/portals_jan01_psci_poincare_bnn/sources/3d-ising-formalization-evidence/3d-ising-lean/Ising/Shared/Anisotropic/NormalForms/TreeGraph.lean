import Ising.Shared.Strips.Bonds.BondTrees
import Ising.Shared.Lattice.Currents.SourceRecursion
import Ising.Shared.Lattice.Series.LowOrder

/-!
# Cherries of all-odd trees

Graph-theoretic input of the tree-amplitude product formula (Lemma `aniso:tree-amplitude`).
Let `J` be an all-odd spanning tree of a set `S` of sites all of whose degrees are at most `3`
(so every site is a leaf or trivalent).

* `combA_branch J v b`: for a site `v` and a bond `b` at `v`, the sites of the component of
  `J ∖ {v}` (the bonds of `J` not meeting `v`) that contains the far end of `b`;
* `combA_exists_cherry`: if `|S| ≥ 4` there is a cherry: a trivalent site `v` with two leaf
  neighbours `ℓ₁, ℓ₂` (bonds `e₁, e₂`) and third bond `e₃` (`combA_IsCherry`). The proof counts:
  `#leaves = #trivalent + 2`, and every leaf hangs at a trivalent site;
* for a cherry, the tree `J' = J ∖ {e₁, e₂}` is an all-odd spanning tree of
  `S' = S ∖ {ℓ₁, ℓ₂}` in which `v` is a leaf (`combA_cherry_isOddSpanTree`), and the branches of
  `J` are those of `J'`, enlarged by `ℓ₁, ℓ₂` when they contain `v`
  (`combA_branch_cherry_transfer`); the branches at `v` are `{ℓ₁}`, `{ℓ₂}` and
  `S ∖ {v, ℓ₁, ℓ₂}` (`combA_branch_cherry_self`).

The basic tool is `combA_reach_pendant`: removing a pendant bond does not change reachability
between the other sites.
-/

open Finset

namespace Ising3D

/-! ### Far ends, incident bonds, branches -/

/-- The far end of the bond `b` seen from the site `v`. -/
def combA_far (v : Site) (b : Bond) : Site := if b.1 = v then b.1 + unitVec b.2 else b.1

/-- The bonds of `J` at the site `v`. -/
def combA_incident (J : Finset Bond) (v : Site) : Finset Bond :=
  J.filter fun b ↦ b.1 = v ∨ b.1 + unitVec b.2 = v

/-- The bonds of `J` that do not meet the site `v` (the forest `J ∖ {v}`). -/
def combA_del (J : Finset Bond) (v : Site) : Finset Bond :=
  J.filter fun b ↦ ¬ (b.1 = v ∨ b.1 + unitVec b.2 = v)

open Classical in
/-- The branch of `J` at `v` through the bond `b`: the sites of `J` joined to the far end of `b`
by bonds of `J` not meeting `v` (the component of `J ∖ {v}` containing that end). -/
noncomputable def combA_branch (J : Finset Bond) (v : Site) (b : Bond) : Finset Site :=
  (sitesOf J).filter fun x ↦ (bondGraph (combA_del J v)).Reachable (combA_far v b) x

/-- The degree is the number of incident bonds. -/
theorem combA_card_incident (J : Finset Bond) (v : Site) :
    (combA_incident J v).card = bondDegree J v := rfl

/-- Membership in the incident bonds. -/
theorem combA_mem_incident {J : Finset Bond} {v : Site} {b : Bond} :
    b ∈ combA_incident J v ↔ b ∈ J ∧ (b.1 = v ∨ b.1 + unitVec b.2 = v) :=
  Finset.mem_filter

/-- The two ends of a bond meeting `v` are `v` and the far end. -/
theorem combA_ends_of_meets {v : Site} {b : Bond} (h : b.1 = v ∨ b.1 + unitVec b.2 = v) :
    ∀ z, (b.1 = z ∨ b.1 + unitVec b.2 = z) ↔ (z = v ∨ z = combA_far v b) := by
  intro z
  have hne := bond_fst_ne_snd b
  unfold combA_far
  rcases h with h | h
  · simp only [h, ↓reduceIte]
    subst h
    constructor
    · rintro (rfl | rfl) <;> simp
    · rintro (rfl | rfl) <;> simp
  · have h1 : b.1 ≠ v := fun h1 ↦ hne (h1.trans h.symm)
    simp only [h1, ↓reduceIte]
    constructor
    · rintro (rfl | h2)
      · exact Or.inr rfl
      · exact Or.inl (h2.symm.trans h)
    · rintro (rfl | rfl)
      · exact Or.inr h
      · exact Or.inl rfl

/-- The far end of a bond meeting `v` is an end of the bond. -/
theorem combA_far_meets {v : Site} {b : Bond} (h : b.1 = v ∨ b.1 + unitVec b.2 = v) :
    b.1 = combA_far v b ∨ b.1 + unitVec b.2 = combA_far v b :=
  (combA_ends_of_meets h _).2 (Or.inr rfl)

/-- The far end differs from `v`. -/
theorem combA_far_ne {v : Site} {b : Bond} (h : b.1 = v ∨ b.1 + unitVec b.2 = v) :
    combA_far v b ≠ v := by
  have hne := bond_fst_ne_snd b
  unfold combA_far
  rcases h with h | h
  · simp only [h, ↓reduceIte]
    intro h2
    rw [h] at hne
    exact hne h2.symm
  · have h1 : b.1 ≠ v := fun h1 ↦ hne (h1.trans h.symm)
    simp only [h1, ↓reduceIte]
    exact h1

/-- Seen from the far end, the far end is `v` again. -/
theorem combA_far_far {v : Site} {b : Bond} (h : b.1 = v ∨ b.1 + unitVec b.2 = v) :
    combA_far (combA_far v b) b = v := by
  have hm := combA_far_meets h
  have hne := combA_far_ne h
  have := (combA_ends_of_meets hm v).1 h
  rcases this with h1 | h1
  · exact absurd h1.symm hne
  · exact h1.symm

/-- The ends of a bond as a finite set, in terms of one end and the far end. -/
theorem combA_ends_eq {v : Site} {b : Bond} (h : b.1 = v ∨ b.1 + unitVec b.2 = v) :
    ({b.1, b.1 + unitVec b.2} : Finset Site) = {v, combA_far v b} := by
  ext z
  simp only [Finset.mem_insert, Finset.mem_singleton]
  have := combA_ends_of_meets h z
  constructor
  · rintro (h1 | h1)
    · exact this.1 (Or.inl h1.symm)
    · exact this.1 (Or.inr h1.symm)
  · intro h1
    rcases this.2 h1 with h2 | h2
    · exact Or.inl h2.symm
    · exact Or.inr h2.symm

/-! ### Removing a pendant bond -/

/-- A site met by no bond of `G` is joined by `G` only to itself. -/
theorem combA_reach_isolated {G : Finset Bond} {ℓ x : Site}
    (hiso : ∀ b ∈ G, ¬ (b.1 = ℓ ∨ b.1 + unitVec b.2 = ℓ))
    (h : (bondGraph G).Reachable x ℓ) : x = ℓ := by
  rcases reachable_eq_or_mem_sitesOf h with h1 | h1
  · exact h1.symm
  · obtain ⟨b, hb, hbℓ⟩ := (mem_sitesOf_iff G ℓ).1 h1
    exact absurd hbℓ (hiso b hb)

/-- **Removing a pendant bond.** Let `e ∈ G` meet `ℓ`, and let `e` be the only bond of `G` at `ℓ`.
For `x ≠ ℓ`, reachability from `x` to sites `y ≠ ℓ` is the same in `G` and in `G ∖ {e}`, and
`ℓ` is reachable from `x` in `G` iff the other end of `e` is reachable in `G ∖ {e}`. -/
theorem combA_reach_pendant {G : Finset Bond} {e : Bond} {ℓ : Site} (he : e ∈ G)
    (hℓ : e.1 = ℓ ∨ e.1 + unitVec e.2 = ℓ)
    (honly : ∀ b ∈ G, (b.1 = ℓ ∨ b.1 + unitVec b.2 = ℓ) → b = e) {x : Site} (hx : x ≠ ℓ) :
    (∀ y, y ≠ ℓ → ((bondGraph G).Reachable x y ↔ (bondGraph (G.erase e)).Reachable x y)) ∧
      ((bondGraph G).Reachable x ℓ ↔
        (bondGraph (G.erase e)).Reachable x (combA_far ℓ e)) := by
  set p := combA_far ℓ e
  have hiso : ∀ b ∈ G.erase e, ¬ (b.1 = ℓ ∨ b.1 + unitVec b.2 = ℓ) := fun b hb hbℓ ↦
    (Finset.mem_erase.mp hb).1 (honly b (Finset.mem_erase.mp hb).2 hbℓ)
  have hpℓ : p ≠ ℓ := combA_far_ne hℓ
  have hadj : (bondGraph G).Adj p ℓ := by
    rw [bondGraph_adj_iff]
    refine ⟨e, he, ?_⟩
    have h1 := (combA_ends_of_meets hℓ ℓ).2 (Or.inl rfl)
    have h2 := combA_far_meets hℓ
    rcases hℓ with h3 | h3
    · rcases h2 with h4 | h4
      · exact absurd (h4.symm.trans h3) hpℓ
      · exact Or.inr ⟨h3, h4⟩
    · rcases h2 with h4 | h4
      · exact Or.inl ⟨h4, h3⟩
      · exact absurd (h4.symm.trans h3) hpℓ
  -- the closure argument
  set T : Set Site := {z | (bondGraph (G.erase e)).Reachable x z ∨
    (z = ℓ ∧ (bondGraph (G.erase e)).Reachable x p)}
  have hT : ∀ u w, u ∈ T → (bondGraph G).Adj u w → w ∈ T := by
    intro u w hu huw
    obtain ⟨b, hb, hbuw⟩ := (bondGraph_adj_iff G u w).1 huw
    by_cases hbe : b = e
    · subst hbe
      have hu' : u = ℓ ∨ u = p :=
        (combA_ends_of_meets hℓ u).1 (by rcases hbuw with ⟨h1, _⟩ | ⟨_, h2⟩ <;> tauto)
      have hw' : w = ℓ ∨ w = p :=
        (combA_ends_of_meets hℓ w).1 (by rcases hbuw with ⟨_, h2⟩ | ⟨h1, _⟩ <;> tauto)
      have huw' : u ≠ w := (bondGraph G).ne_of_adj huw
      rcases hu' with rfl | rfl
      · rcases hw' with rfl | rfl
        · exact absurd rfl huw'
        · rcases hu with h1 | ⟨-, h1⟩
          · exact absurd (combA_reach_isolated hiso h1) hx
          · exact Or.inl h1
      · rcases hw' with rfl | rfl
        · rcases hu with h1 | ⟨h1, -⟩
          · exact Or.inr ⟨rfl, h1⟩
          · exact absurd h1 hpℓ
        · exact absurd rfl huw'
    · have hb' : b ∈ G.erase e := Finset.mem_erase.mpr ⟨hbe, hb⟩
      have hbℓ := hiso b hb'
      have huℓ : u ≠ ℓ := by rintro rfl; rcases hbuw with ⟨h1, _⟩ | ⟨_, h2⟩ <;> tauto
      have hu1 : (bondGraph (G.erase e)).Reachable x u := by
        rcases hu with h1 | ⟨h1, -⟩
        · exact h1
        · exact absurd h1 huℓ
      exact Or.inl (hu1.trans ((bondGraph_adj_iff _ u w).2 ⟨b, hb', hbuw⟩).reachable)
  have hxT : x ∈ T := Or.inl (SimpleGraph.Reachable.refl x)
  refine ⟨fun y hy ↦ ⟨fun h ↦ ?_, fun h ↦ h.mono (bondGraph_mono (Finset.erase_subset e G))⟩,
    ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · rcases mem_of_reachable_of_adj_closed h hxT hT with h1 | ⟨h1, -⟩
    · exact h1
    · exact absurd h1 hy
  · rcases mem_of_reachable_of_adj_closed h hxT hT with h1 | ⟨-, h1⟩
    · exact absurd (combA_reach_isolated hiso h1) hx
    · exact h1
  · exact (h.mono (bondGraph_mono (Finset.erase_subset e G))).trans hadj.reachable

/-! ### Degrees in an all-odd tree -/

/-- The handshake identity: the degrees of the sites of `S` add up to `2 |J|` when every bond
of `J` has both ends in `S`. -/
theorem combA_sum_bondDegree {J : Finset Bond} {S : Finset Site} (hJS : sitesOf J ⊆ S) :
    ∑ x ∈ S, bondDegree J x = 2 * J.card := by
  simp only [bondDegree_eq_sum]
  rw [Finset.sum_comm, Finset.card_eq_sum_ones, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have h1 : b.1 ∈ S := hJS ((mem_sitesOf_iff J _).2 ⟨b, hb, Or.inl rfl⟩)
  have h2 : b.1 + unitVec b.2 ∈ S := hJS ((mem_sitesOf_iff J _).2 ⟨b, hb, Or.inr rfl⟩)
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
  simp [h1, h2]

/-- In an all-odd spanning tree with degrees at most `3`, every site is a leaf or trivalent. -/
theorem combA_deg_one_or_three {J : Finset Bond} {S : Finset Site} (hJ : IsOddSpanTree J S)
    (hdeg : ∀ v ∈ S, bondDegree J v ≤ 3) {v : Site} (hv : v ∈ S) :
    bondDegree J v = 1 ∨ bondDegree J v = 3 := by
  have hodd : Odd (bondDegree J v) := (mem_oddSites J v).1 (hJ.2.2 ▸ hv)
  have h3 := hdeg v hv
  obtain ⟨k, hk⟩ := hodd
  omega

/-- In an all-odd spanning tree with degrees at most `3`, there are two more leaves than
trivalent sites. -/
theorem combA_card_leaves {J : Finset Bond} {S : Finset Site} (hJ : IsOddSpanTree J S)
    (hdeg : ∀ v ∈ S, bondDegree J v ≤ 3) :
    (S.filter fun v ↦ bondDegree J v = 1).card =
      (S.filter fun v ↦ bondDegree J v = 3).card + 2 := by
  have hsum := combA_sum_bondDegree (sitesOf_eq_of_isOddSpanTree hJ).le
  have hsplit : ∑ x ∈ S, bondDegree J x =
      ∑ x ∈ S.filter (fun v ↦ bondDegree J v = 1), bondDegree J x +
        ∑ x ∈ S.filter (fun v ↦ ¬ bondDegree J v = 1), bondDegree J x :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have h1 : ∑ x ∈ S.filter (fun v ↦ bondDegree J v = 1), bondDegree J x =
      (S.filter fun v ↦ bondDegree J v = 1).card := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_congr rfl fun x hx ↦ (Finset.mem_filter.mp hx).2
  have hfeq : S.filter (fun v ↦ ¬ bondDegree J v = 1) = S.filter (fun v ↦ bondDegree J v = 3) := by
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hx, h⟩
      exact ⟨hx, (combA_deg_one_or_three hJ hdeg hx).resolve_left h⟩
    · rintro ⟨hx, h⟩
      exact ⟨hx, by omega⟩
  have h3 : ∑ x ∈ S.filter (fun v ↦ ¬ bondDegree J v = 1), bondDegree J x =
      3 * (S.filter fun v ↦ bondDegree J v = 3).card := by
    rw [hfeq, Finset.card_eq_sum_ones, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]; ring
  have hcard : (S.filter fun v ↦ bondDegree J v = 1).card +
      (S.filter fun v ↦ ¬ bondDegree J v = 1).card = S.card :=
    Finset.card_filter_add_card_filter_not _
  rw [hfeq] at hcard
  have hJc := hJ.2.1
  omega

/-! ### Cherries -/

/-- A cherry of the all-odd tree `J` on `S`: a trivalent site `v ∈ S` whose bonds are `e₁, e₂,
e₃`, where `e₁, e₂` join `v` to the leaves `ℓ₁ ≠ ℓ₂` (the only bonds of `J` at `ℓ₁`, `ℓ₂`). -/
structure combA_IsCherry (J : Finset Bond) (S : Finset Site) (v ℓ₁ ℓ₂ : Site)
    (e₁ e₂ e₃ : Bond) : Prop where
  /-- The cherry vertex is a site of the tree. -/
  mem_v : v ∈ S
  /-- The first leaf is a site of the tree. -/
  mem_ℓ₁ : ℓ₁ ∈ S
  /-- The second leaf is a site of the tree. -/
  mem_ℓ₂ : ℓ₂ ∈ S
  /-- The first leaf is not the cherry vertex. -/
  v_ne_ℓ₁ : v ≠ ℓ₁
  /-- The second leaf is not the cherry vertex. -/
  v_ne_ℓ₂ : v ≠ ℓ₂
  /-- The two leaves are distinct. -/
  ℓ₁_ne_ℓ₂ : ℓ₁ ≠ ℓ₂
  /-- The two leaf bonds are distinct. -/
  e₁_ne_e₂ : e₁ ≠ e₂
  /-- The first leaf bond is not the third bond. -/
  e₁_ne_e₃ : e₁ ≠ e₃
  /-- The second leaf bond is not the third bond. -/
  e₂_ne_e₃ : e₂ ≠ e₃
  /-- The bonds at the cherry vertex. -/
  incident_v : combA_incident J v = {e₁, e₂, e₃}
  /-- The first leaf bond joins `v` to `ℓ₁`. -/
  far₁ : combA_far v e₁ = ℓ₁
  /-- The second leaf bond joins `v` to `ℓ₂`. -/
  far₂ : combA_far v e₂ = ℓ₂
  /-- `e₁` is the only bond at `ℓ₁`. -/
  leaf₁ : ∀ b ∈ J, (b.1 = ℓ₁ ∨ b.1 + unitVec b.2 = ℓ₁) → b = e₁
  /-- `e₂` is the only bond at `ℓ₂`. -/
  leaf₂ : ∀ b ∈ J, (b.1 = ℓ₂ ∨ b.1 + unitVec b.2 = ℓ₂) → b = e₂

section CherryFacts

variable {J : Finset Bond} {S : Finset Site} {v ℓ₁ ℓ₂ : Site} {e₁ e₂ e₃ : Bond}

/-- The three bonds of a cherry belong to the tree and meet the cherry vertex. -/
theorem combA_cherry_mem_meets (hc : combA_IsCherry J S v ℓ₁ ℓ₂ e₁ e₂ e₃) :
    (e₁ ∈ J ∧ (e₁.1 = v ∨ e₁.1 + unitVec e₁.2 = v)) ∧
      (e₂ ∈ J ∧ (e₂.1 = v ∨ e₂.1 + unitVec e₂.2 = v)) ∧
      (e₃ ∈ J ∧ (e₃.1 = v ∨ e₃.1 + unitVec e₃.2 = v)) := by
  have h1 : e₁ ∈ combA_incident J v := by rw [hc.incident_v]; simp
  have h2 : e₂ ∈ combA_incident J v := by rw [hc.incident_v]; simp
  have h3 : e₃ ∈ combA_incident J v := by rw [hc.incident_v]; simp
  exact ⟨combA_mem_incident.1 h1, combA_mem_incident.1 h2, combA_mem_incident.1 h3⟩

/-- The bonds of a cherry tree meeting the cherry vertex are `e₁, e₂, e₃`. -/
theorem combA_cherry_eq_of_meets (hc : combA_IsCherry J S v ℓ₁ ℓ₂ e₁ e₂ e₃) {b : Bond}
    (hb : b ∈ J) (hbv : b.1 = v ∨ b.1 + unitVec b.2 = v) : b = e₁ ∨ b = e₂ ∨ b = e₃ := by
  have h : b ∈ combA_incident J v := combA_mem_incident.2 ⟨hb, hbv⟩
  rw [hc.incident_v] at h
  simpa using h

/-- The leaf bond `e_i` meets the leaf `ℓ_i`. -/
theorem combA_cherry_meets_leaf (hc : combA_IsCherry J S v ℓ₁ ℓ₂ e₁ e₂ e₃) :
    (e₁.1 = ℓ₁ ∨ e₁.1 + unitVec e₁.2 = ℓ₁) ∧ (e₂.1 = ℓ₂ ∨ e₂.1 + unitVec e₂.2 = ℓ₂) := by
  obtain ⟨⟨-, h1⟩, ⟨-, h2⟩, -⟩ := (combA_cherry_mem_meets hc)
  exact ⟨hc.far₁ ▸ combA_far_meets h1, hc.far₂ ▸ combA_far_meets h2⟩

/-- The sites met by the leaf bond `e_i` are `v` and `ℓ_i`. -/
theorem combA_cherry_ends (hc : combA_IsCherry J S v ℓ₁ ℓ₂ e₁ e₂ e₃) (z : Site) :
    ((e₁.1 = z ∨ e₁.1 + unitVec e₁.2 = z) ↔ (z = v ∨ z = ℓ₁)) ∧
      ((e₂.1 = z ∨ e₂.1 + unitVec e₂.2 = z) ↔ (z = v ∨ z = ℓ₂)) := by
  obtain ⟨⟨-, h1⟩, ⟨-, h2⟩, -⟩ := (combA_cherry_mem_meets hc)
  have k1 := combA_ends_of_meets h1 z
  have k2 := combA_ends_of_meets h2 z
  rw [hc.far₁] at k1
  rw [hc.far₂] at k2
  exact ⟨k1, k2⟩

/-- The degree of the cherry vertex is `3`. -/
theorem combA_cherry_bondDegree_v (hc : combA_IsCherry J S v ℓ₁ ℓ₂ e₁ e₂ e₃) :
    bondDegree J v = 3 := by
  rw [← combA_card_incident, hc.incident_v]
  rw [Finset.card_insert_of_notMem (by simp [hc.e₁_ne_e₂, hc.e₁_ne_e₃]),
    Finset.card_pair hc.e₂_ne_e₃]

end CherryFacts

/-- **Existence of a cherry.** An all-odd spanning tree of `S` with all degrees at most `3` and
`|S| ≥ 4` has a cherry. -/
theorem combA_exists_cherry {J : Finset Bond} {S : Finset Site} (hJ : IsOddSpanTree J S)
    (hdeg : ∀ v ∈ S, bondDegree J v ≤ 3) (hS : 4 ≤ S.card) :
    ∃ (v ℓ₁ ℓ₂ : Site) (e₁ e₂ e₃ : Bond), combA_IsCherry J S v ℓ₁ ℓ₂ e₁ e₂ e₃ := by
  classical
  have hsites := sitesOf_eq_of_isOddSpanTree hJ
  set L := S.filter fun v ↦ bondDegree J v = 1
  set I := S.filter fun v ↦ bondDegree J v = 3
  have hLI : L.card = I.card + 2 := combA_card_leaves hJ hdeg
  -- the bond at a leaf
  let lb : Site → Bond := fun ℓ ↦
    if h : (combA_incident J ℓ).Nonempty then h.choose else (0, 0)
  have hlb : ∀ ℓ ∈ L, lb ℓ ∈ combA_incident J ℓ ∧ ∀ b ∈ combA_incident J ℓ, b = lb ℓ := by
    intro ℓ hℓ
    have h1 : (combA_incident J ℓ).card = 1 := (Finset.mem_filter.mp hℓ).2
    have hne : (combA_incident J ℓ).Nonempty := Finset.card_pos.mp (by omega)
    have hm : lb ℓ ∈ combA_incident J ℓ := by
      simp only [lb, hne, ↓reduceDIte]
      exact hne.choose_spec
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
    refine ⟨hm, fun b hb ↦ ?_⟩
    rw [ha, Finset.mem_singleton] at hb hm
    rw [hb, hm]
  have hlbJ : ∀ ℓ ∈ L, lb ℓ ∈ J ∧ (( lb ℓ).1 = ℓ ∨ (lb ℓ).1 + unitVec (lb ℓ).2 = ℓ) :=
    fun ℓ hℓ ↦ combA_mem_incident.1 (hlb ℓ hℓ).1
  -- the neighbour of a leaf
  let n : Site → Site := fun ℓ ↦ combA_far ℓ (lb ℓ)
  have hnS : ∀ ℓ ∈ L, n ℓ ∈ S := by
    intro ℓ hℓ
    obtain ⟨hJm, hm⟩ := hlbJ ℓ hℓ
    rw [← hsites]
    exact (mem_sitesOf_iff J _).2 ⟨lb ℓ, hJm, combA_far_meets hm⟩
  have hnI : Set.MapsTo n L I := by
    intro ℓ hℓ
    have hℓS : ℓ ∈ S := (Finset.mem_filter.mp hℓ).1
    obtain ⟨hJm, hm⟩ := hlbJ ℓ hℓ
    refine Finset.mem_filter.mpr ⟨hnS ℓ hℓ, ?_⟩
    rcases combA_deg_one_or_three hJ hdeg (hnS ℓ hℓ) with h1 | h3
    · exfalso
      -- `{ℓ, n ℓ}` is closed under the bonds of `J`
      have hnL : n ℓ ∈ L := Finset.mem_filter.mpr ⟨hnS ℓ hℓ, h1⟩
      have hmn : (lb ℓ).1 = n ℓ ∨ (lb ℓ).1 + unitVec (lb ℓ).2 = n ℓ := combA_far_meets hm
      have honly : ∀ b ∈ J, (b.1 = n ℓ ∨ b.1 + unitVec b.2 = n ℓ) → b = lb ℓ := by
        intro b hb hbn
        have h2 := (hlb (n ℓ) hnL).2 b (combA_mem_incident.2 ⟨hb, hbn⟩)
        have h3 := (hlb (n ℓ) hnL).2 (lb ℓ) (combA_mem_incident.2 ⟨hJm, hmn⟩)
        rw [h2, ← h3]
      set T : Set Site := {z | z = ℓ ∨ z = n ℓ}
      have hT : ∀ u w, u ∈ T → (bondGraph J).Adj u w → w ∈ T := by
        intro u w hu huw
        obtain ⟨b, hb, hbuw⟩ := (bondGraph_adj_iff J u w).1 huw
        have hbu : b.1 = u ∨ b.1 + unitVec b.2 = u := by
          rcases hbuw with ⟨h4, _⟩ | ⟨_, h5⟩ <;> tauto
        have hbw : b.1 = w ∨ b.1 + unitVec b.2 = w := by
          rcases hbuw with ⟨_, h5⟩ | ⟨h4, _⟩ <;> tauto
        have hbe : b = lb ℓ := by
          rcases hu with rfl | rfl
          · exact (hlb u hℓ).2 b (combA_mem_incident.2 ⟨hb, hbu⟩)
          · exact honly b hb hbu
        subst hbe
        exact (combA_ends_of_meets hm w).1 hbw
      have hsub : S ⊆ {ℓ, n ℓ} := by
        intro z hz
        have := mem_of_reachable_of_adj_closed (hJ.1 ℓ hℓS z hz) (Or.inl rfl) hT
        rcases this with rfl | rfl <;> simp
      have := Finset.card_le_card hsub
      have := Finset.card_le_two (a := ℓ) (b := n ℓ)
      omega
    · exact h3
  obtain ⟨ℓ₁, hℓ₁, ℓ₂, hℓ₂, hne, hn⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (by omega) hnI
  set v := n ℓ₁
  have hvI : v ∈ I := hnI hℓ₁
  have hv3 : bondDegree J v = 3 := (Finset.mem_filter.mp hvI).2
  have hℓ₁1 : bondDegree J ℓ₁ = 1 := (Finset.mem_filter.mp hℓ₁).2
  have hℓ₂1 : bondDegree J ℓ₂ = 1 := (Finset.mem_filter.mp hℓ₂).2
  set e₁ := lb ℓ₁
  set e₂ := lb ℓ₂
  obtain ⟨he₁J, he₁ℓ⟩ := hlbJ ℓ₁ hℓ₁
  obtain ⟨he₂J, he₂ℓ⟩ := hlbJ ℓ₂ hℓ₂
  have he₁v : e₁.1 = v ∨ e₁.1 + unitVec e₁.2 = v := combA_far_meets he₁ℓ
  have he₂v : e₂.1 = v ∨ e₂.1 + unitVec e₂.2 = v := by
    rw [hn]
    exact combA_far_meets he₂ℓ
  have hvℓ₁ : v ≠ ℓ₁ := fun h ↦ by rw [h] at hv3; omega
  have hvℓ₂ : v ≠ ℓ₂ := fun h ↦ by rw [h] at hv3; omega
  have he₁₂ : e₁ ≠ e₂ := by
    intro h
    have hm : e₁.1 = ℓ₂ ∨ e₁.1 + unitVec e₁.2 = ℓ₂ := h ▸ he₂ℓ
    rcases (combA_ends_of_meets he₁ℓ ℓ₂).1 hm with h1 | h1
    · exact hne h1.symm
    · exact hvℓ₂ h1.symm
  -- the third bond
  set R := ((combA_incident J v).erase e₁).erase e₂
  have hR : R.card = 1 := by
    rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem, combA_card_incident, hv3]
    · exact combA_mem_incident.2 ⟨he₁J, he₁v⟩
    · exact Finset.mem_erase.2 ⟨he₁₂.symm, combA_mem_incident.2 ⟨he₂J, he₂v⟩⟩
  obtain ⟨e₃, he₃⟩ := Finset.card_eq_one.mp hR
  have he₃R : e₃ ∈ R := by rw [he₃]; exact Finset.mem_singleton_self _
  simp only [R, Finset.mem_erase] at he₃R
  obtain ⟨he₃₂, he₃₁, -⟩ := he₃R
  refine ⟨v, ℓ₁, ℓ₂, e₁, e₂, e₃, ⟨(Finset.mem_filter.mp hvI).1, (Finset.mem_filter.mp hℓ₁).1,
    (Finset.mem_filter.mp hℓ₂).1, hvℓ₁, hvℓ₂, hne, he₁₂, Ne.symm he₃₁, Ne.symm he₃₂, ?_, ?_, ?_,
    ?_, ?_⟩⟩
  · ext b
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hb
      by_cases h1 : b = e₁
      · exact Or.inl h1
      by_cases h2 : b = e₂
      · exact Or.inr (Or.inl h2)
      have : b ∈ R := Finset.mem_erase.2 ⟨h2, Finset.mem_erase.2 ⟨h1, hb⟩⟩
      rw [he₃, Finset.mem_singleton] at this
      exact Or.inr (Or.inr this)
    · intro hb
      rcases hb with hb | hb | hb <;> rw [hb]
      · exact combA_mem_incident.2 ⟨he₁J, he₁v⟩
      · exact combA_mem_incident.2 ⟨he₂J, he₂v⟩
      · have : e₃ ∈ R := by rw [he₃]; exact Finset.mem_singleton_self _
        exact (Finset.mem_erase.1 (Finset.mem_erase.1 this).2).2
  · exact combA_far_far he₁ℓ
  · rw [hn]
    exact combA_far_far he₂ℓ
  · intro b hb hbℓ
    exact (hlb ℓ₁ hℓ₁).2 b (combA_mem_incident.2 ⟨hb, hbℓ⟩)
  · intro b hb hbℓ
    exact (hlb ℓ₂ hℓ₂).2 b (combA_mem_incident.2 ⟨hb, hbℓ⟩)


/-! ### The tree with a cherry removed -/

section CherryReduction

variable {J : Finset Bond} {S : Finset Site} {v ℓ₁ ℓ₂ : Site} {e₁ e₂ e₃ : Bond}

/-- Seen from a leaf of a cherry, the far end of its bond is the cherry vertex. -/
theorem combA_cherry_far_leaf (hc : combA_IsCherry J S v ℓ₁ ℓ₂ e₁ e₂ e₃) :
    combA_far ℓ₁ e₁ = v ∧ combA_far ℓ₂ e₂ = v := by
  obtain ⟨⟨-, h1⟩, ⟨-, h2⟩, -⟩ := (combA_cherry_mem_meets hc)
  constructor
  · rw [← hc.far₁]
    exact combA_far_far h1
  · rw [← hc.far₂]
    exact combA_far_far h2

/-- Removing the two leaf bonds of a cherry from a bond set `G ⊆ J` containing them does not
change reachability between sites other than the leaves; a leaf is reachable iff the cherry
vertex is. -/
theorem combA_cherry_reach (hc : combA_IsCherry J S v ℓ₁ ℓ₂ e₁ e₂ e₃) {G : Finset Bond}
    (hGJ : G ⊆ J) (he₁G : e₁ ∈ G) (he₂G : e₂ ∈ G) {x : Site} (hx₁ : x ≠ ℓ₁) (hx₂ : x ≠ ℓ₂) :
    (∀ y, y ≠ ℓ₁ → y ≠ ℓ₂ →
        ((bondGraph G).Reachable x y ↔ (bondGraph ((G.erase e₁).erase e₂)).Reachable x y)) ∧
      ((bondGraph G).Reachable x ℓ₁ ↔ (bondGraph ((G.erase e₁).erase e₂)).Reachable x v) ∧
      ((bondGraph G).Reachable x ℓ₂ ↔ (bondGraph ((G.erase e₁).erase e₂)).Reachable x v) := by
  have hm := (combA_cherry_meets_leaf hc)
  have hfl := (combA_cherry_far_leaf hc)
  have P := combA_reach_pendant he₁G hm.1 (fun b hb hbℓ ↦ hc.leaf₁ b (hGJ hb) hbℓ) hx₁
  have Q := combA_reach_pendant (G := G.erase e₁) (Finset.mem_erase.2 ⟨hc.e₁_ne_e₂.symm, he₂G⟩)
    hm.2 (fun b hb hbℓ ↦ hc.leaf₂ b (hGJ (Finset.mem_erase.1 hb).2) hbℓ) hx₂
  rw [hfl.1] at P
  rw [hfl.2] at Q
  refine ⟨fun y hy₁ hy₂ ↦ (P.1 y hy₁).trans (Q.1 y hy₂), P.2.trans (Q.1 v hc.v_ne_ℓ₂),
    (P.1 ℓ₂ hc.ℓ₁_ne_ℓ₂.symm).trans Q.2⟩

/-- The bonds of `J ∖ {e₁, e₂}` at the cherry vertex: only `e₃`. -/
theorem combA_cherry_incident_v (hc : combA_IsCherry J S v ℓ₁ ℓ₂ e₁ e₂ e₃) :
    combA_incident ((J.erase e₁).erase e₂) v = {e₃} := by
  obtain ⟨-, -, ⟨he₃J, he₃v⟩⟩ := (combA_cherry_mem_meets hc)
  ext b
  simp only [combA_mem_incident, Finset.mem_erase, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hb2, hb1, hbJ⟩, hbv⟩
    rcases combA_cherry_eq_of_meets hc hbJ hbv with h | h | h
    · exact absurd h hb1
    · exact absurd h hb2
    · exact h
  · rintro rfl
    exact ⟨⟨hc.e₂_ne_e₃.symm, hc.e₁_ne_e₃.symm, he₃J⟩, he₃v⟩

/-- Away from the cherry, `J ∖ {e₁, e₂}` has the same bonds at each site as `J`. -/
theorem combA_cherry_incident (hc : combA_IsCherry J S v ℓ₁ ℓ₂ e₁ e₂ e₃) {x : Site}
    (hxv : x ≠ v) (hx₁ : x ≠ ℓ₁) (hx₂ : x ≠ ℓ₂) :
    combA_incident ((J.erase e₁).erase e₂) x = combA_incident J x := by
  ext b
  simp only [combA_mem_incident, Finset.mem_erase]
  constructor
  · rintro ⟨⟨-, -, hbJ⟩, hbx⟩
    exact ⟨hbJ, hbx⟩
  · rintro ⟨hbJ, hbx⟩
    refine ⟨⟨?_, ?_, hbJ⟩, hbx⟩
    · rintro rfl
      rcases ((combA_cherry_ends hc x).2).1 hbx with h | h
      · exact hxv h
      · exact hx₂ h
    · rintro rfl
      rcases ((combA_cherry_ends hc x).1).1 hbx with h | h
      · exact hxv h
      · exact hx₁ h

/-- **Removing a cherry.** `J ∖ {e₁, e₂}` is an all-odd spanning tree of `S ∖ {ℓ₁, ℓ₂}`. -/
theorem combA_cherry_isOddSpanTree (hJ : IsOddSpanTree J S)
    (hc : combA_IsCherry J S v ℓ₁ ℓ₂ e₁ e₂ e₃) :
    IsOddSpanTree ((J.erase e₁).erase e₂) ((S.erase ℓ₁).erase ℓ₂) := by
  obtain ⟨⟨he₁J, he₁v⟩, ⟨he₂J, he₂v⟩, -⟩ := (combA_cherry_mem_meets hc)
  refine ⟨fun x hx y hy ↦ ?_, ?_, ?_⟩
  · simp only [Finset.mem_erase] at hx hy
    exact ((combA_cherry_reach hc subset_rfl he₁J he₂J hx.2.1 hx.1).1 y hy.2.1 hy.1).1
      (hJ.1 x hx.2.2 y hy.2.2)
  · have h1 := hJ.2.1
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hc.e₁_ne_e₂.symm, he₂J⟩),
      Finset.card_erase_of_mem he₁J,
      Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hc.ℓ₁_ne_ℓ₂.symm, hc.mem_ℓ₂⟩),
      Finset.card_erase_of_mem hc.mem_ℓ₁]
    have : 2 ≤ J.card := by
      have := Finset.card_le_card (show {e₁, e₂} ⊆ J by
        intro b hb; simp only [Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl <;> assumption)
      rwa [Finset.card_pair hc.e₁_ne_e₂] at this
    omega
  · have he₂' : e₂ ∉ (J.erase e₁).erase e₂ := Finset.notMem_erase _ _
    have he₁' : e₁ ∉ insert e₂ ((J.erase e₁).erase e₂) := by
      simp [hc.e₁_ne_e₂]
    have hJeq : J = insert e₁ (insert e₂ ((J.erase e₁).erase e₂)) := by
      rw [Finset.insert_erase (Finset.mem_erase.2 ⟨hc.e₁_ne_e₂.symm, he₂J⟩),
        Finset.insert_erase he₁J]
    have key := hJ.2.2
    rw [hJeq, oddSites_insert _ _ he₁', oddSites_insert _ _ he₂', combA_ends_eq he₁v,
      combA_ends_eq he₂v, hc.far₁, hc.far₂] at key
    have hodd : oddSites ((J.erase e₁).erase e₂) = symmDiff (symmDiff S {v, ℓ₁}) {v, ℓ₂} := by
      rw [← key, symmDiff_symmDiff_cancel_right, symmDiff_symmDiff_cancel_right]
    rw [hodd]
    ext x
    simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
    by_cases hxv : x = v
    · subst hxv
      simp [hc.mem_v, hc.v_ne_ℓ₁, hc.v_ne_ℓ₂]
    · by_cases hx1 : x = ℓ₁
      · subst hx1
        simp [hxv, hc.ℓ₁_ne_ℓ₂, hc.mem_ℓ₁]
      · by_cases hx2 : x = ℓ₂
        · subst hx2
          simp [hxv, hx1, hc.mem_ℓ₂]
        · simp [hxv, hx1, hx2]

/-- For a subset `F` of `J ∖ {e₁, e₂}`, the cherry vertex is odd iff `e₃ ∈ F`, and the leaves
are not odd. -/
theorem combA_cherry_oddSites (hc : combA_IsCherry J S v ℓ₁ ℓ₂ e₁ e₂ e₃) {F : Finset Bond}
    (hF : F ⊆ (J.erase e₁).erase e₂) :
    (v ∈ oddSites F ↔ e₃ ∈ F) ∧ ℓ₁ ∉ oddSites F ∧ ℓ₂ ∉ oddSites F := by
  have hFJ : ∀ b ∈ F, b ∈ J ∧ b ≠ e₁ ∧ b ≠ e₂ := fun b hb ↦ by
    have := hF hb
    simp only [Finset.mem_erase] at this
    exact ⟨this.2.2, this.2.1, this.1⟩
  have hdegv : bondDegree F v = if e₃ ∈ F then 1 else 0 := by
    rw [bondDegree]
    split_ifs with h3
    · rw [Finset.card_eq_one]
      refine ⟨e₃, ?_⟩
      ext b
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hb, hbv⟩
        obtain ⟨hbJ, hb1, hb2⟩ := hFJ b hb
        rcases combA_cherry_eq_of_meets hc hbJ hbv with h | h | h
        · exact absurd h hb1
        · exact absurd h hb2
        · exact h
      · rintro rfl
        exact ⟨h3, (combA_cherry_mem_meets hc).2.2.2⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro b hb hbv
      obtain ⟨hbJ, hb1, hb2⟩ := hFJ b hb
      rcases combA_cherry_eq_of_meets hc hbJ hbv with h | h | h
      · exact hb1 h
      · exact hb2 h
      · exact h3 (h ▸ hb)
  have hdeg₁ : bondDegree F ℓ₁ = 0 := by
    rw [bondDegree, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro b hb hbℓ
    exact (hFJ b hb).2.1 (hc.leaf₁ b (hFJ b hb).1 hbℓ)
  have hdeg₂ : bondDegree F ℓ₂ = 0 := by
    rw [bondDegree, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro b hb hbℓ
    exact (hFJ b hb).2.2 (hc.leaf₂ b (hFJ b hb).1 hbℓ)
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_oddSites, hdegv]
    split_ifs with h3
    · simp [h3]
    · simp [h3]
  · rw [mem_oddSites, hdeg₁]
    simp
  · rw [mem_oddSites, hdeg₂]
    simp

/-- The bonds of `J` not meeting a site `x ≠ v` of `S ∖ {ℓ₁, ℓ₂}`, with `e₁, e₂` removed, are the
bonds of `J ∖ {e₁, e₂}` not meeting `x`. -/
theorem combA_cherry_del (hc : combA_IsCherry J S v ℓ₁ ℓ₂ e₁ e₂ e₃) {x : Site}
    (hxv : x ≠ v) (hx₁ : x ≠ ℓ₁) (hx₂ : x ≠ ℓ₂) :
    combA_del ((J.erase e₁).erase e₂) x = ((combA_del J x).erase e₁).erase e₂ ∧
      e₁ ∈ combA_del J x ∧ e₂ ∈ combA_del J x := by
  obtain ⟨⟨he₁J, -⟩, ⟨he₂J, -⟩, -⟩ := (combA_cherry_mem_meets hc)
  refine ⟨?_, ?_, ?_⟩
  · ext b
    simp only [combA_del, Finset.mem_filter, Finset.mem_erase]
    tauto
  · refine Finset.mem_filter.2 ⟨he₁J, fun h ↦ ?_⟩
    rcases ((combA_cherry_ends hc x).1).1 h with h1 | h1
    · exact hxv h1
    · exact hx₁ h1
  · refine Finset.mem_filter.2 ⟨he₂J, fun h ↦ ?_⟩
    rcases ((combA_cherry_ends hc x).2).1 h with h1 | h1
    · exact hxv h1
    · exact hx₂ h1

/-- **Branches after removing a cherry.** For a site `x ≠ v` of `S ∖ {ℓ₁, ℓ₂}` and a bond `b` of
`J` at `x`, the branch of `J` at `x` through `b` is the branch of `J ∖ {e₁, e₂}`, enlarged by
`ℓ₁, ℓ₂` when it contains `v`. -/
theorem combA_cherry_branch_transfer (hJ : IsOddSpanTree J S)
    (hc : combA_IsCherry J S v ℓ₁ ℓ₂ e₁ e₂ e₃) {x : Site} {b : Bond}
    (hxv : x ≠ v) (hx₁ : x ≠ ℓ₁) (hx₂ : x ≠ ℓ₂) (hb : b ∈ combA_incident J x) :
    combA_branch J x b =
      if v ∈ combA_branch ((J.erase e₁).erase e₂) x b then
        insert ℓ₁ (insert ℓ₂ (combA_branch ((J.erase e₁).erase e₂) x b))
      else combA_branch ((J.erase e₁).erase e₂) x b := by
  classical
  obtain ⟨hbJ, hbx⟩ := combA_mem_incident.1 hb
  obtain ⟨hdel, he₁d, he₂d⟩ := combA_cherry_del hc hxv hx₁ hx₂
  set y := combA_far x b
  have hym : b.1 = y ∨ b.1 + unitVec b.2 = y := combA_far_meets hbx
  have hy₁ : y ≠ ℓ₁ := by
    intro h
    have hbe := hc.leaf₁ b hbJ (h ▸ hym)
    subst hbe
    rcases ((combA_cherry_ends hc x).1).1 hbx with h1 | h1
    · exact hxv h1
    · exact hx₁ h1
  have hy₂ : y ≠ ℓ₂ := by
    intro h
    have hbe := hc.leaf₂ b hbJ (h ▸ hym)
    subst hbe
    rcases ((combA_cherry_ends hc x).2).1 hbx with h1 | h1
    · exact hxv h1
    · exact hx₂ h1
  have R := combA_cherry_reach (G := combA_del J x) hc (Finset.filter_subset _ J) he₁d he₂d
    hy₁ hy₂
  rw [← hdel] at R
  have hS := sitesOf_eq_of_isOddSpanTree hJ
  have hS' := sitesOf_eq_of_isOddSpanTree (combA_cherry_isOddSpanTree hJ hc)
  have hmem : ∀ z, z ∈ combA_branch J x b ↔ z ∈ S ∧
      (bondGraph (combA_del J x)).Reachable y z := by
    intro z
    rw [combA_branch, Finset.mem_filter, hS]
  have hmem' : ∀ z, z ∈ combA_branch ((J.erase e₁).erase e₂) x b ↔
      z ∈ (S.erase ℓ₁).erase ℓ₂ ∧
        (bondGraph (combA_del ((J.erase e₁).erase e₂) x)).Reachable y z := by
    intro z
    rw [combA_branch, Finset.mem_filter, hS']
  have hvS' : v ∈ (S.erase ℓ₁).erase ℓ₂ :=
    Finset.mem_erase.2 ⟨hc.v_ne_ℓ₂, Finset.mem_erase.2 ⟨hc.v_ne_ℓ₁, hc.mem_v⟩⟩
  ext z
  split_ifs with hv
  · rw [Finset.mem_insert, Finset.mem_insert, hmem]
    by_cases hz₁ : z = ℓ₁
    · subst hz₁
      simp only [true_or, iff_true]
      exact ⟨hc.mem_ℓ₁, R.2.1.2 ((hmem' v).1 hv).2⟩
    by_cases hz₂ : z = ℓ₂
    · subst hz₂
      simp only [hz₁, true_or, or_true, iff_true]
      exact ⟨hc.mem_ℓ₂, R.2.2.2 ((hmem' v).1 hv).2⟩
    simp only [hz₁, hz₂, false_or, hmem', Finset.mem_erase, ne_eq, not_false_eq_true,
      true_and, R.1 z hz₁ hz₂]
  · rw [hmem, hmem']
    by_cases hz₁ : z = ℓ₁
    · subst hz₁
      simp only [Finset.mem_erase, ne_eq, not_true_eq_false, false_and, and_false, iff_false,
        not_and]
      intro _ hr
      exact hv ((hmem' v).2 ⟨hvS', R.2.1.1 hr⟩)
    by_cases hz₂ : z = ℓ₂
    · subst hz₂
      simp only [Finset.mem_erase, ne_eq, not_true_eq_false, false_and, iff_false, not_and]
      intro _ hr
      exact hv ((hmem' v).2 ⟨hvS', R.2.2.1 hr⟩)
    simp only [Finset.mem_erase, hz₁, hz₂, ne_eq, not_false_eq_true, true_and, R.1 z hz₁ hz₂]

/-- **The branches at the cherry vertex.** They are `{ℓ₁}`, `{ℓ₂}` and `S ∖ {v, ℓ₁, ℓ₂}`. -/
theorem combA_cherry_branch_self (hJ : IsOddSpanTree J S)
    (hc : combA_IsCherry J S v ℓ₁ ℓ₂ e₁ e₂ e₃) :
    combA_branch J v e₁ = {ℓ₁} ∧ combA_branch J v e₂ = {ℓ₂} ∧
      combA_branch J v e₃ = ((S.erase v).erase ℓ₁).erase ℓ₂ := by
  classical
  obtain ⟨⟨he₁J, he₁v⟩, ⟨he₂J, he₂v⟩, ⟨he₃J, he₃v⟩⟩ := (combA_cherry_mem_meets hc)
  have hS := sitesOf_eq_of_isOddSpanTree hJ
  have hdel_meets : ∀ b ∈ combA_del J v, ¬ (b.1 = v ∨ b.1 + unitVec b.2 = v) :=
    fun b hb ↦ (Finset.mem_filter.1 hb).2
  have hiso₁ : ∀ b ∈ combA_del J v, ¬ (b.1 = ℓ₁ ∨ b.1 + unitVec b.2 = ℓ₁) := by
    intro b hb hbℓ
    have := hc.leaf₁ b (Finset.mem_filter.1 hb).1 hbℓ
    subst this
    exact hdel_meets _ hb he₁v
  have hiso₂ : ∀ b ∈ combA_del J v, ¬ (b.1 = ℓ₂ ∨ b.1 + unitVec b.2 = ℓ₂) := by
    intro b hb hbℓ
    have := hc.leaf₂ b (Finset.mem_filter.1 hb).1 hbℓ
    subst this
    exact hdel_meets _ hb he₂v
  refine ⟨?_, ?_, ?_⟩
  · ext z
    rw [combA_branch, Finset.mem_filter, hS, hc.far₁, Finset.mem_singleton]
    constructor
    · rintro ⟨-, hr⟩
      exact (combA_reach_isolated hiso₁ hr.symm)
    · rintro rfl
      exact ⟨hc.mem_ℓ₁, SimpleGraph.Reachable.refl _⟩
  · ext z
    rw [combA_branch, Finset.mem_filter, hS, hc.far₂, Finset.mem_singleton]
    constructor
    · rintro ⟨-, hr⟩
      exact (combA_reach_isolated hiso₂ hr.symm)
    · rintro rfl
      exact ⟨hc.mem_ℓ₂, SimpleGraph.Reachable.refl _⟩
  · set y := combA_far v e₃
    have hym : e₃.1 = y ∨ e₃.1 + unitVec e₃.2 = y := combA_far_meets he₃v
    have hyv : y ≠ v := combA_far_ne he₃v
    have hy₁ : y ≠ ℓ₁ := fun h ↦ hc.e₁_ne_e₃ (hc.leaf₁ e₃ he₃J (h ▸ hym)).symm
    have hy₂ : y ≠ ℓ₂ := fun h ↦ hc.e₂_ne_e₃ (hc.leaf₂ e₃ he₃J (h ▸ hym)).symm
    have hdel : combA_del J v = ((J.erase e₁).erase e₂).erase e₃ := by
      ext b
      simp only [combA_del, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hbJ, hbv⟩
        refine ⟨?_, ?_, ?_, hbJ⟩ <;> rintro rfl <;> tauto
      · rintro ⟨hb3, hb2, hb1, hbJ⟩
        refine ⟨hbJ, fun hbv ↦ ?_⟩
        rcases combA_cherry_eq_of_meets hc hbJ hbv with h | h | h
        · exact hb1 h
        · exact hb2 h
        · exact hb3 h
    have hT := combA_cherry_isOddSpanTree hJ hc
    have hinc := combA_cherry_incident_v hc
    have P := combA_reach_pendant (G := (J.erase e₁).erase e₂)
      (Finset.mem_erase.2 ⟨hc.e₂_ne_e₃.symm, Finset.mem_erase.2 ⟨hc.e₁_ne_e₃.symm, he₃J⟩⟩)
      he₃v (fun b hb hbv ↦ by
        have : b ∈ combA_incident ((J.erase e₁).erase e₂) v := combA_mem_incident.2 ⟨hb, hbv⟩
        rw [hinc, Finset.mem_singleton] at this
        exact this) hyv
    have R := combA_cherry_reach hc (subset_refl J) he₁J he₂J hy₁ hy₂
    ext z
    rw [combA_branch, Finset.mem_filter, hS]
    simp only [Finset.mem_erase]
    constructor
    · rintro ⟨hzS, hr⟩
      refine ⟨?_, ?_, ?_, hzS⟩
      · rintro rfl
        exact hy₂ (combA_reach_isolated hiso₂ hr)
      · rintro rfl
        exact hy₁ (combA_reach_isolated hiso₁ hr)
      · rintro rfl
        exact hyv (combA_reach_isolated hdel_meets hr)
    · rintro ⟨hz₂, hz₁, hzv, hzS⟩
      refine ⟨hzS, ?_⟩
      rw [hdel]
      exact (P.1 z hzv).1 ((R.1 z hz₁ hz₂).1 (hJ.1 y (by
        rw [← hS]; exact (mem_sitesOf_iff J y).2 ⟨e₃, he₃J, hym⟩) z hzS))

end CherryReduction

end Ising3D
