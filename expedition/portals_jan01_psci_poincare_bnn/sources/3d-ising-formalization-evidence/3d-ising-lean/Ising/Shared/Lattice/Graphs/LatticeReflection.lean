import Ising.Shared.Lattice.Graphs.ReflectionGraph
import Ising.Shared.Lattice.Graphs.LatticeGibbsBridge

/-!
# Reflection monotonicity on the lattice
-/

namespace Ising3D

/-- Reflection of a site in the plane `x_i = m + 1/2`. -/
def reflectSite (i : Fin 3) (m : ℤ) (x : Site) : Site := Function.update x i (2 * m + 1 - x i)

/-- The reflection is an involution. -/
theorem reflectSite_involutive (i : Fin 3) (m : ℤ) : Function.Involutive (reflectSite i m) := by
  intro x
  funext j
  by_cases hj : j = i
  · subst hj
    simp [reflectSite]
  · simp [reflectSite, hj]

/-- Reflecting in the plane just beyond `x` moves `x` one step outwards. -/
theorem reflectSite_self (i : Fin 3) (x : Site) : reflectSite i (x i) x = x + unitVec i := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [reflectSite, unitVec]
    ring
  · simp [reflectSite, unitVec, hj]

/-- The reflected coordinate in the direction of the reflection. -/
theorem reflectSite_apply_self (i : Fin 3) (m : ℤ) (x : Site) :
    reflectSite i m x i = 2 * m + 1 - x i := by
  simp [reflectSite]

/-- The reflection commutes with unit steps transverse to its direction. -/
theorem reflectSite_add_unitVec_of_ne {i d : Fin 3} (hd : d ≠ i) (m : ℤ) (x : Site) :
    reflectSite i m (x + unitVec d) = reflectSite i m x + unitVec d := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [reflectSite, unitVec, Ne.symm hd]
  · simp [reflectSite, unitVec, hj]

/-- The reflection reverses unit steps in its own direction. -/
theorem reflectSite_add_unitVec_self (i : Fin 3) (m : ℤ) (x : Site) :
    reflectSite i m (x + unitVec i) + unitVec i = reflectSite i m x := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [reflectSite, unitVec]
    ring
  · simp [reflectSite, unitVec, hj]

/-- The lattice edges of a region symmetric about the plane `x_i = m + 1/2` split into the edges
of its lower half `L`, their mirror images, and the bonds `{x, θ x}` crossing the plane. -/
theorem latticeEdges_reflect_split (i : Fin 3) (m : ℤ) (Λ L : Finset Site)
    (hΛ : ∀ x ∈ Λ, reflectSite i m x ∈ Λ) (hmemL : ∀ x, x ∈ L ↔ x ∈ Λ ∧ x i ≤ m) :
    latticeEdges Λ = latticeEdges L ∪ (latticeEdges L).image (Sym2.map (reflectSite i m)) ∪
      (L.filter fun x ↦ x i = m).image fun x ↦ s(x, reflectSite i m x) := by
  have hθ := reflectSite_involutive i m
  have hedge : ∀ {Λ' : Finset Site} {x : Site} {d : Fin 3}, x ∈ Λ' → x + unitVec d ∈ Λ' →
      s(x, x + unitVec d) ∈ latticeEdges Λ' := fun hx hxd ↦
    Finset.mem_image.2 ⟨(_, _), mem_bonds_iff.2 ⟨hx, hxd⟩, rfl⟩
  ext e
  constructor
  · intro he
    obtain ⟨⟨x, d⟩, hb, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨hx, hxd⟩ := mem_bonds_iff.1 hb
    simp only at hx hxd ⊢
    by_cases hd : d = i
    · subst hd
      have hxdd : (x + unitVec d) d = x d + 1 := by simp [unitVec]
      rcases lt_trichotomy (x d) m with h | h | h
      · refine Finset.mem_union_left _ (Finset.mem_union_left _ (hedge ?_ ?_))
        · exact (hmemL x).2 ⟨hx, h.le⟩
        · exact (hmemL _).2 ⟨hxd, by omega⟩
      · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨x, ?_, ?_⟩)
        · exact Finset.mem_filter.2 ⟨(hmemL x).2 ⟨hx, h.le⟩, h⟩
        · rw [← h, reflectSite_self]
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2
          ⟨s(reflectSite d m (x + unitVec d), reflectSite d m (x + unitVec d) + unitVec d),
            hedge ?_ ?_, ?_⟩))
        · refine (hmemL _).2 ⟨hΛ _ hxd, ?_⟩
          rw [reflectSite_apply_self, hxdd]
          omega
        · rw [reflectSite_add_unitVec_self]
          refine (hmemL _).2 ⟨hΛ _ hx, ?_⟩
          rw [reflectSite_apply_self]
          omega
        · rw [Sym2.map_mk, reflectSite_add_unitVec_self, hθ, hθ, Sym2.eq_swap]
    · have hxdi : (x + unitVec d) i = x i := by simp [unitVec, Ne.symm hd]
      by_cases h : x i ≤ m
      · refine Finset.mem_union_left _ (Finset.mem_union_left _ (hedge ?_ ?_))
        · exact (hmemL x).2 ⟨hx, h⟩
        · exact (hmemL _).2 ⟨hxd, by omega⟩
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2
          ⟨s(reflectSite i m x, reflectSite i m x + unitVec d), hedge ?_ ?_, ?_⟩))
        · refine (hmemL _).2 ⟨hΛ _ hx, ?_⟩
          rw [reflectSite_apply_self]
          omega
        · rw [← reflectSite_add_unitVec_of_ne hd]
          refine (hmemL _).2 ⟨hΛ _ hxd, ?_⟩
          rw [reflectSite_apply_self, hxdi]
          omega
        · rw [Sym2.map_mk, ← reflectSite_add_unitVec_of_ne hd, hθ, hθ]
  · intro he
    rcases Finset.mem_union.1 he with he | he
    · rcases Finset.mem_union.1 he with he | he
      · exact latticeEdges_mono (fun x hx ↦ ((hmemL x).1 hx).1) he
      · obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 he
        obtain ⟨⟨p, d⟩, hb, rfl⟩ := Finset.mem_image.1 he'
        obtain ⟨hp, hpd⟩ := mem_bonds_iff.1 hb
        simp only at hp hpd ⊢
        rw [Sym2.map_mk]
        by_cases hd : d = i
        · subst hd
          have h := hedge (hΛ _ ((hmemL _).1 hpd).1)
            (by rw [reflectSite_add_unitVec_self]; exact hΛ _ ((hmemL _).1 hp).1)
          rwa [reflectSite_add_unitVec_self, Sym2.eq_swap] at h
        · rw [reflectSite_add_unitVec_of_ne hd]
          refine hedge (hΛ _ ((hmemL _).1 hp).1) ?_
          rw [← reflectSite_add_unitVec_of_ne hd]
          exact hΛ _ ((hmemL _).1 hpd).1
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 he
      obtain ⟨hxL, hxm⟩ := Finset.mem_filter.1 hx
      have hxΛ := ((hmemL x).1 hxL).1
      have hθx : reflectSite i m x = x + unitVec i := by
        rw [← hxm]
        exact reflectSite_self i x
      rw [hθx]
      exact hedge hxΛ (hθx ▸ hΛ x hxΛ)

/-- Reflection monotonicity in a region symmetric about the plane `x_i = m + 1/2`: for `u, v`
on the same (lower) side, `⟨σ_u σ_{θ v}⟩ ≤ ⟨σ_u σ_v⟩`. -/
theorem gibbs_reflect_le (β : ℝ) (hβ : 0 ≤ β) (i : Fin 3) (m : ℤ) (Λ : Finset Site)
    (hΛ : ∀ x ∈ Λ, reflectSite i m x ∈ Λ) (u v : Site) (hu : u ∈ Λ) (hv : v ∈ Λ)
    (hui : u i ≤ m) (hvi : v i ≤ m) :
    gibbs Λ (fun _ ↦ β) 0 (fun S ↦ spin S u * spin S (reflectSite i m v)) ≤
      gibbs Λ (fun _ ↦ β) 0 (fun S ↦ spin S u * spin S v) := by
  have hmemL : ∀ x, x ∈ Λ.filter (fun x ↦ x i ≤ m) ↔ x ∈ Λ ∧ x i ≤ m :=
    fun x ↦ Finset.mem_filter
  have hLθ : ∀ x ∈ Λ.filter (fun x ↦ x i ≤ m),
      reflectSite i m x ∉ Λ.filter (fun x ↦ x i ≤ m) := by
    intro x hx hθx
    rw [hmemL] at hx hθx
    rw [reflectSite_apply_self] at hθx
    omega
  have hsplit : Λ.filter (fun x ↦ x i ≤ m) ∪ (Λ.filter (fun x ↦ x i ≤ m)).image
      (reflectSite i m) = Λ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_image, hmemL]
    constructor
    · rintro (h | ⟨y, hy, rfl⟩)
      · exact h.1
      · exact hΛ y hy.1
    · intro hx
      by_cases h : x i ≤ m
      · exact Or.inl ⟨hx, h⟩
      · refine Or.inr ⟨reflectSite i m x, ⟨hΛ x hx, ?_⟩, reflectSite_involutive i m x⟩
        rw [reflectSite_apply_self]
        omega
  have key := graphGibbs_reflect_le (reflectSite i m) (reflectSite_involutive i m)
    (Λ.filter fun x ↦ x i ≤ m) hLθ (latticeEdges (Λ.filter fun x ↦ x i ≤ m))
    (latticeEdges_valid _) ((Λ.filter fun x ↦ x i ≤ m).filter fun x ↦ x i = m)
    (Finset.filter_subset _ _) β hβ u v ((hmemL u).2 ⟨hu, hui⟩) ((hmemL v).2 ⟨hv, hvi⟩)
  rw [← latticeEdges_reflect_split i m Λ _ hΛ hmemL, hsplit] at key
  rw [gibbs_eq_graphGibbs, gibbs_eq_graphGibbs]
  exact key

end Ising3D
