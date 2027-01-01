import Ising.Shared.Strips.Bonds.BondComponents
import Ising.Shared.Lattice.Series.HalfSeriesMul

/-!
# The polymer recursion for the even-subgraph gas
-/

namespace Ising3D

/-- A bond set consists of bonds of `Λ` iff its sites lie in `Λ`. -/
theorem subset_bonds_iff_sitesOf_subset {Λ : Finset Site} {E : Finset Bond} :
    E ⊆ bonds Λ ↔ sitesOf E ⊆ Λ := by
  constructor
  · intro h y hy
    obtain ⟨b, hb, rfl | rfl⟩ := (mem_sitesOf_iff E y).1 hy
    · exact (Finset.mem_product.1 (Finset.mem_filter.1 (h hb)).1).1
    · exact (Finset.mem_filter.1 (h hb)).2
  · intro h b hb
    refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨h ?_, Finset.mem_univ _⟩, h ?_⟩
    · exact (mem_sitesOf_iff E _).2 ⟨b, hb, Or.inl rfl⟩
    · exact (mem_sitesOf_iff E _).2 ⟨b, hb, Or.inr rfl⟩

/-- Membership in `polymersAt Λ x`, unfolded. -/
theorem mem_polymersAt_iff {Λ : Finset Site} {x : Site} {γ : Finset Bond} :
    γ ∈ polymersAt Λ x ↔ (γ ⊆ bonds Λ ∧ IsEvenSet γ) ∧ x ∈ sitesOf γ ∧
      ∀ y ∈ sitesOf γ, (bondGraph γ).Reachable x y := by
  simp only [polymersAt, Finset.mem_filter, mem_evenSubsets]

/-- The empty region has partition function `1`. -/
theorem gasZ_empty (v : Fin 3 → ℂ) : gasZ v ∅ = 1 := by
  have hb : bonds ∅ = ∅ := by simp [bonds]
  have he : evenSubsets (∅ : Finset Bond) = {∅} := by
    ext E
    rw [mem_evenSubsets, Finset.subset_empty, Finset.mem_singleton]
    refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
    subst h
    exact (mem_evenSubsets.1 (empty_mem_evenSubsets ∅)).2
  rw [gasZ, hb, he, Finset.sum_singleton, bondWeight, Finset.prod_empty]

/-- A polymer of `Λ` lives on sites of `Λ`. -/
theorem sitesOf_subset_of_mem_polymersAt {Λ : Finset Site} {x : Site} {γ : Finset Bond}
    (h : γ ∈ polymersAt Λ x) : sitesOf γ ⊆ Λ :=
  subset_bonds_iff_sitesOf_subset.1 (mem_polymersAt_iff.1 h).1.1

/-- A polymer through `x` contains `x`. -/
theorem mem_sitesOf_of_mem_polymersAt {Λ : Finset Site} {x : Site} {γ : Finset Bond}
    (h : γ ∈ polymersAt Λ x) : x ∈ sitesOf γ :=
  (mem_polymersAt_iff.1 h).2.1

/-- **Polymer recursion.** Splitting the even subgraphs of `Λ` according to the connected
component of the site `x`. -/
theorem gasZ_eq_erase_add_sum_polymers (v : Fin 3 → ℂ) (Λ : Finset Site) (x : Site) :
    gasZ v Λ = gasZ v (Λ.erase x) +
      ∑ γ ∈ polymersAt Λ x, bondWeight v γ * gasZ v (Λ \ sitesOf γ) := by
  classical
  unfold gasZ
  rw [← Finset.sum_filter_not_add_sum_filter _ (fun E ↦ x ∈ sitesOf E)]
  congr 1
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext E
    simp only [Finset.mem_filter, mem_evenSubsets, subset_bonds_iff_sitesOf_subset,
      Finset.subset_erase]
    tauto
  · simp_rw [Finset.mul_sum]
    rw [Finset.sum_sigma']
    refine Finset.sum_nbij' (fun E ↦ ⟨component E x, E \ component E x⟩)
      (fun p ↦ p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
    · intro E hE
      simp only [Finset.mem_filter, mem_evenSubsets] at hE
      obtain ⟨⟨hsub, hev⟩, hx⟩ := hE
      refine Finset.mem_sigma.2 ⟨mem_polymersAt_iff.2 ⟨⟨(component_subset E x).trans hsub,
        isEvenSet_component hev x⟩, (mem_sitesOf_component_iff E x x hx).2
        (SimpleGraph.Reachable.refl x), fun y hy ↦ reachable_component E x y hy⟩, ?_⟩
      refine mem_evenSubsets.2 ⟨subset_bonds_iff_sitesOf_subset.2 fun y hy ↦ ?_,
        isEvenSet_sdiff_component hev x⟩
      refine Finset.mem_sdiff.2 ⟨subset_bonds_iff_sitesOf_subset.1
        (Finset.sdiff_subset.trans hsub) hy, ?_⟩
      exact Finset.disjoint_left.1 (disjoint_sitesOf_sdiff_component E x) hy
    · rintro ⟨γ, E'⟩ hp
      obtain ⟨hγ, hE'⟩ := Finset.mem_sigma.1 hp
      obtain ⟨⟨hγsub, hγev⟩, hx, -⟩ := mem_polymersAt_iff.1 hγ
      obtain ⟨hE'sub, hE'ev⟩ := mem_evenSubsets.1 hE'
      have hsites := subset_bonds_iff_sitesOf_subset.1 hE'sub
      have hdisj : Disjoint (sitesOf E') (sitesOf γ) :=
        Finset.disjoint_of_subset_left hsites Finset.sdiff_disjoint
      simp only [Finset.mem_filter, mem_evenSubsets]
      refine ⟨⟨Finset.union_subset hγsub (subset_bonds_iff_sitesOf_subset.2
        (hsites.trans Finset.sdiff_subset)),
        (isEvenSet_union_iff hdisj.symm).2 ⟨hγev, hE'ev⟩⟩,
        sitesOf_mono Finset.subset_union_left hx⟩
    · intro E _
      exact Finset.union_sdiff_of_subset (component_subset E x)
    · rintro ⟨γ, E'⟩ hp
      obtain ⟨hγ, hE'⟩ := Finset.mem_sigma.1 hp
      obtain ⟨-, hx, hconn⟩ := mem_polymersAt_iff.1 hγ
      have hdisj : Disjoint (sitesOf E') (sitesOf γ) :=
        Finset.disjoint_of_subset_left
          (subset_bonds_iff_sitesOf_subset.1 (mem_evenSubsets.1 hE').1) Finset.sdiff_disjoint
      simp only [component_union_eq hx hconn hdisj,
        Finset.union_sdiff_cancel_left (siteDisjoint_disjoint hdisj.symm)]
    · intro E _
      simp only [bondWeight]
      rw [← Finset.prod_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (component_subset E x)]

end Ising3D
