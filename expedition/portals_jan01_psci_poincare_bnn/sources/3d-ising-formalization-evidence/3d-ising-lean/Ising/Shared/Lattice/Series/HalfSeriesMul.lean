import Ising.Shared.Lattice.Clusters.ClusterDefs
import Ising.Shared.Lattice.Graphs.EvenDirCount

/-!
# The half-degree generating series: constant term and multiplicativity
-/

namespace Ising3D

/-- Membership in `evenSubsets G`: the even sub-bond-sets of `G`. -/
theorem mem_evenSubsets {G E : Finset Bond} : E ∈ evenSubsets G ↔ E ⊆ G ∧ IsEvenSet E := by
  simp only [evenSubsets, Finset.mem_filter, Finset.mem_powerset]

/-- The base site of a bond of `G` is a site of `G`. -/
theorem fst_mem_sitesOf {G : Finset Bond} {b : Bond} (hb : b ∈ G) : b.1 ∈ sitesOf G :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ hb)

/-- `sitesOf` is monotone. -/
theorem sitesOf_mono {E G : Finset Bond} (h : E ⊆ G) : sitesOf E ⊆ sitesOf G :=
  Finset.union_subset_union (Finset.image_subset_image h) (Finset.image_subset_image h)

/-- Site-disjoint bond sets are disjoint. -/
theorem siteDisjoint_disjoint {G₁ G₂ : Finset Bond} (h : SiteDisjoint G₁ G₂) :
    Disjoint G₁ G₂ :=
  Finset.disjoint_left.mpr fun _ hb₁ hb₂ ↦
    Finset.disjoint_left.mp h (fst_mem_sitesOf hb₁) (fst_mem_sitesOf hb₂)

/-- Site-disjointness passes to subsets. -/
theorem siteDisjoint_mono {E₁ E₂ G₁ G₂ : Finset Bond} (h : SiteDisjoint G₁ G₂)
    (h₁ : E₁ ⊆ G₁) (h₂ : E₂ ⊆ G₂) : SiteDisjoint E₁ E₂ :=
  Disjoint.mono (sitesOf_mono h₁) (sitesOf_mono h₂) h

/-- A site of nonzero degree in `E` is a site of `E`. -/
theorem mem_sitesOf_of_bondDegree_ne_zero {E : Finset Bond} {x : Site}
    (h : bondDegree E x ≠ 0) : x ∈ sitesOf E := by
  obtain ⟨b, hb⟩ := Finset.card_ne_zero.mp h
  rw [Finset.mem_filter] at hb
  rcases hb.2 with hx | hx
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨b, hb.1, hx⟩)
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, hb.1, hx⟩)

/-- Degrees add over a disjoint union of bond sets. -/
theorem bondDegree_union_of_disjoint {E₁ E₂ : Finset Bond} (h : Disjoint E₁ E₂) (x : Site) :
    bondDegree (E₁ ∪ E₂) x = bondDegree E₁ x + bondDegree E₂ x := by
  rw [bondDegree, Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter h)]
  rfl

/-- Bond counts per direction add over a disjoint union of bond sets. -/
theorem dirCount_union_of_disjoint {E₁ E₂ : Finset Bond} (h : Disjoint E₁ E₂) (d : Fin 3) :
    dirCount (E₁ ∪ E₂) d = dirCount E₁ d + dirCount E₂ d := by
  rw [dirCount, Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter h)]
  rfl

/-- The half-degree monomial is additive over a disjoint union of even bond sets. -/
theorem halfMonomial_union {E₁ E₂ : Finset Bond} (h : Disjoint E₁ E₂) (h₁ : IsEvenSet E₁)
    (h₂ : IsEvenSet E₂) : halfMonomial (E₁ ∪ E₂) = halfMonomial E₁ + halfMonomial E₂ := by
  ext d
  obtain ⟨a, ha⟩ := even_dirCount E₁ h₁ d
  obtain ⟨c, hc⟩ := even_dirCount E₂ h₂ d
  simp only [halfMonomial, Finsupp.coe_add, Pi.add_apply, Finsupp.coe_equivFunOnFinite_symm]
  rw [dirCount_union_of_disjoint h, ha, hc]
  omega

/-- A union of two site-disjoint bond sets is even iff both of them are. -/
theorem isEvenSet_union_iff {E₁ E₂ : Finset Bond} (h : SiteDisjoint E₁ E₂) :
    IsEvenSet (E₁ ∪ E₂) ↔ IsEvenSet E₁ ∧ IsEvenSet E₂ := by
  have key : ∀ x : Site, bondDegree E₁ x = 0 ∨ bondDegree E₂ x = 0 := by
    intro x
    by_cases h₁ : bondDegree E₁ x = 0
    · exact Or.inl h₁
    · refine Or.inr (Classical.byContradiction fun h₂ ↦ ?_)
      exact Finset.disjoint_left.mp h (mem_sitesOf_of_bondDegree_ne_zero h₁)
        (mem_sitesOf_of_bondDegree_ne_zero h₂)
  simp only [IsEvenSet, bondDegree_union_of_disjoint (siteDisjoint_disjoint h)]
  constructor
  · intro hE
    constructor
    · intro x
      rcases key x with h0 | h0
      · rw [h0]
        exact Even.zero
      · simpa [h0] using hE x
    · intro x
      rcases key x with h0 | h0
      · simpa [h0] using hE x
      · rw [h0]
        exact Even.zero
  · rintro ⟨h₁, h₂⟩ x
    exact (h₁ x).add (h₂ x)

/-- The half-degree monomial of the empty bond set is `0`. -/
theorem halfMonomial_empty : halfMonomial ∅ = 0 := by
  ext d
  simp [halfMonomial, dirCount]

/-- The only even bond set with zero half-degree monomial is the empty set. -/
theorem eq_empty_of_halfMonomial_eq_zero {E : Finset Bond} (hE : IsEvenSet E)
    (h : halfMonomial E = 0) : E = ∅ := by
  by_contra hne
  obtain ⟨b, hb⟩ := Finset.ne_empty_iff_nonempty.mp hne
  have hpos : 0 < dirCount E b.2 :=
    Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, rfl⟩⟩
  obtain ⟨a, ha⟩ := even_dirCount E hE b.2
  have h0 := congrArg (fun m : Fin 3 →₀ ℕ ↦ m b.2) h
  simp only [halfMonomial, Finsupp.coe_equivFunOnFinite_symm, Finsupp.coe_zero,
    Pi.zero_apply] at h0
  omega

/-- The empty bond set is an even sub-bond-set of every `G`. -/
theorem empty_mem_evenSubsets (G : Finset Bond) : ∅ ∈ evenSubsets G :=
  mem_evenSubsets.mpr ⟨Finset.empty_subset _, fun x ↦ by simp [bondDegree]⟩

/-- The constant coefficient of `halfPoly G` is `1`. -/
theorem coeff_zero_halfPoly (G : Finset Bond) : (halfPoly G).coeff 0 = 1 := by
  classical
  rw [halfPoly, MvPolynomial.coeff_sum, Finset.sum_eq_single ∅]
  · rw [MvPolynomial.coeff_monomial, ite_eq_left halfMonomial_empty]
  · intro E hE hne
    rw [MvPolynomial.coeff_monomial, ite_eq_right]
    exact fun h0 ↦ hne (eq_empty_of_halfMonomial_eq_zero (mem_evenSubsets.mp hE).2 h0)
  · exact fun h ↦ absurd (empty_mem_evenSubsets G) h

/-- The constant coefficient of `halfSeries G` is `1`: the empty set is the only even
sub-bond-set with at most one bond in each direction. -/
theorem constantCoeff_halfSeries (G : Finset Bond) :
    MvPowerSeries.constantCoeff (halfSeries G) = 1 := by
  rw [halfSeries, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe,
    MvPolynomial.coeff_map, coeff_zero_halfPoly, map_one]

/-- The generating polynomial of even sub-bond-sets is multiplicative over site-disjoint
unions. -/
theorem halfPoly_union {G₁ G₂ : Finset Bond} (h : SiteDisjoint G₁ G₂) :
    halfPoly (G₁ ∪ G₂) = halfPoly G₁ * halfPoly G₂ := by
  have hd := siteDisjoint_disjoint h
  rw [halfPoly, halfPoly, halfPoly, Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun p ↦ p.1 ∪ p.2) (fun E ↦ (E ∩ G₁, E ∩ G₂)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨E₁, E₂⟩ hp
    rw [Finset.mem_product, mem_evenSubsets, mem_evenSubsets] at hp
    exact mem_evenSubsets.mpr ⟨Finset.union_subset_union hp.1.1 hp.2.1,
      (isEvenSet_union_iff (siteDisjoint_mono h hp.1.1 hp.2.1)).mpr ⟨hp.1.2, hp.2.2⟩⟩
  · intro E hE
    rw [mem_evenSubsets] at hE
    have hE' : (E ∩ G₁) ∪ (E ∩ G₂) = E := by
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hE.1]
    have hev := (isEvenSet_union_iff (siteDisjoint_mono h Finset.inter_subset_right
      Finset.inter_subset_right)).mp (hE'.symm ▸ hE.2)
    rw [Finset.mem_product, mem_evenSubsets, mem_evenSubsets]
    exact ⟨⟨Finset.inter_subset_right, hev.1⟩, ⟨Finset.inter_subset_right, hev.2⟩⟩
  · rintro ⟨E₁, E₂⟩ hp
    rw [Finset.mem_product, mem_evenSubsets, mem_evenSubsets] at hp
    have h₁₂ : E₁ ∩ G₂ = ∅ :=
      Finset.disjoint_iff_inter_eq_empty.mp (hd.mono_left hp.1.1)
    have h₂₁ : E₂ ∩ G₁ = ∅ :=
      Finset.disjoint_iff_inter_eq_empty.mp (hd.symm.mono_left hp.2.1)
    simp only [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hp.1.1,
      Finset.inter_eq_left.mpr hp.2.1, h₁₂, h₂₁, Finset.union_empty, Finset.empty_union]
  · intro E hE
    rw [mem_evenSubsets] at hE
    simp only
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hE.1]
  · rintro ⟨E₁, E₂⟩ hp
    rw [Finset.mem_product, mem_evenSubsets, mem_evenSubsets] at hp
    rw [MvPolynomial.monomial_mul_monomial, one_mul,
      halfMonomial_union (hd.mono hp.1.1 hp.2.1) hp.1.2 hp.2.2]

/-- The generating series of even sub-bond-sets is multiplicative over site-disjoint unions. -/
theorem halfSeries_union (G₁ G₂ : Finset Bond) (h : SiteDisjoint G₁ G₂) :
    halfSeries (G₁ ∪ G₂) = halfSeries G₁ * halfSeries G₂ := by
  rw [halfSeries, halfSeries, halfSeries, halfPoly_union h, map_mul, MvPolynomial.coe_mul]

end Ising3D
