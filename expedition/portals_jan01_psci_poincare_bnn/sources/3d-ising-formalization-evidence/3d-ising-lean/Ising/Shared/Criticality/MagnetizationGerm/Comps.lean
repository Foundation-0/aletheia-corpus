import Ising.Shared.Analyticity.Polymers.PolymerSmall
import Ising.Shared.Criticality.Peierls.Separate

/-!
# Low-temperature germ of the magnetization, part 3: connected components of a vertex set

For a simple graph `G` and a finite vertex set `D`, `magGermComps G D` is the family of the
connected components of `D`: the connected subsets of `D` closed under adjacency inside `D`.

* `magGermComps_eq_of_mem`: two components with a common vertex are equal;
* `magGermComps_sep`, `magGermComps_mem_fam`: the components are pairwise separated, so they
  form an admissible polymer family of every region containing `D`;
* `magGermComps_biUnion`, `magGermComps_prod`: they cover `D`, and a product over `D` is the
  product over the components of the products over each component;
* `magGermComps_biUnion_of_sep`: the components of the union of a family of pairwise separated
  connected sets are the members of the family.
-/

namespace Ising3D

variable {V : Type*}

open Classical in
/-- The connected components of a finite vertex set `D` of a graph: the subsets of `D` which
are connected and closed under adjacency inside `D`. -/
noncomputable def magGermComps (G : SimpleGraph V) (D : Finset V) : Finset (Finset V) :=
  D.powerset.filter fun C ↦
    (G.induce (C : Set V)).Connected ∧ ∀ c ∈ C, ∀ d ∈ D, G.Adj c d → d ∈ C

/-- Membership in the family of components. -/
theorem magGerm_mem_comps {G : SimpleGraph V} {D C : Finset V} :
    C ∈ magGermComps G D ↔ C ⊆ D ∧ (G.induce (C : Set V)).Connected ∧
      ∀ c ∈ C, ∀ d ∈ D, G.Adj c d → d ∈ C := by
  simp only [magGermComps, Finset.mem_filter, Finset.mem_powerset]

/-- A connected vertex set is non-empty. -/
theorem magGerm_nonempty_of_connected {G : SimpleGraph V} {C : Finset V}
    (h : (G.induce (C : Set V)).Connected) : C.Nonempty := by
  obtain ⟨⟨a, ha⟩⟩ := h.nonempty
  exact ⟨a, Finset.mem_coe.1 ha⟩

/-- Two components with a common vertex are equal. -/
theorem magGermComps_eq_of_mem {G : SimpleGraph V} {D C C' : Finset V}
    (hC : C ∈ magGermComps G D) (hC' : C' ∈ magGermComps G D) {b : V} (hb : b ∈ C)
    (hb' : b ∈ C') : C = C' := by
  classical
  have key : ∀ {C C' : Finset V}, C ∈ magGermComps G D → C' ∈ magGermComps G D → b ∈ C →
      b ∈ C' → C' ⊆ C := by
    intro C C' hC hC' hb hb'
    obtain ⟨-, -, hclosed⟩ := magGerm_mem_comps.1 hC
    obtain ⟨hCD', hconn', -⟩ := magGerm_mem_comps.1 hC'
    by_contra hsub
    have hne : C ∩ C' ≠ C' := fun h ↦ hsub (h ▸ Finset.inter_subset_left)
    obtain ⟨u, hu, v, hv, hvn, huv⟩ := ottPolymer_exists_adj_of_connected hconn'
      Finset.inter_subset_right ⟨b, Finset.mem_inter.2 ⟨hb, hb'⟩⟩ hne
    exact hvn (Finset.mem_inter.2 ⟨hclosed u (Finset.mem_inter.1 hu).1 v (hCD' hv) huv, hv⟩)
  exact Finset.Subset.antisymm (key hC' hC hb' hb) (key hC hC' hb hb')

/-- Distinct components are separated: they are disjoint and no edge joins them. -/
theorem magGermComps_sep {G : SimpleGraph V} {D C C' : Finset V} (hC : C ∈ magGermComps G D)
    (hC' : C' ∈ magGermComps G D) (hne : C ≠ C') : ottPolymer_sep G C C' := by
  intro u hu v hv
  obtain ⟨-, -, hclosed⟩ := magGerm_mem_comps.1 hC
  obtain ⟨hCD', -, -⟩ := magGerm_mem_comps.1 hC'
  exact ⟨fun h ↦ hne (magGermComps_eq_of_mem hC hC' hu (h ▸ hv)),
    fun h ↦ hne (magGermComps_eq_of_mem hC hC' (hclosed u hu v (hCD' hv) h) hv)⟩

/-- The components of a subset `D` of a region `R` form an admissible polymer family of `R`. -/
theorem magGermComps_mem_fam {G : SimpleGraph V} {D R : Finset V} (hD : D ⊆ R) :
    magGermComps G D ∈ ottPolymer_fam G R := by
  rw [ottPolymer_mem_fam]
  exact ⟨fun C hC ↦ ⟨(magGerm_mem_comps.1 hC).1.trans hD,
    magGerm_nonempty_of_connected (magGerm_mem_comps.1 hC).2.1⟩,
    fun C hC C' hC' hne ↦ magGermComps_sep hC hC' hne⟩

/-- The components cover the vertex set. -/
theorem magGermComps_biUnion [DecidableEq V] (G : SimpleGraph V) (D : Finset V) :
    ((magGermComps G D).biUnion fun C ↦ C) = D := by
  ext b
  simp only [Finset.mem_biUnion]
  constructor
  · rintro ⟨C, hC, hb⟩
    exact (magGerm_mem_comps.1 hC).1 hb
  · intro hb
    obtain ⟨C, hbC, hCD, hconn, hclosed⟩ := peierls_exists_component G D hb
    exact ⟨C, magGerm_mem_comps.2 ⟨hCD, hconn, hclosed⟩, hbC⟩

/-- A product over a vertex set is the product over its components of the products over each
component. -/
theorem magGermComps_prod [DecidableEq V] {K : Type*} [CommMonoid K] (G : SimpleGraph V)
    (D : Finset V) (φ : V → K) :
    ∏ C ∈ magGermComps G D, ∏ b ∈ C, φ b = ∏ b ∈ D, φ b := by
  have hdisj : ((magGermComps G D : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint
      fun C ↦ C := by
    intro C hC C' hC' hne
    rw [Function.onFun, Finset.disjoint_left]
    exact fun b hb hb' ↦ hne (magGermComps_eq_of_mem hC hC' hb hb')
  rw [← Finset.prod_biUnion hdisj, magGermComps_biUnion]

/-- The components of the union of a family of pairwise separated connected sets are the
members of the family. -/
theorem magGermComps_biUnion_of_sep [DecidableEq V] {G : SimpleGraph V}
    {F : Finset (Finset V)} (hconn : ∀ γ ∈ F, (G.induce (γ : Set V)).Connected)
    (hsep : ∀ γ ∈ F, ∀ γ' ∈ F, γ ≠ γ' → ottPolymer_sep G γ γ') :
    magGermComps G (F.biUnion fun γ ↦ γ) = F := by
  have hmem : ∀ γ ∈ F, γ ∈ magGermComps G (F.biUnion fun γ ↦ γ) := by
    intro γ hγ
    refine magGerm_mem_comps.2 ⟨Finset.subset_biUnion_of_mem (fun γ ↦ γ) hγ, hconn γ hγ,
      fun c hc d hd hadj ↦ ?_⟩
    obtain ⟨γ', hγ', hd'⟩ := Finset.mem_biUnion.1 hd
    by_cases h : γ = γ'
    · rw [h]
      exact hd'
    · exact absurd hadj (hsep γ hγ γ' hγ' h c hc d hd').2
  ext C
  constructor
  · intro hC
    obtain ⟨b, hb⟩ := magGerm_nonempty_of_connected (magGerm_mem_comps.1 hC).2.1
    obtain ⟨γ, hγ, hbγ⟩ := Finset.mem_biUnion.1 ((magGerm_mem_comps.1 hC).1 hb)
    rw [magGermComps_eq_of_mem hC (hmem γ hγ) hb hbγ]
    exact hγ
  · exact hmem C

end Ising3D
