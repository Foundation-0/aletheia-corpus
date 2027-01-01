import Ising.Shared.LowTemperature.PolymerExpansion.Gas

/-!
# The polymer decomposition of minus sets (audit entry PM1)

Lines 1103-1111 of `manuscript/ising_obstructions_combined.tex`: a polymer is a nonempty finite
nearest-neighbour connected set of sites with weight `Q^{A(γ)} V^{B(γ)}`; two polymers are
incompatible if they overlap or a nearest-neighbour bond joins them, and a polymer is
incompatible with itself. Every minus set decomposes uniquely into pairwise compatible connected
components, whose boundary counts add; hence `Ξ_L` is exactly the finite hard-core polymer
partition polynomial.

* `combQL_inc_iff`, `combQL_inc_symm`, `combQL_inc_self`: the incompatibility relation.
* `combQL_A_B_biUnion`: `A` and `B` are additive over families of pairwise compatible sets.
* `combQL_decomposition`: the connected components of a finite set `S` of sites are connected
  and pairwise compatible, their union is `S`, `A(S) = Σ A(γ)`, `B(S) = Σ B(γ)`, and they are
  the only family of pairwise compatible connected sets with union `S`.
* `combQL_polymer_bijOn`: `S ↦ {components of S}` is a bijection from the subsets of `Λ_L` onto
  the families of pairwise compatible polymers of `Λ_L`.
* `combQL_Xi_eq_polymerGas`: `Ξ_L = Σ_F ∏_{γ ∈ F} Q^{A(γ)} V^{B(γ)}`, the sum over the families
  of pairwise compatible polymers of `Λ_L`.
* `combQL_ursell_empty`, `combQL_ursell_one`, `combQL_mayerTerm_zero`,
  `combQL_mayerTerm_eq_zero`: `φ` of the empty tuple is `0`, `φ(γ_1) = 1`, and the `n`-th term of
  the connected-graph series `lt:eq:mayer` has no coefficient at `V^m` for `m < 2n` (because
  `B(γ) ≥ 2`), so every fixed `V` coefficient involves finitely many tuple lengths.
-/

set_option autoImplicit false

namespace Ising3D

/-- Adjacency in the nearest-neighbour graph of `ℤ³`: the two sites differ by a unit vector. -/
theorem combQL_cubic_adj {x y : Site} :
    blockRed_cubicGraph.Adj x y ↔ ∃ d : Fin 3, y = x + unitVec d ∨ x = y + unitVec d := by
  have hne : ∀ (v : Site) (d : Fin 3), v ≠ v + unitVec d := by
    intro v d h
    have h1 := congrFun h d
    rw [lowTA_add_unitVec_apply] at h1
    simp at h1
  rw [blockRed_cubicGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, ⟨d, h⟩ | ⟨d, h⟩⟩
    · exact ⟨d, Or.inl h⟩
    · exact ⟨d, Or.inr h⟩
  · rintro ⟨d, h | h⟩
    · exact ⟨h ▸ hne x d, Or.inl ⟨d, h⟩⟩
    · exact ⟨fun e ↦ hne y d (e ▸ h), Or.inr ⟨d, h⟩⟩

/-- Two finite sets of sites are incompatible iff they overlap or a nearest-neighbour bond
joins them. -/
theorem combQL_inc_iff {γ γ' : Finset Site} :
    combQL_inc γ γ' ↔ ∃ u ∈ γ, ∃ v ∈ γ',
      u = v ∨ ∃ d : Fin 3, v = u + unitVec d ∨ u = v + unitVec d := by
  unfold combQL_inc ottPolymer_sep
  constructor
  · intro h
    by_contra hc
    exact h fun u hu v hv ↦ ⟨fun e ↦ hc ⟨u, hu, v, hv, Or.inl e⟩,
      fun hadj ↦ hc ⟨u, hu, v, hv, Or.inr (combQL_cubic_adj.1 hadj)⟩⟩
  · rintro ⟨u, hu, v, hv, h | h⟩ hsep
    · exact (hsep u hu v hv).1 h
    · exact (hsep u hu v hv).2 (combQL_cubic_adj.2 h)

/-- Incompatibility is symmetric. -/
theorem combQL_inc_symm {γ γ' : Finset Site} (h : combQL_inc γ γ') : combQL_inc γ' γ :=
  fun hsep ↦ h (ottPolymer_sep_symm hsep)

/-- A polymer (any nonempty set of sites) is incompatible with itself. -/
theorem combQL_inc_self {γ : Finset Site} (hγ : γ.Nonempty) : combQL_inc γ γ := by
  obtain ⟨v, hv⟩ := hγ
  exact fun hsep ↦ (hsep v hv v hv).1 rfl

/-- Membership in the set of polymers of `Λ_L`. -/
theorem combQL_mem_polymers {L : ℕ} {γ : Finset Site} :
    γ ∈ combQL_polymers L ↔
      γ ⊆ lowT_cube L ∧ (blockRed_cubicGraph.induce (γ : Set Site)).Connected := by
  simp only [combQL_polymers, Finset.mem_filter, Finset.mem_powerset]

/-- **Boundary counts add.** For a family of pairwise compatible finite sets of sites,
`A(⋃ γ) = Σ A(γ)` and `B(⋃ γ) = Σ B(γ)`. -/
theorem combQL_A_B_biUnion (F : Finset (Finset Site))
    (hsep : ∀ γ ∈ F, ∀ γ' ∈ F, γ ≠ γ' → ¬combQL_inc γ γ') :
    lowT_A (F.biUnion fun γ ↦ γ) = ∑ γ ∈ F, lowT_A γ ∧
      lowT_B (F.biUnion fun γ ↦ γ) = ∑ γ ∈ F, lowT_B γ := by
  induction F using Finset.induction_on with
  | empty =>
    simp only [Finset.biUnion_empty, Finset.sum_empty]
    exact (lowT_A_B_bounds ∅).1 rfl
  | insert γ F hγ ih =>
    have ih' := ih fun a ha b hb ↦
      hsep a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb)
    have hs : ∀ γ' ∈ F, ottPolymer_sep blockRed_cubicGraph γ γ' := fun γ' hγ' ↦
      not_not.1 (hsep γ (Finset.mem_insert_self _ _) γ' (Finset.mem_insert_of_mem hγ')
        fun h ↦ hγ (h ▸ hγ'))
    have hd : Disjoint γ (F.biUnion fun γ ↦ γ) := by
      rw [Finset.disjoint_left]
      intro v hv hv'
      obtain ⟨γ', hγ', hvγ'⟩ := Finset.mem_biUnion.1 hv'
      exact (hs γ' hγ' v hv v hvγ').1 rfl
    have hbond : ∀ (v : Site) (j : Fin 3),
        ¬(v ∈ γ ∧ v + unitVec j ∈ F.biUnion fun γ ↦ γ) ∧
          ¬(v ∈ (F.biUnion fun γ ↦ γ) ∧ v + unitVec j ∈ γ) := by
      intro v j
      constructor
      · rintro ⟨hv, hv'⟩
        obtain ⟨γ', hγ', hvγ'⟩ := Finset.mem_biUnion.1 hv'
        exact (hs γ' hγ' v hv _ hvγ').2 (combQL_cubic_adj.2 ⟨j, Or.inl rfl⟩)
      · rintro ⟨hv', hv⟩
        obtain ⟨γ', hγ', hvγ'⟩ := Finset.mem_biUnion.1 hv'
        exact (hs γ' hγ' _ hv v hvγ').2 (combQL_cubic_adj.2 ⟨j, Or.inr rfl⟩)
    rw [Finset.biUnion_insert, Finset.sum_insert hγ, Finset.sum_insert hγ,
      lowTM_A_union hd hbond, lowTM_B_union hd hbond, ih'.1, ih'.2]
    exact ⟨rfl, rfl⟩

/-- **Unique decomposition of a minus set into polymers** (l.1109). The nearest-neighbour
connected components of a finite set `S` of sites are connected, pairwise compatible, their
union is `S` and their boundary counts add; and every family of pairwise compatible connected
sets with union `S` is the family of the components of `S`. -/
theorem combQL_decomposition (S : Finset Site) :
    (∀ γ ∈ magGermComps blockRed_cubicGraph S,
        (blockRed_cubicGraph.induce (γ : Set Site)).Connected) ∧
      (∀ γ ∈ magGermComps blockRed_cubicGraph S, ∀ γ' ∈ magGermComps blockRed_cubicGraph S,
        γ ≠ γ' → ¬combQL_inc γ γ') ∧
      ((magGermComps blockRed_cubicGraph S).biUnion fun γ ↦ γ) = S ∧
      lowT_A S = ∑ γ ∈ magGermComps blockRed_cubicGraph S, lowT_A γ ∧
      lowT_B S = ∑ γ ∈ magGermComps blockRed_cubicGraph S, lowT_B γ ∧
      ∀ F : Finset (Finset Site),
        (∀ γ ∈ F, (blockRed_cubicGraph.induce (γ : Set Site)).Connected) →
        (∀ γ ∈ F, ∀ γ' ∈ F, γ ≠ γ' → ¬combQL_inc γ γ') → (F.biUnion fun γ ↦ γ) = S →
        F = magGermComps blockRed_cubicGraph S := by
  have hsep : ∀ γ ∈ magGermComps blockRed_cubicGraph S,
      ∀ γ' ∈ magGermComps blockRed_cubicGraph S, γ ≠ γ' → ¬combQL_inc γ γ' :=
    fun γ hγ γ' hγ' hne ↦ not_not.2 (magGermComps_sep hγ hγ' hne)
  have hU := magGermComps_biUnion blockRed_cubicGraph S
  have hAB := combQL_A_B_biUnion _ hsep
  rw [hU] at hAB
  refine ⟨fun γ hγ ↦ (magGerm_mem_comps.1 hγ).2.1, hsep, hU, hAB.1, hAB.2, ?_⟩
  intro F hconn hF hFS
  rw [← hFS]
  exact (magGermComps_biUnion_of_sep hconn fun γ hγ γ' hγ' hne ↦
    not_not.1 (hF γ hγ γ' hγ' hne)).symm

/-- The subsets of `Λ_L` contain the components of their members. -/
theorem combQL_cube_comps_mem (L : ℕ) : ∀ D ∈ (lowT_cube L).powerset,
    ∀ C ∈ magGermComps blockRed_cubicGraph D, C ∈ (lowT_cube L).powerset :=
  fun _ hD _ hC ↦ Finset.mem_powerset.2
    ((magGerm_mem_comps.1 hC).1.trans (Finset.mem_powerset.1 hD))

/-- The subsets of `Λ_L` contain the unions of their families. -/
theorem combQL_cube_biUnion_mem (L : ℕ) : ∀ F : Finset (Finset Site),
    (∀ γ ∈ F, γ ∈ (lowT_cube L).powerset ∧
      (blockRed_cubicGraph.induce (γ : Set Site)).Connected) →
    (∀ γ ∈ F, ∀ γ' ∈ F, γ ≠ γ' → ottPolymer_sep blockRed_cubicGraph γ γ') →
    (F.biUnion fun γ ↦ γ) ∈ (lowT_cube L).powerset :=
  fun _ hF _ ↦ Finset.mem_powerset.2
    (Finset.biUnion_subset.2 fun γ hγ ↦ Finset.mem_powerset.1 (hF γ hγ).1)

/-- **The polymer representation is a bijection.** `S ↦ {connected components of S}` maps the
subsets of `Λ_L` bijectively onto the families of pairwise compatible polymers of `Λ_L`. -/
theorem combQL_polymer_bijOn (L : ℕ) :
    Set.BijOn (magGermComps blockRed_cubicGraph)
      ((lowT_cube L).powerset : Set (Finset Site))
      (combQL_gasFam combQL_inc (combQL_polymers L) : Set (Finset (Finset Site))) :=
  combQL_comps_bijOn blockRed_cubicGraph (lowT_cube L).powerset (combQL_cube_comps_mem L)
    (combQL_cube_biUnion_mem L)

/-- **`Ξ_L` is the hard-core polymer partition polynomial** (l.1109-1111):
`Ξ_L(Q, V) = Σ_F ∏_{γ ∈ F} Q^{A(γ)} V^{B(γ)}`, the sum over the families `F` of pairwise
compatible polymers of `Λ_L`. -/
theorem combQL_Xi_eq_polymerGas (L : ℕ) :
    lowT_Xi L = combQL_gasXi combQL_inc combQL_polyWeight (combQL_polymers L) := by
  have h := combQL_gasXi_comps blockRed_cubicGraph (lowT_cube L).powerset
    (combQL_cube_comps_mem L) (combQL_cube_biUnion_mem L) combQL_polyWeight
  rw [show combQL_gasXi combQL_inc combQL_polyWeight (combQL_polymers L) = _ from h, lowT_Xi]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  obtain ⟨-, -, -, hA, hB, -⟩ := combQL_decomposition S
  simp only [combQL_polyWeight]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, ← hA,
    ← hB]

/-! ### The Ursell function and the terms of the connected-graph series -/

/-- The Ursell function of the empty tuple vanishes (there is no connected graph on the empty
vertex set), so the series `lt:eq:mayer` starts at `n = 1`. -/
theorem combQL_ursell_empty {P : Type*} (inc : P → P → Prop) (γ : Fin 0 → P) :
    combQL_ursell inc γ = 0 := by
  have h : blockRed_connGraphs 0 = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun H hH ↦ ?_
    simp only [blockRed_connGraphs, Finset.mem_filter] at hH
    exact hH.2.nonempty.elim Fin.elim0
  rw [combQL_ursell, h, Finset.sum_empty]

/-- `φ(γ_1) = 1` (l.1117): the only graph on one vertex is connected and has no edge. -/
theorem combQL_ursell_one {P : Type*} (inc : P → P → Prop) (γ : Fin 1 → P) :
    combQL_ursell inc γ = 1 := by
  have h : blockRed_connGraphs 1 = {⊥} := by
    ext H
    simp only [blockRed_connGraphs, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · intro _
      ext a b
      simp [Subsingleton.elim a b]
    · rintro rfl
      exact ⟨SimpleGraph.Preconnected.of_subsingleton⟩
  rw [combQL_ursell, h, Finset.sum_singleton]
  simp

/-- The term `n = 0` of the connected-graph series vanishes. -/
theorem combQL_mayerTerm_zero (L : ℕ) (e : Fin 2 →₀ ℕ) : combQL_mayerTerm L 0 e = 0 := by
  rw [combQL_mayerTerm, Finset.sum_eq_zero fun γ _ ↦ ?_, mul_zero]
  rw [combQL_ursell_empty, Int.cast_zero]

/-- **Every fixed `V` coefficient involves finitely many tuple lengths** (l.1127): since
`B(γ) ≥ 2` for every polymer, an `n`-tuple of polymers has `Σ_i B(γ_i) ≥ 2n`, so the `n`-th term
of the connected-graph series has no coefficient at `V^m` with `m < 2n`. -/
theorem combQL_mayerTerm_eq_zero {L n : ℕ} {e : Fin 2 →₀ ℕ} (h : e 1 < 2 * n) :
    combQL_mayerTerm L n e = 0 := by
  classical
  have hempty : (Fintype.piFinset fun _ : Fin n ↦ combQL_polymers L).filter
      (fun γ ↦ ∑ i, lowTM_expo (γ i) = e) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro γ hγ he
    have hB : ∀ i, 2 ≤ lowT_B (γ i) := fun i ↦
      ((lowT_A_B_bounds (γ i)).2 (magGerm_nonempty_of_connected
        (combQL_mem_polymers.1 (Fintype.mem_piFinset.1 hγ i)).2)).2
    have h1 : e 1 = ∑ i, lowT_B (γ i) := by
      rw [← he, Finsupp.finsetSum_apply]
      simp
    have h2 : 2 * n ≤ ∑ i : Fin n, lowT_B (γ i) := by
      calc 2 * n = ∑ _i : Fin n, 2 := by simp [mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun i _ ↦ hB i
    omega
  rw [combQL_mayerTerm]
  convert mul_zero _
  convert Finset.sum_empty

end Ising3D
