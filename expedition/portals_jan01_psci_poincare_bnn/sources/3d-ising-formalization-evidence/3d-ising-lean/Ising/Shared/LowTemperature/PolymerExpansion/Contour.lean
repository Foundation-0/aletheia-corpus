import Ising.Shared.LowTemperature.PolymerExpansion.Gas

/-!
# The gas of boundary contours with vertex adjacency (audit entries CT2, CT3)

Lines 1257-1267 of `manuscript/ising_obstructions_combined.tex`. Plaquettes are adjacent when
they share a dual vertex (`combQL_plaqGraph`), a contour is a connected set of plaquettes with
the even-edge condition (`combQL_isContour`), and the contours of `Λ_L` are those with filling
in `Λ_L` (`combQL_contours L`, see `combQL_mem_contours`).

* **CT2** (`combQL_contour_bijOn`, `combQL_contour_exists_unique`): the map sending `S ⊆ Λ_L`
  to the vertex-connected components of its complete boundary is a bijection onto the families
  of pairwise vertex-disjoint contours with fillings in `Λ_L`; the inverse sends a family to
  the unique `S ⊆ Λ_L` whose complete boundary is the union of the family (the symmetric
  difference of the fillings, `combQL_exists_filling_biUnion`). Each component satisfies the
  even-edge condition (`combQL_evenEdges_of_closed`) and has its filling in `Λ_L`
  (`combQL_comps_bdry_mem`).
* **CT3** (`combQL_Xi_eq_contourGas`, `combQL_aeval_Xi_eq_contourGas`): `Ξ_L` is exactly the
  hard-core gas of these contours with activity `w(γ) = Q^{n_x/2} V^{(n_y + n_z)/2}`; each
  `n_i(γ)` is even for a set of plaquettes with a finite filling
  (`combQL_dirCount_bdry_even`), so the activity is a genuine monomial of total degree `n/2`,
  and on `|Q|, |V| ≤ ρ` its modulus is at most `ρ^{n/2}` (`combQL_norm_contourAct_le`).

The library's earlier contour gas (`lowTA_cXi_eq`, `LowTAnContour.lean`) uses the coarser
proximity adjacency `peierlsGraph`; the filling lemmas `lowTA_fill_exists` and
`lowTA_cut_injective` proved there are reused here.
-/

set_option autoImplicit false

namespace Ising3D

/-! ### Boundaries -/

/-- Membership in the complete boundary: exactly one end of the bond lies in `S`. -/
theorem combQL_mem_bdry {S : Finset Site} {b : Site × Fin 3} :
    b ∈ combQL_bdry S ↔ ¬(b.1 ∈ S ↔ b.1 + unitVec b.2 ∈ S) := by
  obtain ⟨v, i⟩ := b
  simp only [combQL_bdry, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Prod.mk.injEq]
  constructor
  · rintro ⟨j, w, hw, rfl, rfl⟩
    exact lowTM_mem_bdry.1 hw
  · intro h
    exact ⟨i, v, lowTM_mem_bdry.2 h, rfl, rfl⟩

/-- For `T ⊆ Λ_L` the edge boundary inside the ambient cube `[-(L+2), L+2]³` is the complete
boundary. -/
theorem combQL_cut_eq_bdry {L : ℕ} {T : Finset Site} (hT : T ⊆ lowT_cube L) :
    peierlsCut (cube (L + 2)) T = combQL_bdry T := by
  ext b
  rw [mem_peierlsCut, combQL_mem_bdry]
  constructor
  · exact fun h ↦ h.2
  · intro h
    refine ⟨lowTA_R_subset_bonds L (lowTA_mem_R.2 ?_), h⟩
    by_cases hb : b.1 ∈ T
    · exact Or.inl (hT hb)
    · exact Or.inr (hT (by tauto))

/-- The complete boundary of a symmetric difference is the symmetric difference of the complete
boundaries. -/
theorem combQL_bdry_symmDiff (S T : Finset Site) :
    combQL_bdry (symmDiff S T) = symmDiff (combQL_bdry S) (combQL_bdry T) := by
  ext b
  simp only [combQL_mem_bdry, Finset.mem_symmDiff]
  tauto

/-- A subset of `Λ_L` is determined by its complete boundary. -/
theorem combQL_bdry_injOn (L : ℕ) :
    Set.InjOn combQL_bdry ((lowT_cube L).powerset : Set (Finset Site)) := by
  intro S hS T hT h
  have hS' := Finset.mem_powerset.1 (Finset.mem_coe.1 hS)
  have hT' := Finset.mem_powerset.1 (Finset.mem_coe.1 hT)
  refine lowTA_cut_injective hS' hT' ?_
  rw [combQL_cut_eq_bdry hS', combQL_cut_eq_bdry hT']
  exact h

/-- **Complete boundaries satisfy the even-edge condition.** -/
theorem combQL_evenEdges_bdry (S : Finset Site) : combQL_evenEdges (combQL_bdry S) := by
  intro y d d' _
  have key : ∀ b : Site × Fin 3, peierlsInd (combQL_bdry S) b =
      (if b.1 ∈ S then (1 : ZMod 2) else 0) + if b.1 + unitVec b.2 ∈ S then 1 else 0 := by
    intro b
    by_cases c1 : b.1 ∈ S <;> by_cases c2 : b.1 + unitVec b.2 ∈ S <;>
      simp [peierlsInd, combQL_mem_bdry, c1, c2, peierls_two_eq_zero, one_add_one_eq_two]
  rw [key, key, key, key]
  simp only [add_right_comm y (unitVec d') (unitVec d)]
  linear_combination ((if y ∈ S then (1 : ZMod 2) else 0) +
    (if y + unitVec d ∈ S then (1 : ZMod 2) else 0) +
    (if y + unitVec d' ∈ S then (1 : ZMod 2) else 0) +
    (if y + unitVec d + unitVec d' ∈ S then (1 : ZMod 2) else 0)) * peierls_two_eq_zero

/-! ### Vertex adjacency -/

/-- Membership in the set of dual vertices of a plaquette. -/
theorem combQL_mem_corners {b : Site × Fin 3} {c : Site} :
    c ∈ combQL_corners b ↔
      ∀ j : Fin 3, (j = b.2 → c j = b.1 j) ∧ (j ≠ b.2 → c j = b.1 j - 1 ∨ c j = b.1 j) := by
  simp only [combQL_corners, Fintype.mem_piFinset]
  refine forall_congr' fun j ↦ ?_
  by_cases h : j = b.2
  · simp [h]
  · simp [h]

/-- Adjacency for vertex adjacency: distinct plaquettes with a common dual vertex. -/
theorem combQL_plaqGraph_adj {b b' : Site × Fin 3} :
    combQL_plaqGraph.Adj b b' ↔ b ≠ b' ∧ ∃ c, c ∈ combQL_corners b ∧ c ∈ combQL_corners b' := by
  rw [combQL_plaqGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨h, ⟨c, h1, h2⟩ | ⟨c, h1, h2⟩⟩
    · exact ⟨h, c, h1, h2⟩
    · exact ⟨h, c, h2, h1⟩
  · rintro ⟨h, c, h1, h2⟩
    exact ⟨h, Or.inl ⟨c, h1, h2⟩⟩

/-- The four bonds of the elementary square `(y; d, d')` have the dual vertex `y` in common. -/
theorem combQL_mem_corners_of_square (y : Site) {d d' : Fin 3} (hdd' : d ≠ d') :
    ∀ b ∈ ({(y, d), (y, d'), (y + unitVec d', d), (y + unitVec d, d')} :
      Finset (Site × Fin 3)), y ∈ combQL_corners b := by
  intro b hb
  simp only [Finset.mem_insert, Finset.mem_singleton] at hb
  rw [combQL_mem_corners]
  rcases hb with rfl | rfl | rfl | rfl
  · exact fun j ↦ ⟨fun _ ↦ rfl, fun _ ↦ Or.inr rfl⟩
  · exact fun j ↦ ⟨fun _ ↦ rfl, fun _ ↦ Or.inr rfl⟩
  · intro j
    simp only [lowTA_add_unitVec_apply]
    constructor
    · intro hj
      rw [hj]
      simp [hdd']
    · intro _
      split_ifs <;> omega
  · intro j
    simp only [lowTA_add_unitVec_apply]
    constructor
    · intro hj
      rw [hj]
      simp [Ne.symm hdd']
    · intro _
      split_ifs <;> omega

/-- Two bonds of a common elementary square are equal or share a dual vertex. -/
theorem combQL_plaqGraph_adj_of_square (y : Site) {d d' : Fin 3} (hdd' : d ≠ d') :
    ∀ b ∈ ({(y, d), (y, d'), (y + unitVec d', d), (y + unitVec d, d')} :
        Finset (Site × Fin 3)),
      ∀ b' ∈ ({(y, d), (y, d'), (y + unitVec d', d), (y + unitVec d, d')} :
        Finset (Site × Fin 3)), b = b' ∨ combQL_plaqGraph.Adj b b' := by
  intro b hb b' hb'
  by_cases hne : b = b'
  · exact Or.inl hne
  · exact Or.inr (combQL_plaqGraph_adj.2 ⟨hne, y, combQL_mem_corners_of_square y hdd' b hb,
      combQL_mem_corners_of_square y hdd' b' hb'⟩)

/-- **Components are even** (l.1261): a subset of a set of plaquettes with the even-edge
condition which is closed under vertex adjacency inside it satisfies the even-edge condition,
because all plaquettes incident to a dual edge belong to the same component. -/
theorem combQL_evenEdges_of_closed {D C : Finset (Site × Fin 3)} (hD : combQL_evenEdges D)
    (hCD : C ⊆ D) (hclosed : ∀ c ∈ C, ∀ d ∈ D, combQL_plaqGraph.Adj c d → d ∈ C) :
    combQL_evenEdges C := by
  intro y d d' hdd'
  have hD' := hD y d d' hdd'
  have hadj := combQL_plaqGraph_adj_of_square y hdd'
  by_cases hex : ∃ b ∈ ({(y, d), (y, d'), (y + unitVec d', d), (y + unitVec d, d')} :
      Finset (Site × Fin 3)), b ∈ C
  · obtain ⟨b, hb, hbC⟩ := hex
    have heq : ∀ b' ∈ ({(y, d), (y, d'), (y + unitVec d', d), (y + unitVec d, d')} :
        Finset (Site × Fin 3)), peierlsInd C b' = peierlsInd D b' := by
      intro b' hb'
      by_cases hb'D : b' ∈ D
      · have hb'C : b' ∈ C := by
          rcases hadj b hb b' hb' with rfl | h
          · exact hbC
          · exact hclosed b hbC b' hb'D h
        simp [peierlsInd, hb'C, hb'D]
      · have hb'C : b' ∉ C := fun h ↦ hb'D (hCD h)
        simp [peierlsInd, hb'C, hb'D]
    rw [heq _ (by simp), heq _ (by simp), heq _ (by simp), heq _ (by simp)]
    exact hD'
  · push Not at hex
    rw [peierlsInd_of_notMem (hex _ (by simp)), peierlsInd_of_notMem (hex _ (by simp)),
      peierlsInd_of_notMem (hex _ (by simp)), peierlsInd_of_notMem (hex _ (by simp))]
    simp

/-- Sharing a dual vertex is symmetric. -/
theorem combQL_touch_symm {γ γ' : Finset (Site × Fin 3)} (h : combQL_touch γ γ') :
    combQL_touch γ' γ :=
  fun hsep ↦ h (ottPolymer_sep_symm hsep)

/-- A nonempty set of plaquettes shares a dual vertex with itself. -/
theorem combQL_touch_self {γ : Finset (Site × Fin 3)} (hγ : γ.Nonempty) : combQL_touch γ γ := by
  obtain ⟨b, hb⟩ := hγ
  exact fun hsep ↦ (hsep b hb b hb).1 rfl

/-- Two sets of plaquettes are incompatible iff a plaquette of the first and a plaquette of the
second have a common dual vertex. -/
theorem combQL_touch_iff {γ γ' : Finset (Site × Fin 3)} :
    combQL_touch γ γ' ↔
      ∃ b ∈ γ, ∃ b' ∈ γ', ∃ c, c ∈ combQL_corners b ∧ c ∈ combQL_corners b' := by
  have hself : ∀ b : Site × Fin 3, b.1 ∈ combQL_corners b := fun b ↦
    combQL_mem_corners.2 fun j ↦ ⟨fun _ ↦ rfl, fun _ ↦ Or.inr rfl⟩
  unfold combQL_touch ottPolymer_sep
  constructor
  · intro h
    by_contra hc
    refine h fun b hb b' hb' ↦ ⟨fun e ↦ hc ⟨b, hb, b', hb', b.1, hself b, e ▸ hself b⟩,
      fun hadj ↦ ?_⟩
    obtain ⟨-, c, h1, h2⟩ := combQL_plaqGraph_adj.1 hadj
    exact hc ⟨b, hb, b', hb', c, h1, h2⟩
  · rintro ⟨b, hb, b', hb', c, h1, h2⟩ hsep
    by_cases e : b = b'
    · exact (hsep b hb b' hb').1 e
    · exact (hsep b hb b' hb').2 (combQL_plaqGraph_adj.2 ⟨e, c, h1, h2⟩)

/-! ### Fillings in the cube -/

/-- **Each component has its filling in `Λ_L`** (l.1261): the vertex-connected components of
the complete boundary of `S ⊆ Λ_L` are complete boundaries of subsets of `Λ_L`. -/
theorem combQL_comps_bdry_mem (L : ℕ) : ∀ D ∈ (lowT_cube L).powerset.image combQL_bdry,
    ∀ C ∈ magGermComps combQL_plaqGraph D, C ∈ (lowT_cube L).powerset.image combQL_bdry := by
  intro D hD C hC
  obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hD
  rw [Finset.mem_powerset] at hS
  obtain ⟨hsub, -, hclosed⟩ := magGerm_mem_comps.1 hC
  have heven := combQL_evenEdges_of_closed (combQL_evenEdges_bdry S) hsub hclosed
  have hR : C ⊆ lowTA_R L := by
    refine hsub.trans ?_
    rw [← combQL_cut_eq_bdry hS]
    exact lowTA_cut_subset_R hS
  obtain ⟨T, hT, hcut⟩ := lowTA_fill_exists L C hR fun y d d' hdd' _ _ _ _ ↦ heven y d d' hdd'
  rw [combQL_cut_eq_bdry hT] at hcut
  exact Finset.mem_image.2 ⟨T, Finset.mem_powerset.2 hT, hcut⟩

/-- **The union of pairwise disjoint boundaries is a boundary** (l.1261): a family of pairwise
disjoint complete boundaries of subsets of `Λ_L` has as its union the complete boundary of a
subset of `Λ_L`, the symmetric difference of the fillings. -/
theorem combQL_exists_filling_biUnion (L : ℕ) (F : Finset (Finset (Site × Fin 3)))
    (hF : ∀ γ ∈ F, ∃ T ⊆ lowT_cube L, combQL_bdry T = γ)
    (hdisj : ∀ γ ∈ F, ∀ γ' ∈ F, γ ≠ γ' → Disjoint γ γ') :
    ∃ T ⊆ lowT_cube L, combQL_bdry T = F.biUnion fun γ ↦ γ := by
  induction F using Finset.induction_on with
  | empty =>
    refine ⟨∅, Finset.empty_subset _, ?_⟩
    ext b
    simp [combQL_mem_bdry]
  | insert γ F hγ ih =>
    obtain ⟨T', hT', hT'b⟩ := ih (fun a ha ↦ hF a (Finset.mem_insert_of_mem ha))
      fun a ha b hb ↦ hdisj a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb)
    obtain ⟨T, hT, hTb⟩ := hF γ (Finset.mem_insert_self _ _)
    have hd : Disjoint γ (F.biUnion fun γ ↦ γ) := by
      rw [Finset.disjoint_biUnion_right]
      exact fun γ' hγ' ↦ hdisj γ (Finset.mem_insert_self _ _) γ' (Finset.mem_insert_of_mem hγ')
        fun h ↦ hγ (h ▸ hγ')
    refine ⟨symmDiff T T', ?_, ?_⟩
    · intro v hv
      rcases Finset.mem_symmDiff.1 hv with h | h
      · exact hT h.1
      · exact hT' h.1
    · rw [combQL_bdry_symmDiff, hTb, hT'b, Finset.biUnion_insert]
      ext b
      have hdb : b ∈ γ → b ∉ F.biUnion fun γ ↦ γ := fun h ↦ Finset.disjoint_left.1 hd h
      simp only [Finset.mem_symmDiff, Finset.mem_union]
      tauto

/-- The class of complete boundaries of subsets of `Λ_L` contains the union of every family of
pairwise vertex-disjoint members. -/
theorem combQL_bdry_biUnion_mem (L : ℕ) : ∀ F : Finset (Finset (Site × Fin 3)),
    (∀ γ ∈ F, γ ∈ (lowT_cube L).powerset.image combQL_bdry ∧
      (combQL_plaqGraph.induce (γ : Set (Site × Fin 3))).Connected) →
    (∀ γ ∈ F, ∀ γ' ∈ F, γ ≠ γ' → ottPolymer_sep combQL_plaqGraph γ γ') →
    (F.biUnion fun γ ↦ γ) ∈ (lowT_cube L).powerset.image combQL_bdry := by
  intro F hF hsep
  obtain ⟨T, hT, hTb⟩ := combQL_exists_filling_biUnion L F
    (fun γ hγ ↦ by
      obtain ⟨T, hT, hTb⟩ := Finset.mem_image.1 (hF γ hγ).1
      exact ⟨T, Finset.mem_powerset.1 hT, hTb⟩)
    fun γ hγ γ' hγ' hne ↦ Finset.disjoint_left.2 fun b hb hb' ↦
      (hsep γ hγ γ' hγ' hne b hb b hb').1 rfl
  exact Finset.mem_image.2 ⟨T, Finset.mem_powerset.2 hT, hTb⟩

/-- **The contours of `Λ_L`** are the contours (connected for vertex adjacency, with the
even-edge condition) having a filling in `Λ_L`. -/
theorem combQL_mem_contours {L : ℕ} {γ : Finset (Site × Fin 3)} :
    γ ∈ combQL_contours L ↔ combQL_isContour γ ∧ ∃ T ⊆ lowT_cube L, combQL_bdry T = γ := by
  simp only [combQL_contours, Finset.mem_filter, Finset.mem_image, Finset.mem_powerset,
    combQL_isContour]
  constructor
  · rintro ⟨⟨T, hT, rfl⟩, hconn⟩
    exact ⟨⟨hconn, combQL_evenEdges_bdry T⟩, T, hT, rfl⟩
  · rintro ⟨⟨hconn, -⟩, T, hT, rfl⟩
    exact ⟨⟨T, hT, rfl⟩, hconn⟩

/-! ### CT2: the bijection -/

/-- **CT2** (l.1261). The map sending `S ⊆ Λ_L` to the family of the vertex-connected
components of its complete dual boundary is a bijection from the subsets of `Λ_L` onto the
families of pairwise vertex-disjoint contours with fillings in `Λ_L`. -/
theorem combQL_contour_bijOn (L : ℕ) :
    Set.BijOn (fun S ↦ magGermComps combQL_plaqGraph (combQL_bdry S))
      ((lowT_cube L).powerset : Set (Finset Site))
      (combQL_gasFam combQL_touch (combQL_contours L) :
        Set (Finset (Finset (Site × Fin 3)))) := by
  have h1 : Set.BijOn combQL_bdry ((lowT_cube L).powerset : Set (Finset Site))
      (((lowT_cube L).powerset.image combQL_bdry : Finset (Finset (Site × Fin 3))) :
        Set (Finset (Site × Fin 3))) := by
    refine ⟨fun S hS ↦ Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_coe.1 hS)),
      combQL_bdry_injOn L, fun D hD ↦ ?_⟩
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hD)
    exact ⟨S, Finset.mem_coe.2 hS, rfl⟩
  exact (combQL_comps_bijOn combQL_plaqGraph _ (combQL_comps_bdry_mem L)
    (combQL_bdry_biUnion_mem L)).comp h1

/-- **CT2, the inverse map** (l.1261). Pairwise vertex-disjoint contours with fillings in `Λ_L`
determine exactly one set `S ⊆ Λ_L` whose complete boundary is their union; the components of
that boundary are the given contours. -/
theorem combQL_contour_exists_unique (L : ℕ) (F : Finset (Finset (Site × Fin 3)))
    (hF : F ∈ combQL_gasFam combQL_touch (combQL_contours L)) :
    ∃! S : Finset Site, S ⊆ lowT_cube L ∧ combQL_bdry S = (F.biUnion fun γ ↦ γ) ∧
      magGermComps combQL_plaqGraph (combQL_bdry S) = F := by
  obtain ⟨S, hS, hSF⟩ := (combQL_contour_bijOn L).surjOn (Finset.mem_coe.2 hF)
  have hS' := Finset.mem_powerset.1 (Finset.mem_coe.1 hS)
  have hSF' : magGermComps combQL_plaqGraph (combQL_bdry S) = F := hSF
  have hU : combQL_bdry S = F.biUnion fun γ ↦ γ := by
    rw [← hSF', magGermComps_biUnion]
  refine ⟨S, ⟨hS', hU, hSF'⟩, fun S' hS' ↦ ?_⟩
  exact combQL_bdry_injOn L (Finset.mem_coe.2 (Finset.mem_powerset.2 hS'.1)) hS
    (hS'.2.1.trans hU.symm)

/-! ### CT3: activities -/

/-- The plaquettes of the complete boundary of `T` perpendicular to `i` are the bonds of the
directional boundary `∂_i T`: `n_i(∂T) = |∂_i T|`. -/
theorem combQL_dirCount_bdry (i : Fin 3) (T : Finset Site) :
    combQL_dirCount i (combQL_bdry T) = (lowT_bdry i T).card := by
  have h : (combQL_bdry T).filter (fun b ↦ b.2 = i) = (lowT_bdry i T).image fun v ↦ (v, i) := by
    ext ⟨v, j⟩
    simp only [Finset.mem_filter, combQL_mem_bdry, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨v, lowTM_mem_bdry.2 h, rfl, rfl⟩
    · rintro ⟨w, hw, rfl, rfl⟩
      exact ⟨lowTM_mem_bdry.1 hw, rfl⟩
  rw [combQL_dirCount, h, Finset.card_image_of_injective _ fun a b hab ↦ (Prod.mk.inj hab).1]

/-- **Each `n_i` is even** (l.1267): for a set of plaquettes with a finite filling `T`, the
number of plaquettes perpendicular to `i` is even (each occupied interval of `T` on a line in
direction `i` has two ends). -/
theorem combQL_dirCount_bdry_even (i : Fin 3) (T : Finset Site) :
    Even (combQL_dirCount i (combQL_bdry T)) := by
  rw [combQL_dirCount_bdry]
  exact lowT_bdry_card_even i T

/-- Each `n_i(γ)` is even for a contour `γ` of `Λ_L`. -/
theorem combQL_dirCount_even {L : ℕ} {γ : Finset (Site × Fin 3)} (hγ : γ ∈ combQL_contours L)
    (i : Fin 3) : Even (combQL_dirCount i γ) := by
  obtain ⟨-, T, -, rfl⟩ := combQL_mem_contours.1 hγ
  exact combQL_dirCount_bdry_even i T

/-- `n = n_x + n_y + n_z`. -/
theorem combQL_card_eq_dirCount (γ : Finset (Site × Fin 3)) :
    γ.card = combQL_dirCount 0 γ + combQL_dirCount 1 γ + combQL_dirCount 2 γ := by
  have h := Finset.card_eq_sum_card_fiberwise (s := γ) (t := Finset.univ)
    (f := fun b : Site × Fin 3 ↦ b.2) fun _ _ ↦ Finset.mem_coe.2 (Finset.mem_univ _)
  rw [Fin.sum_univ_three] at h
  exact h

/-- A sum over a set of plaquettes is the sum over its components of the sums over each
component. -/
theorem combQL_comps_sum {V M : Type*} [DecidableEq V] [AddCommMonoid M] (G : SimpleGraph V)
    (D : Finset V) (f : V → M) : ∑ C ∈ magGermComps G D, ∑ b ∈ C, f b = ∑ b ∈ D, f b := by
  have hdisj : ((magGermComps G D : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint
      fun C ↦ C := by
    intro C hC C' hC' hne
    rw [Function.onFun, Finset.disjoint_left]
    exact fun b hb hb' ↦ hne (magGermComps_eq_of_mem hC hC' hb hb')
  rw [← Finset.sum_biUnion hdisj, magGermComps_biUnion]

/-- The counts `n_i` add over the components. -/
theorem combQL_dirCount_comps (i : Fin 3) (D : Finset (Site × Fin 3)) :
    ∑ C ∈ magGermComps combQL_plaqGraph D, combQL_dirCount i C = combQL_dirCount i D := by
  simp only [combQL_dirCount, Finset.card_filter]
  exact combQL_comps_sum combQL_plaqGraph D fun b ↦ if b.2 = i then 1 else 0

/-- The weight of a configuration is the product of the activities of its contours:
`Q^{A(S)} V^{B(S)} = ∏_γ Q^{n_x(γ)/2} V^{(n_y(γ) + n_z(γ))/2}` for `S ⊆ Λ_L`. -/
theorem combQL_prod_contourWeight {L : ℕ} {S : Finset Site} (hS : S ⊆ lowT_cube L) :
    ∏ C ∈ magGermComps combQL_plaqGraph (combQL_bdry S), combQL_contourWeight C =
      MvPolynomial.X 0 ^ lowT_A S * MvPolynomial.X 1 ^ lowT_B S := by
  have hfill : ∀ C ∈ magGermComps combQL_plaqGraph (combQL_bdry S),
      ∃ T, combQL_bdry T = C := by
    intro C hC
    obtain ⟨T, -, hT⟩ := Finset.mem_image.1 (combQL_comps_bdry_mem L _
      (Finset.mem_image_of_mem _ (Finset.mem_powerset.2 hS)) C hC)
    exact ⟨T, hT⟩
  have h0 : ∑ C ∈ magGermComps combQL_plaqGraph (combQL_bdry S), combQL_dirCount 0 C / 2 =
      lowT_A S := by
    have h2 : ∑ C ∈ magGermComps combQL_plaqGraph (combQL_bdry S),
        2 * (combQL_dirCount 0 C / 2) = (lowT_bdry 0 S).card := by
      rw [← combQL_dirCount_bdry, ← combQL_dirCount_comps]
      refine Finset.sum_congr rfl fun C hC ↦ ?_
      obtain ⟨T, rfl⟩ := hfill C hC
      exact Nat.mul_div_cancel' (even_iff_two_dvd.1 (combQL_dirCount_bdry_even 0 T))
    rw [← Finset.mul_sum] at h2
    rw [lowT_A, ← h2, Nat.mul_div_cancel_left _ (by norm_num)]
  have h12 : ∑ C ∈ magGermComps combQL_plaqGraph (combQL_bdry S),
      (combQL_dirCount 1 C + combQL_dirCount 2 C) / 2 = lowT_B S := by
    have h2 : ∑ C ∈ magGermComps combQL_plaqGraph (combQL_bdry S),
        2 * ((combQL_dirCount 1 C + combQL_dirCount 2 C) / 2) =
        (lowT_bdry 1 S).card + (lowT_bdry 2 S).card := by
      rw [← combQL_dirCount_bdry, ← combQL_dirCount_bdry, ← combQL_dirCount_comps,
        ← combQL_dirCount_comps, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun C hC ↦ ?_
      obtain ⟨T, rfl⟩ := hfill C hC
      exact Nat.mul_div_cancel' (even_iff_two_dvd.1
        ((combQL_dirCount_bdry_even 1 T).add (combQL_dirCount_bdry_even 2 T)))
    rw [← Finset.mul_sum] at h2
    rw [lowT_B, ← h2, Nat.mul_div_cancel_left _ (by norm_num)]
  simp only [combQL_contourWeight]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, h0, h12]

/-- **CT3** (l.1263-1265). `Ξ_L` is exactly the hard-core gas of the contours with fillings in
`Λ_L`, incompatible when they share a dual vertex, with activity
`w(γ) = Q^{n_x(γ)/2} V^{(n_y(γ) + n_z(γ))/2}`. -/
theorem combQL_Xi_eq_contourGas (L : ℕ) :
    lowT_Xi L = combQL_gasXi combQL_touch combQL_contourWeight (combQL_contours L) := by
  have h := combQL_gasXi_comps combQL_plaqGraph ((lowT_cube L).powerset.image combQL_bdry)
    (combQL_comps_bdry_mem L) (combQL_bdry_biUnion_mem L) combQL_contourWeight
  rw [show combQL_gasXi combQL_touch combQL_contourWeight (combQL_contours L) = _ from h,
    Finset.sum_image (combQL_bdry_injOn L), lowT_Xi]
  exact Finset.sum_congr rfl fun S hS ↦
    (combQL_prod_contourWeight (Finset.mem_powerset.1 hS)).symm

/-- The hard-core partition function commutes with ring homomorphisms. -/
theorem combQL_map_gasXi {P R R' : Type*} [CommSemiring R] [CommSemiring R'] (f : R →+* R')
    (inc : P → P → Prop) (w : P → R) (Λ : Finset P) :
    f (combQL_gasXi inc w Λ) = combQL_gasXi inc (fun γ ↦ f (w γ)) Λ := by
  simp only [combQL_gasXi, map_sum, map_prod]

/-- **CT3 at a complex point.** `Ξ_L(q, u)` is the hard-core contour gas with the complex
activities `q^{n_x/2} u^{(n_y + n_z)/2}`. -/
theorem combQL_aeval_Xi_eq_contourGas (L : ℕ) (q u : ℂ) :
    MvPolynomial.aeval ![q, u] (lowT_Xi L) =
      combQL_gasXi combQL_touch (combQL_contourAct q u) (combQL_contours L) := by
  rw [combQL_Xi_eq_contourGas]
  have h := combQL_map_gasXi ((MvPolynomial.aeval ![q, u] :
    MvPolynomial (Fin 2) ℤ →ₐ[ℤ] ℂ) : MvPolynomial (Fin 2) ℤ →+* ℂ) combQL_touch
    combQL_contourWeight (combQL_contours L)
  simp only [RingHom.coe_coe] at h
  rw [h]
  congr 1
  funext γ
  simp [combQL_contourWeight, combQL_contourAct]

/-- **CT3, the modulus of the activity** (l.1267). For a set of plaquettes with even `n_x` and
even `n_y + n_z` (in particular for a set with a finite filling), on `|q|, |u| ≤ ρ` the modulus
of `q^{n_x/2} u^{(n_y + n_z)/2}` is at most `ρ^{n/2}`. -/
theorem combQL_norm_contourAct_le {q u : ℂ} {ρ : ℝ} (hq : ‖q‖ ≤ ρ) (hu : ‖u‖ ≤ ρ)
    (γ : Finset (Site × Fin 3)) (h0 : Even (combQL_dirCount 0 γ))
    (h12 : Even (combQL_dirCount 1 γ + combQL_dirCount 2 γ)) :
    ‖combQL_contourAct q u γ‖ ≤ ρ ^ (γ.card / 2) := by
  have hcard : γ.card / 2 =
      combQL_dirCount 0 γ / 2 + (combQL_dirCount 1 γ + combQL_dirCount 2 γ) / 2 := by
    obtain ⟨r, hr⟩ := h0
    obtain ⟨s, hs⟩ := h12
    rw [combQL_card_eq_dirCount]
    omega
  rw [combQL_contourAct, norm_mul, norm_pow, norm_pow, hcard, pow_add]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hq _)
    (pow_le_pow_left₀ (norm_nonneg _) hu _) (by positivity)
    (pow_nonneg ((norm_nonneg _).trans hq) _)

/-- The modulus bound `|w(γ)| ≤ ρ^{n(γ)/2}` for the contours of `Λ_L`. -/
theorem combQL_norm_contourAct_le_of_mem {L : ℕ} {q u : ℂ} {ρ : ℝ} (hq : ‖q‖ ≤ ρ)
    (hu : ‖u‖ ≤ ρ) {γ : Finset (Site × Fin 3)} (hγ : γ ∈ combQL_contours L) :
    ‖combQL_contourAct q u γ‖ ≤ ρ ^ (γ.card / 2) :=
  combQL_norm_contourAct_le hq hu γ (combQL_dirCount_even hγ 0)
    ((combQL_dirCount_even hγ 1).add (combQL_dirCount_even hγ 2))

end Ising3D
