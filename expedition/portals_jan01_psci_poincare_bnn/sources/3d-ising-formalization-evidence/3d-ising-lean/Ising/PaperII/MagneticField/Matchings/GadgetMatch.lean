import Ising.PaperII.MagneticField.Matchings.GadgetLocal
import Ising.PaperII.MagneticField.Matchings.GadgetBasic
import Ising.PaperII.MagneticField.Matchings.GadgetCount

/-!
# Stage ExAL (local gadget): perfect matchings of the decorated torus (tex l.4026-4030)

For `L ≥ 3` a perfect matching `M` of the decorated graph is described by

* its active set `A = exAL_active L M`, an arbitrary set of torus edges (an original edge is
  active iff its physical edge is selected), and
* its field part `exAL_fieldPart L M`, a perfect matching of the field stubs of the odd
  vertices `∂A` of `A` (`exAL_mt_fieldPart_mem`).

In every cell the local edges of `M` form the local completion of the set of active stubs
(`exAL_mt_local`, from the cell analysis of `ExALGadgetLocal`); the number of active stubs is
even, so the field stub of a cell is active exactly when the cell is an odd vertex of `A`
(`exAL_mt_fd_ne_zero_iff`). Conversely every pair `(A, P)` of a set `A` of torus edges and a
perfect matching `P` of the field stubs of `∂A` comes from exactly one perfect matching
(`exAL_mt_build`, `exAL_fieldPart_bijOn`). Since `2k` points have `d_k = (2k-1)!!` pairings and
a matching with active set `A` has weight `v^{|A|} q^{|∂A|/2}`, the hafnian of `W_L(v, q)` is
`∑_A d_{|∂A|/2} v^{|A|} q^{|∂A|/2}` (`exAL_Haf_WL`, equation `field:haf`).

The statements about matchings without intercell edges (`exAL_eq_refMatching`,
`exAL_refMatching_mem_pm`, `exAL_active_refMatching`) hold for every `L ≥ 1`.
-/

set_option autoImplicit false

open Finset

namespace Ising3D

variable {L : ℕ} [NeZero L]

/-! ### Local, physical and field edges of the decorated graph -/

/-- The copy of a local edge in the cell `u` is a local edge of the decorated graph. -/
theorem exAL_mt_map_mem_localSet (u : InfraSite L) {f : Sym2 (Fin 22)}
    (hf : f ∈ exAL_localEdges) : f.map (exAL_cell L u) ∈ exAL_localSet L :=
  mem_image.mpr ⟨(u, f), mem_product.mpr ⟨mem_univ _, hf⟩, rfl⟩

/-- The local edges of the decorated graph are the copies of the local edges of the gadget. -/
theorem exAL_mt_mem_localSet {e : Sym2 (exAL_Vtx L)} :
    e ∈ exAL_localSet L ↔
      ∃ u : InfraSite L, ∃ f ∈ exAL_localEdges, f.map (exAL_cell L u) = e := by
  unfold exAL_localSet
  simp only [mem_image, mem_product, mem_univ, true_and, Prod.exists]

omit [NeZero L] in
/-- Copies of pairs in two cells coincide only if the cells and the pairs coincide. -/
theorem exAL_mt_map_inj {u v : InfraSite L} {f g : Sym2 (Fin 22)}
    (h : f.map (exAL_cell L u) = g.map (exAL_cell L v)) : u = v ∧ f = g := by
  induction f using Sym2.ind with
  | _ a b =>
    induction g using Sym2.ind with
    | _ c d =>
      simp only [Sym2.map_mk, Sym2.eq_iff, exAL_cell_inj] at h
      rcases h with ⟨⟨h1, h2⟩, ⟨-, h3⟩⟩ | ⟨⟨h1, h2⟩, ⟨-, h3⟩⟩
      · exact ⟨h1, by rw [h2, h3]⟩
      · exact ⟨h1, by rw [h2, h3, Sym2.eq_swap]⟩

/-- A physical edge is not a local edge. -/
theorem exAL_mt_phys_not_mem_localSet (u : InfraSite L) (i : Fin 3) :
    exAL_phys L u i ∉ exAL_localSet L := by
  unfold exAL_phys
  rw [exAL_mk_mem_localSet]
  rintro ⟨-, h⟩
  exact exAL_out_in_notMem i i h

/-- The physical edges of the decorated graph are the edges `exAL_phys L u i`. -/
theorem exAL_mt_mem_physSet {e : Sym2 (exAL_Vtx L)} :
    e ∈ exAL_physSet L ↔ ∃ u : InfraSite L, ∃ i : Fin 3, exAL_phys L u i = e := by
  unfold exAL_physSet
  simp only [mem_image, mem_univ, true_and, Prod.exists]

/-- The physical edge `exAL_phys L u i` is a physical edge of the decorated graph. -/
theorem exAL_mt_phys_mem_physSet (u : InfraSite L) (i : Fin 3) :
    exAL_phys L u i ∈ exAL_physSet L :=
  exAL_mt_mem_physSet.mpr ⟨u, i, rfl⟩

omit [NeZero L] in
/-- The physical edge `exAL_phys L u i` determines `u` and `i`. -/
theorem exAL_mt_phys_inj {u v : InfraSite L} {i j : Fin 3}
    (h : exAL_phys L u i = exAL_phys L v j) : u = v ∧ i = j := by
  unfold exAL_phys at h
  rw [Sym2.eq_iff, exAL_cell_inj, exAL_cell_inj, exAL_cell_inj, exAL_cell_inj] at h
  rcases h with ⟨⟨h1, h2⟩, -⟩ | ⟨⟨-, h2⟩, -⟩
  · exact ⟨h1, exAL_out_injective h2⟩
  · exact absurd h2 (exAL_out_ne_in i j)

omit [NeZero L] in
/-- The vertex `(u, α)` lies on the physical edge `exAL_phys L v j` iff it is its outgoing end
(`u = v`, `α = a_j`) or its incoming end (`u = v + e_j`, `α = b_j`). -/
theorem exAL_mt_mem_phys {u v : InfraSite L} {α : Fin 22} {j : Fin 3} :
    exAL_cell L u α ∈ exAL_phys L v j ↔
      (u = v ∧ α = exAL_out j) ∨ (u = v + infraUnit L j ∧ α = exAL_in j) := by
  unfold exAL_phys
  rw [Sym2.mem_iff, exAL_cell_inj, exAL_cell_inj]

/-- A physical edge through the vertex `(u, α)` is the edge leaving `(u, a_j)` or the edge
entering `(u, b_j)`. -/
theorem exAL_mt_phys_at {u : InfraSite L} {α : Fin 22} {e : Sym2 (exAL_Vtx L)}
    (he : e ∈ exAL_physSet L) (hx : exAL_cell L u α ∈ e) :
    ∃ j : Fin 3, (α = exAL_out j ∧ e = exAL_phys L u j) ∨
      (α = exAL_in j ∧ e = exAL_phys L (u - infraUnit L j) j) := by
  obtain ⟨v, j, rfl⟩ := exAL_mt_mem_physSet.mp he
  refine ⟨j, ?_⟩
  rcases exAL_mt_mem_phys.mp hx with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact Or.inl ⟨h, rfl⟩
  · exact Or.inr ⟨h, by rw [add_sub_cancel_right]⟩

/-- The field edges of the decorated graph are the pairs `exAL_fld L u w` with `u ≠ w`. -/
theorem exAL_mt_mem_fieldSet {e : Sym2 (exAL_Vtx L)} :
    e ∈ exAL_fieldSet L ↔ ∃ u w : InfraSite L, u ≠ w ∧ exAL_fld L u w = e := by
  unfold exAL_fieldSet
  simp only [mem_image, mem_filter, mem_univ, true_and, Prod.exists]

/-- For `u ≠ w` the pair `exAL_fld L u w` is a field edge. -/
theorem exAL_mt_fld_mem_fieldSet {u w : InfraSite L} (h : u ≠ w) :
    exAL_fld L u w ∈ exAL_fieldSet L :=
  exAL_mt_mem_fieldSet.mpr ⟨u, w, h, rfl⟩

omit [NeZero L] in
/-- The pair of the field stubs of `u` and `w` does not depend on the order of `u`, `w`. -/
theorem exAL_mt_fld_comm (u w : InfraSite L) : exAL_fld L u w = exAL_fld L w u :=
  Sym2.eq_swap

omit [NeZero L] in
/-- The vertex `(u, α)` lies on the pair `exAL_fld L v w` iff `α = 13` and `u ∈ {v, w}`. -/
theorem exAL_mt_mem_fld {u v w : InfraSite L} {α : Fin 22} :
    exAL_cell L u α ∈ exAL_fld L v w ↔ α = 13 ∧ (u = v ∨ u = w) := by
  unfold exAL_fld
  rw [Sym2.mem_iff, exAL_cell_inj, exAL_cell_inj]
  tauto

/-- A field edge is not a local edge. -/
theorem exAL_mt_field_not_mem_localSet {e : Sym2 (exAL_Vtx L)} (he : e ∈ exAL_fieldSet L) :
    e ∉ exAL_localSet L := by
  obtain ⟨u, w, huw, rfl⟩ := exAL_mt_mem_fieldSet.mp he
  unfold exAL_fld
  rw [exAL_mk_mem_localSet]
  rintro ⟨h, -⟩
  exact huw h

/-- A field edge is not a physical edge. -/
theorem exAL_mt_field_not_mem_physSet {e : Sym2 (exAL_Vtx L)} (he : e ∈ exAL_fieldSet L) :
    e ∉ exAL_physSet L := by
  obtain ⟨u, w, huw, rfl⟩ := exAL_mt_mem_fieldSet.mp he
  unfold exAL_fld
  rw [exAL_mk_mem_physSet]
  rintro ⟨i, ⟨h, -⟩ | ⟨h, -⟩⟩
  · exact exAL_out_ne_fs i h.symm
  · exact exAL_in_ne_fs i h.symm

/-- The edges of the decorated graph are its local, physical and field edges. -/
theorem exAL_mt_mem_edges {e : Sym2 (exAL_Vtx L)} :
    e ∈ exAL_edges L ↔ e ∈ exAL_localSet L ∨ e ∈ exAL_physSet L ∨ e ∈ exAL_fieldSet L := by
  unfold exAL_edges
  rw [mem_union, mem_union, or_assoc]

/-- An element of the field part of `M` is a field edge of `M`. -/
theorem exAL_mt_mem_fieldPart {M : Finset (Sym2 (exAL_Vtx L))} {e : Sym2 (exAL_Vtx L)} :
    e ∈ exAL_fieldPart L M ↔ e ∈ M ∧ e ∈ exAL_fieldSet L := by
  unfold exAL_fieldPart
  rw [mem_filter]

/-! ### The local configuration and the active stubs of a cell -/

/-- The local configuration `N_u(M)` of the cell `u` in a set `M` of edges: the local edges of
the gadget whose copy in the cell `u` belongs to `M`. -/
def exAL_mt_N (M : Finset (Sym2 (exAL_Vtx L))) (u : InfraSite L) : Finset (Sym2 (Fin 22)) :=
  exAL_localEdges.filter fun f ↦ f.map (exAL_cell L u) ∈ M

/-- The directions `i` whose physical edge leaving the cell `u` (from `(u, a_i)`) lies in `M`. -/
def exAL_mt_Fo (M : Finset (Sym2 (exAL_Vtx L))) (u : InfraSite L) : Finset (Fin 3) :=
  univ.filter fun i ↦ exAL_phys L u i ∈ M

/-- The directions `i` whose physical edge entering the cell `u` (at `(u, b_i)`) lies in `M`. -/
def exAL_mt_Fi (M : Finset (Sym2 (exAL_Vtx L))) (u : InfraSite L) : Finset (Fin 3) :=
  univ.filter fun i ↦ exAL_phys L (u - infraUnit L i) i ∈ M

/-- The active physical stubs of the cell `u`: the stubs `a_i` and `b_i` matched by a physical
edge of `M`. -/
def exAL_mt_Fp (M : Finset (Sym2 (exAL_Vtx L))) (u : InfraSite L) : Finset (Fin 22) :=
  (exAL_mt_Fo M u).image exAL_out ∪ (exAL_mt_Fi M u).image exAL_in

/-- The number of field edges of `M` at the field stub `(u, 13)`. -/
def exAL_mt_fd (M : Finset (Sym2 (exAL_Vtx L))) (u : InfraSite L) : ℕ :=
  ((exAL_fieldPart L M).filter fun e ↦ exAL_cell L u 13 ∈ e).card

/-- The active stubs `F_u(M)` of the cell `u`: the active physical stubs, and the field stub
`13` if a field edge of `M` ends at `(u, 13)`. -/
def exAL_mt_F (M : Finset (Sym2 (exAL_Vtx L))) (u : InfraSite L) : Finset (Fin 22) :=
  exAL_mt_Fp M u ∪ (if exAL_mt_fd M u = 0 then ∅ else {13})

/-- A label is an active physical stub of `u` iff it is `a_i` with the edge leaving `(u, a_i)`
in `M`, or `b_i` with the edge entering `(u, b_i)` in `M`. -/
theorem exAL_mt_mem_Fp {M : Finset (Sym2 (exAL_Vtx L))} {u : InfraSite L} {α : Fin 22} :
    α ∈ exAL_mt_Fp M u ↔ ∃ i : Fin 3, (α = exAL_out i ∧ exAL_phys L u i ∈ M) ∨
      (α = exAL_in i ∧ exAL_phys L (u - infraUnit L i) i ∈ M) := by
  simp only [exAL_mt_Fp, exAL_mt_Fo, exAL_mt_Fi, mem_union, mem_image, mem_filter, mem_univ,
    true_and]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact ⟨i, Or.inl ⟨rfl, hi⟩⟩
    · exact ⟨i, Or.inr ⟨rfl, hi⟩⟩
  · rintro ⟨i, ⟨rfl, hi⟩ | ⟨rfl, hi⟩⟩
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr ⟨i, hi, rfl⟩

/-- The field stub is not a physical stub. -/
theorem exAL_mt_fs_not_mem_Fp (M : Finset (Sym2 (exAL_Vtx L))) (u : InfraSite L) :
    (13 : Fin 22) ∉ exAL_mt_Fp M u := by
  intro h
  obtain ⟨i, ⟨h1, -⟩ | ⟨h1, -⟩⟩ := exAL_mt_mem_Fp.mp h
  · exact exAL_out_ne_fs i h1.symm
  · exact exAL_in_ne_fs i h1.symm

/-- A label other than `13` is an active stub iff it is an active physical stub. -/
theorem exAL_mt_mem_F_of_ne (M : Finset (Sym2 (exAL_Vtx L))) (u : InfraSite L) {α : Fin 22}
    (hα : α ≠ 13) : α ∈ exAL_mt_F M u ↔ α ∈ exAL_mt_Fp M u := by
  unfold exAL_mt_F
  rw [mem_union]
  split_ifs
  · simp
  · simp [hα]

/-- The field stub of `u` is active iff a field edge of `M` ends at it. -/
theorem exAL_mt_fs_mem_F (M : Finset (Sym2 (exAL_Vtx L))) (u : InfraSite L) :
    (13 : Fin 22) ∈ exAL_mt_F M u ↔ exAL_mt_fd M u ≠ 0 := by
  unfold exAL_mt_F
  rw [mem_union]
  split_ifs with h
  · simp [h, exAL_mt_fs_not_mem_Fp]
  · simp [h]

/-- The active stubs are stubs. -/
theorem exAL_mt_F_subset (M : Finset (Sym2 (exAL_Vtx L))) (u : InfraSite L) :
    exAL_mt_F M u ⊆ exAL_stubs := by
  intro α hα
  by_cases h13 : α = 13
  · rw [h13]
    exact exAL_fs_mem_stubs
  · obtain ⟨i, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := exAL_mt_mem_Fp.mp ((exAL_mt_mem_F_of_ne M u h13).mp hα)
    · exact exAL_out_mem_stubs i
    · exact exAL_in_mem_stubs i

/-- The number of stubs `a_i`, `b_j` attached to two sets of directions. -/
theorem exAL_mt_card_stubs (A B : Finset (Fin 3)) :
    (A.image exAL_out ∪ B.image exAL_in).card = A.card + B.card := by
  rw [card_union_of_disjoint, card_image_of_injective _ exAL_out_injective,
    card_image_of_injective _ exAL_in_injective]
  rw [disjoint_left]
  intro α h1 h2
  obtain ⟨i, -, rfl⟩ := mem_image.mp h1
  obtain ⟨j, -, hj⟩ := mem_image.mp h2
  exact exAL_out_ne_in i j hj.symm

/-- The number of active stubs of `u` is the number of selected physical edges leaving `u`,
plus the number of selected physical edges entering `u`, plus one if the field stub is
active. -/
theorem exAL_mt_card_F (M : Finset (Sym2 (exAL_Vtx L))) (u : InfraSite L) :
    (exAL_mt_F M u).card = (exAL_mt_Fo M u).card + (exAL_mt_Fi M u).card +
      (if exAL_mt_fd M u = 0 then 0 else 1) := by
  unfold exAL_mt_F
  split_ifs with h
  · rw [union_empty, add_zero]
    exact exAL_mt_card_stubs _ _
  · rw [card_union_of_disjoint, card_singleton]
    · congr 1
      exact exAL_mt_card_stubs _ _
    · rw [disjoint_singleton_right]
      exact exAL_mt_fs_not_mem_Fp M u

/-- **Degree decomposition.** For a set `M` of edges of the decorated graph, the number of edges
of `M` at the vertex `(u, α)` is the degree of `α` in the local configuration `N_u(M)`, plus `1`
if `α` is an active physical stub of `u`, plus the number of field edges of `M` at `(u, 13)` if
`α = 13`. -/
theorem exAL_mt_deg (M : Finset (Sym2 (exAL_Vtx L))) (hM : M ⊆ exAL_edges L)
    (u : InfraSite L) (α : Fin 22) :
    (M.filter fun e ↦ exAL_cell L u α ∈ e).card =
      ((exAL_mt_N M u).filter fun f ↦ α ∈ f).card +
        (if α ∈ exAL_mt_Fp M u then 1 else 0) + (if α = 13 then exAL_mt_fd M u else 0) := by
  have hA : ((M.filter fun e ↦ exAL_cell L u α ∈ e).filter fun e ↦ e ∈ exAL_localSet L).card =
      ((exAL_mt_N M u).filter fun f ↦ α ∈ f).card := by
    rw [← card_image_of_injective _ (Sym2.map.injective (exAL_cell_injective u))]
    congr 1
    ext e
    simp only [mem_filter, mem_image, exAL_mt_N]
    constructor
    · rintro ⟨⟨heM, hx⟩, hloc⟩
      obtain ⟨v, f, hf, rfl⟩ := exAL_mt_mem_localSet.mp hloc
      obtain ⟨a, ha, hav⟩ := Sym2.mem_map.mp hx
      obtain ⟨rfl, rfl⟩ := exAL_cell_inj.mp hav
      exact ⟨f, ⟨⟨hf, heM⟩, ha⟩, rfl⟩
    · rintro ⟨f, ⟨⟨hf, heM⟩, ha⟩, rfl⟩
      exact ⟨⟨heM, Sym2.mem_map.mpr ⟨α, ha, rfl⟩⟩, exAL_mt_map_mem_localSet u hf⟩
  have hB : (((M.filter fun e ↦ exAL_cell L u α ∈ e).filter
      fun e ↦ ¬ e ∈ exAL_localSet L).filter fun e ↦ e ∈ exAL_physSet L).card =
      if α ∈ exAL_mt_Fp M u then 1 else 0 := by
    have key : ∀ e, e ∈ ((M.filter fun e ↦ exAL_cell L u α ∈ e).filter
        fun e ↦ ¬ e ∈ exAL_localSet L).filter (fun e ↦ e ∈ exAL_physSet L) ↔
          e ∈ M ∧ ∃ j : Fin 3, (α = exAL_out j ∧ e = exAL_phys L u j) ∨
            (α = exAL_in j ∧ e = exAL_phys L (u - infraUnit L j) j) := by
      intro e
      simp only [mem_filter]
      constructor
      · rintro ⟨⟨⟨heM, hx⟩, -⟩, hp⟩
        exact ⟨heM, exAL_mt_phys_at hp hx⟩
      · rintro ⟨heM, j, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact ⟨⟨⟨heM, exAL_mt_mem_phys.mpr (Or.inl ⟨rfl, rfl⟩)⟩,
            exAL_mt_phys_not_mem_localSet _ _⟩, exAL_mt_phys_mem_physSet _ _⟩
        · exact ⟨⟨⟨heM, exAL_mt_mem_phys.mpr (Or.inr ⟨(sub_add_cancel u _).symm, rfl⟩)⟩,
            exAL_mt_phys_not_mem_localSet _ _⟩, exAL_mt_phys_mem_physSet _ _⟩
    split_ifs with hF
    · obtain ⟨i, hi⟩ := exAL_mt_mem_Fp.mp hF
      rw [card_eq_one]
      rcases hi with ⟨rfl, hiM⟩ | ⟨rfl, hiM⟩
      · refine ⟨exAL_phys L u i, ?_⟩
        ext e
        rw [key, mem_singleton]
        constructor
        · rintro ⟨-, j, ⟨hj, rfl⟩ | ⟨hj, rfl⟩⟩
          · rw [exAL_out_injective hj]
          · exact absurd hj (exAL_out_ne_in i j)
        · rintro rfl
          exact ⟨hiM, i, Or.inl ⟨rfl, rfl⟩⟩
      · refine ⟨exAL_phys L (u - infraUnit L i) i, ?_⟩
        ext e
        rw [key, mem_singleton]
        constructor
        · rintro ⟨-, j, ⟨hj, rfl⟩ | ⟨hj, rfl⟩⟩
          · exact absurd hj.symm (exAL_out_ne_in j i)
          · rw [exAL_in_injective hj]
        · rintro rfl
          exact ⟨hiM, i, Or.inr ⟨rfl, rfl⟩⟩
    · rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro e he
      rw [key] at he
      obtain ⟨heM, j, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := he
      · exact hF (exAL_mt_mem_Fp.mpr ⟨j, Or.inl ⟨rfl, heM⟩⟩)
      · exact hF (exAL_mt_mem_Fp.mpr ⟨j, Or.inr ⟨rfl, heM⟩⟩)
  have hC : (((M.filter fun e ↦ exAL_cell L u α ∈ e).filter
      fun e ↦ ¬ e ∈ exAL_localSet L).filter fun e ↦ ¬ e ∈ exAL_physSet L).card =
      if α = 13 then exAL_mt_fd M u else 0 := by
    split_ifs with h13
    · subst h13
      unfold exAL_mt_fd
      congr 1
      ext e
      simp only [mem_filter, exAL_mt_mem_fieldPart]
      constructor
      · rintro ⟨⟨⟨heM, hx⟩, hl⟩, hp⟩
        exact ⟨⟨heM, ((exAL_mt_mem_edges.mp (hM heM)).resolve_left hl).resolve_left hp⟩, hx⟩
      · rintro ⟨⟨heM, hf⟩, hx⟩
        exact ⟨⟨⟨heM, hx⟩, exAL_mt_field_not_mem_localSet hf⟩,
          exAL_mt_field_not_mem_physSet hf⟩
    · rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro e he
      simp only [mem_filter] at he
      obtain ⟨⟨⟨heM, hx⟩, hl⟩, hp⟩ := he
      have hf := ((exAL_mt_mem_edges.mp (hM heM)).resolve_left hl).resolve_left hp
      obtain ⟨v, w, -, rfl⟩ := exAL_mt_mem_fieldSet.mp hf
      exact h13 (exAL_mt_mem_fld.mp hx).1
  rw [← card_filter_add_card_filter_not (s := M.filter fun e ↦ exAL_cell L u α ∈ e)
    (fun e ↦ e ∈ exAL_localSet L), hA, add_assoc]
  congr 1
  rw [← card_filter_add_card_filter_not
    (s := (M.filter fun e ↦ exAL_cell L u α ∈ e).filter fun e ↦ ¬ e ∈ exAL_localSet L)
    (fun e ↦ e ∈ exAL_physSet L), hB, hC]

/-- If at most one field edge of `M` ends at every field stub, the number of edges of `M` at
the vertex `(u, α)` is the degree of `α` in the local configuration plus `1` if `α` is an
active stub of `u`. -/
theorem exAL_mt_deg_F {M : Finset (Sym2 (exAL_Vtx L))} (hM : M ⊆ exAL_edges L)
    (hfd : ∀ u, exAL_mt_fd M u ≤ 1) (u : InfraSite L) (α : Fin 22) :
    (M.filter fun e ↦ exAL_cell L u α ∈ e).card =
      ((exAL_mt_N M u).filter fun f ↦ α ∈ f).card +
        (if α ∈ exAL_mt_F M u then 1 else 0) := by
  rw [exAL_mt_deg M hM u α, add_assoc]
  congr 1
  by_cases h13 : α = 13
  · subst h13
    have h1 := exAL_mt_fs_not_mem_Fp M u
    have h2 := exAL_mt_fs_mem_F M u
    have h3 := hfd u
    by_cases h0 : exAL_mt_fd M u = 0
    · have h4 : (13 : Fin 22) ∉ exAL_mt_F M u := fun h ↦ h2.mp h h0
      simp only [h1, h4, ↓reduceIte, h0]
    · have h4 : (13 : Fin 22) ∈ exAL_mt_F M u := h2.mpr h0
      simp only [h1, h4, ↓reduceIte]
      omega
  · have h1 := exAL_mt_mem_F_of_ne M u h13
    simp only [h13, ↓reduceIte, add_zero]
    by_cases h2 : α ∈ exAL_mt_Fp M u
    · simp only [h2, h1.mpr h2, ↓reduceIte]
    · have h3 : α ∉ exAL_mt_F M u := fun h ↦ h2 (h1.mp h)
      simp only [h2, h3, ↓reduceIte]

/-! ### Perfect matchings: the local analysis in every cell -/

/-- A perfect matching covers every vertex exactly once. -/
theorem exAL_mt_deg_one {M : Finset (Sym2 (exAL_Vtx L))}
    (hM : M ∈ evenDetMatchings (exAL_Vtx L)) (x : exAL_Vtx L) :
    (M.filter fun e ↦ x ∈ e).card = 1 :=
  cubAK_matching_card hM x

/-- A perfect matching contains no loop. -/
theorem exAL_mt_not_diag {M : Finset (Sym2 (exAL_Vtx L))}
    (hM : M ∈ evenDetMatchings (exAL_Vtx L)) {e : Sym2 (exAL_Vtx L)} (he : e ∈ M) :
    ¬ e.IsDiag :=
  (mem_filter.mp hM).2.1 e he

/-- Membership in the perfect matchings of the decorated graph. -/
theorem exAL_mt_mem_pm {M : Finset (Sym2 (exAL_Vtx L))} :
    M ∈ exAL_pm L ↔ M ∈ evenDetMatchings (exAL_Vtx L) ∧ M ⊆ exAL_edges L := by
  unfold exAL_pm cubAI_perfectMatchings
  rw [mem_filter]

/-- In a perfect matching at most one field edge ends at every field stub. -/
theorem exAL_mt_fd_le_one {M : Finset (Sym2 (exAL_Vtx L))}
    (hM : M ∈ evenDetMatchings (exAL_Vtx L)) (u : InfraSite L) : exAL_mt_fd M u ≤ 1 := by
  rw [← exAL_mt_deg_one hM (exAL_cell L u 13)]
  unfold exAL_mt_fd
  refine card_le_card fun e he ↦ ?_
  rw [mem_filter, exAL_mt_mem_fieldPart] at he
  exact mem_filter.mpr ⟨he.1.1, he.2⟩

/-- **Local analysis of a perfect matching.** In a perfect matching `M` of the decorated graph,
the local configuration of every cell is the local completion of its active stubs, and the
number of active stubs is even. -/
theorem exAL_mt_local {M : Finset (Sym2 (exAL_Vtx L))}
    (hM : M ∈ evenDetMatchings (exAL_Vtx L)) (hE : M ⊆ exAL_edges L) (u : InfraSite L) :
    exAL_mt_N M u = exAL_localMatch (exAL_mt_F M u) ∧ Even (exAL_mt_F M u).card :=
  exAL_local_unique _ (exAL_mt_F_subset M u) _ (filter_subset _ _) fun α ↦ by
    rw [← exAL_mt_deg_F hE (exAL_mt_fd_le_one hM) u α]
    exact exAL_mt_deg_one hM _

/-- Conversely, a set of edges of the decorated graph without loops, with at most one field
edge at every field stub, whose local configurations are the local completions of their active
stubs, with an even number of active stubs in every cell, is a perfect matching. -/
theorem exAL_mt_mem_evenDet_of_local {M : Finset (Sym2 (exAL_Vtx L))}
    (hE : M ⊆ exAL_edges L) (hd : ∀ e ∈ M, ¬ e.IsDiag) (hfd : ∀ u, exAL_mt_fd M u ≤ 1)
    (hN : ∀ u, exAL_mt_N M u = exAL_localMatch (exAL_mt_F M u))
    (hev : ∀ u, Even (exAL_mt_F M u).card) :
    M ∈ evenDetMatchings (exAL_Vtx L) := by
  refine cubAK_matching_of hd fun x ↦ ?_
  rw [← exAL_cell_site_label x, exAL_mt_deg_F hE hfd, hN]
  exact (exAL_local_exists _ (exAL_mt_F_subset M _) (hev _)).2 _

/-! ### The reference matching (every `L ≥ 1`) -/

/-- The edges of the reference matching are local edges. -/
theorem exAL_mt_refMatching_subset : exAL_refMatching L ⊆ exAL_localSet L := by
  intro e he
  unfold exAL_refMatching at he
  obtain ⟨⟨u, f⟩, hf, rfl⟩ := mem_image.mp he
  exact exAL_mt_map_mem_localSet u (mem_union_right _ (mem_product.mp hf).2)

/-- The copy of a pair in the cell `u` lies in the reference matching iff the pair is one of the
eleven consecutive pairs. -/
theorem exAL_mt_map_mem_refMatching (u : InfraSite L) (f : Sym2 (Fin 22)) :
    f.map (exAL_cell L u) ∈ exAL_refMatching L ↔ f ∈ exAL_refEdges := by
  unfold exAL_refMatching
  rw [mem_image]
  constructor
  · rintro ⟨⟨v, g⟩, hg, he⟩
    obtain ⟨-, rfl⟩ := exAL_mt_map_inj he
    exact (mem_product.mp hg).2
  · intro hf
    exact ⟨(u, f), mem_product.mpr ⟨mem_univ _, hf⟩, rfl⟩

/-- A set of local edges contains no field edge. -/
theorem exAL_mt_fd_of_local {M : Finset (Sym2 (exAL_Vtx L))} (hloc : M ⊆ exAL_localSet L)
    (u : InfraSite L) : exAL_mt_fd M u = 0 := by
  unfold exAL_mt_fd
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  intro e he
  obtain ⟨he1, he2⟩ := exAL_mt_mem_fieldPart.mp (mem_filter.mp he).1
  exact exAL_mt_field_not_mem_localSet he2 (hloc he1)

/-- A set of local edges contains no physical and no field edge, so no stub is active. -/
theorem exAL_mt_F_of_local {M : Finset (Sym2 (exAL_Vtx L))} (hloc : M ⊆ exAL_localSet L)
    (u : InfraSite L) : exAL_mt_F M u = ∅ := by
  unfold exAL_mt_F
  simp only [exAL_mt_fd_of_local hloc u, ↓reduceIte, union_empty]
  rw [eq_empty_iff_forall_notMem]
  intro α hα
  obtain ⟨i, ⟨-, h⟩ | ⟨-, h⟩⟩ := exAL_mt_mem_Fp.mp hα
  · exact exAL_mt_phys_not_mem_localSet _ _ (hloc h)
  · exact exAL_mt_phys_not_mem_localSet _ _ (hloc h)

/-- The local configuration of every cell in the reference matching is the set of the eleven
consecutive pairs. -/
theorem exAL_mt_N_refMatching (u : InfraSite L) :
    exAL_mt_N (exAL_refMatching L) u = exAL_refEdges := by
  ext f
  simp only [exAL_mt_N, mem_filter, exAL_mt_map_mem_refMatching]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨mem_union_right _ h, h⟩⟩

/-- A set of edges of the decorated graph is contained in another one if its physical edges,
its field edges and its local configurations are. -/
theorem exAL_mt_subset_of_parts {M1 M2 : Finset (Sym2 (exAL_Vtx L))}
    (h1e : M1 ⊆ exAL_edges L)
    (hp : ∀ u i, exAL_phys L u i ∈ M1 → exAL_phys L u i ∈ M2)
    (hf : exAL_fieldPart L M1 ⊆ exAL_fieldPart L M2)
    (hN : ∀ u, exAL_mt_N M1 u ⊆ exAL_mt_N M2 u) : M1 ⊆ M2 := by
  intro e he
  rcases exAL_mt_mem_edges.mp (h1e he) with hl | hph | hfl
  · obtain ⟨u, f, hf2, rfl⟩ := exAL_mt_mem_localSet.mp hl
    exact (mem_filter.mp (hN u (mem_filter.mpr ⟨hf2, he⟩))).2
  · obtain ⟨u, i, rfl⟩ := exAL_mt_mem_physSet.mp hph
    exact hp u i he
  · exact (exAL_mt_mem_fieldPart.mp (hf (exAL_mt_mem_fieldPart.mpr ⟨he, hfl⟩))).1

/-- A perfect matching of the vertex set of the decorated graph all of whose pairs are local
edges is the reference matching (every `L ≥ 1`). -/
theorem exAL_eq_refMatching (M : Finset (Sym2 (exAL_Vtx L)))
    (hM : M ∈ evenDetMatchings (exAL_Vtx L)) (hloc : M ⊆ exAL_localSet L) :
    M = exAL_refMatching L := by
  have hE : M ⊆ exAL_edges L := fun e he ↦ exAL_mt_mem_edges.mpr (Or.inl (hloc he))
  ext e
  constructor
  · intro he
    obtain ⟨u, f, hf, rfl⟩ := exAL_mt_mem_localSet.mp (hloc he)
    have h1 : f ∈ exAL_mt_N M u := mem_filter.mpr ⟨hf, he⟩
    rw [(exAL_mt_local hM hE u).1, exAL_mt_F_of_local hloc, exAL_localMatch_empty] at h1
    exact (exAL_mt_map_mem_refMatching u f).mpr h1
  · intro he
    obtain ⟨u, f, -, rfl⟩ := exAL_mt_mem_localSet.mp (exAL_mt_refMatching_subset he)
    have h1 := (exAL_mt_map_mem_refMatching u f).mp he
    rw [← exAL_localMatch_empty, ← exAL_mt_F_of_local hloc u,
      ← (exAL_mt_local hM hE u).1] at h1
    exact (mem_filter.mp h1).2

/-- The reference matching is a perfect matching of the decorated graph (every `L ≥ 1`). -/
theorem exAL_refMatching_mem_pm : exAL_refMatching L ∈ exAL_pm L := by
  have hloc : exAL_refMatching L ⊆ exAL_localSet L := exAL_mt_refMatching_subset
  have hE : exAL_refMatching L ⊆ exAL_edges L :=
    fun e he ↦ exAL_mt_mem_edges.mpr (Or.inl (hloc he))
  refine exAL_mt_mem_pm.mpr ⟨exAL_mt_mem_evenDet_of_local hE ?_ (fun u ↦ ?_) (fun u ↦ ?_)
    (fun u ↦ ?_), hE⟩
  · intro e he
    unfold exAL_refMatching at he
    obtain ⟨⟨u, f⟩, hf, rfl⟩ := mem_image.mp he
    rw [Sym2.isDiag_map (exAL_cell_injective u)]
    exact exAL_localEdges_not_diag f (mem_union_right _ (mem_product.mp hf).2)
  · rw [exAL_mt_fd_of_local hloc]
    exact Nat.zero_le _
  · rw [exAL_mt_N_refMatching, exAL_mt_F_of_local hloc, exAL_localMatch_empty]
  · rw [exAL_mt_F_of_local hloc, card_empty]
    exact ⟨0, rfl⟩

/-- The reference matching selects no physical edge. -/
theorem exAL_active_refMatching : exAL_active L (exAL_refMatching L) = ∅ := by
  unfold exAL_active
  rw [image_eq_empty, filter_eq_empty_iff]
  intro p _ hp
  exact exAL_mt_phys_not_mem_localSet _ _ (exAL_mt_refMatching_subset hp)

/-! ### The active set (`L ≥ 3`) -/

/-- For `L ≥ 3` the physical edge `exAL_phys L u i` lies in `M` iff the torus edge
`{u, u + e_i}` is active. -/
theorem exAL_mt_phys_mem_iff_active (hL : 3 ≤ L) (M : Finset (Sym2 (exAL_Vtx L)))
    (u : InfraSite L) (i : Fin 3) :
    exAL_phys L u i ∈ M ↔ s(u, u + infraUnit L i) ∈ exAL_active L M := by
  unfold exAL_active
  rw [mem_image]
  constructor
  · intro h
    exact ⟨(u, i), mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩
  · rintro ⟨⟨v, j⟩, hp, he⟩
    obtain ⟨rfl, rfl⟩ := cubAK_mt_tedge_inj hL he
    exact (mem_filter.mp hp).2

/-- For `L ≥ 3` the degree of `v` in the active set of `M` is the number of active physical
stubs of `v`. -/
theorem exAL_mt_deg_active (hL : 3 ≤ L) (M : Finset (Sym2 (exAL_Vtx L))) (v : InfraSite L) :
    ((exAL_active L M).filter fun e ↦ v ∈ e).card =
      (exAL_mt_Fo M v).card + (exAL_mt_Fi M v).card := by
  unfold exAL_active
  rw [cubAK_mt_deg_image hL]
  simp only [mem_filter, mem_univ, true_and]
  rfl

/-- The active set is a set of torus edges. -/
theorem exAL_mt_active_subset (M : Finset (Sym2 (exAL_Vtx L))) :
    exAL_active L M ⊆ infraEdges L := by
  unfold exAL_active infraEdges
  exact image_subset_image (filter_subset _ _)

/-- For `L ≥ 3` the number of physical edges of a set `M` of pairs is the number of its active
torus edges. -/
theorem exAL_mt_card_phys (hL : 3 ≤ L) (M : Finset (Sym2 (exAL_Vtx L))) :
    (M.filter fun e ↦ e ∈ exAL_physSet L).card = (exAL_active L M).card := by
  have h1 : M.filter (fun e ↦ e ∈ exAL_physSet L) =
      (univ.filter fun p : InfraSite L × Fin 3 ↦ exAL_phys L p.1 p.2 ∈ M).image
        fun p ↦ exAL_phys L p.1 p.2 := by
    ext e
    simp only [mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨he, hp⟩
      obtain ⟨u, i, rfl⟩ := exAL_mt_mem_physSet.mp hp
      exact ⟨(u, i), he, rfl⟩
    · rintro ⟨⟨u, i⟩, hp, rfl⟩
      exact ⟨hp, exAL_mt_phys_mem_physSet u i⟩
  rw [h1, card_image_of_injective _ fun p q h ↦
    Prod.ext (exAL_mt_phys_inj h).1 (exAL_mt_phys_inj h).2]
  unfold exAL_active
  rw [card_image_of_injOn fun p _ q _ h ↦
    Prod.ext (cubAK_mt_tedge_inj hL h).1 (cubAK_mt_tedge_inj hL h).2]

/-! ### The field stub is active exactly at the odd vertices -/

/-- A site is an odd vertex of `A` iff it lies in an odd number of elements of `A`. -/
theorem exAL_mem_odd {A : Finset (Sym2 (InfraSite L))} {u : InfraSite L} :
    u ∈ exAL_odd L A ↔ Odd (A.filter fun e ↦ u ∈ e).card := by
  unfold exAL_odd
  rw [mem_filter]
  exact and_iff_right (mem_univ _)

/-- **The field stub is active exactly at the odd vertices** (`L ≥ 3`): in a perfect matching
`M` of the decorated graph, a field edge ends at the field stub of the cell `u` iff `u` is an
odd vertex of the active set of `M`. -/
theorem exAL_mt_fd_ne_zero_iff (hL : 3 ≤ L) {M : Finset (Sym2 (exAL_Vtx L))}
    (hM : M ∈ exAL_pm L) (u : InfraSite L) :
    exAL_mt_fd M u ≠ 0 ↔ u ∈ exAL_odd L (exAL_active L M) := by
  obtain ⟨hM1, hE⟩ := exAL_mt_mem_pm.mp hM
  have hev := (exAL_mt_local hM1 hE u).2
  rw [exAL_mt_card_F, ← exAL_mt_deg_active hL] at hev
  rw [exAL_mem_odd]
  by_cases h0 : exAL_mt_fd M u = 0
  · simp only [h0, ↓reduceIte, add_zero] at hev
    simp only [h0, ne_eq, not_true_eq_false, false_iff, Nat.not_odd_iff_even]
    exact hev
  · simp only [h0, ↓reduceIte] at hev
    rw [Nat.even_add_one, Nat.not_even_iff_odd] at hev
    simp only [ne_eq, h0, not_false_eq_true, true_iff]
    exact hev

/-- A field edge of `M` through the field stub of `u` makes that stub active. -/
theorem exAL_mt_fd_ne_zero_of_mem {M : Finset (Sym2 (exAL_Vtx L))} {e : Sym2 (exAL_Vtx L)}
    (he : e ∈ exAL_fieldPart L M) {u : InfraSite L} (hu : exAL_cell L u 13 ∈ e) :
    exAL_mt_fd M u ≠ 0 := by
  unfold exAL_mt_fd
  exact card_ne_zero_of_mem (mem_filter.mpr ⟨he, hu⟩)

/-- In a perfect matching `M`, the field stub of `u` is matched by a field edge iff `M` contains
the pair of the field stubs of `u` and of some cell `w`. -/
theorem exAL_mt_fd_ne_zero_iff_exists {M : Finset (Sym2 (exAL_Vtx L))}
    (hM : M ∈ evenDetMatchings (exAL_Vtx L)) (u : InfraSite L) :
    exAL_mt_fd M u ≠ 0 ↔ ∃ w : InfraSite L, exAL_fld L u w ∈ M := by
  constructor
  · intro h
    unfold exAL_mt_fd at h
    obtain ⟨e, he⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
    obtain ⟨he1, he2⟩ := mem_filter.mp he
    obtain ⟨heM, hef⟩ := exAL_mt_mem_fieldPart.mp he1
    obtain ⟨v, w, -, rfl⟩ := exAL_mt_mem_fieldSet.mp hef
    rcases (exAL_mt_mem_fld.mp he2).2 with rfl | rfl
    · exact ⟨w, heM⟩
    · exact ⟨v, by rw [exAL_mt_fld_comm]; exact heM⟩
  · rintro ⟨w, hw⟩
    have huw : u ≠ w := by
      rintro rfl
      exact exAL_mt_not_diag hM hw (Sym2.mk_isDiag_iff.mpr rfl)
    exact exAL_mt_fd_ne_zero_of_mem
      (exAL_mt_mem_fieldPart.mpr ⟨hw, exAL_mt_fld_mem_fieldSet huw⟩)
      (exAL_mt_mem_fld.mpr ⟨rfl, Or.inl rfl⟩)

/-- The vertex `(u, α)` is a field stub of a cell of `T` iff `α = 13` and `u ∈ T`. -/
theorem exAL_mt_mem_fstubs {T : Finset (InfraSite L)} {u : InfraSite L} {α : Fin 22} :
    exAL_cell L u α ∈ exAL_fstubs L T ↔ α = 13 ∧ u ∈ T := by
  unfold exAL_fstubs
  rw [mem_image]
  constructor
  · rintro ⟨w, hw, h⟩
    obtain ⟨rfl, rfl⟩ := exAL_cell_inj.mp h
    exact ⟨rfl, hw⟩
  · rintro ⟨rfl, hu⟩
    exact ⟨u, hu, rfl⟩

/-- A set of cells has as many field stubs as elements. -/
theorem exAL_mt_card_fstubs (T : Finset (InfraSite L)) : (exAL_fstubs L T).card = T.card := by
  unfold exAL_fstubs
  exact card_image_of_injective _ fun u w h ↦ (exAL_cell_inj.mp h).1

/-- **The field part of a perfect matching** (`L ≥ 3`) is a perfect matching of the field stubs
of the odd vertices of its active set. -/
theorem exAL_mt_fieldPart_mem (hL : 3 ≤ L) {M : Finset (Sym2 (exAL_Vtx L))}
    (hM : M ∈ exAL_pm L) :
    exAL_fieldPart L M ∈
      cubAI_matchingsOn (exAL_fstubs L (exAL_odd L (exAL_active L M))) := by
  obtain ⟨hM1, hE⟩ := exAL_mt_mem_pm.mp hM
  refine cubAI_cb_mem_matchingsOn.mpr ⟨?_, ?_, ?_⟩
  · intro e he
    rw [mem_sym2_iff]
    intro a ha
    obtain ⟨-, hef⟩ := exAL_mt_mem_fieldPart.mp he
    obtain ⟨v, w, -, rfl⟩ := exAL_mt_mem_fieldSet.mp hef
    rw [← exAL_cell_site_label a] at ha ⊢
    have h13 := (exAL_mt_mem_fld.mp ha).1
    rw [h13] at ha
    rw [exAL_mt_mem_fstubs]
    exact ⟨h13, (exAL_mt_fd_ne_zero_iff hL hM _).mp (exAL_mt_fd_ne_zero_of_mem he ha)⟩
  · intro e he
    exact exAL_mt_not_diag hM1 (exAL_mt_mem_fieldPart.mp he).1
  · intro i hi
    rw [← exAL_cell_site_label i] at hi ⊢
    obtain ⟨h13, hu⟩ := exAL_mt_mem_fstubs.mp hi
    rw [h13]
    have h1 := (exAL_mt_fd_ne_zero_iff hL hM _).mpr hu
    have h2 := exAL_mt_fd_le_one hM1 (exAL_site i)
    unfold exAL_mt_fd at h1 h2
    omega

/-! ### The matching attached to a set of torus edges and a pairing of its odd vertices -/

/-- The directions `i` with `{u, u + e_i} ∈ S`. -/
def exAL_mt_Go (S : Finset (Sym2 (InfraSite L))) (u : InfraSite L) : Finset (Fin 3) :=
  univ.filter fun i ↦ s(u, u + infraUnit L i) ∈ S

/-- The directions `i` with `{u - e_i, u} ∈ S` (written `{u - e_i, (u - e_i) + e_i}`). -/
def exAL_mt_Gi (S : Finset (Sym2 (InfraSite L))) (u : InfraSite L) : Finset (Fin 3) :=
  univ.filter fun i ↦ s(u - infraUnit L i, u - infraUnit L i + infraUnit L i) ∈ S

/-- The stubs of the cell `u` activated by a set `S` of torus edges: `a_i` if
`{u, u + e_i} ∈ S`, `b_i` if `{u - e_i, u} ∈ S`, and the field stub `13` if `u` is an odd
vertex of `S`. -/
def exAL_mt_G (S : Finset (Sym2 (InfraSite L))) (u : InfraSite L) : Finset (Fin 22) :=
  ((exAL_mt_Go S u).image exAL_out ∪ (exAL_mt_Gi S u).image exAL_in) ∪
    (if u ∈ exAL_odd L S then {13} else ∅)

/-- The set of edges of the decorated graph attached to a set `S` of torus edges and a set `P`
of field edges: in every cell the local completion of the stubs activated by `S`, the physical
edges of the edges of `S`, and the field edges of `P`. -/
def exAL_mt_build (S : Finset (Sym2 (InfraSite L))) (P : Finset (Sym2 (exAL_Vtx L))) :
    Finset (Sym2 (exAL_Vtx L)) :=
  ((univ.biUnion fun u ↦
      (exAL_localMatch (exAL_mt_G S u)).image (Sym2.map (exAL_cell L u))) ∪
    (univ.filter fun p : InfraSite L × Fin 3 ↦ s(p.1, p.1 + infraUnit L p.2) ∈ S).image
      fun p ↦ exAL_phys L p.1 p.2) ∪ P

/-- The elements of the set attached to `S` and `P`. -/
theorem exAL_mt_mem_build {S : Finset (Sym2 (InfraSite L))} {P : Finset (Sym2 (exAL_Vtx L))}
    {e : Sym2 (exAL_Vtx L)} :
    e ∈ exAL_mt_build S P ↔
      (∃ u : InfraSite L, ∃ f ∈ exAL_localMatch (exAL_mt_G S u), f.map (exAL_cell L u) = e) ∨
      (∃ (u : InfraSite L) (i : Fin 3), s(u, u + infraUnit L i) ∈ S ∧ exAL_phys L u i = e) ∨
      e ∈ P := by
  unfold exAL_mt_build
  simp only [mem_union, mem_biUnion, mem_image, mem_filter, mem_univ, true_and, Prod.exists,
    or_assoc]

/-- The physical edge `exAL_phys L u i` is selected iff `{u, u + e_i} ∈ S`. -/
theorem exAL_mt_phys_mem_build (S : Finset (Sym2 (InfraSite L)))
    {P : Finset (Sym2 (exAL_Vtx L))} (hP : P ⊆ exAL_fieldSet L) (u : InfraSite L) (i : Fin 3) :
    exAL_phys L u i ∈ exAL_mt_build S P ↔ s(u, u + infraUnit L i) ∈ S := by
  rw [exAL_mt_mem_build]
  constructor
  · rintro (⟨v, f, hf, he⟩ | ⟨v, j, hS, he⟩ | h)
    · have h1 := exAL_mt_map_mem_localSet v (filter_subset _ _ hf)
      rw [he] at h1
      exact absurd h1 (exAL_mt_phys_not_mem_localSet u i)
    · obtain ⟨rfl, rfl⟩ := exAL_mt_phys_inj he
      exact hS
    · exact absurd (exAL_mt_phys_mem_physSet u i) (exAL_mt_field_not_mem_physSet (hP h))
  · intro h
    exact Or.inr (Or.inl ⟨u, i, h, rfl⟩)

/-- The copy of a local edge `f` in the cell `u` is selected iff `f` belongs to the local
completion of the stubs of `u` activated by `S`. -/
theorem exAL_mt_map_mem_build (S : Finset (Sym2 (InfraSite L)))
    {P : Finset (Sym2 (exAL_Vtx L))} (hP : P ⊆ exAL_fieldSet L) (u : InfraSite L)
    {f : Sym2 (Fin 22)} (hf : f ∈ exAL_localEdges) :
    f.map (exAL_cell L u) ∈ exAL_mt_build S P ↔ f ∈ exAL_localMatch (exAL_mt_G S u) := by
  rw [exAL_mt_mem_build]
  constructor
  · rintro (⟨v, g, hg, he⟩ | ⟨v, j, -, he⟩ | h)
    · obtain ⟨rfl, rfl⟩ := exAL_mt_map_inj he
      exact hg
    · have h1 := exAL_mt_map_mem_localSet u hf
      rw [← he] at h1
      exact absurd h1 (exAL_mt_phys_not_mem_localSet v j)
    · exact absurd (exAL_mt_map_mem_localSet u hf) (exAL_mt_field_not_mem_localSet (hP h))
  · intro h
    exact Or.inl ⟨u, f, h, rfl⟩

/-- The field part of the set attached to `S` and a set `P` of field edges is `P`. -/
theorem exAL_mt_fieldPart_build (S : Finset (Sym2 (InfraSite L)))
    {P : Finset (Sym2 (exAL_Vtx L))} (hP : P ⊆ exAL_fieldSet L) :
    exAL_fieldPart L (exAL_mt_build S P) = P := by
  ext e
  rw [exAL_mt_mem_fieldPart, exAL_mt_mem_build]
  constructor
  · rintro ⟨⟨v, f, hf, rfl⟩ | ⟨v, j, -, rfl⟩ | h, hfl⟩
    · exact absurd (exAL_mt_map_mem_localSet v (filter_subset _ _ hf))
        (exAL_mt_field_not_mem_localSet hfl)
    · exact absurd (exAL_mt_phys_mem_physSet v j) (exAL_mt_field_not_mem_physSet hfl)
    · exact h
  · intro h
    exact ⟨Or.inr (Or.inr h), hP h⟩

/-- The active physical stubs of the set attached to `S` and `P` are those activated by `S`. -/
theorem exAL_mt_Fp_build (S : Finset (Sym2 (InfraSite L)))
    {P : Finset (Sym2 (exAL_Vtx L))} (hP : P ⊆ exAL_fieldSet L) (u : InfraSite L) :
    exAL_mt_Fp (exAL_mt_build S P) u =
      (exAL_mt_Go S u).image exAL_out ∪ (exAL_mt_Gi S u).image exAL_in := by
  unfold exAL_mt_Fp exAL_mt_Fo exAL_mt_Fi exAL_mt_Go exAL_mt_Gi
  simp only [exAL_mt_phys_mem_build S hP]

/-- The number of field edges at `(u, 13)` in the set attached to `S` and `P` is the number of
elements of `P` through `(u, 13)`. -/
theorem exAL_mt_fd_build (S : Finset (Sym2 (InfraSite L)))
    {P : Finset (Sym2 (exAL_Vtx L))} (hP : P ⊆ exAL_fieldSet L) (u : InfraSite L) :
    exAL_mt_fd (exAL_mt_build S P) u = (P.filter fun e ↦ exAL_cell L u 13 ∈ e).card := by
  unfold exAL_mt_fd
  rw [exAL_mt_fieldPart_build S hP]

/-- A perfect matching of the field stubs of a set of cells consists of field edges. -/
theorem exAL_mt_matching_subset {T : Finset (InfraSite L)} {P : Finset (Sym2 (exAL_Vtx L))}
    (hP : P ∈ cubAI_matchingsOn (exAL_fstubs L T)) : P ⊆ exAL_fieldSet L := by
  intro e he
  obtain ⟨hsub, hdiag, -⟩ := cubAI_cb_mem_matchingsOn.mp hP
  have h1 := mem_sym2_iff.mp (hsub he)
  have h2 := hdiag e he
  induction e using Sym2.ind with
  | _ x y =>
    have hx := h1 x (Sym2.mem_mk_left x y)
    have hy := h1 y (Sym2.mem_mk_right x y)
    rw [← exAL_cell_site_label x, exAL_mt_mem_fstubs] at hx
    rw [← exAL_cell_site_label y, exAL_mt_mem_fstubs] at hy
    rw [exAL_mk_mem_fieldSet]
    refine ⟨hx.1, hy.1, fun h ↦ h2 ?_⟩
    rw [Sym2.mk_isDiag_iff]
    exact exAL_vtx_ext h (hx.1.trans hy.1.symm)

/-- In a perfect matching of the field stubs of the cells of `T`, exactly one pair ends at the
field stub of a cell of `T` and none at the field stub of another cell. -/
theorem exAL_mt_matching_fd {T : Finset (InfraSite L)} {P : Finset (Sym2 (exAL_Vtx L))}
    (hP : P ∈ cubAI_matchingsOn (exAL_fstubs L T)) (u : InfraSite L) :
    (P.filter fun e ↦ exAL_cell L u 13 ∈ e).card = if u ∈ T then 1 else 0 := by
  obtain ⟨hsub, -, hone⟩ := cubAI_cb_mem_matchingsOn.mp hP
  split_ifs with hu
  · exact hone _ (exAL_mt_mem_fstubs.mpr ⟨rfl, hu⟩)
  · rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro e he
    obtain ⟨he1, he2⟩ := mem_filter.mp he
    exact hu (exAL_mt_mem_fstubs.mp (mem_sym2_iff.mp (hsub he1) _ he2)).2

/-- The active stubs of the matching attached to `S` and a pairing `P` of the field stubs of
the odd vertices of `S` are the stubs activated by `S`. -/
theorem exAL_mt_F_build (S : Finset (Sym2 (InfraSite L))) {P : Finset (Sym2 (exAL_Vtx L))}
    (hP : P ∈ cubAI_matchingsOn (exAL_fstubs L (exAL_odd L S))) (u : InfraSite L) :
    exAL_mt_F (exAL_mt_build S P) u = exAL_mt_G S u := by
  have hPf := exAL_mt_matching_subset hP
  unfold exAL_mt_F exAL_mt_G
  rw [exAL_mt_Fp_build S hPf, exAL_mt_fd_build S hPf, exAL_mt_matching_fd hP]
  by_cases hu : u ∈ exAL_odd L S
  · simp only [hu, ↓reduceIte, one_ne_zero]
  · simp only [hu, ↓reduceIte]

/-- The local configurations of the set attached to `S` and `P` are the local completions of
the activated stubs. -/
theorem exAL_mt_N_build (S : Finset (Sym2 (InfraSite L))) {P : Finset (Sym2 (exAL_Vtx L))}
    (hP : P ⊆ exAL_fieldSet L) (u : InfraSite L) :
    exAL_mt_N (exAL_mt_build S P) u = exAL_localMatch (exAL_mt_G S u) := by
  ext f
  unfold exAL_mt_N
  rw [mem_filter]
  constructor
  · rintro ⟨hf, h⟩
    exact (exAL_mt_map_mem_build S hP u hf).mp h
  · intro h
    have hf : f ∈ exAL_localEdges := filter_subset _ _ h
    exact ⟨hf, (exAL_mt_map_mem_build S hP u hf).mpr h⟩

/-- The set attached to `S` and a set `P` of field edges consists of edges of the decorated
graph. -/
theorem exAL_mt_build_subset (S : Finset (Sym2 (InfraSite L)))
    {P : Finset (Sym2 (exAL_Vtx L))} (hP : P ⊆ exAL_fieldSet L) :
    exAL_mt_build S P ⊆ exAL_edges L := by
  intro e he
  rcases exAL_mt_mem_build.mp he with ⟨u, f, hf, rfl⟩ | ⟨u, i, -, rfl⟩ | h
  · exact exAL_mt_mem_edges.mpr (Or.inl (exAL_mt_map_mem_localSet u (filter_subset _ _ hf)))
  · exact exAL_mt_mem_edges.mpr (Or.inr (Or.inl (exAL_mt_phys_mem_physSet u i)))
  · exact exAL_mt_mem_edges.mpr (Or.inr (Or.inr (hP h)))

/-- The set attached to `S` and a loopless set `P` contains no loop. -/
theorem exAL_mt_build_not_diag (S : Finset (Sym2 (InfraSite L)))
    {P : Finset (Sym2 (exAL_Vtx L))} (hP : ∀ e ∈ P, ¬ e.IsDiag) :
    ∀ e ∈ exAL_mt_build S P, ¬ e.IsDiag := by
  intro e he
  rcases exAL_mt_mem_build.mp he with ⟨u, f, hf, rfl⟩ | ⟨u, i, -, rfl⟩ | h
  · rw [Sym2.isDiag_map (exAL_cell_injective u)]
    exact exAL_localEdges_not_diag f (filter_subset _ _ hf)
  · unfold exAL_phys
    rw [Sym2.mk_isDiag_iff, exAL_cell_inj]
    exact fun h ↦ exAL_out_ne_in i i h.2
  · exact hP e h

/-- For `L ≥ 3` the degree of `u` in a set `S` of torus edges is the number of directions `i`
with `{u, u + e_i} ∈ S` plus the number of directions `i` with `{u - e_i, u} ∈ S`. -/
theorem exAL_mt_deg_eq (hL : 3 ≤ L) {S : Finset (Sym2 (InfraSite L))}
    (hS : S ⊆ infraEdges L) (u : InfraSite L) :
    (S.filter fun e ↦ u ∈ e).card = (exAL_mt_Go S u).card + (exAL_mt_Gi S u).card := by
  have hQ : S = (univ.filter fun p : InfraSite L × Fin 3 ↦
      s(p.1, p.1 + infraUnit L p.2) ∈ S).image fun p ↦ s(p.1, p.1 + infraUnit L p.2) := by
    ext e
    rw [mem_image]
    constructor
    · intro he
      have h1 := hS he
      unfold infraEdges at h1
      obtain ⟨p, -, rfl⟩ := mem_image.mp h1
      exact ⟨p, mem_filter.mpr ⟨mem_univ _, he⟩, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact (mem_filter.mp hp).2
  conv_lhs => rw [hQ]
  rw [cubAK_mt_deg_image hL]
  simp only [mem_filter, mem_univ, true_and]
  rfl

/-- For `L ≥ 3` every cell has an even number of stubs activated by a set of torus edges: the
field stub restores the parity at the odd vertices. -/
theorem exAL_mt_even_G (hL : 3 ≤ L) {S : Finset (Sym2 (InfraSite L))}
    (hS : S ⊆ infraEdges L) (u : InfraSite L) : Even (exAL_mt_G S u).card := by
  have hdeg := exAL_mt_deg_eq hL hS u
  unfold exAL_mt_G
  by_cases hu : u ∈ exAL_odd L S
  · have hodd := exAL_mem_odd.mp hu
    simp only [hu, ↓reduceIte]
    rw [card_union_of_disjoint, card_singleton, exAL_mt_card_stubs, ← hdeg]
    · exact hodd.add_one
    · rw [disjoint_singleton_right]
      intro h
      rcases mem_union.mp h with h | h
      · obtain ⟨i, -, hi⟩ := mem_image.mp h
        exact exAL_out_ne_fs i hi
      · obtain ⟨i, -, hi⟩ := mem_image.mp h
        exact exAL_in_ne_fs i hi
  · simp only [hu, ↓reduceIte, union_empty]
    rw [exAL_mt_card_stubs, ← hdeg]
    exact Nat.not_odd_iff_even.mp fun h ↦ hu (exAL_mem_odd.mpr h)

/-- For `L ≥ 3`, a set `S` of torus edges and a pairing `P` of the field stubs of its odd
vertices, the attached set of edges is a perfect matching of the decorated graph. -/
theorem exAL_mt_build_mem_pm (hL : 3 ≤ L) {S : Finset (Sym2 (InfraSite L))}
    (hS : S ⊆ infraEdges L) {P : Finset (Sym2 (exAL_Vtx L))}
    (hP : P ∈ cubAI_matchingsOn (exAL_fstubs L (exAL_odd L S))) :
    exAL_mt_build S P ∈ exAL_pm L := by
  have hPf := exAL_mt_matching_subset hP
  have hE := exAL_mt_build_subset S hPf
  refine exAL_mt_mem_pm.mpr ⟨exAL_mt_mem_evenDet_of_local hE
    (exAL_mt_build_not_diag S (cubAI_cb_mem_matchingsOn.mp hP).2.1) (fun u ↦ ?_) (fun u ↦ ?_)
    (fun u ↦ ?_), hE⟩
  · rw [exAL_mt_fd_build S hPf, exAL_mt_matching_fd hP]
    split_ifs <;> omega
  · rw [exAL_mt_N_build S hPf, exAL_mt_F_build S hP]
  · rw [exAL_mt_F_build S hP]
    exact exAL_mt_even_G hL hS u

/-- The active set of the set attached to a set `S` of torus edges is `S`. -/
theorem exAL_mt_active_build {S : Finset (Sym2 (InfraSite L))} (hS : S ⊆ infraEdges L)
    {P : Finset (Sym2 (exAL_Vtx L))} (hP : P ⊆ exAL_fieldSet L) :
    exAL_active L (exAL_mt_build S P) = S := by
  ext e
  unfold exAL_active
  simp only [mem_image, mem_filter, mem_univ, true_and, exAL_mt_phys_mem_build S hP]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact hp
  · intro he
    have h1 := hS he
    unfold infraEdges at h1
    obtain ⟨p, -, rfl⟩ := mem_image.mp h1
    exact ⟨p, he, rfl⟩

/-! ### The bijection, the multiplicity and the weights -/

/-- **The matchings with a prescribed active set** (`L ≥ 3`). For a set `A` of torus edges, the
field part is a bijection from the perfect matchings of the decorated graph with active set `A`
onto the perfect matchings (pairings) of the field stubs of the odd vertices of `A`. -/
theorem exAL_fieldPart_bijOn (hL : 3 ≤ L) {A : Finset (Sym2 (InfraSite L))}
    (hA : A ⊆ infraEdges L) :
    Set.BijOn (exAL_fieldPart L)
      (↑((exAL_pm L).filter fun M ↦ exAL_active L M = A) : Set (Finset (Sym2 (exAL_Vtx L))))
      (↑(cubAI_matchingsOn (exAL_fstubs L (exAL_odd L A))) :
        Set (Finset (Sym2 (exAL_Vtx L)))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro M hM
    rw [mem_coe, mem_filter] at hM
    rw [mem_coe, ← hM.2]
    exact exAL_mt_fieldPart_mem hL hM.1
  · intro M1 h1 M2 h2 h
    rw [mem_coe, mem_filter] at h1 h2
    obtain ⟨h1m, h1e⟩ := exAL_mt_mem_pm.mp h1.1
    obtain ⟨h2m, h2e⟩ := exAL_mt_mem_pm.mp h2.1
    have hp : ∀ u i, exAL_phys L u i ∈ M1 ↔ exAL_phys L u i ∈ M2 := fun u i ↦ by
      rw [exAL_mt_phys_mem_iff_active hL, exAL_mt_phys_mem_iff_active hL M2, h1.2, h2.2]
    have hF : ∀ u, exAL_mt_F M1 u = exAL_mt_F M2 u := fun u ↦ by
      unfold exAL_mt_F exAL_mt_Fp exAL_mt_Fo exAL_mt_Fi exAL_mt_fd
      simp only [hp, h]
    have hN : ∀ u, exAL_mt_N M1 u = exAL_mt_N M2 u := fun u ↦ by
      rw [(exAL_mt_local h1m h1e u).1, (exAL_mt_local h2m h2e u).1, hF]
    exact subset_antisymm
      (exAL_mt_subset_of_parts h1e (fun u i ↦ (hp u i).mp) h.subset fun u ↦ (hN u).subset)
      (exAL_mt_subset_of_parts h2e (fun u i ↦ (hp u i).mpr) h.symm.subset
        fun u ↦ (hN u).symm.subset)
  · intro P hP
    rw [mem_coe] at hP
    have hPf := exAL_mt_matching_subset hP
    refine ⟨exAL_mt_build A P, ?_, exAL_mt_fieldPart_build A hPf⟩
    rw [mem_coe, mem_filter]
    exact ⟨exAL_mt_build_mem_pm hL hA hP, exAL_mt_active_build hA hPf⟩

/-- For `L ≥ 2` a set of torus edges has an even number of odd vertices (handshake lemma). -/
theorem exAL_even_card_odd (hL : 2 ≤ L) {A : Finset (Sym2 (InfraSite L))}
    (hA : A ⊆ infraEdges L) : Even (exAL_odd L A).card := by
  unfold exAL_odd
  refine exAL_even_card_oddVertices A fun e he ↦ ?_
  have h1 := hA he
  unfold infraEdges at h1
  obtain ⟨p, -, rfl⟩ := mem_image.mp h1
  rw [Sym2.mk_isDiag_iff]
  intro h
  exact cubAK_mt_unit_ne_zero hL p.2 (add_eq_left.mp h.symm)

/-- **The multiplicity `d_k = (2k-1)!!`** (`L ≥ 3`, tex l.4027): a set `A` of torus edges with
`2k` odd vertices is the active set of exactly `d_k` perfect matchings of the decorated graph
(the `2k` active field stubs can be paired in `d_k` ways). -/
theorem exAL_card_fibre (hL : 3 ≤ L) {A : Finset (Sym2 (InfraSite L))}
    (hA : A ⊆ infraEdges L) :
    ((exAL_pm L).filter fun M ↦ exAL_active L M = A).card =
      exAL_dfact ((exAL_odd L A).card / 2) := by
  have hb := exAL_fieldPart_bijOn hL hA
  rw [card_nbij (exAL_fieldPart L) hb.mapsTo hb.injOn hb.surjOn,
    exAL_card_matchingsOn_dfact _
      (by rw [exAL_mt_card_fstubs]; exact exAL_even_card_odd (by omega) hA),
    exAL_mt_card_fstubs]

/-- The entry of `W_L(v, q)` at an unordered pair: `1` on local edges, `v` on physical edges,
`q` on field edges, `0` elsewhere. -/
theorem exAL_mt_WL_apply (R : Type*) [CommRing R] (v q : R) (e : Sym2 (exAL_Vtx L)) :
    exAL_WL R L v q e.inf e.sup =
      if e ∈ exAL_localSet L then 1
      else if e ∈ exAL_physSet L then v
      else if e ∈ exAL_fieldSet L then q else 0 := by
  unfold exAL_WL
  rw [Matrix.of_apply, cubAI_mk_inf_sup]

/-- No edge of the decorated graph is a loop. -/
theorem exAL_edges_not_diag {e : Sym2 (exAL_Vtx L)} (he : e ∈ exAL_edges L) : ¬ e.IsDiag := by
  rcases exAL_mt_mem_edges.mp he with hl | hp | hf
  · obtain ⟨u, f, hf, rfl⟩ := exAL_mt_mem_localSet.mp hl
    rw [Sym2.isDiag_map (exAL_cell_injective u)]
    exact exAL_localEdges_not_diag f hf
  · obtain ⟨u, i, rfl⟩ := exAL_mt_mem_physSet.mp hp
    unfold exAL_phys
    rw [Sym2.mk_isDiag_iff, exAL_cell_inj]
    exact fun h ↦ exAL_out_ne_in i i h.2
  · obtain ⟨u, w, huw, rfl⟩ := exAL_mt_mem_fieldSet.mp hf
    unfold exAL_fld
    rw [Sym2.mk_isDiag_iff, exAL_cell_inj]
    exact fun h ↦ huw h.1

/-- **The underlying graph of `W_L(v, q)`** is the decorated graph, as soon as `1`, `v` and `q`
are nonzero (e.g. over `ℤ[v, q]`, or over `R⟦v, q⟧` for a nontrivial ring `R`). -/
theorem exAL_graph_WL (R : Type*) [CommRing R] {v q : R} (h1 : (1 : R) ≠ 0) (hv : v ≠ 0)
    (hq : q ≠ 0) : cubAI_graph (exAL_WL R L v q) = exAL_edges L := by
  classical
  unfold cubAI_graph
  ext e
  rw [mem_filter, exAL_mt_WL_apply]
  constructor
  · rintro ⟨-, -, hw⟩
    rw [exAL_mt_mem_edges]
    by_contra hne
    rw [not_or, not_or] at hne
    simp only [hne.1, hne.2.1, hne.2.2, ↓reduceIte, ne_eq, not_true_eq_false] at hw
  · intro he
    refine ⟨mem_univ _, exAL_edges_not_diag he, ?_⟩
    rcases exAL_mt_mem_edges.mp he with hl | hp | hf
    · simp only [hl, ↓reduceIte]
      exact h1
    · have hl : e ∉ exAL_localSet L := fun hl ↦ by
        obtain ⟨u, i, rfl⟩ := exAL_mt_mem_physSet.mp hp
        exact exAL_mt_phys_not_mem_localSet u i hl
      simp only [hl, hp, ↓reduceIte]
      exact hv
    · simp only [exAL_mt_field_not_mem_localSet hf, exAL_mt_field_not_mem_physSet hf, hf,
        ↓reduceIte]
      exact hq

/-- **The underlying graph of `A_L(v, q)`** is the decorated graph, as soon as `1`, `v` and `q`
are nonzero; the perfect matchings of that graph are `exAL_pm L`. -/
theorem exAL_graph_AL (R : Type*) [CommRing R] {v q : R} (h1 : (1 : R) ≠ 0) (hv : v ≠ 0)
    (hq : q ≠ 0) :
    cubAI_graph (exAL_AL R L v q) = exAL_edges L ∧
      cubAI_perfectMatchings (cubAI_graph (exAL_AL R L v q)) = exAL_pm L := by
  have h : cubAI_graph (exAL_AL R L v q) = exAL_edges L := by
    unfold exAL_AL
    rw [cubAI_graph_signMat, exAL_graph_WL R h1 hv hq]
  exact ⟨h, by rw [h]; rfl⟩

/-- A perfect matching of the decorated graph with active set `A` has `|∂A| / 2` field edges
(`L ≥ 3`). -/
theorem exAL_card_fieldPart (hL : 3 ≤ L) {M : Finset (Sym2 (exAL_Vtx L))}
    (hM : M ∈ exAL_pm L) :
    (exAL_fieldPart L M).card = (exAL_odd L (exAL_active L M)).card / 2 := by
  have h2 := exAL_two_mul_card_matching (exAL_mt_fieldPart_mem hL hM)
  rw [exAL_mt_card_fstubs] at h2
  omega

/-- **Weights.** The weight `∏_{e ∈ M} w_e` of a perfect matching `M` of the decorated graph
for `W_L(v, q)` is `v^{|A|} q^{|∂A|/2}`, `A` the active set (`L ≥ 3`, any commutative ring). -/
theorem exAL_weight_eq (hL : 3 ≤ L) (R : Type*) [CommRing R] (v q : R)
    {M : Finset (Sym2 (exAL_Vtx L))} (hM : M ∈ exAL_pm L) :
    ∏ e ∈ M, exAL_WL R L v q e.inf e.sup =
      v ^ (exAL_active L M).card * q ^ ((exAL_odd L (exAL_active L M)).card / 2) := by
  have hE := (exAL_mt_mem_pm.mp hM).2
  have h : ∀ e ∈ M, exAL_WL R L v q e.inf e.sup =
      (if e ∈ exAL_physSet L then v else 1) * (if e ∈ exAL_fieldSet L then q else 1) := by
    intro e he
    rw [exAL_mt_WL_apply]
    rcases exAL_mt_mem_edges.mp (hE he) with hl | hp | hf
    · have h1 : e ∉ exAL_physSet L := fun hp ↦ by
        obtain ⟨u, i, rfl⟩ := exAL_mt_mem_physSet.mp hp
        exact exAL_mt_phys_not_mem_localSet u i hl
      have h2 : e ∉ exAL_fieldSet L := fun hf ↦ exAL_mt_field_not_mem_localSet hf hl
      simp only [hl, h1, h2, ↓reduceIte, mul_one]
    · have h1 : e ∉ exAL_localSet L := fun hl ↦ by
        obtain ⟨u, i, rfl⟩ := exAL_mt_mem_physSet.mp hp
        exact exAL_mt_phys_not_mem_localSet u i hl
      have h2 : e ∉ exAL_fieldSet L := fun hf ↦ exAL_mt_field_not_mem_physSet hf hp
      simp only [h1, hp, h2, ↓reduceIte, mul_one]
    · have h1 := exAL_mt_field_not_mem_localSet hf
      have h2 := exAL_mt_field_not_mem_physSet hf
      simp only [h1, h2, hf, ↓reduceIte, one_mul]
  have h2 := exAL_two_mul_card_matching (exAL_mt_fieldPart_mem hL hM)
  rw [exAL_mt_card_fstubs] at h2
  unfold exAL_fieldPart at h2
  rw [prod_congr rfl h, prod_mul_distrib, prod_ite, prod_ite, prod_const_one, prod_const_one,
    mul_one, mul_one, prod_const, prod_const, exAL_mt_card_phys hL]
  congr 2
  omega

/-- **The hafnian identity `field:haf`** (tex l.4028-4030; `L ≥ 3`, any commutative ring, any
`v, q`): `Haf W_L(v, q) = ∑_A d_{|∂A|/2} v^{|A|} q^{|∂A|/2}`, the sum running over all sets `A`
of torus edges. -/
theorem exAL_Haf_WL (hL : 3 ≤ L) (R : Type*) [CommRing R] (v q : R) :
    cubAI_Haf (exAL_WL R L v q) =
      ∑ A ∈ (infraEdges L).powerset,
        ((exAL_dfact ((exAL_odd L A).card / 2) : ℕ) : R) * v ^ A.card *
          q ^ ((exAL_odd L A).card / 2) := by
  rw [cubAI_Haf_eq_evenDetHaf, evenDetHaf]
  have h1 : ∑ M ∈ evenDetMatchings (exAL_Vtx L), ∏ e ∈ M, exAL_WL R L v q e.inf e.sup =
      ∑ M ∈ exAL_pm L, ∏ e ∈ M, exAL_WL R L v q e.inf e.sup := by
    symm
    refine sum_subset (filter_subset _ _) fun M hM hM2 ↦ ?_
    have hns : ¬ M ⊆ exAL_edges L := fun h ↦ hM2 (exAL_mt_mem_pm.mpr ⟨hM, h⟩)
    obtain ⟨e, he, hne⟩ := not_subset.mp hns
    refine prod_eq_zero he ?_
    rw [exAL_mt_mem_edges, not_or, not_or] at hne
    rw [exAL_mt_WL_apply]
    simp only [hne.1, hne.2.1, hne.2.2, ↓reduceIte]
  rw [h1, ← sum_fiberwise_of_maps_to (g := exAL_active L) (t := (infraEdges L).powerset)
    (fun M _ ↦ mem_powerset.mpr (exAL_mt_active_subset M))]
  refine sum_congr rfl fun A hA ↦ ?_
  have hA2 := mem_powerset.mp hA
  have hw : ∀ M ∈ (exAL_pm L).filter (fun M ↦ exAL_active L M = A),
      ∏ e ∈ M, exAL_WL R L v q e.inf e.sup =
        v ^ A.card * q ^ ((exAL_odd L A).card / 2) := by
    intro M hM
    obtain ⟨hM1, hM2⟩ := mem_filter.mp hM
    rw [exAL_weight_eq hL R v q hM1, hM2]
  rw [sum_congr rfl hw, sum_const, exAL_card_fibre hL hA2, nsmul_eq_mul, mul_assoc]

/-- **Weighted matching sums** (`L ≥ 3`, any commutative ring): for a weight `g k` depending on
the number `k` of field edges of a matching,
`∑_M g(k_M) ∏_{e ∈ M} w_e = ∑_A d_{|∂A|/2} g(|∂A|/2) v^{|A|} q^{|∂A|/2}`, the first sum running
over the perfect matchings of the decorated graph. With `g = 1` this is `field:haf`; a weight
with `d_k g(k) = 1` removes the multiplicity (tex l.4053). -/
theorem exAL_sum_pm_weighted (hL : 3 ≤ L) (R : Type*) [CommRing R] (v q : R) (g : ℕ → R) :
    ∑ M ∈ exAL_pm L, g (exAL_fieldPart L M).card * ∏ e ∈ M, exAL_WL R L v q e.inf e.sup =
      ∑ A ∈ (infraEdges L).powerset,
        ((exAL_dfact ((exAL_odd L A).card / 2) : ℕ) : R) * g ((exAL_odd L A).card / 2) *
          v ^ A.card * q ^ ((exAL_odd L A).card / 2) := by
  rw [← sum_fiberwise_of_maps_to (g := exAL_active L) (t := (infraEdges L).powerset)
    (fun M _ ↦ mem_powerset.mpr (exAL_mt_active_subset M))]
  refine sum_congr rfl fun A hA ↦ ?_
  have hA2 := mem_powerset.mp hA
  have hw : ∀ M ∈ (exAL_pm L).filter (fun M ↦ exAL_active L M = A),
      g (exAL_fieldPart L M).card * ∏ e ∈ M, exAL_WL R L v q e.inf e.sup =
        g ((exAL_odd L A).card / 2) * (v ^ A.card * q ^ ((exAL_odd L A).card / 2)) := by
    intro M hM
    obtain ⟨hM1, hM2⟩ := mem_filter.mp hM
    rw [exAL_weight_eq hL R v q hM1, exAL_card_fieldPart hL hM1, hM2]
  rw [sum_congr rfl hw, sum_const, exAL_card_fibre hL hA2, nsmul_eq_mul]
  ring

/-- **The hafnian identity `field:haf` over `ℤ[v, q]`** (`L ≥ 3`): the hafnian of the unsigned
matrix `W_L` is the matching polynomial `P̃_L(v, q) = ∑_A d_{|∂A|/2} v^{|A|} q^{|∂A|/2}`. -/
theorem exAL_Haf_W (hL : 3 ≤ L) : cubAI_Haf (exAL_W L) = exAL_Ptilde L := by
  unfold exAL_W exAL_Ptilde
  rw [exAL_Haf_WL hL]
  refine sum_congr rfl fun A _ ↦ ?_
  rw [map_natCast]

/-- The hafnian of `W_L(v, q)` over any commutative ring is the value of the matching
polynomial `P̃_L` at `(v, q)` (`L ≥ 3`). -/
theorem exAL_Haf_WL_eq_aeval (hL : 3 ≤ L) (R : Type*) [CommRing R] (v q : R) :
    cubAI_Haf (exAL_WL R L v q) =
      MvPolynomial.aeval (![v, q] : Fin 2 → R) (exAL_Ptilde L) := by
  rw [exAL_Haf_WL hL, exAL_Ptilde, map_sum]
  refine sum_congr rfl fun A _ ↦ ?_
  simp

end Ising3D
