import Ising.PaperII.MagneticField.Matchings.GadgetDefs

/-!
# Stage ExAL (local gadget): basic facts on the decorated graph

* cells and labels of the vertices `exAL_Vtx L`;
* the lexicographic order (`exAL_lt_iff_lex`), its restriction to a cell and to the field stubs
  (`exAL_cell_lt_cell_iff`, `exAL_fstub_lt_iff`: the field stubs are ordered by the cell key
  `exAL_ckey`, i.e. by the lexicographic order of the cells);
* membership in the local, physical and field edge sets;
* elementary facts on the labels of the gadget.
-/

set_option autoImplicit false

open Finset

namespace Ising3D

variable {L : ℕ}

/-! ### Cells and labels -/

/-- The cell of the vertex `(u, α)` is `u`. -/
@[simp] theorem exAL_site_cell (u : InfraSite L) (α : Fin 22) :
    exAL_site (exAL_cell L u α) = u := rfl

/-- The label of the vertex `(u, α)` is `α`. -/
@[simp] theorem exAL_label_cell (u : InfraSite L) (α : Fin 22) :
    exAL_label (exAL_cell L u α) = α := rfl

/-- Every vertex is the vertex of its cell and its label. -/
theorem exAL_cell_site_label (x : exAL_Vtx L) :
    exAL_cell L (exAL_site x) (exAL_label x) = x := rfl

/-- A vertex is determined by its cell and its label. -/
theorem exAL_vtx_ext {x y : exAL_Vtx L} (h1 : exAL_site x = exAL_site y)
    (h2 : exAL_label x = exAL_label y) : x = y :=
  Prod.ext h1 h2

/-- Two vertices `(u, α)`, `(w, β)` are equal iff `u = w` and `α = β`. -/
theorem exAL_cell_inj {u w : InfraSite L} {α β : Fin 22} :
    exAL_cell L u α = exAL_cell L w β ↔ u = w ∧ α = β :=
  Prod.mk_inj

/-- The cell embedding `α ↦ (u, α)` is injective. -/
theorem exAL_cell_injective (u : InfraSite L) : Function.Injective (exAL_cell L u) :=
  fun _ _ h ↦ (exAL_cell_inj.mp h).2

/-! ### The lexicographic order -/

/-- The order of the decorated graph is the order of the keys. -/
theorem exAL_lt_iff_key [NeZero L] (x y : exAL_Vtx L) :
    x < y ↔ exAL_key L x < exAL_key L y := Iff.rfl

/-- The order of the cell keys is the lexicographic order of `(u₁, u₂, u₃)`, the cells being
represented in `{0, …, L-1}³`. -/
theorem exAL_ckey_lt_iff_lex [NeZero L] (u w : InfraSite L) :
    exAL_ckey L u < exAL_ckey L w ↔
      (u 0).val < (w 0).val ∨ ((u 0).val = (w 0).val ∧ (u 1).val < (w 1).val) ∨
      ((u 0).val = (w 0).val ∧ (u 1).val = (w 1).val ∧ (u 2).val < (w 2).val) := by
  have hv : ∀ (z : InfraSite L) (i : Fin 3), (z i).val < L := fun z i ↦ ZMod.val_lt _
  unfold exAL_ckey
  rw [cubAK_lt_mixed (hv u 2) (hv w 2), cubAK_lt_mixed (hv u 1) (hv w 1),
    cubAK_eq_mixed (hv u 1) (hv w 1)]
  tauto

/-- The order of the decorated graph: first the cells by their keys, then the labels. -/
theorem exAL_lt_iff_ckey [NeZero L] (x y : exAL_Vtx L) :
    x < y ↔ exAL_ckey L (exAL_site x) < exAL_ckey L (exAL_site y) ∨
      (exAL_site x = exAL_site y ∧ exAL_label x < exAL_label y) := by
  rw [exAL_lt_iff_key]
  unfold exAL_key
  rw [cubAK_lt_mixed (exAL_label x).isLt (exAL_label y).isLt, Fin.lt_def]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨exAL_ckey_injective L h1, h2⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨by rw [h1], h2⟩

/-- The order of the decorated graph is the lexicographic order of `(u₁, u₂, u₃, α)`, the cells
being represented in `{0, …, L-1}³`. -/
theorem exAL_lt_iff_lex [NeZero L] (x y : exAL_Vtx L) :
    x < y ↔
      (exAL_site x 0).val < (exAL_site y 0).val ∨
      ((exAL_site x 0).val = (exAL_site y 0).val ∧
        (exAL_site x 1).val < (exAL_site y 1).val) ∨
      ((exAL_site x 0).val = (exAL_site y 0).val ∧
        (exAL_site x 1).val = (exAL_site y 1).val ∧
        (exAL_site x 2).val < (exAL_site y 2).val) ∨
      ((exAL_site x 0).val = (exAL_site y 0).val ∧
        (exAL_site x 1).val = (exAL_site y 1).val ∧
        (exAL_site x 2).val = (exAL_site y 2).val ∧ exAL_label x < exAL_label y) := by
  rw [exAL_lt_iff_ckey, exAL_ckey_lt_iff_lex]
  constructor
  · rintro ((h | h | h) | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr ⟨by rw [h1], by rw [h1], by rw [h1], h2⟩))
  · rintro (h | h | h | ⟨h0, h1, h2, h3⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inl (Or.inr (Or.inr h))
    · refine Or.inr ⟨?_, h3⟩
      funext i
      fin_cases i
      · exact ZMod.val_injective L h0
      · exact ZMod.val_injective L h1
      · exact ZMod.val_injective L h2

/-- Inside a cell the order is the order of the labels. -/
theorem exAL_cell_lt_cell_iff [NeZero L] (u : InfraSite L) (α β : Fin 22) :
    exAL_cell L u α < exAL_cell L u β ↔ α < β := by
  rw [exAL_lt_iff_ckey]
  simp only [exAL_site_cell, exAL_label_cell, lt_self_iff_false, true_and, false_or]

/-- The field stubs are ordered by the lexicographic order of their cells. -/
theorem exAL_fstub_lt_iff [NeZero L] (u w : InfraSite L) :
    exAL_cell L u 13 < exAL_cell L w 13 ↔ exAL_ckey L u < exAL_ckey L w := by
  rw [exAL_lt_iff_ckey]
  simp only [exAL_site_cell, exAL_label_cell, lt_self_iff_false, and_false, or_false]

/-! ### Local, physical and field edges -/

/-- A pair `{x, y}` is a local edge iff `x, y` lie in the same cell and their labels form a
local edge of the gadget. -/
theorem exAL_mk_mem_localSet [NeZero L] (x y : exAL_Vtx L) :
    s(x, y) ∈ exAL_localSet L ↔
      exAL_site x = exAL_site y ∧ s(exAL_label x, exAL_label y) ∈ exAL_localEdges := by
  unfold exAL_localSet
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨u, f⟩, hf, he⟩
    rw [Finset.mem_product] at hf
    induction f using Sym2.ind with
    | _ a b =>
      rw [Sym2.map_mk, Sym2.eq_iff] at he
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨rfl, hf.2⟩
      · exact ⟨rfl, by rw [Sym2.eq_swap]; exact hf.2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨(exAL_site x, s(exAL_label x, exAL_label y)), ?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_univ _, h2⟩
    · rw [Sym2.map_mk]
      simp only
      rw [h1]
      conv_rhs => rw [← exAL_cell_site_label x, ← exAL_cell_site_label y, h1]

/-- A pair `{x, y}` is a physical edge iff for some direction `i` it is
`{(u, a_i), (u + e_i, b_i)}`, in one of the two orders. -/
theorem exAL_mk_mem_physSet [NeZero L] (x y : exAL_Vtx L) :
    s(x, y) ∈ exAL_physSet L ↔
      ∃ i : Fin 3,
        (exAL_label x = exAL_out i ∧ exAL_label y = exAL_in i ∧
          exAL_site y = exAL_site x + infraUnit L i) ∨
        (exAL_label x = exAL_in i ∧ exAL_label y = exAL_out i ∧
          exAL_site x = exAL_site y + infraUnit L i) := by
  unfold exAL_physSet exAL_phys
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨u, i⟩, -, he⟩
    rw [Sym2.eq_iff] at he
    refine ⟨i, ?_⟩
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl, rfl⟩
  · rintro ⟨i, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩
    · refine ⟨(exAL_site x, i), Finset.mem_univ _, ?_⟩
      simp only
      rw [← h1, ← h3, ← h2]
      rfl
    · refine ⟨(exAL_site y, i), Finset.mem_univ _, ?_⟩
      simp only
      rw [← h2, ← h3, ← h1, Sym2.eq_swap]
      rfl

/-- A pair `{x, y}` is a field edge iff `x` and `y` are the field stubs of two distinct cells. -/
theorem exAL_mk_mem_fieldSet [NeZero L] (x y : exAL_Vtx L) :
    s(x, y) ∈ exAL_fieldSet L ↔
      exAL_label x = 13 ∧ exAL_label y = 13 ∧ exAL_site x ≠ exAL_site y := by
  unfold exAL_fieldSet exAL_fld
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨u, w⟩, hp, he⟩
    have huw : u ≠ w := (Finset.mem_filter.mp hp).2
    rw [Sym2.eq_iff] at he
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl, huw⟩
    · exact ⟨rfl, rfl, huw.symm⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(exAL_site x, exAL_site y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩, ?_⟩
    simp only
    conv_rhs => rw [← exAL_cell_site_label x, ← exAL_cell_site_label y, h1, h2]

/-! ### Labels of the gadget -/

/-- No local edge joins two stubs `a_i`, `b_j`. -/
theorem exAL_out_in_notMem (i j : Fin 3) : s(exAL_out i, exAL_in j) ∉ exAL_localEdges := by
  revert i j
  decide

/-- No local edge joins two stubs `b_i`, `a_j`. -/
theorem exAL_in_out_notMem (i j : Fin 3) : s(exAL_in i, exAL_out j) ∉ exAL_localEdges := by
  revert i j
  decide

/-- The stub labels `a_i` and `b_j` are distinct. -/
theorem exAL_out_ne_in (i j : Fin 3) : exAL_out i ≠ exAL_in j := by
  revert i j
  decide

/-- The physical stubs `a_i` are not the field stub. -/
theorem exAL_out_ne_fs (i : Fin 3) : exAL_out i ≠ 13 := by
  revert i
  decide

/-- The physical stubs `b_i` are not the field stub. -/
theorem exAL_in_ne_fs (i : Fin 3) : exAL_in i ≠ 13 := by
  revert i
  decide

/-- The labels `a_i` are distinct. -/
theorem exAL_out_injective : Function.Injective exAL_out := by
  decide

/-- The labels `b_i` are distinct. -/
theorem exAL_in_injective : Function.Injective exAL_in := by
  decide

/-- No local edge is a loop. -/
theorem exAL_diag_notMem (α : Fin 22) : s(α, α) ∉ exAL_localEdges := by
  revert α
  decide

/-- No local edge of the gadget is a loop. -/
theorem exAL_localEdges_not_diag : ∀ f ∈ exAL_localEdges, ¬ f.IsDiag := by
  decide +kernel

/-- The outgoing stubs are stubs. -/
theorem exAL_out_mem_stubs (i : Fin 3) : exAL_out i ∈ exAL_stubs :=
  mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (mem_univ i)))

/-- The incoming stubs are stubs. -/
theorem exAL_in_mem_stubs (i : Fin 3) : exAL_in i ∈ exAL_stubs :=
  mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ i)))

/-- The field stub is a stub. -/
theorem exAL_fs_mem_stubs : (13 : Fin 22) ∈ exAL_stubs :=
  mem_union_right _ (mem_singleton_self _)

/-- The pair edges are local edges. -/
theorem exAL_refEdges_subset : exAL_refEdges ⊆ exAL_localEdges :=
  Finset.subset_union_right

end Ising3D
