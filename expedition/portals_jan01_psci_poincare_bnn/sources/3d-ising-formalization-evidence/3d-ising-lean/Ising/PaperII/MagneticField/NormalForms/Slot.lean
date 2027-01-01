import Ising.PaperII.MagneticField.NormalForms.NfDefs

/-!
# Stage ExAM: semantics of slots

A slot of the decorated field torus `𝒟_L`, `L = 2n + 5`, is a slot type `τ` (a local edge
`{α < β}` of the seven-port gadget, a physical edge of direction `j` with a wrap bit, or a field
edge) with six coordinates `c ∈ {0, …, 2n + 4}⁶`: a first cell and a second cell
(`exAM_slotOK`). This file proves that slots describe the edges of `𝒟_L` faithfully:

* the affine relation builders `exAM_relVLt`, `exAM_relVEq`, `exAM_relCLt`, the type relation
  `exAM_typeRel` and the cell forms `exAM_cellForm` evaluate to their semantic counterparts;
* endpoint cells are cell representatives, and on representatives the vertex order of `𝒟_L` is
  the lexicographic order of `(c₀, c₁, c₂, α)`;
* the endpoint `0` of a valid slot is its lower endpoint (`exAM_endVtx_lt`, `exAM_slotEdge_inf`,
  `exAM_slotEdge_sup`);
* the slot edge is an edge of `𝒟_L`, of the class given by the slot type, with sign `-1`
  exactly for wrapping physical edges, and the entry of `A_L` at it is explicit
  (`exAM_slotEdge_mem_edges`, `exAM_slotEdge_mem_physSet`, `exAM_slotEdge_mem_fieldSet`,
  `exAM_eps_slot`, `exAM_A_slot`);
* valid slots are in bijection with the edges of `𝒟_L` (`exAM_slotEdge_inj`,
  `exAM_slotEdge_surj`);
* the affine slot relation `exAM_slotRel` expresses validity, increasing keys, disjointness and
  crossing of the slot edges (`exAM_holds_slotRel`);
* the slot sums of the families of the corrected sums are well formed (`exAM_slotRel_WF`,
  `exAM_Yterm_WF`, `exAM_fam_WF`).

The key computations: a physical slot of direction `j` at the cell `c` is the physical edge
`{(c, a_j), (c + e_j, b_j)}` whether or not it wraps (for a wrapping slot,
`c_j + 1 - L ≡ c_j + 1` modulo `L`), and a field slot with cells `c <_lex c'` is the field edge
`{(c, 13), (c', 13)}` read in increasing vertex order.
-/

set_option autoImplicit false

open Finset

namespace Ising3D

/-! ### Evaluation of the relation builders -/

/-- `exAM_relVLt` expresses the lexicographic order of the vertices. -/
theorem exAM_sl_holds_relVLt {d : ℕ} (c : Fin 3 → cubAM_AffForm d) (α : Fin 22)
    (c' : Fin 3 → cubAM_AffForm d) (α' : Fin 22) (x : Fin d → ℕ) :
    cubAM_Holds (exAM_relVLt c α c' α') x ↔
      exAM_lexLt (fun i ↦ cubAM_formEval (c i) x) α (fun i ↦ cubAM_formEval (c' i) x) α' := by
  unfold exAM_relVLt exAM_lexLt
  by_cases h : α < α'
  · simp only [h, ↓reduceIte, cubAM_Holds, cubAN_holds_relLt, cubAN_holds_relEq, and_true]
  · simp only [h, ↓reduceIte, cubAM_Holds, cubAN_holds_relLt, cubAN_holds_relEq,
      cubAN_holds_relFalse, and_false, or_false]

/-- `exAM_relVEq` expresses the equality of the vertices. -/
theorem exAM_sl_holds_relVEq {d : ℕ} (c : Fin 3 → cubAM_AffForm d) (α : Fin 22)
    (c' : Fin 3 → cubAM_AffForm d) (α' : Fin 22) (x : Fin d → ℕ) :
    cubAM_Holds (exAM_relVEq c α c' α') x ↔
      (∀ i, cubAM_formEval (c i) x = cubAM_formEval (c' i) x) ∧ α = α' := by
  unfold exAM_relVEq
  by_cases h : α = α'
  · simp only [h, ↓reduceIte, cubAM_Holds, cubAN_holds_relEq, and_true]
    constructor
    · rintro ⟨h0, h1, h2⟩ i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
    · intro hi
      exact ⟨hi 0, hi 1, hi 2⟩
  · simp only [h, ↓reduceIte, cubAN_holds_relFalse, and_false]

/-- `exAM_relCLt` expresses the lexicographic order of the cells. -/
theorem exAM_sl_holds_relCLt {d : ℕ} (c c' : Fin 3 → cubAM_AffForm d) (x : Fin d → ℕ) :
    cubAM_Holds (exAM_relCLt c c') x ↔
      exAM_cellLt (fun i ↦ cubAM_formEval (c i) x) (fun i ↦ cubAM_formEval (c' i) x) := by
  unfold exAM_relCLt exAM_cellLt
  simp only [cubAM_Holds, cubAN_holds_relLt, cubAN_holds_relEq]

/-! ### Evaluation of slot forms -/

/-- The coordinate form `x_{(a,c)}` evaluates to the coordinate `c` of slot `a`. -/
theorem exAM_sl_ev_cX (m : ℕ) (a : Fin m) (c : Fin 6) (n : ℕ) (x : Fin (m * 6) → ℕ) :
    cubAN_ev (exAM_cX m a c) n x = exAM_cells m x a c := by
  rw [exAM_cX, cubAN_ev_form]
  simp [Pi.single_apply, exAM_cells]

/-- The coordinate form `x_{(a,c)}` evaluates to the coordinate `c` of slot `a` (stated with
`cubAM_formEval`). -/
theorem exAM_sl_formEval_cX (m : ℕ) (a : Fin m) (c : Fin 6) (n : ℕ) (x : Fin (m * 6) → ℕ) :
    cubAM_formEval (exAM_cX m a c) (Fin.cons n x) = exAM_cells m x a c :=
  exAM_sl_ev_cX m a c n x

/-- The cell form of endpoint `b` of slot `a` evaluates to `exAM_endCellZ`. -/
theorem exAM_sl_ev_cellForm (m : ℕ) (τ : exAM_ST) (a : Fin m) (b : Fin 2) (i : Fin 3) (n : ℕ)
    (x : Fin (m * 6) → ℕ) :
    cubAN_ev (exAM_cellForm m τ a b i) n x = exAM_endCellZ n τ (exAM_cells m x a) b i := by
  unfold exAM_cellForm exAM_endCellZ
  by_cases h : exAM_isField τ = true ∧ b = 1
  · rw [ite_eq_left h, ite_eq_left h]
    exact exAM_sl_ev_cX m a (exAM_c2 i) n x
  · rw [ite_eq_right h, ite_eq_right h, cubAN_ev_form]
    simp [Pi.single_apply, exAM_cells]
    ring

/-- The padding relation of slot `a` holds iff its second cell is zero. -/
theorem exAM_sl_holds_padRel (m : ℕ) (a : Fin m) (n : ℕ) (x : Fin (m * 6) → ℕ) :
    cubAM_Holds (exAM_padRel m a) (Fin.cons n x) ↔
      ∀ i, exAM_cells m x a (exAM_c2 i) = 0 := by
  simp only [exAM_padRel, cubAN_holds_relFin, cubAN_holds_relEq, exAM_sl_formEval_cX,
    cubAM_formEval_const, Nat.cast_eq_zero]

/-- The type relation of slot `a` holds iff its coordinates satisfy the type condition. -/
theorem exAM_sl_holds_typeRel (m : ℕ) (τ : exAM_ST) (a : Fin m) (n : ℕ)
    (x : Fin (m * 6) → ℕ) :
    cubAM_Holds (exAM_typeRel m τ a) (Fin.cons n x) ↔ exAM_typeOK n τ (exAM_cells m x a) := by
  rcases τ with q | ⟨j, w⟩ | u
  · simp only [exAM_typeRel, exAM_typeOK, exAM_sl_holds_padRel]
  · have h2 := cubAN_ev_fN2 (s := m * 6) 3 n x
    have h3 := cubAN_ev_fN2 (s := m * 6) 4 n x
    unfold cubAN_ev at h2 h3
    cases w
    · simp only [exAM_typeRel, exAM_typeOK, cubAM_Holds, cubAN_holds_relLe,
        exAM_sl_formEval_cX, h2, exAM_sl_holds_padRel]
      refine and_congr_left' ?_
      omega
    · simp only [exAM_typeRel, exAM_typeOK, cubAM_Holds, cubAN_holds_relEq,
        exAM_sl_formEval_cX, h3, exAM_sl_holds_padRel]
      refine and_congr_left' ?_
      omega
  · simp only [exAM_typeRel, exAM_typeOK, exAM_sl_holds_relCLt, exAM_sl_formEval_cX]

/-- The bound relation `x_{(a,c)} ≤ 2n + 4` holds iff coordinate `c` of slot `a` is at most
`2n + 4`. -/
theorem exAM_sl_holds_bound (m : ℕ) (a : Fin m) (c : Fin 6) (n : ℕ) (x : Fin (m * 6) → ℕ) :
    cubAM_Holds (cubAN_relLe (exAM_cX m a c) (cubAN_fN2 4)) (Fin.cons n x) ↔
      exAM_cells m x a c ≤ 2 * n + 4 := by
  have h3 := cubAN_ev_fN2 (s := m * 6) 4 n x
  unfold cubAN_ev at h3
  rw [cubAN_holds_relLe, exAM_sl_formEval_cX, h3]
  omega

/-- The comparison relation of two endpoints, in terms of their integer cells and labels. -/
theorem exAM_sl_holds_endLt_Z (m : ℕ) (τ : Fin m → exAM_ST) (a : Fin m) (b : Fin 2)
    (a' : Fin m) (b' : Fin 2) (n : ℕ) (x : Fin (m * 6) → ℕ) :
    cubAM_Holds (exAM_endLt m τ a b a' b') (Fin.cons n x) ↔
      exAM_lexLt (exAM_endCellZ n (τ a) (exAM_cells m x a) b) (exAM_endLab (τ a) b)
        (exAM_endCellZ n (τ a') (exAM_cells m x a') b') (exAM_endLab (τ a') b') := by
  rw [exAM_endLt, exAM_sl_holds_relVLt]
  have h : ∀ (a : Fin m) (b : Fin 2), (fun i ↦ cubAM_formEval (exAM_cellForm m (τ a) a b i)
      (Fin.cons n x)) = exAM_endCellZ n (τ a) (exAM_cells m x a) b := by
    intro a b
    funext i
    exact exAM_sl_ev_cellForm m (τ a) a b i n x
  rw [h, h]

/-- The equality relation of two endpoints, in terms of their integer cells and labels. -/
theorem exAM_sl_holds_endEq_Z (m : ℕ) (τ : Fin m → exAM_ST) (a : Fin m) (b : Fin 2)
    (a' : Fin m) (b' : Fin 2) (n : ℕ) (x : Fin (m * 6) → ℕ) :
    cubAM_Holds (exAM_endEq m τ a b a' b') (Fin.cons n x) ↔
      (∀ i, exAM_endCellZ n (τ a) (exAM_cells m x a) b i =
        exAM_endCellZ n (τ a') (exAM_cells m x a') b' i) ∧
      exAM_endLab (τ a) b = exAM_endLab (τ a') b' := by
  rw [exAM_endEq, exAM_sl_holds_relVEq]
  have h : ∀ (a : Fin m) (b : Fin 2) (i : Fin 3),
      cubAM_formEval (exAM_cellForm m (τ a) a b i) (Fin.cons n x) =
        exAM_endCellZ n (τ a) (exAM_cells m x a) b i :=
    fun a b i ↦ exAM_sl_ev_cellForm m (τ a) a b i n x
  simp only [h]

/-! ### Cell representatives and the vertex order -/

/-- For an integer `0 ≤ u ≤ 2n + 4`, the representative in `{0, …, 2n + 4}` of
`u mod (2n + 5)` is `u` itself. -/
theorem exAM_sl_val_intCast {n : ℕ} {u : ℤ} (h : 0 ≤ u ∧ u ≤ 2 * n + 4) :
    (((u : ZMod (2 * n + 5)).val : ℕ) : ℤ) = u := by
  rw [ZMod.val_intCast]
  exact Int.emod_eq_of_lt h.1 (by push_cast; omega)

/-- For integers `u, u' ∈ [0, 2n + 4]`, the representatives of `u, u' mod (2n + 5)` compare
as `u` and `u'`. -/
theorem exAM_sl_val_lt_iff {n : ℕ} {u u' : ℤ} (h : 0 ≤ u ∧ u ≤ 2 * n + 4)
    (h' : 0 ≤ u' ∧ u' ≤ 2 * n + 4) :
    (u : ZMod (2 * n + 5)).val < (u' : ZMod (2 * n + 5)).val ↔ u < u' := by
  have e := exAM_sl_val_intCast h
  have e' := exAM_sl_val_intCast h'
  omega

/-- For integers `u, u' ∈ [0, 2n + 4]`, the representatives of `u, u' mod (2n + 5)` are
equal iff `u = u'`. -/
theorem exAM_sl_val_eq_iff {n : ℕ} {u u' : ℤ} (h : 0 ≤ u ∧ u ≤ 2 * n + 4)
    (h' : 0 ≤ u' ∧ u' ≤ 2 * n + 4) :
    (u : ZMod (2 * n + 5)).val = (u' : ZMod (2 * n + 5)).val ↔ u = u' := by
  have e := exAM_sl_val_intCast h
  have e' := exAM_sl_val_intCast h'
  omega

/-- For integer cells in `{0, …, 2n + 4}³`, the vertex order of `𝒟_L` is the lexicographic
order of `(c₀, c₁, c₂, α)`. -/
theorem exAM_sl_vtx_lt_iff (n : ℕ) (u u' : Fin 3 → ℤ) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 2 * n + 4)
    (hu' : ∀ i, 0 ≤ u' i ∧ u' i ≤ 2 * n + 4) (α α' : Fin 22) :
    exAL_cell (2 * n + 5) (fun i ↦ ((u i : ℤ) : ZMod (2 * n + 5))) α <
        exAL_cell (2 * n + 5) (fun i ↦ ((u' i : ℤ) : ZMod (2 * n + 5))) α' ↔
      exAM_lexLt u α u' α' := by
  rw [exAL_lt_iff_lex]
  simp only [exAL_site_cell, exAL_label_cell, exAM_lexLt,
    exAM_sl_val_lt_iff (hu 0) (hu' 0), exAM_sl_val_lt_iff (hu 1) (hu' 1),
    exAM_sl_val_lt_iff (hu 2) (hu' 2), exAM_sl_val_eq_iff (hu 0) (hu' 0),
    exAM_sl_val_eq_iff (hu 1) (hu' 1), exAM_sl_val_eq_iff (hu 2) (hu' 2)]

/-- Reduction modulo `2n + 5` is injective on integer cells in `{0, …, 2n + 4}³`. -/
theorem exAM_sl_cast_inj (n : ℕ) (u u' : Fin 3 → ℤ) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 2 * n + 4)
    (hu' : ∀ i, 0 ≤ u' i ∧ u' i ≤ 2 * n + 4) :
    (fun i ↦ ((u i : ℤ) : ZMod (2 * n + 5))) = (fun i ↦ ((u' i : ℤ) : ZMod (2 * n + 5))) ↔
      u = u' := by
  constructor
  · intro h
    funext i
    have := congrArg ZMod.val (congrFun h i)
    exact (exAM_sl_val_eq_iff (hu i) (hu' i)).mp this
  · rintro rfl
    rfl

/-- For integer cells in `{0, …, 2n + 4}³`, vertices are equal iff cells and labels are. -/
theorem exAM_sl_vtx_eq_iff (n : ℕ) (u u' : Fin 3 → ℤ) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 2 * n + 4)
    (hu' : ∀ i, 0 ≤ u' i ∧ u' i ≤ 2 * n + 4) (α α' : Fin 22) :
    exAL_cell (2 * n + 5) (fun i ↦ ((u i : ℤ) : ZMod (2 * n + 5))) α =
        exAL_cell (2 * n + 5) (fun i ↦ ((u' i : ℤ) : ZMod (2 * n + 5))) α' ↔
      u = u' ∧ α = α' := by
  rw [exAL_cell_inj, exAM_sl_cast_inj n u u' hu hu']

/-! ### The slot data at each slot type -/

/-- The six coordinates `(u, w)` of a first cell `u` and a second cell `w`. -/
def exAM_sl_pack (u w : Fin 3 → ℕ) : Fin 6 → ℕ :=
  ![u 0, u 1, u 2, w 0, w 1, w 2]

/-- The first cell of the coordinates `(u, w)` is `u`. -/
theorem exAM_sl_pack_c1 (u w : Fin 3 → ℕ) (i : Fin 3) : exAM_sl_pack u w (exAM_c1 i) = u i := by
  fin_cases i <;> rfl

/-- The second cell of the coordinates `(u, w)` is `w`. -/
theorem exAM_sl_pack_c2 (u w : Fin 3 → ℕ) (i : Fin 3) : exAM_sl_pack u w (exAM_c2 i) = w i := by
  fin_cases i <;> rfl

/-- Six coordinates are determined by their first cell and their second cell. -/
theorem exAM_sl_ext6 {c c' : Fin 6 → ℕ}
    (h1 : (fun i ↦ c (exAM_c1 i)) = fun i ↦ c' (exAM_c1 i))
    (h2 : (fun i ↦ c (exAM_c2 i)) = fun i ↦ c' (exAM_c2 i)) : c = c' := by
  funext k
  fin_cases k
  · exact congrFun h1 0
  · exact congrFun h1 1
  · exact congrFun h1 2
  · exact congrFun h2 0
  · exact congrFun h2 1
  · exact congrFun h2 2

/-- The integer cell of an endpoint of a local slot is its first cell. -/
theorem exAM_sl_endCellZ_inl (n : ℕ) (q : Fin 22 × Fin 22) (c : Fin 6 → ℕ) (b : Fin 2)
    (i : Fin 3) : exAM_endCellZ n (.inl q) c b i = (c (exAM_c1 i) : ℤ) := by
  simp [exAM_endCellZ, exAM_endShift, exAM_isField]

/-- The integer cell of an endpoint of a non-wrapping physical slot of direction `j`: the first
cell, shifted by `e_j` at the endpoint `1`. -/
theorem exAM_sl_endCellZ_phys (n : ℕ) (j : Fin 3) (c : Fin 6 → ℕ) (b : Fin 2) (i : Fin 3) :
    exAM_endCellZ n (.inr (.inl (j, false))) c b i =
      (c (exAM_c1 i) : ℤ) + if b = 1 ∧ i = j then 1 else 0 := by
  by_cases h : b = 1 ∧ i = j
  · simp [exAM_endCellZ, exAM_endShift, exAM_isField, h]
  · simp [exAM_endCellZ, exAM_endShift, exAM_isField, h]

/-- The integer cell of an endpoint of a wrapping physical slot of direction `j`: the first
cell, shifted by `(1 - L) e_j` at the endpoint `0`. -/
theorem exAM_sl_endCellZ_wrap (n : ℕ) (j : Fin 3) (c : Fin 6 → ℕ) (b : Fin 2) (i : Fin 3) :
    exAM_endCellZ n (.inr (.inl (j, true))) c b i =
      (c (exAM_c1 i) : ℤ) + if b = 0 ∧ i = j then -4 - 2 * (n : ℤ) else 0 := by
  by_cases h : b = 0 ∧ i = j
  · simp [exAM_endCellZ, exAM_endShift, exAM_isField, h]
    ring
  · simp [exAM_endCellZ, exAM_endShift, exAM_isField, h]

/-- The integer cell of an endpoint of a field slot: the first cell at the endpoint `0`, the
second cell at the endpoint `1`. -/
theorem exAM_sl_endCellZ_fld (n : ℕ) (u : Unit) (c : Fin 6 → ℕ) (b : Fin 2) (i : Fin 3) :
    exAM_endCellZ n (.inr (.inr u)) c b i =
      if b = 1 then (c (exAM_c2 i) : ℤ) else (c (exAM_c1 i) : ℤ) := by
  by_cases h : b = 1
  · simp [exAM_endCellZ, exAM_isField, h]
  · simp [exAM_endCellZ, exAM_endShift, exAM_isField, h]

/-! ### Endpoints and edges of slots -/

/-- Endpoint cells of a slot whose coordinates lie in `{0, …, 2n + 4}` and which satisfies its
type condition are cell representatives `0, …, 2n + 4` (the slot type need not be valid). -/
theorem exAM_sl_endCellZ_range {n : ℕ} {τ : exAM_ST} {c : Fin 6 → ℕ}
    (hc : ∀ i, c i ≤ 2 * n + 4) (hw : exAM_typeOK n τ c) (b : Fin 2) (i : Fin 3) :
    0 ≤ exAM_endCellZ n τ c b i ∧ exAM_endCellZ n τ c b i ≤ 2 * n + 4 := by
  have hc1 := hc (exAM_c1 i)
  have hc2 := hc (exAM_c2 i)
  rcases τ with q | ⟨j, w⟩ | u
  · rw [exAM_sl_endCellZ_inl]
    omega
  · cases w
    · rw [exAM_sl_endCellZ_phys]
      have hj : c (exAM_c1 j) ≤ 2 * n + 3 := hw.1
      by_cases hb : b = 1 ∧ i = j
      · obtain ⟨rfl, rfl⟩ := hb
        simp only [and_self, ↓reduceIte]
        omega
      · simp only [hb, ↓reduceIte]
        omega
    · rw [exAM_sl_endCellZ_wrap]
      have hj : c (exAM_c1 j) = 2 * n + 4 := hw.1
      by_cases hb : b = 0 ∧ i = j
      · obtain ⟨rfl, rfl⟩ := hb
        simp only [and_self, ↓reduceIte]
        omega
      · simp only [hb, ↓reduceIte]
        omega
  · rw [exAM_sl_endCellZ_fld]
    split_ifs <;> omega

/-- Modulo `L = 2n + 5`, `a + (1 - L) = a - 4 - 2n` is congruent to `a + 1`. -/
theorem exAM_sl_cast_wrap (n : ℕ) (a : ℕ) :
    (((a : ℤ) + (-4 - 2 * (n : ℤ)) : ℤ) : ZMod (2 * n + 5)) = (a : ZMod (2 * n + 5)) + 1 := by
  have h : ((2 * n + 5 : ℕ) : ZMod (2 * n + 5)) = 0 := ZMod.natCast_self _
  push_cast at h ⊢
  linear_combination (-1 : ZMod (2 * n + 5)) * h

/-- The endpoint `0` of a local slot `{α < β}` with first cell `c` is `(c, α)`. -/
theorem exAM_sl_endVtx_lo (n : ℕ) (q : Fin 22 × Fin 22) (c : Fin 6 → ℕ) :
    exAM_endVtx n (.inl q) c 0 =
      exAL_cell _ (fun i ↦ ((c (exAM_c1 i) : ℕ) : ZMod (2 * n + 5))) q.1 := by
  unfold exAM_endVtx
  rw [exAL_cell_inj]
  refine ⟨?_, rfl⟩
  funext i
  rw [exAM_sl_endCellZ_inl]
  push_cast
  rfl

/-- The endpoint `1` of a local slot `{α < β}` with first cell `c` is `(c, β)`. -/
theorem exAM_sl_endVtx_hi (n : ℕ) (q : Fin 22 × Fin 22) (c : Fin 6 → ℕ) :
    exAM_endVtx n (.inl q) c 1 =
      exAL_cell _ (fun i ↦ ((c (exAM_c1 i) : ℕ) : ZMod (2 * n + 5))) q.2 := by
  unfold exAM_endVtx
  rw [exAL_cell_inj]
  refine ⟨?_, rfl⟩
  funext i
  rw [exAM_sl_endCellZ_inl]
  push_cast
  rfl

/-- The endpoint `0` of a non-wrapping physical slot of direction `j` with first cell `c` is
`(c, a_j)`. -/
theorem exAM_sl_endVtx_out (n : ℕ) (j : Fin 3) (c : Fin 6 → ℕ) :
    exAM_endVtx n (.inr (.inl (j, false))) c 0 =
      exAL_cell _ (fun i ↦ ((c (exAM_c1 i) : ℕ) : ZMod (2 * n + 5))) (exAL_out j) := by
  unfold exAM_endVtx
  rw [exAL_cell_inj]
  refine ⟨?_, rfl⟩
  funext i
  rw [exAM_sl_endCellZ_phys]
  simp

/-- The endpoint `1` of a non-wrapping physical slot of direction `j` with first cell `c` is
`(c + e_j, b_j)`. -/
theorem exAM_sl_endVtx_in (n : ℕ) (j : Fin 3) (c : Fin 6 → ℕ) :
    exAM_endVtx n (.inr (.inl (j, false))) c 1 =
      exAL_cell _ ((fun i ↦ ((c (exAM_c1 i) : ℕ) : ZMod (2 * n + 5))) + infraUnit _ j)
        (exAL_in j) := by
  unfold exAM_endVtx
  rw [exAL_cell_inj]
  refine ⟨?_, rfl⟩
  funext i
  rw [exAM_sl_endCellZ_phys]
  by_cases hi : i = j
  · subst hi
    simp [infraUnit]
  · simp [infraUnit, hi]

/-- The endpoint `0` of a wrapping physical slot of direction `j` with first cell `c` is
`(c + e_j, b_j)` (its integer cell `c + (1 - L) e_j` reduces to `c + e_j` modulo `L`). -/
theorem exAM_sl_endVtx_win (n : ℕ) (j : Fin 3) (c : Fin 6 → ℕ) :
    exAM_endVtx n (.inr (.inl (j, true))) c 0 =
      exAL_cell _ ((fun i ↦ ((c (exAM_c1 i) : ℕ) : ZMod (2 * n + 5))) + infraUnit _ j)
        (exAL_in j) := by
  unfold exAM_endVtx
  rw [exAL_cell_inj]
  refine ⟨?_, rfl⟩
  funext i
  rw [exAM_sl_endCellZ_wrap]
  by_cases hi : i = j
  · subst hi
    simp only [and_self, ↓reduceIte, Pi.add_apply, infraUnit, Pi.single_eq_same]
    exact exAM_sl_cast_wrap n (c (exAM_c1 i))
  · simp [infraUnit, hi]

/-- The endpoint `1` of a wrapping physical slot of direction `j` with first cell `c` is
`(c, a_j)`. -/
theorem exAM_sl_endVtx_wout (n : ℕ) (j : Fin 3) (c : Fin 6 → ℕ) :
    exAM_endVtx n (.inr (.inl (j, true))) c 1 =
      exAL_cell _ (fun i ↦ ((c (exAM_c1 i) : ℕ) : ZMod (2 * n + 5))) (exAL_out j) := by
  unfold exAM_endVtx
  rw [exAL_cell_inj]
  refine ⟨?_, rfl⟩
  funext i
  rw [exAM_sl_endCellZ_wrap]
  simp

/-- The endpoint `0` of a field slot is the field stub of its first cell. -/
theorem exAM_sl_endVtx_f0 (n : ℕ) (u : Unit) (c : Fin 6 → ℕ) :
    exAM_endVtx n (.inr (.inr u)) c 0 =
      exAL_cell _ (fun i ↦ ((c (exAM_c1 i) : ℕ) : ZMod (2 * n + 5))) 13 := by
  unfold exAM_endVtx
  rw [exAL_cell_inj]
  refine ⟨?_, rfl⟩
  funext i
  rw [exAM_sl_endCellZ_fld]
  simp

/-- The endpoint `1` of a field slot is the field stub of its second cell. -/
theorem exAM_sl_endVtx_f1 (n : ℕ) (u : Unit) (c : Fin 6 → ℕ) :
    exAM_endVtx n (.inr (.inr u)) c 1 =
      exAL_cell _ (fun i ↦ ((c (exAM_c2 i) : ℕ) : ZMod (2 * n + 5))) 13 := by
  unfold exAM_endVtx
  rw [exAL_cell_inj]
  refine ⟨?_, rfl⟩
  funext i
  rw [exAM_sl_endCellZ_fld]
  simp

/-- The edge of a local slot `(α, β)` with first cell `c` is `{(c, α), (c, β)}`. -/
theorem exAM_sl_slotEdge_inl (n : ℕ) (q : Fin 22 × Fin 22) (c : Fin 6 → ℕ) :
    exAM_slotEdge n (.inl q) c =
      s(exAL_cell _ (fun i ↦ ((c (exAM_c1 i) : ℕ) : ZMod (2 * n + 5))) q.1,
        exAL_cell _ (fun i ↦ ((c (exAM_c1 i) : ℕ) : ZMod (2 * n + 5))) q.2) := by
  rw [exAM_slotEdge, exAM_sl_endVtx_lo, exAM_sl_endVtx_hi]

/-- The edge of a physical slot of direction `j` with first cell `c`, wrapping or not, is the
physical edge `{(c, a_j), (c + e_j, b_j)}` of `𝒟_L`. -/
theorem exAM_sl_slotEdge_phys (n : ℕ) (j : Fin 3) (w : Bool) (c : Fin 6 → ℕ) :
    exAM_slotEdge n (.inr (.inl (j, w))) c =
      exAL_phys (2 * n + 5) (fun i ↦ ((c (exAM_c1 i) : ℕ) : ZMod (2 * n + 5))) j := by
  cases w
  · rw [exAM_slotEdge, exAM_sl_endVtx_out, exAM_sl_endVtx_in]
    rfl
  · rw [exAM_slotEdge, exAM_sl_endVtx_win, exAM_sl_endVtx_wout, Sym2.eq_swap]
    rfl

/-- The edge of a field slot with cells `c`, `c'` is the pair `{(c, 13), (c', 13)}` of field
stubs. -/
theorem exAM_sl_slotEdge_fld (n : ℕ) (u : Unit) (c : Fin 6 → ℕ) :
    exAM_slotEdge n (.inr (.inr u)) c =
      exAL_fld (2 * n + 5) (fun i ↦ ((c (exAM_c1 i) : ℕ) : ZMod (2 * n + 5)))
        (fun i ↦ ((c (exAM_c2 i) : ℕ) : ZMod (2 * n + 5))) := by
  rw [exAM_slotEdge, exAM_sl_endVtx_f0, exAM_sl_endVtx_f1]
  rfl

/-! ### Order of the endpoints -/

/-- For slots satisfying the coordinate bounds and the type condition, the comparison of two
endpoints is the lexicographic comparison of their integer cells and labels. -/
theorem exAM_sl_endVtx_lt_iff {n : ℕ} {τ τ' : exAM_ST} {c c' : Fin 6 → ℕ}
    (hc : ∀ i, c i ≤ 2 * n + 4) (hw : exAM_typeOK n τ c) (hc' : ∀ i, c' i ≤ 2 * n + 4)
    (hw' : exAM_typeOK n τ' c') (b b' : Fin 2) :
    exAM_endVtx n τ c b < exAM_endVtx n τ' c' b' ↔
      exAM_lexLt (exAM_endCellZ n τ c b) (exAM_endLab τ b) (exAM_endCellZ n τ' c' b')
        (exAM_endLab τ' b') :=
  exAM_sl_vtx_lt_iff n _ _ (exAM_sl_endCellZ_range hc hw b)
    (exAM_sl_endCellZ_range hc' hw' b') _ _

/-- For slots satisfying the coordinate bounds and the type condition, two endpoints are equal
iff their integer cells and their labels are. -/
theorem exAM_sl_endVtx_eq_iff {n : ℕ} {τ τ' : exAM_ST} {c c' : Fin 6 → ℕ}
    (hc : ∀ i, c i ≤ 2 * n + 4) (hw : exAM_typeOK n τ c) (hc' : ∀ i, c' i ≤ 2 * n + 4)
    (hw' : exAM_typeOK n τ' c') (b b' : Fin 2) :
    exAM_endVtx n τ c b = exAM_endVtx n τ' c' b' ↔
      exAM_endCellZ n τ c b = exAM_endCellZ n τ' c' b' ∧
        exAM_endLab τ b = exAM_endLab τ' b' :=
  exAM_sl_vtx_eq_iff n _ _ (exAM_sl_endCellZ_range hc hw b)
    (exAM_sl_endCellZ_range hc' hw' b') _ _

/-- The endpoint `0` of a valid slot is smaller than its endpoint `1`. -/
theorem exAM_endVtx_lt {n : ℕ} {τ : exAM_ST} {c : Fin 6 → ℕ} (h : exAM_slotOK n τ c) :
    exAM_endVtx n τ c 0 < exAM_endVtx n τ c 1 := by
  obtain ⟨hτ, hc, hw⟩ := h
  rw [exAM_sl_endVtx_lt_iff hc hw hc hw]
  rcases τ with q | ⟨j, w⟩ | u
  · simp only [exAM_lexLt, exAM_sl_endCellZ_inl, lt_self_iff_false, true_and, false_or]
    exact hτ.1
  · cases w
    · simp only [exAM_lexLt, exAM_sl_endCellZ_phys]
      fin_cases j <;> simp [exAM_endLab]
    · have hj : c (exAM_c1 j) = 2 * n + 4 := hw.1
      simp only [exAM_lexLt, exAM_sl_endCellZ_wrap]
      fin_cases j <;> simp [exAM_endLab] at hj ⊢ <;> omega
  · have hlt : exAM_cellLt (fun i ↦ (c (exAM_c1 i) : ℤ)) (fun i ↦ (c (exAM_c2 i) : ℤ)) := hw
    simp only [exAM_lexLt, exAM_sl_endCellZ_fld]
    unfold exAM_cellLt at hlt
    simp only [Fin.isValue, zero_ne_one, ↓reduceIte]
    tauto

/-- The lower endpoint of the edge of a valid slot is its endpoint `0`. -/
theorem exAM_slotEdge_inf {n : ℕ} {τ : exAM_ST} {c : Fin 6 → ℕ} (h : exAM_slotOK n τ c) :
    (exAM_slotEdge n τ c).inf = exAM_endVtx n τ c 0 :=
  cubAI_cb_inf_of_lt (exAM_endVtx_lt h)

/-- The upper endpoint of the edge of a valid slot is its endpoint `1`. -/
theorem exAM_slotEdge_sup {n : ℕ} {τ : exAM_ST} {c : Fin 6 → ℕ} (h : exAM_slotOK n τ c) :
    (exAM_slotEdge n τ c).sup = exAM_endVtx n τ c 1 :=
  cubAI_cb_sup_of_lt (exAM_endVtx_lt h)

/-! ### Edge classes, signs and matrix entries at a slot -/

/-- For natural cells in `{0, …, 2n + 4}³`, reduction modulo `2n + 5` is injective. -/
theorem exAM_sl_natCast_inj {n : ℕ} {c c' : Fin 3 → ℕ} (hc : ∀ i, c i ≤ 2 * n + 4)
    (hc' : ∀ i, c' i ≤ 2 * n + 4)
    (h : (fun i ↦ ((c i : ℕ) : ZMod (2 * n + 5))) = (fun i ↦ ((c' i : ℕ) : ZMod (2 * n + 5)))) :
    c = c' := by
  funext i
  have := congrArg ZMod.val (congrFun h i)
  have h1 := hc i
  have h2 := hc' i
  rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this

/-- The two cells of a field slot satisfying its type condition are distinct modulo `L`. -/
theorem exAM_sl_fld_ne {n : ℕ} {u : Unit} {c : Fin 6 → ℕ} (hc : ∀ i, c i ≤ 2 * n + 4)
    (hw : exAM_typeOK n (.inr (.inr u)) c) :
    (fun i ↦ ((c (exAM_c1 i) : ℕ) : ZMod (2 * n + 5))) ≠
      (fun i ↦ ((c (exAM_c2 i) : ℕ) : ZMod (2 * n + 5))) := by
  intro h
  have he := exAM_sl_natCast_inj (c := fun i ↦ c (exAM_c1 i)) (c' := fun i ↦ c (exAM_c2 i))
    (fun i ↦ hc _) (fun i ↦ hc _) h
  have hlt : exAM_cellLt (fun i ↦ (c (exAM_c1 i) : ℤ)) (fun i ↦ (c (exAM_c2 i) : ℤ)) := hw
  simp only [exAM_cellLt] at hlt
  have h0 : c (exAM_c1 0) = c (exAM_c2 0) := congrFun he 0
  have h1 : c (exAM_c1 1) = c (exAM_c2 1) := congrFun he 1
  have h2 : c (exAM_c1 2) = c (exAM_c2 2) := congrFun he 2
  omega

/-- The edge of a valid local slot is a local edge of `𝒟_L`. -/
theorem exAM_sl_mem_localSet {n : ℕ} {q : Fin 22 × Fin 22} (hq : exAM_stOK (.inl q))
    (c : Fin 6 → ℕ) : exAM_slotEdge n (.inl q) c ∈ exAL_localSet (2 * n + 5) := by
  rw [exAM_sl_slotEdge_inl, exAL_mk_mem_localSet]
  exact ⟨rfl, hq.2⟩

/-- The edge of a valid local slot is not a physical edge of `𝒟_L` (no local edge joins `a_j`
and `b_j`). -/
theorem exAM_sl_inl_not_mem_physSet {n : ℕ} {q : Fin 22 × Fin 22} (hq : exAM_stOK (.inl q))
    (c : Fin 6 → ℕ) : exAM_slotEdge n (.inl q) c ∉ exAL_physSet (2 * n + 5) := by
  rw [exAM_sl_slotEdge_inl, exAL_mk_mem_physSet]
  have h2 := hq.2
  rintro ⟨i, ⟨h1, h3, -⟩ | ⟨h1, h3, -⟩⟩
  · simp only [exAL_label_cell] at h1 h3
    rw [h1, h3] at h2
    exact exAL_out_in_notMem i i h2
  · simp only [exAL_label_cell] at h1 h3
    rw [h1, h3] at h2
    exact exAL_in_out_notMem i i h2

/-- The edge of a valid local slot is not a field edge of `𝒟_L`. -/
theorem exAM_sl_inl_not_mem_fieldSet {n : ℕ} {q : Fin 22 × Fin 22} (hq : exAM_stOK (.inl q))
    (c : Fin 6 → ℕ) : exAM_slotEdge n (.inl q) c ∉ exAL_fieldSet (2 * n + 5) := by
  rw [exAM_sl_slotEdge_inl, exAL_mk_mem_fieldSet]
  have h1 := hq.1
  rintro ⟨h2, h3, -⟩
  simp only [exAL_label_cell] at h2 h3
  rw [h2, h3] at h1
  exact lt_irrefl _ h1

/-- The edge of a physical slot is a physical edge of `𝒟_L`. -/
theorem exAM_sl_mem_physSet (n : ℕ) (j : Fin 3) (w : Bool) (c : Fin 6 → ℕ) :
    exAM_slotEdge n (.inr (.inl (j, w))) c ∈ exAL_physSet (2 * n + 5) := by
  rw [exAM_sl_slotEdge_phys, exAL_phys, exAL_mk_mem_physSet]
  exact ⟨j, Or.inl ⟨rfl, rfl, rfl⟩⟩

/-- The edge of a physical slot is not a local edge of `𝒟_L` (no local edge joins `a_j`
and `b_j`). -/
theorem exAM_sl_phys_not_mem_localSet (n : ℕ) (j : Fin 3) (w : Bool) (c : Fin 6 → ℕ) :
    exAM_slotEdge n (.inr (.inl (j, w))) c ∉ exAL_localSet (2 * n + 5) := by
  rw [exAM_sl_slotEdge_phys, exAL_phys, exAL_mk_mem_localSet]
  exact fun h ↦ exAL_out_in_notMem j j h.2

/-- The edge of a physical slot is not a field edge of `𝒟_L`. -/
theorem exAM_sl_phys_not_mem_fieldSet (n : ℕ) (j : Fin 3) (w : Bool) (c : Fin 6 → ℕ) :
    exAM_slotEdge n (.inr (.inl (j, w))) c ∉ exAL_fieldSet (2 * n + 5) := by
  rw [exAM_sl_slotEdge_phys, exAL_phys, exAL_mk_mem_fieldSet]
  exact fun h ↦ exAL_out_ne_fs j h.1

/-- The edge of a field slot satisfying the bounds and its type condition is a field edge of
`𝒟_L`. -/
theorem exAM_sl_mem_fieldSet {n : ℕ} {u : Unit} {c : Fin 6 → ℕ} (hc : ∀ i, c i ≤ 2 * n + 4)
    (hw : exAM_typeOK n (.inr (.inr u)) c) :
    exAM_slotEdge n (.inr (.inr u)) c ∈ exAL_fieldSet (2 * n + 5) := by
  rw [exAM_sl_slotEdge_fld, exAL_fld, exAL_mk_mem_fieldSet]
  exact ⟨rfl, rfl, exAM_sl_fld_ne hc hw⟩

/-- The edge of a field slot is not a local edge of `𝒟_L`. -/
theorem exAM_sl_fld_not_mem_localSet (n : ℕ) (u : Unit) (c : Fin 6 → ℕ) :
    exAM_slotEdge n (.inr (.inr u)) c ∉ exAL_localSet (2 * n + 5) := by
  rw [exAM_sl_slotEdge_fld, exAL_fld, exAL_mk_mem_localSet]
  exact fun h ↦ exAL_diag_notMem 13 h.2

/-- The edge of a field slot is not a physical edge of `𝒟_L`. -/
theorem exAM_sl_fld_not_mem_physSet (n : ℕ) (u : Unit) (c : Fin 6 → ℕ) :
    exAM_slotEdge n (.inr (.inr u)) c ∉ exAL_physSet (2 * n + 5) := by
  rw [exAM_sl_slotEdge_fld, exAL_fld, exAL_mk_mem_physSet]
  rintro ⟨i, ⟨h1, -, -⟩ | ⟨h1, -, -⟩⟩
  · exact exAL_out_ne_fs i h1.symm
  · exact exAL_in_ne_fs i h1.symm

/-- The edge of a valid slot is an edge of the decorated torus. -/
theorem exAM_slotEdge_mem_edges {n : ℕ} {τ : exAM_ST} {c : Fin 6 → ℕ}
    (h : exAM_slotOK n τ c) : exAM_slotEdge n τ c ∈ exAL_edges (2 * n + 5) := by
  unfold exAL_edges
  rcases τ with q | ⟨j, w⟩ | u
  · exact mem_union_left _ (mem_union_left _ (exAM_sl_mem_localSet h.1 c))
  · exact mem_union_left _ (mem_union_right _ (exAM_sl_mem_physSet n j w c))
  · exact mem_union_right _ (exAM_sl_mem_fieldSet h.2.1 h.2.2)

/-- The edge of a valid slot is a physical edge exactly for the physical slot types. -/
theorem exAM_slotEdge_mem_physSet {n : ℕ} {τ : exAM_ST} {c : Fin 6 → ℕ}
    (h : exAM_slotOK n τ c) :
    exAM_slotEdge n τ c ∈ exAL_physSet (2 * n + 5) ↔ exAM_isPhys τ = true := by
  rcases τ with q | ⟨j, w⟩ | u
  · simp only [exAM_sl_inl_not_mem_physSet h.1, exAM_isPhys, Bool.false_eq_true]
  · simp only [exAM_sl_mem_physSet, exAM_isPhys]
  · simp only [exAM_sl_fld_not_mem_physSet, exAM_isPhys, Bool.false_eq_true]

/-- The edge of a valid slot is a field edge exactly for the field slot type. -/
theorem exAM_slotEdge_mem_fieldSet {n : ℕ} {τ : exAM_ST} {c : Fin 6 → ℕ}
    (h : exAM_slotOK n τ c) :
    exAM_slotEdge n τ c ∈ exAL_fieldSet (2 * n + 5) ↔ exAM_isField τ = true := by
  rcases τ with q | ⟨j, w⟩ | u
  · simp only [exAM_sl_inl_not_mem_fieldSet h.1, exAM_isField, Bool.false_eq_true]
  · simp only [exAM_sl_phys_not_mem_fieldSet, exAM_isField, Bool.false_eq_true]
  · simp only [exAM_sl_mem_fieldSet h.2.1 h.2.2, exAM_isField]

/-- The orientation sign of the vertices `(u, α)`, `(v, β)`: `-1` iff `(α, β) = (b_i, a_i)` and
`u = v + e_i` for some direction `i`. -/
theorem exAM_sl_eps_cell (L : ℕ) [NeZero L] (u v : InfraSite L) (α β : Fin 22) :
    exAL_eps L (exAL_cell L u α) (exAL_cell L v β) =
      if ∃ i : Fin 3, α = exAL_in i ∧ β = exAL_out i ∧ u = v + infraUnit L i then -1 else 1 :=
  rfl

/-- The upper-triangular sign of the edge of a valid slot is `-1` exactly for wrapping physical
edges (singleton sign marks test the physical wraps, tex l.4087). -/
theorem exAM_eps_slot {n : ℕ} {τ : exAM_ST} {c : Fin 6 → ℕ} (h : exAM_slotOK n τ c) :
    exAL_eps (2 * n + 5) (exAM_endVtx n τ c 0) (exAM_endVtx n τ c 1) =
      if exAM_isWrap τ then -1 else 1 := by
  rcases τ with q | ⟨j, w⟩ | u
  · rw [exAM_sl_endVtx_lo, exAM_sl_endVtx_hi, exAM_sl_eps_cell]
    have hn : ¬ ∃ i : Fin 3, q.1 = exAL_in i ∧ q.2 = exAL_out i ∧
        (fun i ↦ ((c (exAM_c1 i) : ℕ) : ZMod (2 * n + 5))) =
          (fun i ↦ ((c (exAM_c1 i) : ℕ) : ZMod (2 * n + 5))) + infraUnit _ i := by
      rintro ⟨i, h1, h2, -⟩
      have := h.1.2
      rw [h1, h2] at this
      exact exAL_in_out_notMem i i this
    simp only [hn, ↓reduceIte, exAM_isWrap, Bool.false_eq_true]
  · cases w
    · rw [exAM_sl_endVtx_out, exAM_sl_endVtx_in, exAM_sl_eps_cell]
      have hn : ¬ ∃ i : Fin 3, exAL_out j = exAL_in i ∧ exAL_in j = exAL_out i ∧
          (fun i ↦ ((c (exAM_c1 i) : ℕ) : ZMod (2 * n + 5))) =
            (fun i ↦ ((c (exAM_c1 i) : ℕ) : ZMod (2 * n + 5))) + infraUnit _ j +
              infraUnit _ i := by
        rintro ⟨i, h1, -, -⟩
        exact exAL_out_ne_in j i h1
      rw [ite_eq_right hn]
      rfl
    · rw [exAM_sl_endVtx_win, exAM_sl_endVtx_wout, exAM_sl_eps_cell]
      have hy : ∃ i : Fin 3, exAL_in j = exAL_in i ∧ exAL_out j = exAL_out i ∧
          (fun i ↦ ((c (exAM_c1 i) : ℕ) : ZMod (2 * n + 5))) + infraUnit _ j =
            (fun i ↦ ((c (exAM_c1 i) : ℕ) : ZMod (2 * n + 5))) + infraUnit _ i :=
        ⟨j, rfl, rfl, rfl⟩
      simp only [hy, ↓reduceIte, exAM_isWrap]
  · rw [exAM_sl_endVtx_f0, exAM_sl_endVtx_f1, exAM_sl_eps_cell]
    have hn : ¬ ∃ i : Fin 3, (13 : Fin 22) = exAL_in i ∧ (13 : Fin 22) = exAL_out i ∧
        (fun i ↦ ((c (exAM_c1 i) : ℕ) : ZMod (2 * n + 5))) =
          (fun i ↦ ((c (exAM_c2 i) : ℕ) : ZMod (2 * n + 5))) + infraUnit _ i := by
      rintro ⟨i, h1, -, -⟩
      exact exAL_in_ne_fs i h1.symm
    simp only [hn, ↓reduceIte, exAM_isWrap, Bool.false_eq_true]

/-- The entry `W_{inf, sup}` of a valid slot over a commutative ring: `1` (local), `v`
(physical) or `q` (field). -/
theorem exAM_sl_W_slot (R : Type*) [CommRing R] (v q : R) {n : ℕ} {τ : exAM_ST}
    {c : Fin 6 → ℕ} (h : exAM_slotOK n τ c) :
    exAL_WL R (2 * n + 5) v q (exAM_endVtx n τ c 0) (exAM_endVtx n τ c 1) =
      (if exAM_isPhys τ then v else 1) * (if exAM_isField τ then q else 1) := by
  have hE : s(exAM_endVtx n τ c 0, exAM_endVtx n τ c 1) = exAM_slotEdge n τ c := rfl
  unfold exAL_WL
  rw [Matrix.of_apply, hE]
  rcases τ with q' | ⟨j, w⟩ | u
  · simp only [exAM_sl_mem_localSet h.1, ↓reduceIte, exAM_isPhys, exAM_isField,
      Bool.false_eq_true, mul_one]
  · simp only [exAM_sl_phys_not_mem_localSet, exAM_sl_mem_physSet, ↓reduceIte, exAM_isPhys,
      exAM_isField, Bool.false_eq_true, mul_one]
  · simp only [exAM_sl_fld_not_mem_localSet, exAM_sl_fld_not_mem_physSet,
      exAM_sl_mem_fieldSet h.2.1 h.2.2, ↓reduceIte, exAM_isPhys, exAM_isField,
      Bool.false_eq_true, one_mul]

/-- The entry `A_{inf, sup}` of a valid slot in `R_p⟦v, q⟧`: `1` (local), `v` (physical, no
wrap), `-v` (physical, wrap), `q` (field). -/
theorem exAM_A_slot (p : ℕ) {n : ℕ} {τ : exAM_ST} {c : Fin 6 → ℕ} (h : exAM_slotOK n τ c) :
    exAL_Ap p (2 * n + 5) (exAM_endVtx n τ c 0) (exAM_endVtx n τ c 1) =
      (if exAM_isWrap τ then -1 else 1) * (if exAM_isPhys τ then MvPowerSeries.X 0 else 1) *
        (if exAM_isField τ then MvPowerSeries.X 1 else 1) := by
  have hW := exAM_sl_W_slot (MvPowerSeries (Fin 2) (ZMod (2 ^ p))) (MvPowerSeries.X 0)
    (MvPowerSeries.X 1) h
  unfold exAL_Ap exAL_AL cubAI_signMat
  rw [Matrix.of_apply, ite_eq_left (exAM_endVtx_lt h), exAM_eps_slot h, hW, mul_assoc]
  split_ifs <;> simp

/-! ### Slots are the edges of `𝒟_L` -/

/-- The second cell of a non-field slot satisfying its type condition is zero. -/
theorem exAM_sl_pad {n : ℕ} {τ : exAM_ST} {c : Fin 6 → ℕ} (hw : exAM_typeOK n τ c)
    (hf : exAM_isField τ = false) (i : Fin 3) : c (exAM_c2 i) = 0 := by
  rcases τ with q | ⟨j, w⟩ | u
  · exact hw i
  · cases w
    · exact hw.2 i
    · exact hw.2 i
  · simp [exAM_isField] at hf

/-- Two non-field slots satisfying the bounds and their type conditions whose first cells
agree modulo `L` have the same coordinates. -/
theorem exAM_sl_coord_eq {n : ℕ} {τ τ' : exAM_ST} {c c' : Fin 6 → ℕ}
    (hc : ∀ i, c i ≤ 2 * n + 4) (hw : exAM_typeOK n τ c) (hf : exAM_isField τ = false)
    (hc' : ∀ i, c' i ≤ 2 * n + 4) (hw' : exAM_typeOK n τ' c') (hf' : exAM_isField τ' = false)
    (h : (fun i ↦ ((c (exAM_c1 i) : ℕ) : ZMod (2 * n + 5))) =
      (fun i ↦ ((c' (exAM_c1 i) : ℕ) : ZMod (2 * n + 5)))) : c = c' := by
  refine exAM_sl_ext6 (exAM_sl_natCast_inj (fun i ↦ hc _) (fun i ↦ hc' _) h) ?_
  funext i
  rw [exAM_sl_pad hw hf i, exAM_sl_pad hw' hf' i]

/-- A valid slot is determined by its edge. -/
theorem exAM_slotEdge_inj {n : ℕ} {τ τ' : exAM_ST} {c c' : Fin 6 → ℕ}
    (h : exAM_slotOK n τ c) (h' : exAM_slotOK n τ' c')
    (he : exAM_slotEdge n τ c = exAM_slotEdge n τ' c') : τ = τ' ∧ c = c' := by
  obtain ⟨hτ, hc, hw⟩ := h
  obtain ⟨hτ', hc', hw'⟩ := h'
  rcases τ with ⟨α, β⟩ | ⟨j, w⟩ | u <;> rcases τ' with ⟨α', β'⟩ | ⟨j', w'⟩ | u'
  · rw [exAM_sl_slotEdge_inl, exAM_sl_slotEdge_inl, Sym2.eq_iff] at he
    simp only [exAL_cell_inj] at he
    rcases he with ⟨⟨hu, rfl⟩, -, rfl⟩ | ⟨⟨-, rfl⟩, -, rfl⟩
    · exact ⟨rfl, exAM_sl_coord_eq hc hw rfl hc' hw' rfl hu⟩
    · exact absurd (hτ.1.trans hτ'.1) (lt_irrefl _)
  · rw [exAM_sl_slotEdge_inl, exAM_sl_slotEdge_phys, exAL_phys, Sym2.eq_iff] at he
    simp only [exAL_cell_inj] at he
    rcases he with ⟨⟨-, rfl⟩, -, rfl⟩ | ⟨⟨-, rfl⟩, -, rfl⟩
    · exact absurd hτ.2 (exAL_out_in_notMem j' j')
    · exact absurd hτ.2 (exAL_in_out_notMem j' j')
  · rw [exAM_sl_slotEdge_inl, exAM_sl_slotEdge_fld, exAL_fld, Sym2.eq_iff] at he
    simp only [exAL_cell_inj] at he
    rcases he with ⟨⟨-, rfl⟩, -, rfl⟩ | ⟨⟨-, rfl⟩, -, rfl⟩
    · exact absurd hτ.1 (lt_irrefl _)
    · exact absurd hτ.1 (lt_irrefl _)
  · rw [exAM_sl_slotEdge_inl, exAM_sl_slotEdge_phys, exAL_phys, Sym2.eq_iff] at he
    simp only [exAL_cell_inj] at he
    rcases he with ⟨⟨-, h1⟩, -, h2⟩ | ⟨⟨-, h1⟩, -, h2⟩
    · have := hτ'.2
      rw [← h1, ← h2] at this
      exact absurd this (exAL_out_in_notMem j j)
    · have := hτ'.2
      rw [← h1, ← h2] at this
      exact absurd this (exAL_in_out_notMem j j)
  · rw [exAM_sl_slotEdge_phys, exAM_sl_slotEdge_phys, exAL_phys, exAL_phys,
      Sym2.eq_iff] at he
    simp only [exAL_cell_inj] at he
    rcases he with ⟨⟨hu, hl⟩, -⟩ | ⟨⟨-, hl⟩, -⟩
    · obtain rfl := exAL_out_injective hl
      have hcc : c = c' := exAM_sl_coord_eq hc hw rfl hc' hw' rfl hu
      subst hcc
      refine ⟨?_, rfl⟩
      cases w <;> cases w'
      · rfl
      · have h1 : c (exAM_c1 j) ≤ 2 * n + 3 := hw.1
        have h2 : c (exAM_c1 j) = 2 * n + 4 := hw'.1
        omega
      · have h1 : c (exAM_c1 j) = 2 * n + 4 := hw.1
        have h2 : c (exAM_c1 j) ≤ 2 * n + 3 := hw'.1
        omega
      · rfl
    · exact absurd hl (exAL_out_ne_in j j')
  · rw [exAM_sl_slotEdge_phys, exAM_sl_slotEdge_fld, exAL_phys, exAL_fld, Sym2.eq_iff] at he
    simp only [exAL_cell_inj] at he
    rcases he with ⟨⟨-, h1⟩, -⟩ | ⟨⟨-, h1⟩, -⟩
    · exact absurd h1 (exAL_out_ne_fs j)
    · exact absurd h1 (exAL_out_ne_fs j)
  · rw [exAM_sl_slotEdge_fld, exAM_sl_slotEdge_inl, exAL_fld, Sym2.eq_iff] at he
    simp only [exAL_cell_inj] at he
    rcases he with ⟨⟨-, h1⟩, -, h2⟩ | ⟨⟨-, h1⟩, -, h2⟩
    · have := hτ'.1
      rw [← h1, ← h2] at this
      exact absurd this (lt_irrefl _)
    · have := hτ'.1
      rw [← h1, ← h2] at this
      exact absurd this (lt_irrefl _)
  · rw [exAM_sl_slotEdge_fld, exAM_sl_slotEdge_phys, exAL_phys, exAL_fld, Sym2.eq_iff] at he
    simp only [exAL_cell_inj] at he
    rcases he with ⟨⟨-, h1⟩, -⟩ | ⟨⟨-, h1⟩, -⟩
    · exact absurd h1.symm (exAL_out_ne_fs j')
    · exact absurd h1.symm (exAL_in_ne_fs j')
  · rw [exAM_sl_slotEdge_fld, exAM_sl_slotEdge_fld, exAL_fld, exAL_fld, Sym2.eq_iff] at he
    simp only [exAL_cell_inj, and_true] at he
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨rfl, exAM_sl_ext6 (exAM_sl_natCast_inj (fun i ↦ hc _) (fun i ↦ hc' _) h1)
        (exAM_sl_natCast_inj (fun i ↦ hc _) (fun i ↦ hc' _) h2)⟩
    · exfalso
      have e1 := exAM_sl_natCast_inj (c := fun i ↦ c (exAM_c1 i))
        (c' := fun i ↦ c' (exAM_c2 i)) (fun i ↦ hc _) (fun i ↦ hc' _) h1
      have e2 := exAM_sl_natCast_inj (c := fun i ↦ c (exAM_c2 i))
        (c' := fun i ↦ c' (exAM_c1 i)) (fun i ↦ hc _) (fun i ↦ hc' _) h2
      have hlt : exAM_cellLt (fun i ↦ (c (exAM_c1 i) : ℤ)) (fun i ↦ (c (exAM_c2 i) : ℤ)) := hw
      have hlt' : exAM_cellLt (fun i ↦ (c' (exAM_c1 i) : ℤ))
          (fun i ↦ (c' (exAM_c2 i) : ℤ)) := hw'
      simp only [exAM_cellLt] at hlt hlt'
      have a0 : c (exAM_c1 0) = c' (exAM_c2 0) := congrFun e1 0
      have a1 : c (exAM_c1 1) = c' (exAM_c2 1) := congrFun e1 1
      have a2 : c (exAM_c1 2) = c' (exAM_c2 2) := congrFun e1 2
      have b0 : c (exAM_c2 0) = c' (exAM_c1 0) := congrFun e2 0
      have b1 : c (exAM_c2 1) = c' (exAM_c1 1) := congrFun e2 1
      have b2 : c (exAM_c2 2) = c' (exAM_c1 2) := congrFun e2 2
      omega

/-- A torus cell is the reduction of its representatives. -/
theorem exAM_sl_natCast_val (L : ℕ) [NeZero L] (u : InfraSite L) :
    (fun i ↦ (((u i).val : ℕ) : ZMod L)) = u := by
  funext i
  exact ZMod.natCast_zmod_val (u i)

/-- The first cell of the coordinates `(u, w)` of two torus cells reduces to `u`. -/
theorem exAM_sl_pack_cast1 (L : ℕ) [NeZero L] (u : InfraSite L) (w : Fin 3 → ℕ) :
    (fun i ↦ ((exAM_sl_pack (fun i ↦ (u i).val) w (exAM_c1 i) : ℕ) : ZMod L)) = u := by
  simp only [exAM_sl_pack_c1]
  exact exAM_sl_natCast_val L u

/-- The second cell of the coordinates `(u, w)` of two torus cells reduces to `w`. -/
theorem exAM_sl_pack_cast2 (L : ℕ) [NeZero L] (u : Fin 3 → ℕ) (w : InfraSite L) :
    (fun i ↦ ((exAM_sl_pack u (fun i ↦ (w i).val) (exAM_c2 i) : ℕ) : ZMod L)) = w := by
  simp only [exAM_sl_pack_c2]
  exact exAM_sl_natCast_val L w

/-- The coordinates `(u, w)` are bounded when both cells are. -/
theorem exAM_sl_pack_le {B : ℕ} {u w : Fin 3 → ℕ} (hu : ∀ i, u i ≤ B) (hw : ∀ i, w i ≤ B)
    (k : Fin 6) : exAM_sl_pack u w k ≤ B := by
  fin_cases k
  · exact hu 0
  · exact hu 1
  · exact hu 2
  · exact hw 0
  · exact hw 1
  · exact hw 2

/-- The field stubs of two cells `u`, `w` with `u` before `w` form the edge of a valid field
slot. -/
theorem exAM_sl_fld_slot {n : ℕ} (u w : InfraSite (2 * n + 5))
    (h : exAL_ckey (2 * n + 5) u < exAL_ckey (2 * n + 5) w) :
    ∃ τ c, exAM_slotOK n τ c ∧ exAM_slotEdge n τ c = exAL_fld (2 * n + 5) u w := by
  have hb : ∀ u : InfraSite (2 * n + 5), ∀ i, (u i).val ≤ 2 * n + 4 := fun u i ↦ by
    have := ZMod.val_lt (u i)
    omega
  refine ⟨.inr (.inr ()), exAM_sl_pack (fun i ↦ (u i).val) (fun i ↦ (w i).val),
    ⟨trivial, exAM_sl_pack_le (hb u) (hb w), ?_⟩, ?_⟩
  · rw [exAL_ckey_lt_iff_lex] at h
    simp only [exAM_typeOK, exAM_cellLt, exAM_sl_pack_c1, exAM_sl_pack_c2]
    omega
  · rw [exAM_sl_slotEdge_fld, exAM_sl_pack_cast1, exAM_sl_pack_cast2]

/-- Every edge of the decorated torus is the edge of a valid slot: physical edge slots are
parametrized by a cell, direction, and wrap bit; field-edge slots by an ordered pair of
distinct cells; local edges by a cell and local labels (tex l.4087). -/
theorem exAM_slotEdge_surj {n : ℕ} {e : Sym2 (exAL_Vtx (2 * n + 5))}
    (he : e ∈ exAL_edges (2 * n + 5)) :
    ∃ τ c, exAM_slotOK n τ c ∧ exAM_slotEdge n τ c = e := by
  have hb : ∀ u : InfraSite (2 * n + 5), ∀ i, (u i).val ≤ 2 * n + 4 := fun u i ↦ by
    have := ZMod.val_lt (u i)
    omega
  have hz : ∀ i : Fin 3, (0 : Fin 3 → ℕ) i ≤ 2 * n + 4 := fun i ↦ Nat.zero_le _
  unfold exAL_edges at he
  rcases mem_union.mp he with he | hf
  · rcases mem_union.mp he with hl | hp
    · unfold exAL_localSet at hl
      obtain ⟨⟨u, f⟩, hf, rfl⟩ := mem_image.mp hl
      have hf2 : f ∈ exAL_localEdges := (mem_product.mp hf).2
      induction f using Sym2.ind with
      | _ α β =>
        simp only [Sym2.map_mk]
        rcases lt_trichotomy α β with hab | rfl | hab
        · refine ⟨.inl (α, β), exAM_sl_pack (fun i ↦ (u i).val) 0,
            ⟨⟨hab, hf2⟩, exAM_sl_pack_le (hb u) hz, fun i ↦ exAM_sl_pack_c2 _ _ i⟩, ?_⟩
          rw [exAM_sl_slotEdge_inl, exAM_sl_pack_cast1]
        · exact absurd hf2 (exAL_diag_notMem α)
        · refine ⟨.inl (β, α), exAM_sl_pack (fun i ↦ (u i).val) 0,
            ⟨⟨hab, Sym2.eq_swap ▸ hf2⟩, exAM_sl_pack_le (hb u) hz,
              fun i ↦ exAM_sl_pack_c2 _ _ i⟩, ?_⟩
          rw [exAM_sl_slotEdge_inl, exAM_sl_pack_cast1, Sym2.eq_swap]
    · unfold exAL_physSet at hp
      obtain ⟨⟨u, j⟩, -, rfl⟩ := mem_image.mp hp
      by_cases hj : (u j).val = 2 * n + 4
      · refine ⟨.inr (.inl (j, true)), exAM_sl_pack (fun i ↦ (u i).val) 0,
          ⟨trivial, exAM_sl_pack_le (hb u) hz, ?_, fun i ↦ exAM_sl_pack_c2 _ _ i⟩, ?_⟩
        · rw [exAM_sl_pack_c1]
          exact hj
        · rw [exAM_sl_slotEdge_phys, exAM_sl_pack_cast1]
      · refine ⟨.inr (.inl (j, false)), exAM_sl_pack (fun i ↦ (u i).val) 0,
          ⟨trivial, exAM_sl_pack_le (hb u) hz, ?_, fun i ↦ exAM_sl_pack_c2 _ _ i⟩, ?_⟩
        · rw [exAM_sl_pack_c1]
          have := hb u j
          show (u j).val ≤ 2 * n + 3
          omega
        · rw [exAM_sl_slotEdge_phys, exAM_sl_pack_cast1]
  · unfold exAL_fieldSet at hf
    obtain ⟨⟨u, w⟩, hne, rfl⟩ := mem_image.mp hf
    have huw : u ≠ w := (mem_filter.mp hne).2
    rcases lt_trichotomy (exAL_ckey (2 * n + 5) u) (exAL_ckey (2 * n + 5) w) with h | h | h
    · exact exAM_sl_fld_slot u w h
    · exact absurd (exAL_ckey_injective _ h) huw
    · obtain ⟨τ, c, hok, hE⟩ := exAM_sl_fld_slot w u h
      refine ⟨τ, c, hok, ?_⟩
      rw [hE, exAL_fld, exAL_fld, Sym2.eq_swap]

/-! ### The affine slot relation -/

/-- The vertex with the cell forms of endpoint `b` of slot `a` is `exAM_endVtx`. -/
theorem exAM_cell_site_cellForm (m : ℕ) (τ : exAM_ST) (a : Fin m) (b : Fin 2) (n : ℕ)
    (x : Fin (m * 6) → ℕ) :
    exAL_cell (2 * n + 5) (exAM_site n (exAM_cellForm m τ a b) x) (exAM_endLab τ b) =
      exAM_endVtx n τ (exAM_cells m x a) b := by
  unfold exAM_endVtx exAM_site
  congr 1
  funext i
  rw [exAM_sl_ev_cellForm]

/-- When all slots satisfy the bounds and the type conditions, the affine comparison of two
endpoints is the comparison of the endpoint vertices in `𝒟_L`. -/
theorem exAM_sl_holds_endLt {m : ℕ} {τ : Fin m → exAM_ST} {n : ℕ} {x : Fin (m * 6) → ℕ}
    (hb : ∀ a i, exAM_cells m x a i ≤ 2 * n + 4)
    (hw : ∀ a, exAM_typeOK n (τ a) (exAM_cells m x a)) (a : Fin m) (b : Fin 2) (a' : Fin m)
    (b' : Fin 2) :
    cubAM_Holds (exAM_endLt m τ a b a' b') (Fin.cons n x) ↔
      exAM_endVtx n (τ a) (exAM_cells m x a) b <
        exAM_endVtx n (τ a') (exAM_cells m x a') b' := by
  rw [exAM_sl_holds_endLt_Z, exAM_sl_endVtx_lt_iff (hb a) (hw a) (hb a') (hw a')]

/-- When all slots satisfy the bounds and the type conditions, the affine equality of two
endpoints is the equality of the endpoint vertices in `𝒟_L`. -/
theorem exAM_sl_holds_endEq {m : ℕ} {τ : Fin m → exAM_ST} {n : ℕ} {x : Fin (m * 6) → ℕ}
    (hb : ∀ a i, exAM_cells m x a i ≤ 2 * n + 4)
    (hw : ∀ a, exAM_typeOK n (τ a) (exAM_cells m x a)) (a : Fin m) (b : Fin 2) (a' : Fin m)
    (b' : Fin 2) :
    cubAM_Holds (exAM_endEq m τ a b a' b') (Fin.cons n x) ↔
      exAM_endVtx n (τ a) (exAM_cells m x a) b =
        exAM_endVtx n (τ a') (exAM_cells m x a') b' := by
  rw [exAM_sl_holds_endEq_Z, exAM_sl_endVtx_eq_iff (hb a) (hw a) (hb a') (hw a'), funext_iff]

/-- **Semantics of the slot relation** (ordering and crossing tests are finite Boolean
combinations of affine equalities and inequalities, tex l.4087): for valid slot types, the
relation holds at `(n, x)` iff all slots are valid, the keys of the slot edges increase
strictly, the endpoints are distinct, and the edges cross when `{a, a'} ∈ T`. -/
theorem exAM_holds_slotRel (m : ℕ) (τ : Fin m → exAM_ST) (T : Finset (Finset (Fin m)))
    (hτ : ∀ a, exAM_stOK (τ a)) (n : ℕ) (x : Fin (m * 6) → ℕ) :
    cubAM_Holds (exAM_slotRel m τ T) (Fin.cons n x) ↔
      (∀ a, exAM_slotOK n (τ a) (exAM_cells m x a)) ∧
      ∀ a a', a < a' →
        cubAJ_key (exAM_slotEdge n (τ a) (exAM_cells m x a)) <
          cubAJ_key (exAM_slotEdge n (τ a') (exAM_cells m x a')) ∧
        (∀ b b', exAM_endVtx n (τ a) (exAM_cells m x a) b ≠
          exAM_endVtx n (τ a') (exAM_cells m x a') b') ∧
        (({a, a'} : Finset (Fin m)) ∈ T →
          cubAI_cross (exAM_slotEdge n (τ a) (exAM_cells m x a))
            (exAM_slotEdge n (τ a') (exAM_cells m x a'))) := by
  have hP : ∀ (hb : ∀ a i, exAM_cells m x a i ≤ 2 * n + 4)
      (hw : ∀ a, exAM_typeOK n (τ a) (exAM_cells m x a)) (a a' : Fin m),
      cubAM_Holds (.inter (exAM_keyLt m τ a a')
        (.inter (exAM_disjRel m τ a a')
          (if ({a, a'} : Finset (Fin m)) ∈ T then exAM_crossRel m τ a a'
            else cubAM_relTrue _))) (Fin.cons n x) ↔
      cubAJ_key (exAM_slotEdge n (τ a) (exAM_cells m x a)) <
          cubAJ_key (exAM_slotEdge n (τ a') (exAM_cells m x a')) ∧
        (∀ b b', exAM_endVtx n (τ a) (exAM_cells m x a) b ≠
          exAM_endVtx n (τ a') (exAM_cells m x a') b') ∧
        (({a, a'} : Finset (Fin m)) ∈ T →
          cubAI_cross (exAM_slotEdge n (τ a) (exAM_cells m x a))
            (exAM_slotEdge n (τ a') (exAM_cells m x a'))) := by
    intro hb hw a a'
    have hv : ∀ a, exAM_slotOK n (τ a) (exAM_cells m x a) := fun a ↦ ⟨hτ a, hb a, hw a⟩
    have hk : cubAM_Holds (exAM_keyLt m τ a a') (Fin.cons n x) ↔
        cubAJ_key (exAM_slotEdge n (τ a) (exAM_cells m x a)) <
          cubAJ_key (exAM_slotEdge n (τ a') (exAM_cells m x a')) := by
      rw [cubAJ_key, cubAJ_key, Prod.Lex.toLex_lt_toLex, exAM_slotEdge_inf (hv a),
        exAM_slotEdge_sup (hv a), exAM_slotEdge_inf (hv a'), exAM_slotEdge_sup (hv a')]
      simp only [exAM_keyLt, cubAM_Holds, exAM_sl_holds_endLt hb hw,
        exAM_sl_holds_endEq hb hw]
    have hd : cubAM_Holds (exAM_disjRel m τ a a') (Fin.cons n x) ↔
        ∀ b b', exAM_endVtx n (τ a) (exAM_cells m x a) b ≠
          exAM_endVtx n (τ a') (exAM_cells m x a') b' := by
      simp only [exAM_disjRel, cubAN_holds_relFin, cubAM_Holds, exAM_sl_holds_endEq hb hw,
        ne_eq]
    have hc : cubAM_Holds (exAM_crossRel m τ a a') (Fin.cons n x) ↔
        cubAI_cross (exAM_slotEdge n (τ a) (exAM_cells m x a))
          (exAM_slotEdge n (τ a') (exAM_cells m x a')) := by
      rw [cubAI_cross, exAM_slotEdge_inf (hv a), exAM_slotEdge_sup (hv a),
        exAM_slotEdge_inf (hv a'), exAM_slotEdge_sup (hv a')]
      simp only [exAM_crossRel, cubAM_Holds, exAM_sl_holds_endLt hb hw]
    by_cases hT : ({a, a'} : Finset (Fin m)) ∈ T
    · simp only [cubAM_Holds, hT, ↓reduceIte, hk, hd, hc, forall_const]
    · simp only [cubAM_Holds, hT, ↓reduceIte, hk, hd, cubAM_holds_relTrue, and_true,
        IsEmpty.forall_iff]
  simp only [exAM_slotRel, cubAM_Holds, cubAN_holds_relFin, exAM_sl_holds_bound,
    exAM_sl_holds_typeRel]
  constructor
  · rintro ⟨hb, hw, hp⟩
    refine ⟨fun a ↦ ⟨hτ a, hb a, hw a⟩, fun a a' haa' ↦ ?_⟩
    have := hp a a'
    simp only [haa', ↓reduceIte] at this
    exact (hP hb hw a a').mp this
  · rintro ⟨hv, hp⟩
    have hb : ∀ a i, exAM_cells m x a i ≤ 2 * n + 4 := fun a ↦ (hv a).2.1
    have hw : ∀ a, exAM_typeOK n (τ a) (exAM_cells m x a) := fun a ↦ (hv a).2.2
    refine ⟨hb, hw, fun a a' ↦ ?_⟩
    by_cases haa' : a < a'
    · simp only [haa', ↓reduceIte]
      exact (hP hb hw a a').mpr (hp a a' haa')
    · simp only [haa', ↓reduceIte, cubAM_holds_relTrue]

/-! ### Well-formedness of the slot sums -/

/-- On the slot relation, every variable is at most `2n + 4` and every endpoint cell form
takes values in `{0, …, 2n + 4}`. -/
theorem exAM_slotRel_WF (m : ℕ) (τ : Fin m → exAM_ST) (T : Finset (Finset (Fin m)))
    (n : ℕ) (x : Fin (m * 6) → ℕ) (h : cubAM_Holds (exAM_slotRel m τ T) (Fin.cons n x)) :
    (∀ i, x i ≤ 2 * n + 4) ∧ ∀ a b i,
      0 ≤ cubAN_ev (exAM_cellForm m (τ a) a b i) n x ∧
        cubAN_ev (exAM_cellForm m (τ a) a b i) n x ≤ 2 * n + 4 := by
  simp only [exAM_slotRel, cubAM_Holds, cubAN_holds_relFin, exAM_sl_holds_bound,
    exAM_sl_holds_typeRel] at h
  obtain ⟨hb, hw, -⟩ := h
  refine ⟨fun i ↦ ?_, fun a b i ↦ ?_⟩
  · have := hb (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
    simp only [exAM_cells, Prod.mk.eta, Equiv.apply_symm_apply] at this
    exact this
  · rw [exAM_sl_ev_cellForm]
    exact exAM_sl_endCellZ_range (hb a) (hw a) b i

/-- The slot sums of the families are well formed. -/
theorem exAM_Yterm_WF (p : ℕ) (σ : Σ m : ℕ, exAM_Skel m) (π : Finset (Sym2 (Fin (2 * σ.1)))) :
    exAM_ssWF (exAM_Yterm p σ π) := by
  intro n x hx
  obtain ⟨h1, h2⟩ := exAM_slotRel_WF σ.1 σ.2.1 σ.2.2.2.2.2 n x hx
  refine ⟨h1, fun φ hφ i ↦ ?_⟩
  obtain ⟨e, -, rfl⟩ := List.mem_map.mp hφ
  exact ⟨h2 _ _ i, h2 _ _ i⟩

/-- The families of the corrected sums are well formed. -/
theorem exAM_fam_WF (p : ℕ) (o : Option (Fin 2)) (w : ℕ) :
    ∀ T ∈ exAM_fam p o w, exAM_ssWF T := by
  intro T hT
  simp only [exAM_fam, List.mem_flatMap, List.mem_map] at hT
  obtain ⟨σ, -, π, -, rfl⟩ := hT
  exact exAM_Yterm_WF p σ π

end Ising3D
