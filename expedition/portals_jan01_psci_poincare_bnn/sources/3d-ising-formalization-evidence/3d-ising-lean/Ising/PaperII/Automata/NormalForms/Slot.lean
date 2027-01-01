import Ising.PaperII.Automata.NormalForms.Basic

/-!
# Stage AN: semantics of slots

A slot of the decorated torus `𝒟_L`, `L = 2n + 3`, is a slot type `τ` (a local edge `{α < β}`
of the gadget, or a physical edge of direction `j` with a wrap bit) at a cell
`c ∈ {0, …, 2n + 2}³` (`cubAN_slotOK`). This file proves that slots describe the edges of `𝒟_L`
faithfully:

* endpoint cells are cell representatives (`cubAN_endCellZ_range`), and on representatives the
  vertex order of `𝒟_L` is the lexicographic order of `(c₀, c₁, c₂, α)` (`cubAN_vtx_lt_iff`,
  `cubAN_vtx_eq_iff`);
* the endpoint `0` of a valid slot is its lower endpoint (`cubAN_endVtx_lt`,
  `cubAN_slotEdge_inf`, `cubAN_slotEdge_sup`);
* the slot edge is an edge of the graph of `W_L`, with sign `-1` exactly for wrapping physical
  edges, and the entries of `A_L(z)` and `A₁` at it are explicit (`cubAN_slotEdge_mem_graph`,
  `cubAN_eps_slot`, `cubAN_A_slot`, `cubAN_A1_slot`);
* valid slots are in bijection with the edges of the graph of `W_L` (`cubAN_slotEdge_inj`,
  `cubAN_slotEdge_surj`);
* the affine slot relation `cubAN_slotRel` expresses validity, increasing keys, disjointness and
  crossing of the slot edges (`cubAN_holds_slotRel`);
* the Green slot sums of `Ỹ_k` and of the first term are well formed, and their numbers of Green
  entries are bounded (`cubAN_Yfam_WF`, `cubAN_firstFam_WF`, `cubAN_Yfam_g`, `cubAN_firstFam_g`).

The key computations: a physical slot of direction `j` at the cell `c` is the physical edge
`{(c, a_j), (c + e_j, b_j)}` whether or not it wraps (for a wrapping slot, `c_j + 1 - L ≡ c_j + 1`
modulo `L`), and a perfect matching of `2m` points has `m` pairs (double counting).
-/

set_option autoImplicit false

open Finset

namespace Ising3D

/-! ### Cell representatives and the vertex order -/

/-- For an integer `0 ≤ u ≤ 2n + 2`, the representative in `{0, …, 2n + 2}` of
`u mod (2n + 3)` is `u` itself. -/
theorem cubAN_sl_val_intCast {n : ℕ} {u : ℤ} (h : 0 ≤ u ∧ u ≤ 2 * n + 2) :
    (((u : ZMod (2 * n + 3)).val : ℕ) : ℤ) = u := by
  rw [ZMod.val_intCast]
  exact Int.emod_eq_of_lt h.1 (by push_cast; omega)

/-- For integers `u, u' ∈ [0, 2n + 2]`, the representatives of `u, u' mod (2n + 3)` compare
as `u` and `u'`. -/
theorem cubAN_sl_val_lt_iff {n : ℕ} {u u' : ℤ} (h : 0 ≤ u ∧ u ≤ 2 * n + 2)
    (h' : 0 ≤ u' ∧ u' ≤ 2 * n + 2) :
    (u : ZMod (2 * n + 3)).val < (u' : ZMod (2 * n + 3)).val ↔ u < u' := by
  have e := cubAN_sl_val_intCast h
  have e' := cubAN_sl_val_intCast h'
  omega

/-- For integers `u, u' ∈ [0, 2n + 2]`, the representatives of `u, u' mod (2n + 3)` are
equal iff `u = u'`. -/
theorem cubAN_sl_val_eq_iff {n : ℕ} {u u' : ℤ} (h : 0 ≤ u ∧ u ≤ 2 * n + 2)
    (h' : 0 ≤ u' ∧ u' ≤ 2 * n + 2) :
    (u : ZMod (2 * n + 3)).val = (u' : ZMod (2 * n + 3)).val ↔ u = u' := by
  have e := cubAN_sl_val_intCast h
  have e' := cubAN_sl_val_intCast h'
  omega

/-- For integer cells in `{0, …, 2n + 2}³`, the vertex order of `𝒟_L` is the lexicographic
order of `(c₀, c₁, c₂, α)`. -/
theorem cubAN_vtx_lt_iff (n : ℕ) (u u' : Fin 3 → ℤ) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 2 * n + 2)
    (hu' : ∀ i, 0 ≤ u' i ∧ u' i ≤ 2 * n + 2) (α α' : Fin 18) :
    cubAK_cell (2 * n + 3) (fun i ↦ ((u i : ℤ) : ZMod (2 * n + 3))) α <
        cubAK_cell (2 * n + 3) (fun i ↦ ((u' i : ℤ) : ZMod (2 * n + 3))) α' ↔
      cubAN_lexLt u α u' α' := by
  rw [cubAK_lt_iff_lex]
  simp only [cubAK_site_cell, cubAK_label_cell, cubAN_lexLt,
    cubAN_sl_val_lt_iff (hu 0) (hu' 0), cubAN_sl_val_lt_iff (hu 1) (hu' 1),
    cubAN_sl_val_lt_iff (hu 2) (hu' 2), cubAN_sl_val_eq_iff (hu 0) (hu' 0),
    cubAN_sl_val_eq_iff (hu 1) (hu' 1), cubAN_sl_val_eq_iff (hu 2) (hu' 2)]

/-- Reduction modulo `2n + 3` is injective on integer cells in `{0, …, 2n + 2}³`. -/
theorem cubAN_sl_cast_inj (n : ℕ) (u u' : Fin 3 → ℤ) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 2 * n + 2)
    (hu' : ∀ i, 0 ≤ u' i ∧ u' i ≤ 2 * n + 2) :
    (fun i ↦ ((u i : ℤ) : ZMod (2 * n + 3))) = (fun i ↦ ((u' i : ℤ) : ZMod (2 * n + 3))) ↔
      u = u' := by
  constructor
  · intro h
    funext i
    have := congrArg ZMod.val (congrFun h i)
    exact (cubAN_sl_val_eq_iff (hu i) (hu' i)).mp this
  · rintro rfl
    rfl

/-- For integer cells in `{0, …, 2n + 2}³`, vertices are equal iff cells and labels are. -/
theorem cubAN_vtx_eq_iff (n : ℕ) (u u' : Fin 3 → ℤ) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 2 * n + 2)
    (hu' : ∀ i, 0 ≤ u' i ∧ u' i ≤ 2 * n + 2) (α α' : Fin 18) :
    cubAK_cell (2 * n + 3) (fun i ↦ ((u i : ℤ) : ZMod (2 * n + 3))) α =
        cubAK_cell (2 * n + 3) (fun i ↦ ((u' i : ℤ) : ZMod (2 * n + 3))) α' ↔
      u = u' ∧ α = α' := by
  rw [cubAK_cell_inj, cubAN_sl_cast_inj n u u' hu hu']

/-! ### Endpoints and edges of slots -/

/-- Endpoint cells of a slot whose cell lies in `{0, …, 2n + 2}³` and which satisfies the
wrap condition are cell representatives `0, …, 2n + 2` (the slot type need not be valid). -/
theorem cubAN_sl_endCellZ_range {n : ℕ} {τ : cubAN_ST} {c : Fin 3 → ℕ}
    (hc : ∀ i, c i ≤ 2 * n + 2) (hw : cubAN_wrapOK n τ c) (b : Fin 2) (i : Fin 3) :
    0 ≤ cubAN_endCellZ n τ c b i ∧ cubAN_endCellZ n τ c b i ≤ 2 * n + 2 := by
  have hci := hc i
  rcases τ with q | ⟨j, w⟩
  · simp only [cubAN_endCellZ, cubAN_endShift]
    omega
  · cases w
    · simp only [cubAN_wrapOK] at hw
      unfold cubAN_endCellZ cubAN_endShift
      by_cases hb : b = 1 ∧ i = j
      · obtain ⟨rfl, rfl⟩ := hb
        simp only [and_self, ↓reduceIte]
        omega
      · simp only [hb, ↓reduceIte]
        omega
    · simp only [cubAN_wrapOK] at hw
      unfold cubAN_endCellZ cubAN_endShift
      by_cases hb : b = 0 ∧ i = j
      · obtain ⟨rfl, rfl⟩ := hb
        simp only [and_self, ↓reduceIte]
        omega
      · simp only [hb, ↓reduceIte]
        omega

/-- Modulo `L = 2n + 3`, `a + (1 - L) = a - 2 - 2n` is congruent to `a + 1`. -/
theorem cubAN_sl_cast_wrap (n : ℕ) (a : ℕ) :
    (((a : ℤ) + (-2) + (-2) * (n : ℤ) : ℤ) : ZMod (2 * n + 3)) = (a : ZMod (2 * n + 3)) + 1 := by
  have h : ((2 * n + 3 : ℕ) : ZMod (2 * n + 3)) = 0 := ZMod.natCast_self _
  push_cast at h ⊢
  linear_combination (-1 : ZMod (2 * n + 3)) * h

/-- The endpoint `0` of a local slot `{α < β}` at the cell `c` is `(c, α)`. -/
theorem cubAN_sl_endVtx_lo (n : ℕ) (q : Fin 18 × Fin 18) (c : Fin 3 → ℕ) :
    cubAN_endVtx n (.inl q) c 0 = cubAK_cell _ (fun i ↦ ((c i : ℕ) : ZMod (2 * n + 3))) q.1 := by
  unfold cubAN_endVtx
  rw [cubAK_cell_inj]
  refine ⟨?_, rfl⟩
  funext i
  simp [cubAN_endCellZ, cubAN_endShift]

/-- The endpoint `1` of a local slot `{α < β}` at the cell `c` is `(c, β)`. -/
theorem cubAN_sl_endVtx_hi (n : ℕ) (q : Fin 18 × Fin 18) (c : Fin 3 → ℕ) :
    cubAN_endVtx n (.inl q) c 1 = cubAK_cell _ (fun i ↦ ((c i : ℕ) : ZMod (2 * n + 3))) q.2 := by
  unfold cubAN_endVtx
  rw [cubAK_cell_inj]
  refine ⟨?_, rfl⟩
  funext i
  simp [cubAN_endCellZ, cubAN_endShift]

/-- The endpoint `0` of a non-wrapping physical slot of direction `j` at `c` is `(c, a_j)`. -/
theorem cubAN_sl_endVtx_out (n : ℕ) (j : Fin 3) (c : Fin 3 → ℕ) :
    cubAN_endVtx n (.inr (j, false)) c 0 =
      cubAK_cell _ (fun i ↦ ((c i : ℕ) : ZMod (2 * n + 3))) (cubAK_out j) := by
  unfold cubAN_endVtx
  rw [cubAK_cell_inj]
  refine ⟨?_, rfl⟩
  funext i
  simp [cubAN_endCellZ, cubAN_endShift]

/-- The endpoint `1` of a non-wrapping physical slot of direction `j` at `c` is
`(c + e_j, b_j)`. -/
theorem cubAN_sl_endVtx_in (n : ℕ) (j : Fin 3) (c : Fin 3 → ℕ) :
    cubAN_endVtx n (.inr (j, false)) c 1 =
      cubAK_cell _ ((fun i ↦ ((c i : ℕ) : ZMod (2 * n + 3))) + infraUnit _ j) (cubAK_in j) := by
  unfold cubAN_endVtx
  rw [cubAK_cell_inj]
  refine ⟨?_, rfl⟩
  funext i
  by_cases hi : i = j
  · subst hi
    simp [cubAN_endCellZ, cubAN_endShift, infraUnit]
  · simp [cubAN_endCellZ, cubAN_endShift, infraUnit, hi]

/-- The endpoint `0` of a wrapping physical slot of direction `j` at `c` is `(c + e_j, b_j)`
(its integer cell `c + (1 - L) e_j` reduces to `c + e_j` modulo `L`). -/
theorem cubAN_sl_endVtx_win (n : ℕ) (j : Fin 3) (c : Fin 3 → ℕ) :
    cubAN_endVtx n (.inr (j, true)) c 0 =
      cubAK_cell _ ((fun i ↦ ((c i : ℕ) : ZMod (2 * n + 3))) + infraUnit _ j) (cubAK_in j) := by
  unfold cubAN_endVtx
  rw [cubAK_cell_inj]
  refine ⟨?_, rfl⟩
  funext i
  by_cases hi : i = j
  · subst hi
    simp only [cubAN_endCellZ, cubAN_endShift, and_self, ↓reduceIte, Pi.add_apply, infraUnit,
      Pi.single_eq_same]
    exact cubAN_sl_cast_wrap n (c i)
  · simp [cubAN_endCellZ, cubAN_endShift, infraUnit, hi]

/-- The endpoint `1` of a wrapping physical slot of direction `j` at `c` is `(c, a_j)`. -/
theorem cubAN_sl_endVtx_wout (n : ℕ) (j : Fin 3) (c : Fin 3 → ℕ) :
    cubAN_endVtx n (.inr (j, true)) c 1 =
      cubAK_cell _ (fun i ↦ ((c i : ℕ) : ZMod (2 * n + 3))) (cubAK_out j) := by
  unfold cubAN_endVtx
  rw [cubAK_cell_inj]
  refine ⟨?_, rfl⟩
  funext i
  simp [cubAN_endCellZ, cubAN_endShift]

/-- The edge of a local slot `(α, β)` at the cell `c` is `{(c, α), (c, β)}`. -/
theorem cubAN_sl_slotEdge_inl (n : ℕ) (q : Fin 18 × Fin 18) (c : Fin 3 → ℕ) :
    cubAN_slotEdge n (.inl q) c =
      s(cubAK_cell _ (fun i ↦ ((c i : ℕ) : ZMod (2 * n + 3))) q.1,
        cubAK_cell _ (fun i ↦ ((c i : ℕ) : ZMod (2 * n + 3))) q.2) := by
  rw [cubAN_slotEdge, cubAN_sl_endVtx_lo, cubAN_sl_endVtx_hi]

/-- The edge of a physical slot of direction `j` at the cell `c`, wrapping or not, is the
physical edge `{(c, a_j), (c + e_j, b_j)}` of `𝒟_L`. -/
theorem cubAN_sl_slotEdge_inr (n : ℕ) (j : Fin 3) (w : Bool) (c : Fin 3 → ℕ) :
    cubAN_slotEdge n (.inr (j, w)) c =
      cubAK_phys (2 * n + 3) (fun i ↦ ((c i : ℕ) : ZMod (2 * n + 3))) j := by
  cases w
  · rw [cubAN_slotEdge, cubAN_sl_endVtx_out, cubAN_sl_endVtx_in]
    rfl
  · rw [cubAN_slotEdge, cubAN_sl_endVtx_win, cubAN_sl_endVtx_wout, Sym2.eq_swap]
    rfl

/-! ### Order of the endpoints -/

/-- Endpoint cells of a valid slot are cell representatives `0, …, 2n + 2`. -/
theorem cubAN_endCellZ_range {n : ℕ} {τ : cubAN_ST} {c : Fin 3 → ℕ} (h : cubAN_slotOK n τ c)
    (b : Fin 2) (i : Fin 3) :
    0 ≤ cubAN_endCellZ n τ c b i ∧ cubAN_endCellZ n τ c b i ≤ 2 * n + 2 :=
  cubAN_sl_endCellZ_range h.2.1 h.2.2 b i

/-- For slots satisfying the cell bounds and the wrap condition, the comparison of two
endpoints is the lexicographic comparison of their integer cells and labels. -/
theorem cubAN_sl_endVtx_lt_iff {n : ℕ} {τ τ' : cubAN_ST} {c c' : Fin 3 → ℕ}
    (hc : ∀ i, c i ≤ 2 * n + 2) (hw : cubAN_wrapOK n τ c) (hc' : ∀ i, c' i ≤ 2 * n + 2)
    (hw' : cubAN_wrapOK n τ' c') (b b' : Fin 2) :
    cubAN_endVtx n τ c b < cubAN_endVtx n τ' c' b' ↔
      cubAN_lexLt (cubAN_endCellZ n τ c b) (cubAN_endLab τ b) (cubAN_endCellZ n τ' c' b')
        (cubAN_endLab τ' b') :=
  cubAN_vtx_lt_iff n _ _ (cubAN_sl_endCellZ_range hc hw b) (cubAN_sl_endCellZ_range hc' hw' b') _ _

/-- For slots satisfying the cell bounds and the wrap condition, two endpoints are equal iff
their integer cells and their labels are. -/
theorem cubAN_sl_endVtx_eq_iff {n : ℕ} {τ τ' : cubAN_ST} {c c' : Fin 3 → ℕ}
    (hc : ∀ i, c i ≤ 2 * n + 2) (hw : cubAN_wrapOK n τ c) (hc' : ∀ i, c' i ≤ 2 * n + 2)
    (hw' : cubAN_wrapOK n τ' c') (b b' : Fin 2) :
    cubAN_endVtx n τ c b = cubAN_endVtx n τ' c' b' ↔
      cubAN_endCellZ n τ c b = cubAN_endCellZ n τ' c' b' ∧ cubAN_endLab τ b = cubAN_endLab τ' b' :=
  cubAN_vtx_eq_iff n _ _ (cubAN_sl_endCellZ_range hc hw b) (cubAN_sl_endCellZ_range hc' hw' b') _ _

/-- The endpoint `0` of a valid slot is smaller than its endpoint `1`. -/
theorem cubAN_endVtx_lt {n : ℕ} {τ : cubAN_ST} {c : Fin 3 → ℕ} (h : cubAN_slotOK n τ c) :
    cubAN_endVtx n τ c 0 < cubAN_endVtx n τ c 1 := by
  obtain ⟨hτ, hc, hw⟩ := h
  rw [cubAN_sl_endVtx_lt_iff hc hw hc hw]
  rcases τ with q | ⟨j, w⟩
  · simp [cubAN_lexLt, cubAN_endCellZ, cubAN_endShift, cubAN_endLab]
    exact hτ.1
  · cases w
    · fin_cases j <;> simp [cubAN_lexLt, cubAN_endCellZ, cubAN_endShift, cubAN_endLab]
    · simp only [cubAN_wrapOK] at hw
      fin_cases j <;> simp [cubAN_lexLt, cubAN_endCellZ, cubAN_endShift, cubAN_endLab] at hw ⊢ <;>
        omega

/-- The lower endpoint of the edge of a valid slot is its endpoint `0`. -/
theorem cubAN_slotEdge_inf {n : ℕ} {τ : cubAN_ST} {c : Fin 3 → ℕ} (h : cubAN_slotOK n τ c) :
    (cubAN_slotEdge n τ c).inf = cubAN_endVtx n τ c 0 :=
  cubAI_cb_inf_of_lt (cubAN_endVtx_lt h)

/-- The upper endpoint of the edge of a valid slot is its endpoint `1`. -/
theorem cubAN_slotEdge_sup {n : ℕ} {τ : cubAN_ST} {c : Fin 3 → ℕ} (h : cubAN_slotOK n τ c) :
    (cubAN_slotEdge n τ c).sup = cubAN_endVtx n τ c 1 :=
  cubAI_cb_sup_of_lt (cubAN_endVtx_lt h)

/-! ### Weights, signs and matrix entries at a slot -/

/-- The edge of a valid local slot is a local edge of `𝒟_L`. -/
theorem cubAN_sl_mem_localSet {n : ℕ} {q : Fin 18 × Fin 18} (hq : cubAN_stOK (.inl q))
    (c : Fin 3 → ℕ) : cubAN_slotEdge n (.inl q) c ∈ cubAK_localSet (2 * n + 3) := by
  rw [cubAN_sl_slotEdge_inl, cubAK_mk_mem_localSet]
  exact ⟨rfl, hq.2⟩

/-- The edge of a physical slot is a physical edge of `𝒟_L`. -/
theorem cubAN_sl_mem_physSet (n : ℕ) (j : Fin 3) (w : Bool) (c : Fin 3 → ℕ) :
    cubAN_slotEdge n (.inr (j, w)) c ∈ cubAK_physSet (2 * n + 3) := by
  rw [cubAN_sl_slotEdge_inr, cubAK_mt_mem_physSet]
  exact ⟨_, j, rfl⟩

/-- The edge of a physical slot is not a local edge of `𝒟_L` (no local edge joins `a_j`
and `b_j`). -/
theorem cubAN_sl_not_mem_localSet (n : ℕ) (j : Fin 3) (w : Bool) (c : Fin 3 → ℕ) :
    cubAN_slotEdge n (.inr (j, w)) c ∉ cubAK_localSet (2 * n + 3) := by
  rw [cubAN_sl_slotEdge_inr, cubAK_phys, cubAK_mk_mem_localSet]
  exact fun h ↦ cubAK_out_in_notMem j j h.2

/-- The entry `W_{inf, sup}` of a valid slot: `1` (local) or `z` (physical). -/
theorem cubAN_sl_W_slot {n : ℕ} {τ : cubAN_ST} {c : Fin 3 → ℕ} (h : cubAN_slotOK n τ c) :
    cubAN_W n (cubAN_endVtx n τ c 0) (cubAN_endVtx n τ c 1) =
      if cubAN_isPhys τ then PowerSeries.X else 1 := by
  rw [← cubAN_slotEdge_inf h, ← cubAN_slotEdge_sup h, cubAN_W, cubAK_mt_WL_apply]
  rcases τ with q | ⟨j, w⟩
  · simp only [cubAN_sl_mem_localSet h.1, ↓reduceIte, cubAN_isPhys, Bool.false_eq_true]
  · simp only [cubAN_sl_not_mem_localSet, cubAN_sl_mem_physSet, ↓reduceIte, cubAN_isPhys]

/-- The edge of a valid slot is an edge of the underlying graph of `W_L`. -/
theorem cubAN_slotEdge_mem_graph {n : ℕ} {τ : cubAN_ST} {c : Fin 3 → ℕ}
    (h : cubAN_slotOK n τ c) : cubAN_slotEdge n τ c ∈ cubAI_graph (cubAN_W n) := by
  classical
  unfold cubAI_graph
  simp only [mem_filter, mem_univ, true_and]
  refine ⟨?_, ?_⟩
  · rw [cubAN_slotEdge, Sym2.mk_isDiag_iff]
    exact (cubAN_endVtx_lt h).ne
  · rw [cubAN_slotEdge_inf h, cubAN_slotEdge_sup h, cubAN_sl_W_slot h]
    split_ifs
    · exact PowerSeries.X_ne_zero
    · exact one_ne_zero

/-- The orientation sign of the vertices `(u, α)`, `(v, β)`: `-1` iff `(α, β) = (b_i, a_i)` and
`u = v + e_i` for some direction `i`. -/
theorem cubAN_sl_eps_cell (L : ℕ) [NeZero L] (u v : InfraSite L) (α β : Fin 18) :
    cubAK_eps L (cubAK_cell L u α) (cubAK_cell L v β) =
      if ∃ i : Fin 3, α = cubAK_in i ∧ β = cubAK_out i ∧ u = v + infraUnit L i then -1 else 1 :=
  rfl

/-- The upper-triangular sign of the edge of a valid slot is `-1` exactly for wrapping physical
edges. -/
theorem cubAN_eps_slot {n : ℕ} {τ : cubAN_ST} {c : Fin 3 → ℕ} (h : cubAN_slotOK n τ c) :
    cubAK_eps (2 * n + 3) (cubAN_endVtx n τ c 0) (cubAN_endVtx n τ c 1) =
      if cubAN_isWrap τ then -1 else 1 := by
  rcases τ with q | ⟨j, w⟩
  · rw [cubAN_sl_endVtx_lo, cubAN_sl_endVtx_hi, cubAN_sl_eps_cell]
    have hn : ¬ ∃ i : Fin 3, q.1 = cubAK_in i ∧ q.2 = cubAK_out i ∧
        (fun i ↦ ((c i : ℕ) : ZMod (2 * n + 3))) =
          (fun i ↦ ((c i : ℕ) : ZMod (2 * n + 3))) + infraUnit _ i := by
      rintro ⟨i, h1, h2, -⟩
      have := h.1.2
      rw [h1, h2] at this
      exact cubAK_in_out_notMem i i this
    simp only [hn, ↓reduceIte, cubAN_isWrap, Bool.false_eq_true]
  · cases w
    · rw [cubAN_sl_endVtx_out, cubAN_sl_endVtx_in, cubAN_sl_eps_cell]
      have hn : ¬ ∃ i : Fin 3, cubAK_out j = cubAK_in i ∧ cubAK_in j = cubAK_out i ∧
          (fun i ↦ ((c i : ℕ) : ZMod (2 * n + 3))) =
            (fun i ↦ ((c i : ℕ) : ZMod (2 * n + 3))) + infraUnit _ j + infraUnit _ i := by
        rintro ⟨i, h1, -, -⟩
        exact cubAK_out_ne_in j i h1
      rw [ite_eq_right hn]
      rfl
    · rw [cubAN_sl_endVtx_win, cubAN_sl_endVtx_wout, cubAN_sl_eps_cell]
      have hy : ∃ i : Fin 3, cubAK_in j = cubAK_in i ∧ cubAK_out j = cubAK_out i ∧
          (fun i ↦ ((c i : ℕ) : ZMod (2 * n + 3))) + infraUnit _ j =
            (fun i ↦ ((c i : ℕ) : ZMod (2 * n + 3))) + infraUnit _ i := ⟨j, rfl, rfl, rfl⟩
      simp only [hy, ↓reduceIte, cubAN_isWrap]

/-- The entry `A_{inf, sup}` of a valid slot: `1` (local), `z` (physical, no wrap), `-z`
(physical, wrap). -/
theorem cubAN_A_slot {n : ℕ} {τ : cubAN_ST} {c : Fin 3 → ℕ} (h : cubAN_slotOK n τ c) :
    cubAN_A n (cubAN_endVtx n τ c 0) (cubAN_endVtx n τ c 1) =
      (if cubAN_isWrap τ then -1 else 1) * (if cubAN_isPhys τ then PowerSeries.X else 1) := by
  have hW := cubAN_sl_W_slot h
  unfold cubAN_W at hW
  unfold cubAN_A cubAK_AL cubAI_signMat
  rw [Matrix.of_apply, ite_eq_left (cubAN_endVtx_lt h), cubAN_eps_slot h, hW]
  split_ifs <;> simp

/-- The entry of `A₁` from `(u, α)` to `(v, β)`: the sum over the directions `i` of `1` if
`(α, β) = (a_i, b_i)` and `v = u + e_i`, minus `1` if `(α, β) = (b_i, a_i)` and `u = v + e_i`. -/
theorem cubAN_sl_A1_cell (L : ℕ) [NeZero L] (u v : InfraSite L) (α β : Fin 18) :
    cubAK_pd_per L cubAK_A1 (cubAK_cell L u α) (cubAK_cell L v β) =
      ∑ i : Fin 3,
        ((if α = cubAK_out i ∧ β = cubAK_in i ∧ v = u + infraUnit L i then 1 else 0) -
          (if α = cubAK_in i ∧ β = cubAK_out i ∧ u = v + infraUnit L i then 1 else 0)) :=
  cubAK_pd_per_A1 L _ _

/-- The entry `(A₁)_{inf, sup}` of a valid slot: `0` (local), `1` (physical, no wrap), `-1`
(physical, wrap). -/
theorem cubAN_A1_slot {n : ℕ} {τ : cubAN_ST} {c : Fin 3 → ℕ} (h : cubAN_slotOK n τ c) :
    cubAN_A1 n (cubAN_endVtx n τ c 0) (cubAN_endVtx n τ c 1) =
      if cubAN_isPhys τ then (if cubAN_isWrap τ then -1 else 1) else 0 := by
  unfold cubAN_A1
  rcases τ with q | ⟨j, w⟩
  · rw [cubAN_sl_endVtx_lo, cubAN_sl_endVtx_hi, cubAN_sl_A1_cell]
    have hq := h.1.2
    rw [Finset.sum_eq_zero]
    · rfl
    intro i _
    have h1 : ¬ (q.1 = cubAK_out i ∧ q.2 = cubAK_in i ∧
        (fun i ↦ ((c i : ℕ) : ZMod (2 * n + 3))) =
          (fun i ↦ ((c i : ℕ) : ZMod (2 * n + 3))) + infraUnit _ i) := by
      rintro ⟨h1, h2, -⟩
      rw [h1, h2] at hq
      exact cubAK_out_in_notMem i i hq
    have h2 : ¬ (q.1 = cubAK_in i ∧ q.2 = cubAK_out i ∧
        (fun i ↦ ((c i : ℕ) : ZMod (2 * n + 3))) =
          (fun i ↦ ((c i : ℕ) : ZMod (2 * n + 3))) + infraUnit _ i) := by
      rintro ⟨h1, h2, -⟩
      rw [h1, h2] at hq
      exact cubAK_in_out_notMem i i hq
    rw [ite_eq_right h1, ite_eq_right h2, sub_zero]
  · cases w
    · rw [cubAN_sl_endVtx_out, cubAN_sl_endVtx_in, cubAN_sl_A1_cell, Finset.sum_eq_single j]
      · rw [ite_eq_left ⟨rfl, rfl, rfl⟩, ite_eq_right (fun h ↦ cubAK_out_ne_in _ _ h.1)]
        rfl
      · intro i _ hij
        rw [ite_eq_right (fun h ↦ hij (cubAK_out_injective h.1).symm),
          ite_eq_right (fun h ↦ cubAK_out_ne_in _ _ h.1), sub_zero]
      · intro hj
        exact absurd (mem_univ j) hj
    · rw [cubAN_sl_endVtx_win, cubAN_sl_endVtx_wout, cubAN_sl_A1_cell, Finset.sum_eq_single j]
      · rw [ite_eq_right (fun h ↦ cubAK_out_ne_in _ _ h.1.symm), ite_eq_left ⟨rfl, rfl, rfl⟩]
        rfl
      · intro i _ hij
        rw [ite_eq_right (fun h ↦ cubAK_out_ne_in _ _ h.1.symm),
          ite_eq_right (fun h ↦ hij (cubAK_in_injective h.1).symm), sub_zero]
      · intro hj
        exact absurd (mem_univ j) hj

/-! ### Slots are the edges of `𝒟_L` -/

/-- Reduction modulo `2n + 3` is injective on natural cells in `{0, …, 2n + 2}³`. -/
theorem cubAN_sl_natCast_inj {n : ℕ} {c c' : Fin 3 → ℕ} (hc : ∀ i, c i ≤ 2 * n + 2)
    (hc' : ∀ i, c' i ≤ 2 * n + 2)
    (h : (fun i ↦ ((c i : ℕ) : ZMod (2 * n + 3))) = (fun i ↦ ((c' i : ℕ) : ZMod (2 * n + 3)))) :
    c = c' := by
  funext i
  have := congrArg ZMod.val (congrFun h i)
  have h1 := hc i
  have h2 := hc' i
  rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this

/-- Valid slots with the same edge are equal: the labels separate local from physical slots and
determine the direction, the cell is recovered from its representatives, and the wrap bit is
determined by the cell. -/
theorem cubAN_slotEdge_inj {n : ℕ} {τ τ' : cubAN_ST} {c c' : Fin 3 → ℕ}
    (h : cubAN_slotOK n τ c) (h' : cubAN_slotOK n τ' c')
    (he : cubAN_slotEdge n τ c = cubAN_slotEdge n τ' c') : τ = τ' ∧ c = c' := by
  obtain ⟨hτ, hc, hw⟩ := h
  obtain ⟨hτ', hc', hw'⟩ := h'
  rcases τ with ⟨α, β⟩ | ⟨j, w⟩ <;> rcases τ' with ⟨α', β'⟩ | ⟨j', w'⟩
  · rw [cubAN_sl_slotEdge_inl, cubAN_sl_slotEdge_inl, Sym2.eq_iff] at he
    simp only [cubAK_cell_inj] at he
    rcases he with ⟨⟨hu, rfl⟩, -, rfl⟩ | ⟨⟨-, rfl⟩, -, rfl⟩
    · exact ⟨rfl, cubAN_sl_natCast_inj hc hc' hu⟩
    · exact absurd (hτ.1.trans hτ'.1) (lt_irrefl _)
  · rw [cubAN_sl_slotEdge_inl, cubAN_sl_slotEdge_inr, cubAK_phys, Sym2.eq_iff] at he
    simp only [cubAK_cell_inj] at he
    rcases he with ⟨⟨-, rfl⟩, -, rfl⟩ | ⟨⟨-, rfl⟩, -, rfl⟩
    · exact absurd hτ.2 (cubAK_out_in_notMem j' j')
    · exact absurd hτ.2 (cubAK_in_out_notMem j' j')
  · rw [cubAN_sl_slotEdge_inl, cubAN_sl_slotEdge_inr, cubAK_phys, Sym2.eq_iff] at he
    simp only [cubAK_cell_inj] at he
    rcases he with ⟨⟨-, h1⟩, -, h2⟩ | ⟨⟨-, h1⟩, -, h2⟩
    · have := hτ'.2
      rw [← h1, ← h2] at this
      exact absurd this (cubAK_out_in_notMem j j)
    · have := hτ'.2
      rw [← h1, ← h2] at this
      exact absurd this (cubAK_in_out_notMem j j)
  · rw [cubAN_sl_slotEdge_inr, cubAN_sl_slotEdge_inr, cubAK_phys, cubAK_phys,
      Sym2.eq_iff] at he
    simp only [cubAK_cell_inj] at he
    rcases he with ⟨⟨hu, hl⟩, -⟩ | ⟨⟨-, hl⟩, -⟩
    · obtain rfl := cubAK_out_injective hl
      obtain rfl := cubAN_sl_natCast_inj hc hc' hu
      refine ⟨?_, rfl⟩
      cases w <;> cases w' <;> simp only [cubAN_wrapOK] at hw hw' <;> first | rfl | omega
    · exact absurd hl (cubAK_out_ne_in j j')

/-- A torus cell is the reduction of its representatives. -/
theorem cubAN_sl_natCast_val (L : ℕ) [NeZero L] (u : InfraSite L) :
    (fun i ↦ (((u i).val : ℕ) : ZMod L)) = u := by
  funext i
  exact ZMod.natCast_zmod_val (u i)

/-- Every edge of the underlying graph of `W_L` is the edge of a valid slot: a local edge
`{(u, α), (u, β)}` is the local slot `(min, max)` at the representative of `u`, and a physical
edge `{(u, a_j), (u + e_j, b_j)}` is the physical slot of direction `j` at the representative of
`u`, wrapping iff `u_j = L - 1`. -/
theorem cubAN_slotEdge_surj {n : ℕ} {e : Sym2 (cubAK_Vtx (2 * n + 3))}
    (he : e ∈ cubAI_graph (cubAN_W n)) :
    ∃ τ c, cubAN_slotOK n τ c ∧ cubAN_slotEdge n τ c = e := by
  classical
  unfold cubAI_graph at he
  simp only [mem_filter, mem_univ, true_and] at he
  have hW := he.2
  rw [cubAN_W, cubAK_mt_WL_apply] at hW
  have hb : ∀ u : InfraSite (2 * n + 3), ∀ i, (u i).val ≤ 2 * n + 2 := fun u i ↦ by
    have := ZMod.val_lt (u i)
    omega
  by_cases hl : e ∈ cubAK_localSet (2 * n + 3)
  · obtain ⟨u, f, hf, rfl⟩ := cubAK_mt_mem_localSet.mp hl
    induction f using Sym2.ind with
    | _ α β =>
      rw [Sym2.map_mk]
      rcases lt_trichotomy α β with hab | rfl | hab
      · refine ⟨.inl (α, β), fun i ↦ (u i).val, ⟨⟨hab, hf⟩, hb u, trivial⟩, ?_⟩
        rw [cubAN_sl_slotEdge_inl, cubAN_sl_natCast_val]
      · exact absurd hf (cubAK_diag_notMem α)
      · refine ⟨.inl (β, α), fun i ↦ (u i).val, ⟨⟨hab, Sym2.eq_swap ▸ hf⟩, hb u, trivial⟩, ?_⟩
        rw [cubAN_sl_slotEdge_inl, cubAN_sl_natCast_val, Sym2.eq_swap]
  by_cases hp : e ∈ cubAK_physSet (2 * n + 3)
  · obtain ⟨u, j, rfl⟩ := cubAK_mt_mem_physSet.mp hp
    by_cases hj : (u j).val = 2 * n + 2
    · refine ⟨.inr (j, true), fun i ↦ (u i).val, ⟨trivial, hb u, hj⟩, ?_⟩
      rw [cubAN_sl_slotEdge_inr, cubAN_sl_natCast_val]
    · refine ⟨.inr (j, false), fun i ↦ (u i).val, ⟨trivial, hb u, ?_⟩, ?_⟩
      · have := hb u j
        show (u j).val ≤ 2 * n + 1
        omega
      · rw [cubAN_sl_slotEdge_inr, cubAN_sl_natCast_val]
  simp only [hl, hp, ↓reduceIte, ne_eq, not_true_eq_false] at hW

/-! ### The affine slot relation -/

/-- The bound relation `x_{(a,i)} ≤ 2n + 2` holds iff coordinate `i` of the cell of slot `a` is
at most `2n + 2`. -/
theorem cubAN_sl_holds_bound (m : ℕ) (a : Fin m) (i : Fin 3) (n : ℕ) (x : Fin (m * 3) → ℕ) :
    cubAM_Holds (cubAN_relLe (cubAN_cX m a i) (cubAN_fN2 2)) (Fin.cons n x) ↔
      cubAN_cells m x a i ≤ 2 * n + 2 := by
  have h1 := cubAN_ev_cX m a i n x
  have h3 := cubAN_ev_fN2 (s := m * 3) 2 n x
  unfold cubAN_ev at h1 h3
  rw [cubAN_holds_relLe, h1, h3]
  omega

/-- When all slot cells satisfy the bounds and the wrap conditions, the affine comparison of
two endpoints is the comparison of the endpoint vertices in `𝒟_L`. -/
theorem cubAN_sl_holds_endLt {m : ℕ} {τ : Fin m → cubAN_ST} {n : ℕ} {x : Fin (m * 3) → ℕ}
    (hb : ∀ a i, cubAN_cells m x a i ≤ 2 * n + 2)
    (hw : ∀ a, cubAN_wrapOK n (τ a) (cubAN_cells m x a)) (a : Fin m) (b : Fin 2) (a' : Fin m)
    (b' : Fin 2) :
    cubAM_Holds (cubAN_endLt m τ a b a' b') (Fin.cons n x) ↔
      cubAN_endVtx n (τ a) (cubAN_cells m x a) b <
        cubAN_endVtx n (τ a') (cubAN_cells m x a') b' := by
  rw [cubAN_holds_endLt, cubAN_sl_endVtx_lt_iff (hb a) (hw a) (hb a') (hw a')]

/-- When all slot cells satisfy the bounds and the wrap conditions, the affine equality of two
endpoints is the equality of the endpoint vertices in `𝒟_L`. -/
theorem cubAN_sl_holds_endEq {m : ℕ} {τ : Fin m → cubAN_ST} {n : ℕ} {x : Fin (m * 3) → ℕ}
    (hb : ∀ a i, cubAN_cells m x a i ≤ 2 * n + 2)
    (hw : ∀ a, cubAN_wrapOK n (τ a) (cubAN_cells m x a)) (a : Fin m) (b : Fin 2) (a' : Fin m)
    (b' : Fin 2) :
    cubAM_Holds (cubAN_endEq m τ a b a' b') (Fin.cons n x) ↔
      cubAN_endVtx n (τ a) (cubAN_cells m x a) b =
        cubAN_endVtx n (τ a') (cubAN_cells m x a') b' := by
  rw [cubAN_holds_endEq, cubAN_sl_endVtx_eq_iff (hb a) (hw a) (hb a') (hw a'), funext_iff]

/-- The affine slot relation holds iff all slots are valid and, for `a < a'`, the lexicographic
keys of the slot edges increase strictly, the endpoints are distinct, and the edges cross when
`{a, a'} ∈ T`. -/
theorem cubAN_holds_slotRel (m : ℕ) (τ : Fin m → cubAN_ST) (T : Finset (Finset (Fin m)))
    (hτ : ∀ a, cubAN_stOK (τ a)) (n : ℕ) (x : Fin (m * 3) → ℕ) :
    cubAM_Holds (cubAN_slotRel m τ T) (Fin.cons n x) ↔
      (∀ a, cubAN_slotOK n (τ a) (cubAN_cells m x a)) ∧
      ∀ a a', a < a' →
        cubAJ_key (cubAN_slotEdge n (τ a) (cubAN_cells m x a)) <
          cubAJ_key (cubAN_slotEdge n (τ a') (cubAN_cells m x a')) ∧
        (∀ b b', cubAN_endVtx n (τ a) (cubAN_cells m x a) b ≠
          cubAN_endVtx n (τ a') (cubAN_cells m x a') b') ∧
        (({a, a'} : Finset (Fin m)) ∈ T →
          cubAI_cross (cubAN_slotEdge n (τ a) (cubAN_cells m x a))
            (cubAN_slotEdge n (τ a') (cubAN_cells m x a'))) := by
  have hP : ∀ (hb : ∀ a i, cubAN_cells m x a i ≤ 2 * n + 2)
      (hw : ∀ a, cubAN_wrapOK n (τ a) (cubAN_cells m x a)) (a a' : Fin m),
      cubAM_Holds (.inter (cubAN_keyLt m τ a a')
        (.inter (cubAN_disjRel m τ a a')
          (if ({a, a'} : Finset (Fin m)) ∈ T then cubAN_crossRel m τ a a'
            else cubAM_relTrue _))) (Fin.cons n x) ↔
      cubAJ_key (cubAN_slotEdge n (τ a) (cubAN_cells m x a)) <
          cubAJ_key (cubAN_slotEdge n (τ a') (cubAN_cells m x a')) ∧
        (∀ b b', cubAN_endVtx n (τ a) (cubAN_cells m x a) b ≠
          cubAN_endVtx n (τ a') (cubAN_cells m x a') b') ∧
        (({a, a'} : Finset (Fin m)) ∈ T →
          cubAI_cross (cubAN_slotEdge n (τ a) (cubAN_cells m x a))
            (cubAN_slotEdge n (τ a') (cubAN_cells m x a'))) := by
    intro hb hw a a'
    have hv : ∀ a, cubAN_slotOK n (τ a) (cubAN_cells m x a) := fun a ↦ ⟨hτ a, hb a, hw a⟩
    have hk : cubAM_Holds (cubAN_keyLt m τ a a') (Fin.cons n x) ↔
        cubAJ_key (cubAN_slotEdge n (τ a) (cubAN_cells m x a)) <
          cubAJ_key (cubAN_slotEdge n (τ a') (cubAN_cells m x a')) := by
      rw [cubAJ_key, cubAJ_key, Prod.Lex.toLex_lt_toLex, cubAN_slotEdge_inf (hv a),
        cubAN_slotEdge_sup (hv a), cubAN_slotEdge_inf (hv a'), cubAN_slotEdge_sup (hv a')]
      simp only [cubAN_keyLt, cubAM_Holds, cubAN_sl_holds_endLt hb hw,
        cubAN_sl_holds_endEq hb hw]
    have hd : cubAM_Holds (cubAN_disjRel m τ a a') (Fin.cons n x) ↔
        ∀ b b', cubAN_endVtx n (τ a) (cubAN_cells m x a) b ≠
          cubAN_endVtx n (τ a') (cubAN_cells m x a') b' := by
      simp only [cubAN_disjRel, cubAN_holds_relFin, cubAM_Holds, cubAN_sl_holds_endEq hb hw,
        ne_eq]
    have hc : cubAM_Holds (cubAN_crossRel m τ a a') (Fin.cons n x) ↔
        cubAI_cross (cubAN_slotEdge n (τ a) (cubAN_cells m x a))
          (cubAN_slotEdge n (τ a') (cubAN_cells m x a')) := by
      rw [cubAI_cross, cubAN_slotEdge_inf (hv a), cubAN_slotEdge_sup (hv a),
        cubAN_slotEdge_inf (hv a'), cubAN_slotEdge_sup (hv a')]
      simp only [cubAN_crossRel, cubAM_Holds, cubAN_sl_holds_endLt hb hw]
    by_cases hT : ({a, a'} : Finset (Fin m)) ∈ T
    · simp only [cubAM_Holds, hT, ↓reduceIte, hk, hd, hc, forall_const]
    · simp only [cubAM_Holds, hT, ↓reduceIte, hk, hd, cubAM_holds_relTrue, and_true,
        IsEmpty.forall_iff]
  simp only [cubAN_slotRel, cubAM_Holds, cubAN_holds_relFin, cubAN_sl_holds_bound,
    cubAN_holds_wrapRel]
  constructor
  · rintro ⟨hb, hw, hp⟩
    refine ⟨fun a ↦ ⟨hτ a, hb a, hw a⟩, fun a a' haa' ↦ ?_⟩
    have := hp a a'
    simp only [haa', ↓reduceIte] at this
    exact (hP hb hw a a').mp this
  · rintro ⟨hv, hp⟩
    have hb : ∀ a i, cubAN_cells m x a i ≤ 2 * n + 2 := fun a ↦ (hv a).2.1
    have hw : ∀ a, cubAN_wrapOK n (τ a) (cubAN_cells m x a) := fun a ↦ (hv a).2.2
    refine ⟨hb, hw, fun a a' ↦ ?_⟩
    by_cases haa' : a < a'
    · simp only [haa', ↓reduceIte]
      exact (hP hb hw a a').mpr (hp a a' haa')
    · simp only [haa', ↓reduceIte, cubAM_holds_relTrue]

/-! ### Well-formedness of the Green slot sums -/

/-- On the slot relation (valid slot types not needed), every cell variable is at most
`2n + 2` and every endpoint cell form takes values in `{0, …, 2n + 2}`. -/
theorem cubAN_sl_slotRel_WF (m : ℕ) (τ : Fin m → cubAN_ST) (T : Finset (Finset (Fin m)))
    (n : ℕ) (x : Fin (m * 3) → ℕ) (h : cubAM_Holds (cubAN_slotRel m τ T) (Fin.cons n x)) :
    (∀ i, x i ≤ 2 * n + 2) ∧ ∀ a b i,
      0 ≤ cubAN_ev (cubAN_cellForm m (τ a) a b i) n x ∧
        cubAN_ev (cubAN_cellForm m (τ a) a b i) n x ≤ 2 * n + 2 := by
  simp only [cubAN_slotRel, cubAM_Holds, cubAN_holds_relFin, cubAN_sl_holds_bound,
    cubAN_holds_wrapRel] at h
  obtain ⟨hb, hw, -⟩ := h
  refine ⟨fun i ↦ ?_, fun a b i ↦ ?_⟩
  · have := hb (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
    simp only [cubAN_cells, Prod.mk.eta, Equiv.apply_symm_apply] at this
    exact this
  · rw [cubAN_ev_cellForm]
    exact cubAN_sl_endCellZ_range (hb a) (hw a) b i

/-- The Green slot sums of `Ỹ_k` are well formed. -/
theorem cubAN_Yterm_WF (k : ℕ) (σ : Σ m : ℕ, cubAN_Skel m) (π : Finset (Sym2 (Fin (2 * σ.1)))) :
    cubAN_ssWF (cubAN_Yterm k σ π) := by
  intro n x hx
  obtain ⟨h1, h2⟩ := cubAN_sl_slotRel_WF σ.1 σ.2.1 σ.2.2.2 n x hx
  exact ⟨h1, fun q i ↦ ⟨h2 _ _ i, h2 _ _ i⟩⟩

/-- The Green slot sums of the first term are well formed. -/
theorem cubAN_firstTerm_WF (j : Fin 3) (w : Bool) : cubAN_ssWF (cubAN_firstTerm j w) := by
  intro n x hx
  obtain ⟨h1, h2⟩ := cubAN_sl_slotRel_WF 1 (fun _ ↦ .inr (j, w)) ∅ n x hx
  exact ⟨h1, fun _ i ↦ ⟨h2 0 0 i, h2 0 1 i⟩⟩

/-- The family of `Ỹ_k` is well formed. -/
theorem cubAN_Yfam_WF (k : ℕ) : ∀ T ∈ cubAN_Yfam k, cubAN_ssWF T := by
  intro T hT
  simp only [cubAN_Yfam, List.mem_flatMap, List.mem_map] at hT
  obtain ⟨σ, -, π, -, rfl⟩ := hT
  exact cubAN_Yterm_WF k σ π

/-- The family of the first term is well formed. -/
theorem cubAN_firstFam_WF : ∀ T ∈ cubAN_firstFam, cubAN_ssWF T := by
  intro T hT
  simp only [cubAN_firstFam, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hT
  obtain ⟨j, -, rfl | rfl⟩ := hT
  · exact cubAN_firstTerm_WF j false
  · exact cubAN_firstTerm_WF j true

/-! ### Numbers of Green entries -/

/-- A perfect matching of `2m` points has `m` pairs (double counting of the incidences: each
point lies in one pair, each pair contains two points). -/
theorem cubAN_sl_matching_card {m : ℕ} {π : Finset (Sym2 (Fin (2 * m)))}
    (hπ : π ∈ evenDetMatchings (Fin (2 * m))) : π.card = m := by
  set r : Fin (2 * m) → Sym2 (Fin (2 * m)) → Prop := fun v e ↦ v ∈ e with hr
  have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r (s := univ) (t := π)
  have h1 : ∀ v ∈ (univ : Finset (Fin (2 * m))), (bipartiteAbove r π v).card = 1 :=
    fun v _ ↦ cubAK_matching_card hπ v
  have h2 : ∀ e ∈ π, (bipartiteBelow r univ e).card = 2 := by
    intro e he
    have hfe : bipartiteBelow r univ e = e.toFinset := by
      ext v
      simp [hr, bipartiteBelow]
    rw [hfe, Sym2.card_toFinset_of_not_isDiag]
    exact (evenDetMatchings_mem_iff.mp hπ).1 e he
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, sum_const, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul, smul_eq_mul] at h
  omega

/-- The Green slot sums of `Ỹ_k` have at most `2k` Green entries and three cell variables per
Green entry. -/
theorem cubAN_Yfam_g (k : ℕ) : ∀ T ∈ cubAN_Yfam k, T.g ≤ 2 * k ∧ T.s = 3 * T.g := by
  intro T hT
  simp only [cubAN_Yfam, List.mem_flatMap, List.mem_map, mem_toList] at hT
  obtain ⟨σ, hσ, π, hπ, rfl⟩ := hT
  have hc : (cubAN_Yterm k σ π).g = σ.1 := cubAN_sl_matching_card hπ
  have hm : σ.1 ≤ 2 * k := by
    simp only [cubAN_skels, mem_sigma, mem_Icc] at hσ
    exact hσ.1.2
  refine ⟨hc ▸ hm, ?_⟩
  rw [hc]
  show σ.1 * 3 = 3 * σ.1
  ring

/-- The Green slot sums of the first term have one Green entry and three cell variables. -/
theorem cubAN_firstFam_g : ∀ T ∈ cubAN_firstFam, T.g = 1 ∧ T.s = 3 * T.g := by
  intro T hT
  simp only [cubAN_firstFam, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hT
  obtain ⟨j, -, rfl | rfl⟩ := hT <;> exact ⟨rfl, rfl⟩

end Ising3D
