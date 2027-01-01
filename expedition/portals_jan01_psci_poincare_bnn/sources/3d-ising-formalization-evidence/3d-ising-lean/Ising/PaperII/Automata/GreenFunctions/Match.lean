import Ising.PaperII.Automata.GreenFunctions.Local
import Ising.PaperII.Automata.GreenFunctions.Basic

/-!
# Stage AK: perfect matchings of `𝒟_L` and even subgraphs of `T_L` (Lemma `mod:lem-bijection`)

Lemma `mod:lem-bijection` (tex l.2271-2318): for `L ≥ 3` the map `M ↦ cubAK_active L M` (an
original edge is active iff its intercell edge is selected) is a bijection from the perfect
matchings of `𝒟_L` (`cubAK_pm L`) onto the even edge subsets of `T_L` (`cubAK_evenSets L`), and
the weight `∏_{e ∈ M} w_e` of `W_L(z)` is `z^{|S|}`. At `z = 0` the only perfect matching of
nonzero weight is the reference matching. Consequently `Haf W_L(z) = P_{T_L}(z)`
(equation `mod:eq-haf-physical`).

The proof assembles the local analysis of `CubAKLocal`: in a perfect matching `M`, the local edges
of the cell `u` form a perfect matching of the labels outside the set of active stubs of `u`;
that set has the parity of the degree of `u` in the active set (here `L ≥ 3` is used: the six
torus edges at `u` are distinct), and it determines the local edges.

The statements about matchings without physical edges (`cubAK_eq_refMatching`,
`cubAK_refMatching_mem_pm`, `cubAK_active_refMatching`) hold for every `L ≥ 1`.
-/

set_option autoImplicit false

open Finset

namespace Ising3D

variable {L : ℕ} [NeZero L]

/-! ### Labels of the gadget -/

/-- An outgoing stub is never an incoming stub: `a_i ≠ b_j`. -/
theorem cubAK_mt_out_ne_in (i j : Fin 3) : cubAK_out i ≠ cubAK_in j := by
  fin_cases i <;> fin_cases j <;> decide

/-- The outgoing stubs `a_i` are distinct. -/
theorem cubAK_mt_out_inj {i j : Fin 3} (h : cubAK_out i = cubAK_out j) : i = j := by
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)

/-- The incoming stubs `b_i` are distinct. -/
theorem cubAK_mt_in_inj {i j : Fin 3} (h : cubAK_in i = cubAK_in j) : i = j := by
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)

/-- The pair `{a_i, b_i}` of stubs is not a local edge. -/
theorem cubAK_mt_stubPair_not_mem (i : Fin 3) : s(cubAK_out i, cubAK_in i) ∉ cubAK_localEdges := by
  fin_cases i <;> decide

/-- No local edge of the gadget is a loop. -/
theorem cubAK_mt_localEdges_not_diag : ∀ f ∈ cubAK_localEdges, ¬ f.IsDiag := by
  decide +kernel

/-- The outgoing stubs are stubs. -/
theorem cubAK_mt_out_mem_stubs (i : Fin 3) : cubAK_out i ∈ cubAK_stubs :=
  mem_union_left _ (mem_image_of_mem _ (mem_univ i))

/-- The incoming stubs are stubs. -/
theorem cubAK_mt_in_mem_stubs (i : Fin 3) : cubAK_in i ∈ cubAK_stubs :=
  mem_union_right _ (mem_image_of_mem _ (mem_univ i))

/-! ### Local and physical edges of `𝒟_L` -/

omit [NeZero L] in
/-- The cell embedding `α ↦ (u, α)` is injective. -/
theorem cubAK_mt_cell_injective (u : InfraSite L) : Function.Injective (cubAK_cell L u) :=
  fun _ _ h ↦ (cubAK_cell_inj.mp h).2

/-- The copy of a local edge in the cell `u` is a local edge of `𝒟_L`. -/
theorem cubAK_mt_map_mem_localSet (u : InfraSite L) {f : Sym2 (Fin 18)}
    (hf : f ∈ cubAK_localEdges) : f.map (cubAK_cell L u) ∈ cubAK_localSet L :=
  mem_image.mpr ⟨(u, f), mem_product.mpr ⟨mem_univ _, hf⟩, rfl⟩

/-- The local edges of `𝒟_L` are the copies of the local edges of the gadget. -/
theorem cubAK_mt_mem_localSet {e : Sym2 (cubAK_Vtx L)} :
    e ∈ cubAK_localSet L ↔
      ∃ u : InfraSite L, ∃ f ∈ cubAK_localEdges, f.map (cubAK_cell L u) = e := by
  unfold cubAK_localSet
  simp only [mem_image, mem_product, mem_univ, true_and, Prod.exists]

omit [NeZero L] in
/-- Copies of pairs in two cells coincide only if the cells and the pairs coincide. -/
theorem cubAK_mt_map_inj {u v : InfraSite L} {f g : Sym2 (Fin 18)}
    (h : f.map (cubAK_cell L u) = g.map (cubAK_cell L v)) : u = v ∧ f = g := by
  induction f using Sym2.ind with
  | _ a b =>
    induction g using Sym2.ind with
    | _ c d =>
      simp only [Sym2.map_mk, Sym2.eq_iff, cubAK_cell_inj] at h
      rcases h with ⟨⟨h1, h2⟩, ⟨-, h3⟩⟩ | ⟨⟨h1, h2⟩, ⟨-, h3⟩⟩
      · exact ⟨h1, by rw [h2, h3]⟩
      · exact ⟨h1, by rw [h2, h3, Sym2.eq_swap]⟩

/-- A physical edge is not a local edge. -/
theorem cubAK_mt_phys_not_mem_localSet (u : InfraSite L) (i : Fin 3) :
    cubAK_phys L u i ∉ cubAK_localSet L := by
  unfold cubAK_phys
  rw [cubAK_mk_mem_localSet]
  rintro ⟨-, h⟩
  exact cubAK_mt_stubPair_not_mem i h

/-- The physical edges of `𝒟_L` are the edges `cubAK_phys L u i`. -/
theorem cubAK_mt_mem_physSet {e : Sym2 (cubAK_Vtx L)} :
    e ∈ cubAK_physSet L ↔ ∃ u : InfraSite L, ∃ i : Fin 3, cubAK_phys L u i = e := by
  unfold cubAK_physSet
  simp only [mem_image, mem_univ, true_and, Prod.exists]

/-- The physical edge `cubAK_phys L u i` is a physical edge of `𝒟_L`. -/
theorem cubAK_mt_phys_mem_physSet (u : InfraSite L) (i : Fin 3) :
    cubAK_phys L u i ∈ cubAK_physSet L :=
  cubAK_mt_mem_physSet.mpr ⟨u, i, rfl⟩

omit [NeZero L] in
/-- The physical edge `cubAK_phys L u i` determines `u` and `i`. -/
theorem cubAK_mt_phys_inj {u v : InfraSite L} {i j : Fin 3}
    (h : cubAK_phys L u i = cubAK_phys L v j) : u = v ∧ i = j := by
  unfold cubAK_phys at h
  rw [Sym2.eq_iff, cubAK_cell_inj, cubAK_cell_inj, cubAK_cell_inj, cubAK_cell_inj] at h
  rcases h with ⟨⟨h1, h2⟩, -⟩ | ⟨⟨-, h2⟩, -⟩
  · exact ⟨h1, cubAK_mt_out_inj h2⟩
  · exact absurd h2 (cubAK_mt_out_ne_in i j)

omit [NeZero L] in
/-- The vertex `(u, α)` lies on the physical edge `cubAK_phys L v j` iff it is its outgoing end
(`u = v`, `α = a_j`) or its incoming end (`u = v + e_j`, `α = b_j`). -/
theorem cubAK_mt_mem_phys {u v : InfraSite L} {α : Fin 18} {j : Fin 3} :
    cubAK_cell L u α ∈ cubAK_phys L v j ↔
      (u = v ∧ α = cubAK_out j) ∨ (u = v + infraUnit L j ∧ α = cubAK_in j) := by
  unfold cubAK_phys
  rw [Sym2.mem_iff, cubAK_cell_inj, cubAK_cell_inj]

/-- A physical edge of `𝒟_L` through the vertex `(u, α)` is the edge leaving `(u, a_j)` or the
edge entering `(u, b_j)`. -/
theorem cubAK_mt_phys_at {u : InfraSite L} {α : Fin 18} {e : Sym2 (cubAK_Vtx L)}
    (he : e ∈ cubAK_physSet L) (hx : cubAK_cell L u α ∈ e) :
    ∃ j : Fin 3, (α = cubAK_out j ∧ e = cubAK_phys L u j) ∨
      (α = cubAK_in j ∧ e = cubAK_phys L (u - infraUnit L j) j) := by
  obtain ⟨v, j, rfl⟩ := cubAK_mt_mem_physSet.mp he
  refine ⟨j, ?_⟩
  rcases cubAK_mt_mem_phys.mp hx with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact Or.inl ⟨h, rfl⟩
  · exact Or.inr ⟨h, by rw [add_sub_cancel_right]⟩

/-! ### The local configuration and the active stubs of a cell -/

/-- The local configuration `N_u(M)` of the cell `u` in a set `M` of edges of `𝒟_L`: the local
edges of the gadget whose copy in the cell `u` belongs to `M`. -/
def cubAK_mt_N (M : Finset (Sym2 (cubAK_Vtx L))) (u : InfraSite L) : Finset (Sym2 (Fin 18)) :=
  cubAK_localEdges.filter fun f ↦ f.map (cubAK_cell L u) ∈ M

/-- The directions `i` whose physical edge leaving the cell `u` (from `(u, a_i)`) lies in `M`. -/
def cubAK_mt_Fo (M : Finset (Sym2 (cubAK_Vtx L))) (u : InfraSite L) : Finset (Fin 3) :=
  univ.filter fun i ↦ cubAK_phys L u i ∈ M

/-- The directions `i` whose physical edge entering the cell `u` (at `(u, b_i)`) lies in `M`. -/
def cubAK_mt_Fi (M : Finset (Sym2 (cubAK_Vtx L))) (u : InfraSite L) : Finset (Fin 3) :=
  univ.filter fun i ↦ cubAK_phys L (u - infraUnit L i) i ∈ M

/-- The active stubs `F_u(M)` of the cell `u`: the stubs `a_i` and `b_i` matched by a physical
edge of `M`. -/
def cubAK_mt_F (M : Finset (Sym2 (cubAK_Vtx L))) (u : InfraSite L) : Finset (Fin 18) :=
  (cubAK_mt_Fo M u).image cubAK_out ∪ (cubAK_mt_Fi M u).image cubAK_in

/-- The active stubs are stubs. -/
theorem cubAK_mt_F_subset (M : Finset (Sym2 (cubAK_Vtx L))) (u : InfraSite L) :
    cubAK_mt_F M u ⊆ cubAK_stubs := by
  intro α hα
  rcases mem_union.mp hα with h | h
  · obtain ⟨i, -, rfl⟩ := mem_image.mp h
    exact cubAK_mt_out_mem_stubs i
  · obtain ⟨i, -, rfl⟩ := mem_image.mp h
    exact cubAK_mt_in_mem_stubs i

/-- A label is an active stub of `u` iff it is `a_i` with the edge leaving `(u, a_i)` in `M`, or
`b_i` with the edge entering `(u, b_i)` in `M`. -/
theorem cubAK_mt_mem_F {M : Finset (Sym2 (cubAK_Vtx L))} {u : InfraSite L} {α : Fin 18} :
    α ∈ cubAK_mt_F M u ↔ ∃ i : Fin 3, (α = cubAK_out i ∧ cubAK_phys L u i ∈ M) ∨
      (α = cubAK_in i ∧ cubAK_phys L (u - infraUnit L i) i ∈ M) := by
  simp only [cubAK_mt_F, cubAK_mt_Fo, cubAK_mt_Fi, mem_union, mem_image, mem_filter, mem_univ,
    true_and]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact ⟨i, Or.inl ⟨rfl, hi⟩⟩
    · exact ⟨i, Or.inr ⟨rfl, hi⟩⟩
  · rintro ⟨i, ⟨rfl, hi⟩ | ⟨rfl, hi⟩⟩
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr ⟨i, hi, rfl⟩

/-- The number of active stubs of `u` is the number of selected physical edges leaving `u` plus
the number of selected physical edges entering `u`. -/
theorem cubAK_mt_card_F (M : Finset (Sym2 (cubAK_Vtx L))) (u : InfraSite L) :
    (cubAK_mt_F M u).card = (cubAK_mt_Fo M u).card + (cubAK_mt_Fi M u).card := by
  unfold cubAK_mt_F
  rw [card_union_of_disjoint, card_image_of_injective _ fun _ _ h ↦ cubAK_mt_out_inj h,
    card_image_of_injective _ fun _ _ h ↦ cubAK_mt_in_inj h]
  rw [disjoint_left]
  intro α h1 h2
  obtain ⟨i, -, rfl⟩ := mem_image.mp h1
  obtain ⟨j, -, hj⟩ := mem_image.mp h2
  exact cubAK_mt_out_ne_in i j hj.symm

/-- **Degree decomposition.** For a set `M` of edges of `𝒟_L`, the number of edges of `M` at the
vertex `(u, α)` is the degree of `α` in the local configuration `N_u(M)` plus `1` if `α` is an
active stub of `u`. -/
theorem cubAK_mt_deg (M : Finset (Sym2 (cubAK_Vtx L))) (hM : M ⊆ cubAK_edges L)
    (u : InfraSite L) (α : Fin 18) :
    (M.filter fun e ↦ cubAK_cell L u α ∈ e).card =
      ((cubAK_mt_N M u).filter fun f ↦ α ∈ f).card +
        (if α ∈ cubAK_mt_F M u then 1 else 0) := by
  rw [← card_filter_add_card_filter_not (s := M.filter fun e ↦ cubAK_cell L u α ∈ e)
    (fun e ↦ e ∈ cubAK_localSet L)]
  congr 1
  · rw [← card_image_of_injective _ (Sym2.map.injective (cubAK_mt_cell_injective u))]
    congr 1
    ext e
    simp only [mem_filter, mem_image, cubAK_mt_N]
    constructor
    · rintro ⟨⟨heM, hx⟩, hloc⟩
      obtain ⟨v, f, hf, rfl⟩ := cubAK_mt_mem_localSet.mp hloc
      obtain ⟨a, ha, hav⟩ := Sym2.mem_map.mp hx
      obtain ⟨rfl, rfl⟩ := cubAK_cell_inj.mp hav
      exact ⟨f, ⟨⟨hf, heM⟩, ha⟩, rfl⟩
    · rintro ⟨f, ⟨⟨hf, heM⟩, ha⟩, rfl⟩
      exact ⟨⟨heM, Sym2.mem_map.mpr ⟨α, ha, rfl⟩⟩, cubAK_mt_map_mem_localSet u hf⟩
  · have key : ∀ e, e ∈ (M.filter fun e ↦ cubAK_cell L u α ∈ e).filter
        (fun e ↦ ¬ e ∈ cubAK_localSet L) ↔
          e ∈ M ∧ ∃ j : Fin 3, (α = cubAK_out j ∧ e = cubAK_phys L u j) ∨
            (α = cubAK_in j ∧ e = cubAK_phys L (u - infraUnit L j) j) := by
      intro e
      simp only [mem_filter]
      constructor
      · rintro ⟨⟨heM, hx⟩, hl⟩
        have hp : e ∈ cubAK_physSet L := by
          have h := hM heM
          rw [cubAK_edges, mem_union] at h
          exact h.resolve_left hl
        exact ⟨heM, cubAK_mt_phys_at hp hx⟩
      · rintro ⟨heM, j, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact ⟨⟨heM, cubAK_mt_mem_phys.mpr (Or.inl ⟨rfl, rfl⟩)⟩,
            cubAK_mt_phys_not_mem_localSet _ _⟩
        · exact ⟨⟨heM, cubAK_mt_mem_phys.mpr (Or.inr ⟨(sub_add_cancel u _).symm, rfl⟩)⟩,
            cubAK_mt_phys_not_mem_localSet _ _⟩
    split_ifs with hF
    · obtain ⟨i, hi⟩ := cubAK_mt_mem_F.mp hF
      rw [card_eq_one]
      rcases hi with ⟨rfl, hiM⟩ | ⟨rfl, hiM⟩
      · refine ⟨cubAK_phys L u i, ?_⟩
        ext e
        rw [key, mem_singleton]
        constructor
        · rintro ⟨-, j, ⟨hj, rfl⟩ | ⟨hj, rfl⟩⟩
          · rw [cubAK_mt_out_inj hj]
          · exact absurd hj (cubAK_mt_out_ne_in i j)
        · rintro rfl
          exact ⟨hiM, i, Or.inl ⟨rfl, rfl⟩⟩
      · refine ⟨cubAK_phys L (u - infraUnit L i) i, ?_⟩
        ext e
        rw [key, mem_singleton]
        constructor
        · rintro ⟨-, j, ⟨hj, rfl⟩ | ⟨hj, rfl⟩⟩
          · exact absurd hj.symm (cubAK_mt_out_ne_in j i)
          · rw [cubAK_mt_in_inj hj]
        · rintro rfl
          exact ⟨hiM, i, Or.inr ⟨rfl, rfl⟩⟩
    · rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro e he
      rw [key] at he
      obtain ⟨heM, j, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := he
      · exact hF (cubAK_mt_mem_F.mpr ⟨j, Or.inl ⟨rfl, heM⟩⟩)
      · exact hF (cubAK_mt_mem_F.mpr ⟨j, Or.inr ⟨rfl, heM⟩⟩)

/-! ### Perfect matchings: the local analysis in every cell -/

/-- A perfect matching covers every vertex exactly once. -/
theorem cubAK_mt_deg_one {M : Finset (Sym2 (cubAK_Vtx L))}
    (hM : M ∈ evenDetMatchings (cubAK_Vtx L)) (x : cubAK_Vtx L) :
    (M.filter fun e ↦ x ∈ e).card = 1 := by
  unfold evenDetMatchings at hM
  rw [mem_filter] at hM
  exact hM.2.2 x

/-- A perfect matching contains no loop. -/
theorem cubAK_mt_not_diag {M : Finset (Sym2 (cubAK_Vtx L))}
    (hM : M ∈ evenDetMatchings (cubAK_Vtx L)) {e : Sym2 (cubAK_Vtx L)} (he : e ∈ M) :
    ¬ e.IsDiag := by
  unfold evenDetMatchings at hM
  rw [mem_filter] at hM
  exact hM.2.1 e he

/-- A set of non-loop edges covering every vertex exactly once is a perfect matching. -/
theorem cubAK_mt_mem_evenDet {M : Finset (Sym2 (cubAK_Vtx L))} (hd : ∀ e ∈ M, ¬ e.IsDiag)
    (hdeg : ∀ x : cubAK_Vtx L, (M.filter fun e ↦ x ∈ e).card = 1) :
    M ∈ evenDetMatchings (cubAK_Vtx L) := by
  unfold evenDetMatchings
  rw [mem_filter]
  exact ⟨mem_univ _, hd, hdeg⟩

/-- Membership in the perfect matchings of `𝒟_L`. -/
theorem cubAK_mt_mem_pm {M : Finset (Sym2 (cubAK_Vtx L))} :
    M ∈ cubAK_pm L ↔ M ∈ evenDetMatchings (cubAK_Vtx L) ∧ M ⊆ cubAK_edges L := by
  unfold cubAK_pm cubAI_perfectMatchings
  rw [mem_filter]

/-- **Local analysis of a perfect matching.** In a perfect matching `M` of the vertices of `𝒟_L`
by edges of `𝒟_L`, the local configuration of every cell is the local matching of its active
stubs, and the number of active stubs is even. -/
theorem cubAK_mt_local {M : Finset (Sym2 (cubAK_Vtx L))}
    (hM : M ∈ evenDetMatchings (cubAK_Vtx L)) (hE : M ⊆ cubAK_edges L) (u : InfraSite L) :
    cubAK_mt_N M u = cubAK_localMatch (cubAK_mt_F M u) ∧ Even (cubAK_mt_F M u).card :=
  cubAK_local_unique _ (cubAK_mt_F_subset M u) _ (filter_subset _ _) fun α ↦ by
    rw [← cubAK_mt_deg M hE u α]
    exact cubAK_mt_deg_one hM _

/-- Conversely, a set of edges of `𝒟_L` whose local configurations are the local matchings of
their active stubs, with an even number of active stubs in every cell, and without loops, is a
perfect matching. -/
theorem cubAK_mt_mem_evenDet_of_local {M : Finset (Sym2 (cubAK_Vtx L))}
    (hE : M ⊆ cubAK_edges L) (hd : ∀ e ∈ M, ¬ e.IsDiag)
    (hN : ∀ u, cubAK_mt_N M u = cubAK_localMatch (cubAK_mt_F M u))
    (hev : ∀ u, Even (cubAK_mt_F M u).card) :
    M ∈ evenDetMatchings (cubAK_Vtx L) := by
  refine cubAK_mt_mem_evenDet hd fun x ↦ ?_
  rw [← cubAK_cell_site_label x, cubAK_mt_deg M hE, hN]
  exact (cubAK_local_exists _ (cubAK_mt_F_subset M _) (hev _)).2 _

/-! ### The reference matching (every `L ≥ 1`) -/

/-- The edges of the reference matching are local edges. -/
theorem cubAK_mt_refMatching_subset : cubAK_refMatching L ⊆ cubAK_localSet L := by
  intro e he
  unfold cubAK_refMatching at he
  obtain ⟨⟨u, f⟩, hf, rfl⟩ := mem_image.mp he
  exact cubAK_mt_map_mem_localSet u (mem_union_right _ (mem_product.mp hf).2)

/-- The copy of a pair in the cell `u` lies in the reference matching iff the pair is a
reference pair. -/
theorem cubAK_mt_map_mem_refMatching (u : InfraSite L) (f : Sym2 (Fin 18)) :
    f.map (cubAK_cell L u) ∈ cubAK_refMatching L ↔ f ∈ cubAK_refEdges := by
  unfold cubAK_refMatching
  rw [mem_image]
  constructor
  · rintro ⟨⟨v, g⟩, hg, he⟩
    obtain ⟨-, rfl⟩ := cubAK_mt_map_inj he
    exact (mem_product.mp hg).2
  · intro hf
    exact ⟨(u, f), mem_product.mpr ⟨mem_univ _, hf⟩, rfl⟩

/-- A set of local edges contains no physical edge, so no stub is active. -/
theorem cubAK_mt_F_of_local {M : Finset (Sym2 (cubAK_Vtx L))} (hloc : M ⊆ cubAK_localSet L)
    (u : InfraSite L) : cubAK_mt_F M u = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro α hα
  obtain ⟨i, ⟨-, h⟩ | ⟨-, h⟩⟩ := cubAK_mt_mem_F.mp hα
  · exact cubAK_mt_phys_not_mem_localSet _ _ (hloc h)
  · exact cubAK_mt_phys_not_mem_localSet _ _ (hloc h)

/-- The local configuration of every cell in the reference matching is the set of the nine
reference pairs. -/
theorem cubAK_mt_N_refMatching (u : InfraSite L) :
    cubAK_mt_N (cubAK_refMatching L) u = cubAK_refEdges := by
  ext f
  simp only [cubAK_mt_N, mem_filter, cubAK_mt_map_mem_refMatching]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨mem_union_right _ h, h⟩⟩

/-- The edges of `𝒟_L` are its local and its physical edges. -/
theorem cubAK_mt_mem_edges {e : Sym2 (cubAK_Vtx L)} :
    e ∈ cubAK_edges L ↔ e ∈ cubAK_localSet L ∨ e ∈ cubAK_physSet L := by
  unfold cubAK_edges
  rw [mem_union]

/-- A set of edges of `𝒟_L` is contained in another one if its physical edges and its local
configurations are. -/
theorem cubAK_mt_subset_of_parts {M1 M2 : Finset (Sym2 (cubAK_Vtx L))}
    (h1e : M1 ⊆ cubAK_edges L)
    (hp : ∀ u i, cubAK_phys L u i ∈ M1 → cubAK_phys L u i ∈ M2)
    (hN : ∀ u, cubAK_mt_N M1 u ⊆ cubAK_mt_N M2 u) : M1 ⊆ M2 := by
  intro e he
  rcases cubAK_mt_mem_edges.mp (h1e he) with hl | hph
  · obtain ⟨u, f, hf, rfl⟩ := cubAK_mt_mem_localSet.mp hl
    exact (mem_filter.mp (hN u (mem_filter.mpr ⟨hf, he⟩))).2
  · obtain ⟨u, i, rfl⟩ := cubAK_mt_mem_physSet.mp hph
    exact hp u i he

/-! ### The torus for `L ≥ 3` -/

omit [NeZero L] in
/-- In `ℤ/L` with `L ≥ 2`, `1 ≠ 0`. -/
theorem cubAK_mt_one_ne_zero (hL : 2 ≤ L) : (1 : ZMod L) ≠ 0 := by
  intro h
  rw [← Nat.cast_one, ZMod.natCast_eq_zero_iff] at h
  have := Nat.le_of_dvd one_pos h
  omega

omit [NeZero L] in
/-- In `ℤ/L` with `L ≥ 3`, `1 + 1 ≠ 0`. -/
theorem cubAK_mt_two_ne_zero (hL : 3 ≤ L) : (1 : ZMod L) + 1 ≠ 0 := by
  intro h
  rw [← Nat.cast_one, ← Nat.cast_add, ZMod.natCast_eq_zero_iff] at h
  have := Nat.le_of_dvd (by norm_num) h
  omega

omit [NeZero L] in
/-- The unit vectors of the torus are distinct (`L ≥ 2`). -/
theorem cubAK_mt_unit_inj (hL : 2 ≤ L) {i j : Fin 3} (h : infraUnit L i = infraUnit L j) :
    i = j := by
  by_contra hij
  have h1 := congrFun h i
  simp only [infraUnit, Pi.single_eq_same, Pi.single_eq_of_ne hij] at h1
  exact cubAK_mt_one_ne_zero hL h1

omit [NeZero L] in
/-- The sum of two unit vectors of the torus is nonzero (`L ≥ 3`). -/
theorem cubAK_mt_unit_add_ne_zero (hL : 3 ≤ L) (i j : Fin 3) :
    infraUnit L i + infraUnit L j ≠ 0 := by
  intro h
  have h1 := congrFun h i
  by_cases hij : i = j
  · subst hij
    simp only [infraUnit, Pi.add_apply, Pi.single_eq_same, Pi.zero_apply] at h1
    exact cubAK_mt_two_ne_zero hL h1
  · simp only [infraUnit, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij, add_zero,
      Pi.zero_apply] at h1
    exact cubAK_mt_one_ne_zero (by omega) h1

omit [NeZero L] in
/-- A unit vector of the torus is nonzero (`L ≥ 2`). -/
theorem cubAK_mt_unit_ne_zero (hL : 2 ≤ L) (i : Fin 3) : infraUnit L i ≠ 0 := by
  intro h
  have h1 := congrFun h i
  simp only [infraUnit, Pi.single_eq_same, Pi.zero_apply] at h1
  exact cubAK_mt_one_ne_zero hL h1

omit [NeZero L] in
/-- For `L ≥ 3` the torus edge `{u, u + e_i}` determines `u` and `i`. -/
theorem cubAK_mt_tedge_inj (hL : 3 ≤ L) {u v : InfraSite L} {i j : Fin 3}
    (h : s(u, u + infraUnit L i) = s(v, v + infraUnit L j)) : u = v ∧ i = j := by
  rcases Sym2.eq_iff.mp h with ⟨rfl, h2⟩ | ⟨h1, h2⟩
  · exact ⟨rfl, cubAK_mt_unit_inj (by omega) (add_left_cancel h2)⟩
  · exfalso
    apply cubAK_mt_unit_add_ne_zero hL j i
    rw [h1, add_assoc] at h2
    exact add_eq_left.mp h2

omit [NeZero L] in
/-- **Degrees in a set of torus edges.** For `L ≥ 3` and a set `Q` of pairs `(u, i)`, the degree
of `v` in the set of torus edges `{u, u + e_i}`, `(u, i) ∈ Q`, is the number of directions `i`
with `(v, i) ∈ Q` plus the number of directions `i` with `(v - e_i, i) ∈ Q`. -/
theorem cubAK_mt_deg_image (hL : 3 ≤ L) (Q : Finset (InfraSite L × Fin 3)) (v : InfraSite L) :
    ((Q.image fun p ↦ s(p.1, p.1 + infraUnit L p.2)).filter fun e ↦ v ∈ e).card =
      (univ.filter fun i ↦ (v, i) ∈ Q).card +
        (univ.filter fun i ↦ (v - infraUnit L i, i) ∈ Q).card := by
  rw [filter_image, card_image_of_injOn fun p _ q _ h ↦
    Prod.ext (cubAK_mt_tedge_inj hL h).1 (cubAK_mt_tedge_inj hL h).2]
  have h1 : Q.filter (fun p ↦ v ∈ s(p.1, p.1 + infraUnit L p.2)) =
      (univ.filter fun i ↦ (v, i) ∈ Q).image (fun i ↦ (v, i)) ∪
        (univ.filter fun i ↦ (v - infraUnit L i, i) ∈ Q).image
          (fun i ↦ (v - infraUnit L i, i)) := by
    ext ⟨w, i⟩
    simp only [mem_filter, mem_union, mem_image, mem_univ, true_and, Sym2.mem_iff,
      Prod.mk.injEq]
    constructor
    · rintro ⟨hQ, rfl | h⟩
      · exact Or.inl ⟨i, hQ, rfl, rfl⟩
      · refine Or.inr ⟨i, ?_, ?_, rfl⟩
        · rw [h, add_sub_cancel_right]
          exact hQ
        · rw [h, add_sub_cancel_right]
    · rintro (⟨j, hj, rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩)
      · exact ⟨hj, Or.inl rfl⟩
      · exact ⟨hj, Or.inr (sub_add_cancel _ _).symm⟩
  rw [h1, card_union_of_disjoint, card_image_of_injective _ fun i j h ↦ (Prod.mk.inj h).2,
    card_image_of_injective _ fun i j h ↦ (Prod.mk.inj h).2]
  rw [disjoint_left]
  intro p h2 h3
  obtain ⟨i, -, rfl⟩ := mem_image.mp h2
  obtain ⟨j, -, hj⟩ := mem_image.mp h3
  obtain ⟨h4, rfl⟩ := Prod.mk.inj hj
  apply cubAK_mt_unit_ne_zero (by omega : 2 ≤ L) j
  have h5 : v - infraUnit L j + infraUnit L j = v + infraUnit L j := by rw [h4]
  rw [sub_add_cancel] at h5
  exact (add_eq_left.mp h5.symm)

/-! ### The active set (`L ≥ 3`) -/

/-- For `L ≥ 3` the physical edge `cubAK_phys L u i` lies in `M` iff the torus edge
`{u, u + e_i}` is active. -/
theorem cubAK_mt_phys_mem_iff_active (hL : 3 ≤ L) (M : Finset (Sym2 (cubAK_Vtx L)))
    (u : InfraSite L) (i : Fin 3) :
    cubAK_phys L u i ∈ M ↔ s(u, u + infraUnit L i) ∈ cubAK_active L M := by
  unfold cubAK_active
  rw [mem_image]
  constructor
  · intro h
    exact ⟨(u, i), mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩
  · rintro ⟨⟨v, j⟩, hp, he⟩
    obtain ⟨rfl, rfl⟩ := cubAK_mt_tedge_inj hL he
    exact (mem_filter.mp hp).2

/-- For `L ≥ 3` the degree of `v` in the active set of `M` is the number of active stubs of `v`. -/
theorem cubAK_mt_deg_active (hL : 3 ≤ L) (M : Finset (Sym2 (cubAK_Vtx L))) (v : InfraSite L) :
    ((cubAK_active L M).filter fun e ↦ v ∈ e).card = (cubAK_mt_F M v).card := by
  rw [cubAK_mt_card_F]
  unfold cubAK_active
  rw [cubAK_mt_deg_image hL]
  simp only [mem_filter, mem_univ, true_and]
  rfl

/-- The active set is a set of torus edges. -/
theorem cubAK_mt_active_subset (M : Finset (Sym2 (cubAK_Vtx L))) :
    cubAK_active L M ⊆ infraEdges L := by
  unfold cubAK_active infraEdges
  exact image_subset_image (filter_subset _ _)

/-- For `L ≥ 3` the number of physical edges of a set `M` of edges of `𝒟_L` is the number of its
active torus edges. -/
theorem cubAK_mt_card_nonlocal (hL : 3 ≤ L) {M : Finset (Sym2 (cubAK_Vtx L))}
    (hE : M ⊆ cubAK_edges L) :
    (M.filter fun e ↦ ¬ e ∈ cubAK_localSet L).card = (cubAK_active L M).card := by
  have h1 : M.filter (fun e ↦ ¬ e ∈ cubAK_localSet L) =
      (univ.filter fun p : InfraSite L × Fin 3 ↦ cubAK_phys L p.1 p.2 ∈ M).image
        fun p ↦ cubAK_phys L p.1 p.2 := by
    ext e
    simp only [mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨he, hl⟩
      obtain ⟨u, i, rfl⟩ :=
        cubAK_mt_mem_physSet.mp ((cubAK_mt_mem_edges.mp (hE he)).resolve_left hl)
      exact ⟨(u, i), he, rfl⟩
    · rintro ⟨⟨u, i⟩, hp, rfl⟩
      exact ⟨hp, cubAK_mt_phys_not_mem_localSet u i⟩
  rw [h1, card_image_of_injective _ fun p q h ↦
    Prod.ext (cubAK_mt_phys_inj h).1 (cubAK_mt_phys_inj h).2]
  unfold cubAK_active
  rw [card_image_of_injOn fun p _ q _ h ↦
    Prod.ext (cubAK_mt_tedge_inj hL h).1 (cubAK_mt_tedge_inj hL h).2]

/-! ### The matching attached to an even subgraph -/

/-- The directions `i` with `{u, u + e_i} ∈ S`. -/
def cubAK_mt_Go (S : Finset (Sym2 (InfraSite L))) (u : InfraSite L) : Finset (Fin 3) :=
  univ.filter fun i ↦ s(u, u + infraUnit L i) ∈ S

/-- The directions `i` with `{u - e_i, u} ∈ S` (written `{u - e_i, (u - e_i) + e_i}`). -/
def cubAK_mt_Gi (S : Finset (Sym2 (InfraSite L))) (u : InfraSite L) : Finset (Fin 3) :=
  univ.filter fun i ↦ s(u - infraUnit L i, u - infraUnit L i + infraUnit L i) ∈ S

/-- The stubs of the cell `u` activated by a set `S` of torus edges: `a_i` if `{u, u + e_i} ∈ S`
and `b_i` if `{u - e_i, u} ∈ S`. -/
def cubAK_mt_G (S : Finset (Sym2 (InfraSite L))) (u : InfraSite L) : Finset (Fin 18) :=
  (cubAK_mt_Go S u).image cubAK_out ∪ (cubAK_mt_Gi S u).image cubAK_in

/-- The set of edges of `𝒟_L` attached to a set `S` of torus edges: in every cell the local
matching of the stubs activated by `S`, and the physical edges of the edges of `S`. -/
def cubAK_mt_build (S : Finset (Sym2 (InfraSite L))) : Finset (Sym2 (cubAK_Vtx L)) :=
  (univ.biUnion fun u ↦ (cubAK_localMatch (cubAK_mt_G S u)).image (Sym2.map (cubAK_cell L u))) ∪
    (univ.filter fun p : InfraSite L × Fin 3 ↦ s(p.1, p.1 + infraUnit L p.2) ∈ S).image
      fun p ↦ cubAK_phys L p.1 p.2

/-- The physical edge `cubAK_phys L u i` is selected by `S` iff `{u, u + e_i} ∈ S`. -/
theorem cubAK_mt_phys_mem_build (S : Finset (Sym2 (InfraSite L))) (u : InfraSite L)
    (i : Fin 3) :
    cubAK_phys L u i ∈ cubAK_mt_build S ↔ s(u, u + infraUnit L i) ∈ S := by
  unfold cubAK_mt_build
  rw [mem_union, mem_biUnion, mem_image]
  constructor
  · rintro (⟨v, -, hv⟩ | ⟨⟨w, j⟩, hp, he⟩)
    · obtain ⟨f, hf, he⟩ := mem_image.mp hv
      have h1 := cubAK_mt_map_mem_localSet v (filter_subset _ _ hf)
      rw [he] at h1
      exact absurd h1 (cubAK_mt_phys_not_mem_localSet u i)
    · obtain ⟨rfl, rfl⟩ := cubAK_mt_phys_inj he
      exact (mem_filter.mp hp).2
  · intro h
    exact Or.inr ⟨(u, i), mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩

/-- The active stubs of the matching attached to `S` are the stubs activated by `S`. -/
theorem cubAK_mt_F_build (S : Finset (Sym2 (InfraSite L))) (u : InfraSite L) :
    cubAK_mt_F (cubAK_mt_build S) u = cubAK_mt_G S u := by
  unfold cubAK_mt_F cubAK_mt_Fo cubAK_mt_Fi cubAK_mt_G cubAK_mt_Go cubAK_mt_Gi
  simp only [cubAK_mt_phys_mem_build]

/-- The copy of a local edge `f` in the cell `u` is selected by `S` iff `f` belongs to the local
matching of the stubs of `u` activated by `S`. -/
theorem cubAK_mt_map_mem_build (S : Finset (Sym2 (InfraSite L))) (u : InfraSite L)
    {f : Sym2 (Fin 18)} (hf : f ∈ cubAK_localEdges) :
    f.map (cubAK_cell L u) ∈ cubAK_mt_build S ↔ f ∈ cubAK_localMatch (cubAK_mt_G S u) := by
  unfold cubAK_mt_build
  rw [mem_union, mem_biUnion, mem_image]
  constructor
  · rintro (⟨v, -, hv⟩ | ⟨⟨w, j⟩, -, he⟩)
    · obtain ⟨g, hg, he⟩ := mem_image.mp hv
      obtain ⟨rfl, rfl⟩ := cubAK_mt_map_inj he
      exact hg
    · have h1 := cubAK_mt_map_mem_localSet u hf
      rw [← he] at h1
      exact absurd h1 (cubAK_mt_phys_not_mem_localSet w j)
  · intro h
    exact Or.inl ⟨u, mem_univ _, mem_image.mpr ⟨f, h, rfl⟩⟩

/-- The local configurations of the matching attached to `S` are the local matchings of the
activated stubs. -/
theorem cubAK_mt_N_build (S : Finset (Sym2 (InfraSite L))) (u : InfraSite L) :
    cubAK_mt_N (cubAK_mt_build S) u = cubAK_localMatch (cubAK_mt_G S u) := by
  ext f
  unfold cubAK_mt_N
  rw [mem_filter]
  constructor
  · rintro ⟨hf, h⟩
    exact (cubAK_mt_map_mem_build S u hf).mp h
  · intro h
    have hf : f ∈ cubAK_localEdges := filter_subset _ _ h
    exact ⟨hf, (cubAK_mt_map_mem_build S u hf).mpr h⟩

/-- The matching attached to `S` consists of edges of `𝒟_L`. -/
theorem cubAK_mt_build_subset (S : Finset (Sym2 (InfraSite L))) :
    cubAK_mt_build S ⊆ cubAK_edges L := by
  intro e he
  unfold cubAK_mt_build at he
  rcases mem_union.mp he with h | h
  · obtain ⟨u, -, hu⟩ := mem_biUnion.mp h
    obtain ⟨f, hf, rfl⟩ := mem_image.mp hu
    exact cubAK_mt_mem_edges.mpr (Or.inl (cubAK_mt_map_mem_localSet u (filter_subset _ _ hf)))
  · obtain ⟨⟨u, i⟩, -, rfl⟩ := mem_image.mp h
    exact cubAK_mt_mem_edges.mpr (Or.inr (cubAK_mt_phys_mem_physSet u i))

/-- The matching attached to `S` contains no loop. -/
theorem cubAK_mt_build_not_diag (S : Finset (Sym2 (InfraSite L))) :
    ∀ e ∈ cubAK_mt_build S, ¬ e.IsDiag := by
  intro e he
  unfold cubAK_mt_build at he
  rcases mem_union.mp he with h | h
  · obtain ⟨u, -, hu⟩ := mem_biUnion.mp h
    obtain ⟨f, hf, rfl⟩ := mem_image.mp hu
    rw [Sym2.isDiag_map (cubAK_mt_cell_injective u)]
    exact cubAK_mt_localEdges_not_diag f (filter_subset _ _ hf)
  · obtain ⟨⟨u, i⟩, -, rfl⟩ := mem_image.mp h
    unfold cubAK_phys
    rw [Sym2.mk_isDiag_iff, cubAK_cell_inj]
    exact fun h ↦ cubAK_mt_out_ne_in i i h.2

/-- The number of stubs `a_i`, `b_j` attached to two sets of directions. -/
theorem cubAK_mt_card_stubs (A B : Finset (Fin 3)) :
    (A.image cubAK_out ∪ B.image cubAK_in).card = A.card + B.card := by
  rw [card_union_of_disjoint, card_image_of_injective _ fun _ _ h ↦ cubAK_mt_out_inj h,
    card_image_of_injective _ fun _ _ h ↦ cubAK_mt_in_inj h]
  rw [disjoint_left]
  intro α h1 h2
  obtain ⟨i, -, rfl⟩ := mem_image.mp h1
  obtain ⟨j, -, hj⟩ := mem_image.mp h2
  exact cubAK_mt_out_ne_in i j hj.symm

/-- For `L ≥ 3` and an even edge subset `S` of the torus, every cell has an even number of
activated stubs. -/
theorem cubAK_mt_even_G (hL : 3 ≤ L) {S : Finset (Sym2 (InfraSite L))}
    (hS : S ∈ cubAK_evenSets L) (u : InfraSite L) : Even (cubAK_mt_G S u).card := by
  unfold cubAK_evenSets at hS
  rw [mem_filter, mem_powerset] at hS
  have hQ : S = (univ.filter fun p : InfraSite L × Fin 3 ↦
      s(p.1, p.1 + infraUnit L p.2) ∈ S).image fun p ↦ s(p.1, p.1 + infraUnit L p.2) := by
    ext e
    rw [mem_image]
    constructor
    · intro he
      have h1 := hS.1 he
      unfold infraEdges at h1
      obtain ⟨p, -, rfl⟩ := mem_image.mp h1
      exact ⟨p, mem_filter.mpr ⟨mem_univ _, he⟩, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact (mem_filter.mp hp).2
  have h2 := hS.2 u
  rw [hQ, cubAK_mt_deg_image hL] at h2
  unfold cubAK_mt_G
  rw [cubAK_mt_card_stubs]
  simp only [mem_filter, mem_univ, true_and] at h2
  exact h2

/-- For `L ≥ 3` the matching attached to an even edge subset is a perfect matching of `𝒟_L`. -/
theorem cubAK_mt_build_mem_pm (hL : 3 ≤ L) {S : Finset (Sym2 (InfraSite L))}
    (hS : S ∈ cubAK_evenSets L) : cubAK_mt_build S ∈ cubAK_pm L := by
  refine cubAK_mt_mem_pm.mpr ⟨cubAK_mt_mem_evenDet_of_local (cubAK_mt_build_subset S)
    (cubAK_mt_build_not_diag S) (fun u ↦ ?_) (fun u ↦ ?_), cubAK_mt_build_subset S⟩
  · rw [cubAK_mt_N_build, cubAK_mt_F_build]
  · rw [cubAK_mt_F_build]
    exact cubAK_mt_even_G hL hS u

/-- The active set of the matching attached to a set `S` of torus edges is `S`. -/
theorem cubAK_mt_active_build {S : Finset (Sym2 (InfraSite L))} (hS : S ⊆ infraEdges L) :
    cubAK_active L (cubAK_mt_build S) = S := by
  ext e
  unfold cubAK_active
  simp only [mem_image, mem_filter, mem_univ, true_and, cubAK_mt_phys_mem_build]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact hp
  · intro he
    have h1 := hS he
    unfold infraEdges at h1
    obtain ⟨p, -, rfl⟩ := mem_image.mp h1
    exact ⟨p, he, rfl⟩

/-! ### Weights -/

/-- The entry of `W_L(z)` at an unordered pair: `1` on local edges, `z` on physical edges,
`0` elsewhere. -/
theorem cubAK_mt_WL_apply (R : Type*) [CommRing R] (z : R) (e : Sym2 (cubAK_Vtx L)) :
    cubAK_WL R L z e.inf e.sup =
      if e ∈ cubAK_localSet L then 1 else if e ∈ cubAK_physSet L then z else 0 := by
  unfold cubAK_WL
  rw [Matrix.of_apply, cubAI_mk_inf_sup]

/-- A perfect matching of the vertex set of `𝒟_L` all of whose pairs are local edges is the
reference matching (every `L ≥ 1`). -/
theorem cubAK_eq_refMatching (M : Finset (Sym2 (cubAK_Vtx L)))
    (hM : M ∈ evenDetMatchings (cubAK_Vtx L)) (hloc : M ⊆ cubAK_localSet L) :
    M = cubAK_refMatching L := by
  have hE : M ⊆ cubAK_edges L := hloc.trans subset_union_left
  ext e
  constructor
  · intro he
    obtain ⟨u, f, hf, rfl⟩ := cubAK_mt_mem_localSet.mp (hloc he)
    have h1 : f ∈ cubAK_mt_N M u := mem_filter.mpr ⟨hf, he⟩
    rw [(cubAK_mt_local hM hE u).1, cubAK_mt_F_of_local hloc, cubAK_localMatch_empty] at h1
    exact (cubAK_mt_map_mem_refMatching u f).mpr h1
  · intro he
    obtain ⟨u, f, -, rfl⟩ := cubAK_mt_mem_localSet.mp (cubAK_mt_refMatching_subset he)
    have h1 := (cubAK_mt_map_mem_refMatching u f).mp he
    rw [← cubAK_localMatch_empty, ← cubAK_mt_F_of_local hloc u,
      ← (cubAK_mt_local hM hE u).1] at h1
    exact (mem_filter.mp h1).2

/-- The reference matching is a perfect matching of `𝒟_L` (every `L ≥ 1`). -/
theorem cubAK_refMatching_mem_pm : cubAK_refMatching L ∈ cubAK_pm L := by
  have hE : cubAK_refMatching L ⊆ cubAK_edges L :=
    cubAK_mt_refMatching_subset.trans subset_union_left
  refine cubAK_mt_mem_pm.mpr ⟨cubAK_mt_mem_evenDet_of_local hE ?_ (fun u ↦ ?_) (fun u ↦ ?_), hE⟩
  · intro e he
    unfold cubAK_refMatching at he
    obtain ⟨⟨u, f⟩, hf, rfl⟩ := mem_image.mp he
    rw [Sym2.isDiag_map (cubAK_mt_cell_injective u)]
    exact cubAK_mt_localEdges_not_diag f (mem_union_right _ (mem_product.mp hf).2)
  · rw [cubAK_mt_N_refMatching, cubAK_mt_F_of_local cubAK_mt_refMatching_subset,
      cubAK_localMatch_empty]
  · rw [cubAK_mt_F_of_local cubAK_mt_refMatching_subset, card_empty]
    exact ⟨0, rfl⟩

/-- The reference matching selects no intercell edge. -/
theorem cubAK_active_refMatching : cubAK_active L (cubAK_refMatching L) = ∅ := by
  unfold cubAK_active
  rw [image_eq_empty, filter_eq_empty_iff]
  intro p _ hp
  exact cubAK_mt_phys_not_mem_localSet _ _ (cubAK_mt_refMatching_subset hp)

/-- The active set of a perfect matching of `𝒟_L` is an even edge subset of `T_L` (`L ≥ 3`). -/
theorem cubAK_active_mem_evenSets (hL : 3 ≤ L) {M : Finset (Sym2 (cubAK_Vtx L))}
    (hM : M ∈ cubAK_pm L) : cubAK_active L M ∈ cubAK_evenSets L := by
  obtain ⟨hM1, hE⟩ := cubAK_mt_mem_pm.mp hM
  unfold cubAK_evenSets
  rw [mem_filter, mem_powerset]
  refine ⟨cubAK_mt_active_subset M, fun v ↦ ?_⟩
  rw [cubAK_mt_deg_active hL]
  exact (cubAK_mt_local hM1 hE v).2

/-- A perfect matching of `𝒟_L` is determined by its active set (`L ≥ 3`). -/
theorem cubAK_active_injOn (hL : 3 ≤ L) :
    Set.InjOn (cubAK_active L) (cubAK_pm L : Set (Finset (Sym2 (cubAK_Vtx L)))) := by
  intro M1 h1 M2 h2 h
  obtain ⟨h1m, h1e⟩ := cubAK_mt_mem_pm.mp h1
  obtain ⟨h2m, h2e⟩ := cubAK_mt_mem_pm.mp h2
  have hp : ∀ u i, cubAK_phys L u i ∈ M1 ↔ cubAK_phys L u i ∈ M2 := fun u i ↦ by
    rw [cubAK_mt_phys_mem_iff_active hL, cubAK_mt_phys_mem_iff_active hL M2, h]
  have hF : ∀ u, cubAK_mt_F M1 u = cubAK_mt_F M2 u := fun u ↦ by
    unfold cubAK_mt_F cubAK_mt_Fo cubAK_mt_Fi
    simp only [hp]
  have hN : ∀ u, cubAK_mt_N M1 u = cubAK_mt_N M2 u := fun u ↦ by
    rw [(cubAK_mt_local h1m h1e u).1, (cubAK_mt_local h2m h2e u).1, hF]
  exact subset_antisymm
    (cubAK_mt_subset_of_parts h1e (fun u i ↦ (hp u i).mp) fun u ↦ (hN u).subset)
    (cubAK_mt_subset_of_parts h2e (fun u i ↦ (hp u i).mpr) fun u ↦ (hN u).symm.subset)

/-- Every even edge subset of `T_L` is the active set of a perfect matching of `𝒟_L`
(`L ≥ 3`). -/
theorem cubAK_active_surjOn (hL : 3 ≤ L) :
    Set.SurjOn (cubAK_active L) (cubAK_pm L : Set (Finset (Sym2 (cubAK_Vtx L))))
      (cubAK_evenSets L : Set (Finset (Sym2 (InfraSite L)))) := by
  intro S hS
  rw [mem_coe] at hS
  have hsub : S ⊆ infraEdges L := by
    unfold cubAK_evenSets at hS
    exact mem_powerset.mp (mem_filter.mp hS).1
  exact ⟨cubAK_mt_build S, cubAK_mt_build_mem_pm hL hS, cubAK_mt_active_build hsub⟩

/-- **Weight preservation.** The weight `∏_{e ∈ M} w_e` of a perfect matching `M` of `𝒟_L` for
`W_L(z)` is `z^{|S|}`, `S` the active set (`L ≥ 3`, any commutative ring, any `z`). -/
theorem cubAK_weight_eq (hL : 3 ≤ L) (R : Type*) [CommRing R] (z : R)
    {M : Finset (Sym2 (cubAK_Vtx L))} (hM : M ∈ cubAK_pm L) :
    ∏ e ∈ M, cubAK_WL R L z e.inf e.sup = z ^ (cubAK_active L M).card := by
  have hE := (cubAK_mt_mem_pm.mp hM).2
  rw [← cubAK_mt_card_nonlocal hL hE]
  have h : ∀ e ∈ M, cubAK_WL R L z e.inf e.sup = if e ∈ cubAK_localSet L then 1 else z := by
    intro e he
    rw [cubAK_mt_WL_apply]
    by_cases h1 : e ∈ cubAK_localSet L
    · simp only [h1, ↓reduceIte]
    · have h2 : e ∈ cubAK_physSet L := (cubAK_mt_mem_edges.mp (hE he)).resolve_left h1
      simp only [h1, h2, ↓reduceIte]
  rw [prod_congr rfl h, prod_ite, prod_const_one, prod_const, one_mul]

/-- **At `z = 0`** the reference matching is the only perfect matching of `𝒟_L` of nonzero
weight (`L ≥ 3`, any nontrivial commutative ring). -/
theorem cubAK_zero_weight_iff (hL : 3 ≤ L) (R : Type*) [CommRing R] [Nontrivial R]
    {M : Finset (Sym2 (cubAK_Vtx L))} (hM : M ∈ cubAK_pm L) :
    ∏ e ∈ M, cubAK_WL R L 0 e.inf e.sup ≠ 0 ↔ M = cubAK_refMatching L := by
  rw [cubAK_weight_eq hL R 0 hM]
  constructor
  · intro h
    have hc : (cubAK_active L M).card = 0 := by
      by_contra hc
      exact h (zero_pow hc)
    have hempty := card_eq_zero.mp hc
    obtain ⟨hM1, hE⟩ := cubAK_mt_mem_pm.mp hM
    apply cubAK_eq_refMatching M hM1
    intro e he
    rcases cubAK_mt_mem_edges.mp (hE he) with hl | hp
    · exact hl
    · obtain ⟨u, i, rfl⟩ := cubAK_mt_mem_physSet.mp hp
      have h1 := (cubAK_mt_phys_mem_iff_active hL M u i).mp he
      rw [hempty] at h1
      exact absurd h1 (notMem_empty _)
  · rintro rfl
    rw [cubAK_active_refMatching, card_empty, pow_zero]
    exact one_ne_zero

/-- **The hafnian of `W_L(z)` is the even-subgraph polynomial of the torus** (`L ≥ 3`, any
commutative ring, any `z`): `Haf W_L(z) = P_{T_L}(z)` (equation `mod:eq-haf-physical`). -/
theorem cubAK_Haf_WL (hL : 3 ≤ L) (R : Type*) [CommRing R] (z : R) :
    cubAI_Haf (cubAK_WL R L z) = (torusHtPoly L).eval₂ (Int.castRingHom R) z := by
  rw [cubAI_Haf_eq_evenDetHaf, evenDetHaf]
  have h1 : ∑ M ∈ evenDetMatchings (cubAK_Vtx L), ∏ e ∈ M, cubAK_WL R L z e.inf e.sup =
      ∑ M ∈ cubAK_pm L, ∏ e ∈ M, cubAK_WL R L z e.inf e.sup := by
    symm
    refine sum_subset (filter_subset _ _) fun M hM hM2 ↦ ?_
    have hns : ¬ M ⊆ cubAK_edges L := fun h ↦ hM2 (cubAK_mt_mem_pm.mpr ⟨hM, h⟩)
    obtain ⟨e, he, hne⟩ := not_subset.mp hns
    refine prod_eq_zero he ?_
    rw [cubAK_mt_mem_edges, not_or] at hne
    rw [cubAK_mt_WL_apply]
    simp only [hne.1, hne.2, ↓reduceIte]
  rw [h1, sum_congr rfl fun M hM ↦ cubAK_weight_eq hL R z hM,
    sum_nbij (t := cubAK_evenSets L) (g := fun S ↦ z ^ S.card) (cubAK_active L)
      (fun M hM ↦ cubAK_active_mem_evenSets hL hM) (cubAK_active_injOn hL)
      (cubAK_active_surjOn hL) (fun M _ ↦ rfl),
    torusHtPoly, Polynomial.eval₂_finsetSum]
  simp only [Polynomial.eval₂_X_pow]
  rfl

end Ising3D
