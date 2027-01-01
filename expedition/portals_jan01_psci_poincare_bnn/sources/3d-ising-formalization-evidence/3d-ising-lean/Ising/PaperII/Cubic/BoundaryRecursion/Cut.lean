import Ising.PaperII.Cubic.BoundaryRecursion.Cube

/-!
# The cut `J_L` and the child sources (stage AD)

`manuscript/cubic_ising_ams.tex`, tex 535-550 and 617:

* `cubAD_latticeEdges_double`: `E(C_{2L}) = J_L ⊔ ⋃_ε E(C_{L,ε})`;
* `cubAD_cut_edge`: every cut edge is `{x, x + e_d}` with `x_d = L - 1`;
* `cubAD_card_cut_dir`: `J_L` has `4L²` edges in each coordinate direction;
* `cubAD_childSource_subset`: `S_ε(F, S) ⊆ B_L` for `F ⊆ J_L`, `S ⊆ B_{2L}`;
* `cubAD_bdryCube_subset_U`, `cubAD_verts_cut_subset_U`: `B_{2L}` and the endpoints of the cut
  edges lie in `U = ⋃_ε (Lε + B_L)`.

The proofs use the subcube index `cubAD_ct_idx L x` (`idx(x)_j = 0` iff `x_j < L`), with
`x ∈ C_{L, idx x}` for `x ∈ C_{2L}`; the hypothesis `1 ≤ L` of the last three statements is not
needed (for `L = 0` all the sets involved are empty).
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open Finset

/-! ### The cut `J_L` -/

/-- The index `idx(x) ∈ {0,1}³` of the subcube of `C_{2L}` containing `x`: `idx(x)_j = 0` if
`x_j < L` and `1` otherwise. -/
def cubAD_ct_idx (L : ℕ) (x : Site) : Fin 3 → Fin 2 :=
  fun j ↦ if x j < (L : ℤ) then 0 else 1

/-- A site `x ∈ C_{2L}` lies in the subcube `C_{L, idx(x)}`. -/
theorem cubAD_ct_mem_subcube_idx {L : ℕ} {x : Site} (hx : x ∈ cubAD_cube (2 * L)) :
    x ∈ cubAD_subcube L (cubAD_ct_idx L x) := by
  rw [cubAD_mem_cube] at hx
  rw [cubAD_mem_subcube]
  intro i
  have h := hx i
  push_cast at h
  unfold cubAD_ct_idx
  by_cases hi : x i < (L : ℤ)
  · simp only [hi, ↓reduceIte, Fin.val_zero, Nat.cast_zero, mul_zero, zero_add, and_true]
    omega
  · simp only [hi, ↓reduceIte, Fin.val_one, Nat.cast_one, mul_one]
    omega

/-- One coordinate: if `L k ≤ w < L k + L` with `k ∈ {0, 1}` and `w ∈ {0, L - 1, L, 2L - 1}`, then
the translated coordinate `w - L k` is `0` or `L - 1`. -/
theorem cubAD_ct_coord {L : ℕ} (k : Fin 2) {w : ℤ}
    (h1 : (L : ℤ) * ((k : ℕ) : ℤ) ≤ w) (h2 : w < (L : ℤ) * ((k : ℕ) : ℤ) + L)
    (hw : w = 0 ∨ w = (L : ℤ) - 1 ∨ w = L ∨ w = 2 * (L : ℤ) - 1) :
    w - (L : ℤ) * ((k : ℕ) : ℤ) = 0 ∨ w - (L : ℤ) * ((k : ℕ) : ℤ) = (L : ℤ) - 1 := by
  have hk : ((k : ℕ) : ℤ) = 0 ∨ ((k : ℕ) : ℤ) = 1 := by fin_cases k <;> simp
  rcases hk with hk | hk <;> rw [hk] at h1 h2 ⊢ <;> omega

/-- If `w ∈ C_{L,ε}` has a coordinate in `{0, L - 1, L, 2L - 1}`, then its translate `w - Lε`
lies in the boundary `B_L`. -/
theorem cubAD_ct_sub_mem_bdry {L : ℕ} {ε : Fin 3 → Fin 2} {w : Site}
    (hw : w ∈ cubAD_subcube L ε)
    (hj : ∃ j, w j = 0 ∨ w j = (L : ℤ) - 1 ∨ w j = L ∨ w j = 2 * (L : ℤ) - 1) :
    w - cubAD_shift L ε ∈ cubAD_bdryCube L := by
  rw [cubAD_mem_subcube] at hw
  simp only [cubAD_bdryCube, Finset.mem_filter, cubAD_mem_cube, Pi.sub_apply, cubAD_shift]
  refine ⟨fun i ↦ ⟨by linarith [hw i], by linarith [hw i]⟩, ?_⟩
  obtain ⟨j, hj⟩ := hj
  exact ⟨j, cubAD_ct_coord (ε j) (hw j).1 (hw j).2 hj⟩

/-- If `w ∈ C_{2L}` has a coordinate in `{0, L - 1, L, 2L - 1}`, then `w ∈ U`: it is
`L idx(w) + (w - L idx(w))` with `w - L idx(w) ∈ B_L`. -/
theorem cubAD_ct_mem_U {L : ℕ} {w : Site} (hw : w ∈ cubAD_cube (2 * L))
    (hj : ∃ j, w j = 0 ∨ w j = (L : ℤ) - 1 ∨ w j = L ∨ w j = 2 * (L : ℤ) - 1) :
    w ∈ cubAD_U L := by
  simp only [cubAD_U, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
  exact ⟨cubAD_ct_idx L w, w - cubAD_shift L (cubAD_ct_idx L w),
    cubAD_ct_sub_mem_bdry (cubAD_ct_mem_subcube_idx hw) hj, sub_add_cancel _ _⟩

/-- An edge of `C_{2L}` is a lattice edge of the eight subcubes (a tile edge) iff some subcube
contains both of its endpoints. -/
theorem cubAD_ct_mem_tile_iff {L : ℕ} {e : Sym2 Site}
    (he : e ∈ latticeEdges (cubAD_cube (2 * L))) :
    e ∈ cubAD_tileEdges L 2 ↔ ∃ ε : Fin 3 → Fin 2, e.toFinset ⊆ cubAD_subcube L ε := by
  constructor
  · intro h
    simp only [cubAD_tileEdges, Finset.mem_biUnion, Finset.mem_univ, true_and] at h
    obtain ⟨ε, hε⟩ := h
    refine ⟨ε, fun v hv ↦ cubAD_verts_latticeEdges_subset _ ?_⟩
    exact cubAA_mem_verts.2 ⟨e, hε, Sym2.mem_toFinset.1 hv⟩
  · rintro ⟨ε, hε⟩
    obtain ⟨x, d, -, -, rfl⟩ := cubAD_mem_latticeEdges.1 he
    simp only [cubAD_tileEdges, Finset.mem_biUnion, Finset.mem_univ, true_and]
    refine ⟨ε, cubAD_mem_latticeEdges.2 ⟨x, d, hε ?_, hε ?_, rfl⟩⟩
    · exact Sym2.mem_toFinset.2 (Sym2.mem_mk_left _ _)
    · exact Sym2.mem_toFinset.2 (Sym2.mem_mk_right _ _)

/-- `E(C_{2L}) = J_L ⊔ ⋃_ε E(C_{L,ε})` (proof of Theorem 3.3, tex 569-576). -/
theorem cubAD_latticeEdges_double (L : ℕ) :
    latticeEdges (cubAD_cube (2 * L)) = cubAD_cut L ∪ cubAD_tileEdges L 2 ∧
      Disjoint (cubAD_cut L) (cubAD_tileEdges L 2) := by
  have hsub : cubAD_tileEdges L 2 ⊆ latticeEdges (cubAD_cube (2 * L)) :=
    cubAD_tileEdges_subset le_rfl
  refine ⟨?_, ?_⟩
  · ext e
    simp only [Finset.mem_union, cubAD_cut, Finset.mem_filter]
    constructor
    · intro he
      by_cases h : ∃ ε : Fin 3 → Fin 2, e.toFinset ⊆ cubAD_subcube L ε
      · exact Or.inr ((cubAD_ct_mem_tile_iff he).2 h)
      · exact Or.inl ⟨he, h⟩
    · rintro (⟨he, -⟩ | he)
      · exact he
      · exact hsub he
  · rw [Finset.disjoint_left]
    intro e he he'
    simp only [cubAD_cut, Finset.mem_filter] at he
    exact he.2 ((cubAD_ct_mem_tile_iff he.1).1 he')

/-- Every cut edge is `{x, x + e_d}` with `x ∈ C_{2L}` and `x_d = L - 1`. -/
theorem cubAD_cut_edge {L : ℕ} {e : Sym2 Site} (he : e ∈ cubAD_cut L) :
    ∃ x : Site, ∃ d : Fin 3, x ∈ cubAD_cube (2 * L) ∧ x d = (L : ℤ) - 1 ∧
      e = s(x, x + unitVec d) := by
  simp only [cubAD_cut, Finset.mem_filter] at he
  obtain ⟨he, hn⟩ := he
  obtain ⟨x, d, hx, hxd, rfl⟩ := cubAD_mem_latticeEdges.1 he
  refine ⟨x, d, hx, ?_, rfl⟩
  by_contra hne
  apply hn
  refine ⟨cubAD_ct_idx L x, ?_⟩
  have hidx : cubAD_ct_idx L (x + unitVec d) = cubAD_ct_idx L x := by
    funext j
    unfold cubAD_ct_idx
    rcases eq_or_ne j d with rfl | hj
    · simp only [unitVec, Pi.add_apply, Pi.single_eq_same]
      split_ifs <;> first | rfl | (exfalso; omega)
    · simp [unitVec, hj]
  intro v hv
  rw [Sym2.toFinset_mk_eq] at hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl
  · exact cubAD_ct_mem_subcube_idx hx
  · rw [← hidx]
    exact cubAD_ct_mem_subcube_idx hxd

/-- The endpoints of the cut edges lie in `C_{2L}` and have a coordinate equal to `L - 1` or `L`
(the endpoints `x`, `x + e_d` of a cut edge with `x_d = L - 1`). -/
theorem cubAD_ct_verts_cut {L : ℕ} {v : Site} (hv : v ∈ cubAA_verts (cubAD_cut L)) :
    v ∈ cubAD_cube (2 * L) ∧ ∃ d, v d = (L : ℤ) - 1 ∨ v d = L := by
  obtain ⟨e, he, hve⟩ := cubAA_mem_verts.1 hv
  have he' : e ∈ latticeEdges (cubAD_cube (2 * L)) := (Finset.mem_filter.1 he).1
  have hcube : v ∈ cubAD_cube (2 * L) :=
    cubAD_verts_latticeEdges_subset _ (cubAA_mem_verts.2 ⟨e, he', hve⟩)
  obtain ⟨x, d, -, hxd, rfl⟩ := cubAD_cut_edge he
  refine ⟨hcube, d, ?_⟩
  rcases Sym2.mem_iff.1 hve with rfl | rfl
  · exact Or.inl hxd
  · right
    simp [unitVec, hxd]

/-- `J_L` contains exactly `4L²` edges in each coordinate direction (tex 536-537). -/
theorem cubAD_card_cut_dir (L : ℕ) (i : Fin 3) :
    ((cubAD_cut L).filter fun e ↦ cubAA_dir e = i).card = 4 * L ^ 2 := by
  obtain ⟨hU, hD⟩ := cubAD_latticeEdges_double L
  have h := cubAD_card_latticeEdges_dir (2 * L) i
  rw [hU, Finset.filter_union, Finset.card_union_of_disjoint
    (Finset.disjoint_filter_filter hD), cubAD_card_tileEdges_dir] at h
  generalize ((cubAD_cut L).filter fun e ↦ cubAA_dir e = i).card = c at h ⊢
  rcases L with _ | m
  · simpa using h
  · have h1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [h1, Nat.add_sub_cancel] at h
    nlinarith [h]

/-- `S_ε(F, S) ⊆ B_L` for `F ⊆ J_L` and `S ⊆ B_{2L}` (tex 548-550). -/
theorem cubAD_childSource_subset {L : ℕ} (hL : 1 ≤ L) (ε : Fin 3 → Fin 2)
    {F : Finset (Sym2 Site)} (hF : F ⊆ cubAD_cut L) {S : Finset Site}
    (hS : S ⊆ cubAD_bdryCube (2 * L)) :
    cubAD_childSource L ε F S ⊆ cubAD_bdryCube L := by
  -- `1 ≤ L` is not needed: for `L = 0` the subcube `C_{0,ε}` is empty
  have _ := hL
  intro v hv
  simp only [cubAD_childSource, Finset.mem_image] at hv
  obtain ⟨w, hw, rfl⟩ := hv
  rw [Finset.mem_symmDiff] at hw
  simp only [Finset.mem_inter] at hw
  have hwc : w ∈ cubAD_subcube L ε := by
    rcases hw with ⟨⟨_, h⟩, _⟩ | ⟨⟨_, h⟩, _⟩ <;> exact h
  apply cubAD_ct_sub_mem_bdry hwc
  rcases hw with ⟨⟨hwS, _⟩, _⟩ | ⟨⟨hwF, _⟩, _⟩
  · have h := hS hwS
    simp only [cubAD_bdryCube, Finset.mem_filter] at h
    obtain ⟨-, j, hj⟩ := h
    refine ⟨j, ?_⟩
    push_cast at hj
    omega
  · have hv : w ∈ cubAA_verts (cubAD_cut L) :=
      cubAA_verts_mono hF (cubAA_bdry_subset_verts F hwF)
    obtain ⟨-, d, hd⟩ := cubAD_ct_verts_cut hv
    exact ⟨d, by omega⟩

/-! ### The vertex set `U` of the functional form -/

/-- `B_{2L} ⊆ U = ⋃_ε (Lε + B_L)`. -/
theorem cubAD_bdryCube_subset_U {L : ℕ} (hL : 1 ≤ L) : cubAD_bdryCube (2 * L) ⊆ cubAD_U L := by
  -- `1 ≤ L` is not needed: for `L = 0` the boundary `B_0` is empty
  have _ := hL
  intro v hv
  simp only [cubAD_bdryCube, Finset.mem_filter] at hv
  obtain ⟨hv, j, hj⟩ := hv
  refine cubAD_ct_mem_U hv ⟨j, ?_⟩
  push_cast at hj
  omega

/-- The endpoints of the cut edges lie in `U`. -/
theorem cubAD_verts_cut_subset_U {L : ℕ} (hL : 1 ≤ L) : cubAA_verts (cubAD_cut L) ⊆ cubAD_U L := by
  -- `1 ≤ L` is not needed: for `L = 0` the cut `J_0` is empty
  have _ := hL
  intro v hv
  obtain ⟨hc, d, hd⟩ := cubAD_ct_verts_cut hv
  exact cubAD_ct_mem_U hc ⟨d, by omega⟩

end

end Ising3D
