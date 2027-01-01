import Ising.PaperII.Cubic.BoundaryRecursion.Graph

/-!
# Geometry of cubes, subcubes and the cut (stage AD)

Lattice geometry of Section 3 of `manuscript/cubic_ising_ams.tex` (tex 509-551) and of the
tilings used in Section 4 (tex 723-748):

* membership in cubes, translated cubes and lattice edge sets; translation of lattice edges;
* the boundary `B_L`: its description by exterior neighbours and its cardinality
  `b_L = L³ - max(L - 2, 0)³` (tex 509-518);
* the translated cubes `C_{L,k} = Lk + C_L`, `k ∈ {0, …, q-1}³`, are pairwise disjoint and tile
  `C_{qL}`; their lattice edges `cubAD_tileEdges L q` have `P = (P^□_L)^{q³}` and
  `q³ L²(L - 1)` edges in each direction;
* the cut `J_L` is treated in `CubADCut.lean`.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open Finset

/-- The lattice edges of the translated cubes `C_{L,k}`, `k ∈ {0, …, q-1}³`. -/
def cubAD_tileEdges (L q : ℕ) : Finset (Sym2 Site) :=
  Finset.univ.biUnion fun k : Fin 3 → Fin q ↦ latticeEdges (cubAD_subcube L k)

/-! ### Membership -/

/-- Membership in the cube: `v ∈ C_L ↔ 0 ≤ v_i < L` for all `i`. -/
theorem cubAD_mem_cube {L : ℕ} {v : Site} : v ∈ cubAD_cube L ↔ ∀ i, 0 ≤ v i ∧ v i < L := by
  simp only [cubAD_cube, box, Fintype.mem_piFinset, Finset.mem_Ico]

/-- Membership in a translated cube: `v ∈ Lk + C_L ↔ L k_i ≤ v_i < L k_i + L` for all `i`. -/
theorem cubAD_mem_subcube {L q : ℕ} {k : Fin 3 → Fin q} {v : Site} :
    v ∈ cubAD_subcube L k ↔
      ∀ i, (L : ℤ) * ((k i : ℕ) : ℤ) ≤ v i ∧ v i < (L : ℤ) * ((k i : ℕ) : ℤ) + L := by
  rw [cubAD_subcube, Finset.mem_image]
  constructor
  · rintro ⟨w, hw, rfl⟩ i
    have := (cubAD_mem_cube.1 hw) i
    simp only [Pi.add_apply, cubAD_shift]
    constructor <;> linarith [this.1, this.2]
  · intro h
    refine ⟨v - cubAD_shift L k, cubAD_mem_cube.2 fun i ↦ ?_, sub_add_cancel _ _⟩
    have := h i
    simp only [Pi.sub_apply, cubAD_shift]
    constructor <;> linarith [this.1, this.2]

/-- Membership in a lattice edge set: `e ∈ E(Λ)` iff `e = {x, x + e_d}` with both ends in `Λ`. -/
theorem cubAD_mem_latticeEdges {Λ : Finset Site} {e : Sym2 Site} :
    e ∈ latticeEdges Λ ↔
      ∃ x : Site, ∃ d : Fin 3, x ∈ Λ ∧ x + unitVec d ∈ Λ ∧ e = s(x, x + unitVec d) := by
  simp only [latticeEdges, Finset.mem_image, mem_bonds_iff, Prod.exists]
  constructor
  · rintro ⟨x, d, ⟨hx, hxd⟩, rfl⟩
    exact ⟨x, d, hx, hxd, rfl⟩
  · rintro ⟨x, d, hx, hxd, rfl⟩
    exact ⟨x, d, ⟨hx, hxd⟩, rfl⟩

/-- The vertices of the lattice edges of `Λ` lie in `Λ`. -/
theorem cubAD_verts_latticeEdges_subset (Λ : Finset Site) :
    cubAA_verts (latticeEdges Λ) ⊆ Λ := by
  intro v hv
  obtain ⟨e, he, hve⟩ := cubAA_mem_verts.1 hv
  exact (latticeEdges_valid Λ e he).2 v hve

/-- The lattice edges of a translate are the translates of the lattice edges. -/
theorem cubAD_latticeEdges_image_add (Λ : Finset Site) (a : Site) :
    latticeEdges (Λ.image (· + a)) = (latticeEdges Λ).image (Sym2.map (· + a)) := by
  ext e
  simp only [cubAD_mem_latticeEdges, Finset.mem_image]
  constructor
  · rintro ⟨x, d, ⟨y, hy, rfl⟩, ⟨z, hz, hz'⟩, rfl⟩
    have hzy : z = y + unitVec d := by
      rw [add_right_comm] at hz'
      exact add_right_cancel hz'
    subst hzy
    refine ⟨s(y, y + unitVec d), ⟨y, d, hy, hz, rfl⟩, ?_⟩
    simp only [Sym2.map_mk, add_right_comm]
  · rintro ⟨e', ⟨x, d, hx, hxd, rfl⟩, rfl⟩
    refine ⟨x + a, d, ⟨x, hx, rfl⟩, ⟨x + unitVec d, hxd, add_right_comm _ _ _⟩, ?_⟩
    simp only [Sym2.map_mk, add_right_comm]

/-- Translation preserves the direction of an edge. -/
theorem cubAD_dir_map_add (a : Site) (e : Sym2 Site) :
    cubAA_dir (Sym2.map (· + a) e) = cubAA_dir e := by
  induction e using Sym2.ind with
  | _ x y => simp [Sym2.map_mk, cubAA_dir]

/-- The number of lattice edges of `C_N` in each direction is `N²(N - 1)` (tex 782-783). -/
theorem cubAD_card_latticeEdges_dir (N : ℕ) (i : Fin 3) :
    ((latticeEdges (cubAD_cube N)).filter fun e ↦ cubAA_dir e = i).card = N ^ 2 * (N - 1) := by
  have hset : (latticeEdges (cubAD_cube N)).filter (fun e ↦ cubAA_dir e = i) =
      ((cubAD_cube N).filter fun x ↦ x + unitVec i ∈ cubAD_cube N).image
        (fun x ↦ s(x, x + unitVec i)) := by
    ext e
    simp only [Finset.mem_filter, cubAD_mem_latticeEdges, Finset.mem_image]
    constructor
    · rintro ⟨⟨x, d, hx, hxd, rfl⟩, hdir⟩
      rw [cubAA_dir_bond] at hdir
      subst hdir
      exact ⟨x, ⟨hx, hxd⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hxd⟩, rfl⟩
      exact ⟨⟨x, i, hx, hxd, rfl⟩, cubAA_dir_bond x i⟩
  have hinj : Function.Injective fun x : Site ↦ s(x, x + unitVec i) := by
    intro x y hxy
    exact congrArg Prod.fst (bond_sym2_injective (a₁ := (x, i)) (a₂ := (y, i)) hxy)
  rw [hset, Finset.card_image_of_injective _ hinj, cubAD_cube, filter_box_add_unitVec,
    card_box_eq_prod, Fin.prod_univ_three]
  fin_cases i <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq,
    ite_true, ite_false, tsub_zero] <;> ring

/-! ### The boundary `B_L` -/

/-- `C_1 = {0}`. -/
theorem cubAD_cube_one : cubAD_cube 1 = {0} := by
  ext v
  rw [cubAD_mem_cube, Finset.mem_singleton]
  constructor
  · intro h
    funext i
    have := h i
    simp only [Nat.cast_one] at this
    simp only [Pi.zero_apply]
    omega
  · rintro rfl i
    simp

/-- `B_1 = {0}`. -/
theorem cubAD_bdryCube_one : cubAD_bdryCube 1 = {0} := by
  rw [cubAD_bdryCube, cubAD_cube_one, Finset.filter_singleton]
  simp

/-- The cube `C_1` has no edges. -/
theorem cubAD_latticeEdges_cube_one : latticeEdges (cubAD_cube 1) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro e he
  obtain ⟨x, d, hx, hxd, rfl⟩ := cubAD_mem_latticeEdges.1 he
  rw [cubAD_cube_one, Finset.mem_singleton] at hx hxd
  rw [hx, zero_add] at hxd
  have := congrFun hxd d
  simp [unitVec] at this

/-- `B_L ⊆ C_L`. -/
theorem cubAD_bdryCube_subset (L : ℕ) : cubAD_bdryCube L ⊆ cubAD_cube L := by
  exact Finset.filter_subset _ _

/-- `B_L` is the vertex boundary of the open cube: the sites of `C_L` with a lattice neighbour
outside `C_L` (tex 515). -/
theorem cubAD_bdryCube_eq_nbrs (L : ℕ) :
    cubAD_bdryCube L = (cubAD_cube L).filter fun v ↦ ∃ u ∈ cubAD_nbrs v, u ∉ cubAD_cube L := by
  ext v
  simp only [cubAD_bdryCube, Finset.mem_filter]
  refine and_congr_right fun hv ↦ ?_
  have hv' := cubAD_mem_cube.1 hv
  simp only [cubAD_nbrs, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi | hi⟩
    · refine ⟨v - unitVec i, Or.inr ⟨i, rfl⟩, fun h ↦ ?_⟩
      have := (cubAD_mem_cube.1 h i).1
      simp [unitVec, hi] at this
    · refine ⟨v + unitVec i, Or.inl ⟨i, rfl⟩, fun h ↦ ?_⟩
      have := (cubAD_mem_cube.1 h i).2
      simp [unitVec, hi] at this
  · rintro ⟨u, ⟨i, rfl⟩ | ⟨i, rfl⟩, hu⟩
    · refine ⟨i, Or.inr ?_⟩
      by_contra hne
      apply hu
      rw [cubAD_mem_cube]
      intro j
      by_cases hji : j = i
      · subst hji
        have := hv' j
        simp only [unitVec, Pi.add_apply, Pi.single_eq_same]
        omega
      · simp only [unitVec, Pi.add_apply, Pi.single_eq_of_ne hji, add_zero]
        exact hv' j
    · refine ⟨i, Or.inl ?_⟩
      by_contra hne
      apply hu
      rw [cubAD_mem_cube]
      intro j
      by_cases hji : j = i
      · subst hji
        have := hv' j
        simp only [unitVec, Pi.sub_apply, Pi.single_eq_same]
        omega
      · simp only [unitVec, Pi.sub_apply, Pi.single_eq_of_ne hji, sub_zero]
        exact hv' j

/-- The cardinality of the boundary (eq. `bulk:boundary-size`, tex 516-518):
`b_L = L³ - max(L - 2, 0)³`. -/
theorem cubAD_card_bdryCube (L : ℕ) :
    ((cubAD_bdryCube L).card : ℤ) = (L : ℤ) ^ 3 - (max ((L : ℤ) - 2) 0) ^ 3 := by
  set I : Finset Site := Fintype.piFinset fun _ ↦ Finset.Ico (1 : ℤ) ((L : ℤ) - 1) with hI
  have hIsub : I ⊆ cubAD_cube L := by
    intro v hv
    rw [hI, Fintype.mem_piFinset] at hv
    rw [cubAD_mem_cube]
    intro i
    have := Finset.mem_Ico.1 (hv i)
    omega
  have hB : cubAD_bdryCube L = cubAD_cube L \ I := by
    ext v
    simp only [cubAD_bdryCube, Finset.mem_filter, Finset.mem_sdiff, hI, Fintype.mem_piFinset,
      Finset.mem_Ico, not_forall]
    refine and_congr_right fun hv ↦ ?_
    have hv' := cubAD_mem_cube.1 hv
    refine exists_congr fun i ↦ ?_
    have := hv' i
    constructor
    · intro h h'
      omega
    · intro h
      by_contra h'
      exact h ⟨by omega, by omega⟩
  rw [hB, Finset.card_sdiff_of_subset hIsub, Nat.cast_sub (Finset.card_le_card hIsub),
    cubAD_cube, card_box_eq_prod, hI, Fintype.card_piFinset]
  simp only [Int.card_Ico, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  push_cast
  rw [Int.toNat_eq_max, show (L : ℤ) - 1 - 1 = L - 2 by ring]

/-! ### Translated cubes and tilings -/

/-- Distinct translated cubes are disjoint. -/
theorem cubAD_subcube_disjoint {L q : ℕ} {k k' : Fin 3 → Fin q} (h : k ≠ k') :
    Disjoint (cubAD_subcube L k) (cubAD_subcube L k') := by
  rw [Finset.disjoint_left]
  intro v hv hv'
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  have h1 := (cubAD_mem_subcube.1 hv) i
  have h2 := (cubAD_mem_subcube.1 hv') i
  have hne : (k i : ℕ) ≠ (k' i : ℕ) := fun h ↦ hi (Fin.ext h)
  have hL : (0 : ℤ) ≤ L := Nat.cast_nonneg L
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have hab : ((k i : ℕ) : ℤ) + 1 ≤ ((k' i : ℕ) : ℤ) := by exact_mod_cast hlt
    have : (L : ℤ) * ((k i : ℕ) : ℤ) + L ≤ (L : ℤ) * ((k' i : ℕ) : ℤ) := by nlinarith
    linarith [h1.2, h2.1]
  · have hab : ((k' i : ℕ) : ℤ) + 1 ≤ ((k i : ℕ) : ℤ) := by exact_mod_cast hlt
    have : (L : ℤ) * ((k' i : ℕ) : ℤ) + L ≤ (L : ℤ) * ((k i : ℕ) : ℤ) := by nlinarith
    linarith [h1.1, h2.2]

/-- The translated cubes `C_{L,k}`, `k ∈ {0, …, q-1}³`, cover `C_{qL}`; for `q = 2` this and
`cubAD_subcube_disjoint` say that `C_{2L}` is the disjoint union of its eight subcubes
(tex 530-533). -/
theorem cubAD_biUnion_subcube (L q : ℕ) :
    Finset.univ.biUnion (fun k : Fin 3 → Fin q ↦ cubAD_subcube L k) = cubAD_cube (q * L) := by
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  have hL : (0 : ℤ) ≤ L := Nat.cast_nonneg L
  constructor
  · rintro ⟨k, hk⟩
    rw [cubAD_mem_cube]
    intro i
    have := (cubAD_mem_subcube.1 hk) i
    have hki : ((k i : ℕ) : ℤ) + 1 ≤ q := by exact_mod_cast (k i).isLt
    have hk0 : (0 : ℤ) ≤ ((k i : ℕ) : ℤ) := Nat.cast_nonneg _
    push_cast
    constructor <;> nlinarith
  · intro hv
    have hv' := cubAD_mem_cube.1 hv
    have hqL : 0 < q * L := by
      have := hv' 0
      exact_mod_cast lt_of_le_of_lt this.1 this.2
    have hLpos : 0 < L := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hqL
    have hlt : ∀ i, (v i).toNat / L < q := fun i ↦ by
      rw [Nat.div_lt_iff_lt_mul hLpos]
      have h0 := hv' i
      have : ((v i).toNat : ℤ) < ((q * L : ℕ) : ℤ) := by
        rw [Int.toNat_of_nonneg h0.1]
        exact h0.2
      exact_mod_cast this
    refine ⟨fun i ↦ ⟨(v i).toNat / L, hlt i⟩, ?_⟩
    rw [cubAD_mem_subcube]
    intro i
    have h0 := hv' i
    have hvn : v i = ((v i).toNat : ℤ) := (Int.toNat_of_nonneg h0.1).symm
    have hdm : L * ((v i).toNat / L) + (v i).toNat % L = (v i).toNat := Nat.div_add_mod _ L
    have hmod : (v i).toNat % L < L := Nat.mod_lt _ hLpos
    have hdmZ : (L : ℤ) * (((v i).toNat / L : ℕ) : ℤ) + (((v i).toNat % L : ℕ) : ℤ) =
        ((v i).toNat : ℤ) := by exact_mod_cast hdm
    have hmodZ : (((v i).toNat % L : ℕ) : ℤ) < L := by exact_mod_cast hmod
    have hr0 : (0 : ℤ) ≤ (((v i).toNat % L : ℕ) : ℤ) := Nat.cast_nonneg _
    simp only
    constructor <;> linarith

/-- The tile edges lie in `C_N` when `qL ≤ N`. -/
theorem cubAD_tileEdges_subset {L q N : ℕ} (h : q * L ≤ N) :
    cubAD_tileEdges L q ⊆ latticeEdges (cubAD_cube N) := by
  intro e he
  simp only [cubAD_tileEdges, Finset.mem_biUnion, Finset.mem_univ, true_and] at he
  obtain ⟨k, hk⟩ := he
  refine latticeEdges_mono ?_ hk
  intro v hv
  have hv' : v ∈ cubAD_cube (q * L) := by
    rw [← cubAD_biUnion_subcube]
    exact Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, hv⟩
  rw [cubAD_mem_cube] at hv' ⊢
  intro i
  have hN : (((q * L : ℕ)) : ℤ) ≤ N := by exact_mod_cast h
  exact ⟨(hv' i).1, lt_of_lt_of_le (hv' i).2 hN⟩

/-- The directional polynomial of the tile edges is `(P^□_L)^{q³}`: the tiles are disjoint
translates of `C_L`. -/
theorem cubAD_rename_P_tileEdges (L q : ℕ) :
    MvPolynomial.rename cubAA_dir (cubAA_P (cubAD_tileEdges L q)) = cubAD_P L ^ (q ^ 3) := by
  have hfac : ∀ k : Fin 3 → Fin q, cubAA_P (latticeEdges (cubAD_subcube L k)) =
      MvPolynomial.rename (Sym2.map (· + cubAD_shift L k))
        (cubAA_P (latticeEdges (cubAD_cube L))) := by
    intro k
    rw [cubAD_subcube, cubAD_latticeEdges_image_add, ← cubAA_N_empty, ← cubAA_N_empty,
      ← Finset.image_empty (· + cubAD_shift L k)]
    exact cubAD_N_image _ ((add_left_injective _).injOn)
  rw [cubAD_tileEdges, cubAD_P_biUnion_sep Finset.univ (fun k ↦ cubAD_subcube L k)
      (fun k ↦ latticeEdges (cubAD_subcube L k))
      (fun k _ k' _ hkk' ↦ cubAD_subcube_disjoint hkk')
      (fun k _ ↦ cubAD_verts_latticeEdges_subset _), map_prod]
  simp only [hfac, MvPolynomial.rename_rename]
  have hcomp : ∀ k : Fin 3 → Fin q, cubAA_dir ∘ Sym2.map (· + cubAD_shift L k) = cubAA_dir :=
    fun k ↦ funext fun e ↦ cubAD_dir_map_add _ e
  simp only [hcomp, Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  rfl

/-- The tile edges have `q³ L²(L - 1)` edges in each direction. -/
theorem cubAD_card_tileEdges_dir (L q : ℕ) (i : Fin 3) :
    ((cubAD_tileEdges L q).filter fun e ↦ cubAA_dir e = i).card = q ^ 3 * (L ^ 2 * (L - 1)) := by
  rw [cubAD_tileEdges, Finset.filter_biUnion, Finset.card_biUnion]
  · have hterm : ∀ k : Fin 3 → Fin q,
        ((latticeEdges (cubAD_subcube L k)).filter fun e ↦ cubAA_dir e = i).card =
          L ^ 2 * (L - 1) := by
      intro k
      rw [cubAD_subcube, cubAD_latticeEdges_image_add, Finset.filter_image]
      simp only [cubAD_dir_map_add]
      rw [Finset.card_image_of_injective _ (Sym2.map.injective (add_left_injective _)),
        cubAD_card_latticeEdges_dir]
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      smul_eq_mul]
  · intro k _ k' _ hkk'
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e he he'
    have he1 := (Finset.mem_filter.1 he).1
    have he2 := (Finset.mem_filter.1 he').1
    obtain ⟨x, d, hx, -, rfl⟩ := cubAD_mem_latticeEdges.1 he1
    have hx' := (latticeEdges_valid _ _ he2).2 x (Sym2.mem_mk_left _ _)
    exact Finset.disjoint_left.1 (cubAD_subcube_disjoint hkk') hx hx'

end

end Ising3D
