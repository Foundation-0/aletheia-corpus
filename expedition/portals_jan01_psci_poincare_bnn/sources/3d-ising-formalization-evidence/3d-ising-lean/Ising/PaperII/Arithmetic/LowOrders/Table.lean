import Ising.PaperII.Arithmetic.LowOrders.Graph
import Ising.Shared.HighField.LatticeGas.MayerValuesMain

set_option autoImplicit false

/-!
# Paper II, stage P2V: the table of supports through order three and the support form of `G_3`

Source: `appendices/A-finite-lattice.tex`, l.305-367 (A.36 with Table `tab:third-shell`, A.37, A.40)
of the paper in `IsingNonDFinite_data/evidence/paper2_2026_12_16/source/`.

* `p2V_straight A`, `p2V_bent A`: `A` is a straight (collinear) path, respectively a bent path, on
  three sites of `ℤ³`; `p2V_three_kinds`: the connected sets of three sites are exactly these, and
  no set is of both kinds;
* `p2V_table_rows`, `p2V_table_weighted`, `p2V_table_classes` (A.36): the table of weights and
  placement counts; its last row counts the translation classes of the lattice;
* `p2V_check_two` (A.37): the support-by-support check of `G_1` and `G_2`;
* `p2V_path_placements`, `p2V_support_three` (A.40): the paths in the boxes, and
  `-G_3 = y⁹ - 3·6y⁸(1 - y) + (3 + 12)·3y⁷(1 - y)²`, equal to (eq:cubic-newton);
* `p2V_placements`, `p2V_H_support`: the same grouping for every box, `H_1`, `H_2`, `H_3` of
  `Q_{abc}` through the numbers of vertices, edges and paths of the box.

Translation classes are `p2J_classes 3 m` (stage J): the connected sets with at most `m` sites and
smallest coordinate zero on each axis.
-/

open Polynomial

namespace Ising3D

/-! ### The two kinds of path on three sites -/

/-- `A` is a straight path: three consecutive sites on a line parallel to an axis. -/
def p2V_straight (A : Finset Site) : Prop :=
  ∃ v ∈ A, ∃ i : Fin 3, A = {v, v + unitVec i, v + unitVec i + unitVec i}

/-- `A` is a bent path: a site `v` (the middle of the path) and two neighbours of `v` in two
different axis directions. -/
def p2V_bent (A : Finset Site) : Prop :=
  ∃ v ∈ A, ∃ i j : Fin 3, i ≠ j ∧ ∃ s ∈ ({1, -1} : Finset ℤ), ∃ r ∈ ({1, -1} : Finset ℤ),
    A = {v, v + s • unitVec i, v + r • unitVec j}

/-- Being a straight path is decidable. -/
instance p2V_straight_decidable : DecidablePred p2V_straight :=
  fun A ↦ inferInstanceAs (Decidable
    (∃ v ∈ A, ∃ i : Fin 3, A = {v, v + unitVec i, v + unitVec i + unitVec i}))

/-- Being a bent path is decidable. -/
instance p2V_bent_decidable : DecidablePred p2V_bent :=
  fun A ↦ inferInstanceAs (Decidable
    (∃ v ∈ A, ∃ i j : Fin 3, i ≠ j ∧ ∃ s ∈ ({1, -1} : Finset ℤ), ∃ r ∈ ({1, -1} : Finset ℤ),
      A = {v, v + s • unitVec i, v + r • unitVec j}))

/-- A path `i, j, k` in a graph is a connected set. -/
theorem p2V_conn_path {W : Type*} [DecidableEq W] (G : SimpleGraph W) (i j k : W)
    (hij : G.Adj i j) (hjk : G.Adj j k) : p2J_conn G {i, j, k} := by
  rw [p2J_conn_iff]
  have hi : i ∈ ({i, j, k} : Finset W) := by simp
  have hj : j ∈ ({i, j, k} : Finset W) := by simp
  have hk : k ∈ ({i, j, k} : Finset W) := by simp
  have key : ∀ u ∈ ({i, j, k} : Finset W),
      Relation.ReflTransGen (fun a b ↦ G.Adj a b ∧ b ∈ ({i, j, k} : Finset W)) u j ∧
        Relation.ReflTransGen (fun a b ↦ G.Adj a b ∧ b ∈ ({i, j, k} : Finset W)) j u := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact ⟨.single ⟨hij, hj⟩, .single ⟨hij.symm, hi⟩⟩
    · exact ⟨.refl, .refl⟩
    · exact ⟨.single ⟨hjk.symm, hj⟩, .single ⟨hjk, hk⟩⟩
  exact ⟨⟨i, hi⟩, fun u hu v hv ↦ (key u hu).1.trans (key v hv).2⟩

/-- The connected sets of two sites of `ℤ³` are the pairs of nearest neighbours. -/
theorem p2V_conn_two (A : Finset Site) :
    (p2J_conn (p2J_lat 3) A ∧ A.card = 2) ↔ ∃ v w, (p2J_lat 3).Adj v w ∧ A = {v, w} := by
  constructor
  · rintro ⟨hA, h2⟩
    obtain ⟨v, w, hvw, rfl⟩ := Finset.card_eq_two.1 h2
    obtain ⟨u, hu, hvu⟩ := p2J_conn_exists_adj hA (u := v) (v := w) (by simp) (by simp) hvw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact absurd hvu ((p2J_lat 3).loopless.irrefl _)
    · exact ⟨v, u, hvu, rfl⟩
  · rintro ⟨v, w, h, rfl⟩
    refine ⟨?_, Finset.card_pair h.ne⟩
    have h1 := p2V_conn_path (p2J_lat 3) v w v h h.symm
    rwa [show ({v, w, v} : Finset Site) = {v, w} by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto] at h1

/-- The nearest neighbours of a site `v` are `v + s e_a` with `s = ± 1`. -/
theorem p2V_adj_sign (v w : Site) : (p2J_lat 3).Adj v w ↔
    ∃ a : Fin 3, ∃ s ∈ ({1, -1} : Finset ℤ), w = v + s • unitVec a := by
  constructor
  · rintro ⟨a, h | h⟩
    · exact ⟨a, 1, by simp, by rw [one_smul]; exact h⟩
    · refine ⟨a, -1, by simp, ?_⟩
      rw [h, neg_one_smul]
      exact (add_neg_cancel_right w (unitVec a)).symm
  · rintro ⟨a, s, hs, rfl⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact ⟨a, Or.inl (by rw [one_smul]; rfl)⟩
    · refine ⟨a, Or.inr ?_⟩
      rw [neg_one_smul]
      exact (neg_add_cancel_right v (unitVec a)).symm

/-- **"Straight path" and "bent path"** (Table `tab:third-shell`): the connected sets of three sites
of the simple cubic lattice are the straight and the bent paths, and no set is both. -/
theorem p2V_three_kinds (A : Finset Site) :
    ((p2J_conn (p2J_lat 3) A ∧ A.card = 3) ↔ p2V_straight A ∨ p2V_bent A) ∧
      ¬(p2V_straight A ∧ p2V_bent A) := by
  have hu : ∀ a b : Fin 3, unitVec a b = if b = a then 1 else 0 := fun a b ↦ by
    rw [unitVec, Pi.single_apply]
  have hs0 : ∀ s ∈ ({1, -1} : Finset ℤ), s ≠ 0 := by decide
  constructor
  · constructor
    · rintro ⟨hA, h3⟩
      obtain ⟨i, j, k, rfl, -, -, hik, hij, hjk, -⟩ := p2J_three_path A hA h3
      obtain ⟨a, s, hs, rfl⟩ := (p2V_adj_sign j i).1 hij.symm
      obtain ⟨b, r, hr, rfl⟩ := (p2V_adj_sign j k).1 hjk
      by_cases hab : a = b
      · subst hab
        left
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs hr
        rcases hs with rfl | rfl <;> rcases hr with rfl | rfl
        · exact absurd rfl hik
        · refine ⟨j + (-1 : ℤ) • unitVec a, by simp, a, ?_⟩
          rw [neg_one_smul, one_smul, neg_add_cancel_right]
          ext x
          simp only [Finset.mem_insert, Finset.mem_singleton]
          tauto
        · refine ⟨j + (-1 : ℤ) • unitVec a, by simp, a, ?_⟩
          rw [neg_one_smul, one_smul, neg_add_cancel_right]
        · exact absurd rfl hik
      · right
        refine ⟨j, by simp, a, b, hab, s, hs, r, hr, ?_⟩
        ext x
        simp only [Finset.mem_insert, Finset.mem_singleton]
        tauto
    · rintro (⟨v, -, i, rfl⟩ | ⟨v, -, i, j, hij, s, hs, r, hr, rfl⟩)
      · refine ⟨p2V_conn_path _ _ _ _ ⟨i, Or.inl rfl⟩ ⟨i, Or.inl rfl⟩, ?_⟩
        refine Finset.card_eq_three.2 ⟨_, _, _, ?_, ?_, ?_, rfl⟩ <;> intro h <;>
          have h1 := congrFun h i <;> simp only [Pi.add_apply, hu, ↓reduceIte] at h1 <;> omega
      · have h1 := p2V_conn_path (p2J_lat 3) (v + s • unitVec i) v (v + r • unitVec j)
          ((p2V_adj_sign _ _).2 ⟨i, s, hs, rfl⟩).symm ((p2V_adj_sign _ _).2 ⟨j, r, hr, rfl⟩)
        rw [Finset.insert_comm] at h1
        refine ⟨h1, Finset.card_eq_three.2 ⟨_, _, _, ?_, ?_, ?_, rfl⟩⟩ <;> intro h
        · have h2 := congrFun h i
          simp [hu, hs0 s hs] at h2
        · have h2 := congrFun h j
          simp [hu, hs0 r hr] at h2
        · have h2 := congrFun h i
          simp [hu, hij, hs0 s hs] at h2
  · rintro ⟨⟨v, -, l, h1⟩, w, -, i, j, hij, s, hs, r, hr, h2⟩
    have key : ∀ x ∈ A, ∀ m : Fin 3, m ≠ l → x m = v m := by
      intro x hx m hm
      rw [h1] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> simp [hu, hm]
    have hl : ∀ (a : Fin 3) (z : ℤ), z ≠ 0 → w + z • unitVec a ∈ A → a = l := by
      intro a z hz hmem
      by_contra hne
      have e1 := key _ hmem a hne
      have e2 := key w (by rw [h2]; simp) a hne
      rw [← e2] at e1
      simp [hu, hz] at e1
    exact hij ((hl i s (hs0 s hs) (by rw [h2]; simp)).trans
      (hl j r (hs0 r hr) (by rw [h2]; simp)).symm)

/-! ### The table (A.36) -/

/-- The number of straight paths in the finite set `V`. -/
def p2V_numStraight (V : Finset Site) : ℕ := (V.powerset.filter p2V_straight).card

/-- The number of bent paths in the finite set `V`. -/
def p2V_numBent (V : Finset Site) : ℕ := (V.powerset.filter p2V_bent).card

/-- **A.36, the rows of Table `tab:third-shell`**: the boxes of the cutoff `N = 3`, their weights
`ω_{abc}`, and their numbers of vertices, edges, straight paths and bent paths. -/
theorem p2V_table_rows :
    p2J_shellBoxes 3 = {(1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 2)} ∧
    (p2J_omega 3 1 1 1 = 10 ∧ (box ![1, 1, 1]).card = 1 ∧ (bonds (box ![1, 1, 1])).card = 0 ∧
      p2V_numStraight (box ![1, 1, 1]) = 0 ∧ p2V_numBent (box ![1, 1, 1]) = 0) ∧
    (p2J_omega 3 1 1 2 = -15 ∧ (box ![1, 1, 2]).card = 2 ∧ (bonds (box ![1, 1, 2])).card = 1 ∧
      p2V_numStraight (box ![1, 1, 2]) = 0 ∧ p2V_numBent (box ![1, 1, 2]) = 0) ∧
    (p2J_omega 3 1 1 3 = 3 ∧ (box ![1, 1, 3]).card = 3 ∧ (bonds (box ![1, 1, 3])).card = 2 ∧
      p2V_numStraight (box ![1, 1, 3]) = 1 ∧ p2V_numBent (box ![1, 1, 3]) = 0) ∧
    (p2J_omega 3 1 2 2 = 3 ∧ (box ![1, 2, 2]).card = 4 ∧ (bonds (box ![1, 2, 2])).card = 4 ∧
      p2V_numStraight (box ![1, 2, 2]) = 0 ∧ p2V_numBent (box ![1, 2, 2]) = 4) := by
  decide +kernel

/-- **A.36, the last row of Table `tab:third-shell`** ("Weighted sum"): the sums over the boxes of
`ω_{abc}` times the numbers of vertices, edges, straight and bent paths are `1, 3, 3, 12`. -/
theorem p2V_table_weighted :
    ∑ p ∈ p2J_shellBoxes 3, p2J_omega 3 p.1 p.2.1 p.2.2 * (box ![p.1, p.2.1, p.2.2]).card = 1 ∧
    ∑ p ∈ p2J_shellBoxes 3,
      p2J_omega 3 p.1 p.2.1 p.2.2 * (bonds (box ![p.1, p.2.1, p.2.2])).card = 3 ∧
    ∑ p ∈ p2J_shellBoxes 3,
      p2J_omega 3 p.1 p.2.1 p.2.2 * p2V_numStraight (box ![p.1, p.2.1, p.2.2]) = 3 ∧
    ∑ p ∈ p2J_shellBoxes 3,
      p2J_omega 3 p.1 p.2.1 p.2.2 * p2V_numBent (box ![p.1, p.2.1, p.2.2]) = 12 := by
  decide +kernel

/-- The sets of `k` sites of the cube `{0, …, m - 1}³` with smallest coordinate zero on every
axis. -/
def p2V_rootedSets (m k : ℕ) : Finset (Finset Site) :=
  ((Fintype.piFinset fun _ : Fin 3 ↦ Finset.Ico (0 : ℤ) m).powersetCard k).filter
    fun A ↦ ∀ i, ∃ v ∈ A, v i = 0

/-- The translation classes of connected sets with `k ≤ m` sites, `k ≥ 1`, which have a property
`P`, as a subset of the finite list `p2V_rootedSets m k`. -/
theorem p2V_classes_filter (m k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) (P R : Finset Site → Prop)
    [DecidablePred P] [DecidablePred R]
    (h : ∀ A, (p2J_conn (p2J_lat 3) A ∧ P A) ↔ (A.card = k ∧ R A)) :
    (p2J_classes 3 m).filter P = (p2V_rootedSets m k).filter R := by
  classical
  ext A
  rw [p2J_classes, p2V_rootedSets, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter,
    Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨h1, -, -, h4, h5⟩, h6⟩
    obtain ⟨h7, h8⟩ := (h A).1 ⟨h5, h6⟩
    exact ⟨⟨⟨h1, h7⟩, h4⟩, h8⟩
  · rintro ⟨⟨⟨h1, h7⟩, h4⟩, h8⟩
    obtain ⟨h5, h6⟩ := (h A).2 ⟨h7, h8⟩
    exact ⟨⟨h1, by omega, by omega, h4, h5⟩, h6⟩

/-- The translation classes of single sites. -/
theorem p2V_classes_one (m : ℕ) (hm : 1 ≤ m) :
    (p2J_classes 3 m).filter (fun A ↦ A.card = 1) = p2V_rootedSets m 1 := by
  rw [p2V_classes_filter m 1 le_rfl hm (fun A ↦ A.card = 1) (fun _ ↦ True) fun A ↦ ?_,
    Finset.filter_true]
  refine ⟨fun h ↦ ⟨h.2, trivial⟩, fun h ↦ ⟨?_, h.1⟩⟩
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 h.1
  exact p2J_conn_singleton _ v

/-- The translation classes of pairs of neighbours. -/
theorem p2V_classes_two (m : ℕ) (hm : 2 ≤ m) :
    (p2J_classes 3 m).filter (fun A ↦ A.card = 2) =
      (p2V_rootedSets m 2).filter fun A ↦ ∃ v ∈ A, ∃ w ∈ A, (p2J_lat 3).Adj v w := by
  refine p2V_classes_filter m 2 (by norm_num) hm _ _ fun A ↦ ?_
  constructor
  · rintro h
    obtain ⟨v, w, hvw, rfl⟩ := (p2V_conn_two A).1 h
    exact ⟨h.2, v, by simp, w, by simp, hvw⟩
  · rintro ⟨h6, v, hv, w, hw, hvw⟩
    refine (p2V_conn_two A).2 ⟨v, w, hvw, (Finset.eq_of_subset_of_card_le ?_ ?_).symm⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hv
      · exact hw
    · rw [Finset.card_pair hvw.ne, h6]

/-- The translation classes of straight paths are `{0, e_i, 2e_i}`, `i = 1, 2, 3`. -/
theorem p2V_card_straight : ((p2J_classes 3 3).filter p2V_straight).card = 3 := by
  have h : (p2J_classes 3 3).filter p2V_straight =
      Finset.univ.image fun i : Fin 3 ↦ ({0, unitVec i, unitVec i + unitVec i} : Finset Site) := by
    have hu : ∀ a b : Fin 3, unitVec a b = if b = a then 1 else 0 := fun a b ↦ by
      rw [unitVec, Pi.single_apply]
    ext A
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hA, v, hv, i, rfl⟩
      refine ⟨i, ?_⟩
      obtain ⟨-, -, hlo⟩ := p2J_mem_classes.1 hA
      have hv0 : v = 0 := by
        funext m
        have h1 := p2J_lo_le hv m
        rw [hlo m] at h1
        obtain ⟨x, hx, hx0⟩ := p2J_exists_lo ⟨v, hv⟩ m
        rw [hlo m] at hx0
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hx0
        · simp only [Pi.add_apply, hu] at hx0
          split_ifs at hx0
          · omega
          · rw [Pi.zero_apply]; omega
        · simp only [Pi.add_apply, hu] at hx0
          split_ifs at hx0
          · omega
          · rw [Pi.zero_apply]; omega
      rw [hv0, zero_add]
    · rintro ⟨i, rfl⟩
      have hst : p2V_straight {0, unitVec i, unitVec i + unitVec i} :=
        ⟨0, by simp, i, by rw [zero_add]⟩
      obtain ⟨hc, h3⟩ := (p2V_three_kinds _).1.2 (Or.inl hst)
      refine ⟨p2J_mem_classes.2 ⟨hc, h3.le, fun m ↦ ?_⟩, hst⟩
      have h1 := p2J_lo_le (A := {0, unitVec i, unitVec i + unitVec i}) (v := 0) (by simp) m
      obtain ⟨x, hx, hx0⟩ := p2J_exists_lo (A := {0, unitVec i, unitVec i + unitVec i})
        ⟨0, by simp⟩ m
      rw [← hx0] at h1 ⊢
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Pi.zero_apply] at h1
      rcases hx with rfl | rfl | rfl
      · rfl
      · rw [hu] at h1 ⊢
        split_ifs at h1 ⊢ <;> omega
      · simp only [Pi.add_apply, hu] at h1 ⊢
        split_ifs at h1 ⊢ <;> omega
  rw [h]
  decide +kernel

/-- A set of three sites of `ℤ³` is connected if and only if it has two internal edges. -/
theorem p2V_conn_three (A : Finset Site) :
    (p2J_conn (p2J_lat 3) A ∧ A.card = 3) ↔ (A.card = 3 ∧ (bonds A).card = 2) := by
  have hb : (bonds A).card = p2B_edgesIn (p2J_lat 3) A := (p2J_edgesIn_lat A).symm
  rw [hb]
  constructor
  · rintro ⟨hA, h3⟩
    obtain ⟨i, j, k, rfl, -, -, hik, hij, hjk, hn⟩ := p2J_three_path A hA h3
    exact ⟨h3, p2V_edgesIn_path _ i j k hik hij hjk hn⟩
  · rintro ⟨h3, h2⟩
    refine ⟨?_, h3⟩
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.1 h3
    rw [p2V_edgesIn_insert _ x {y, z} (by simp [hxy, hxz]), p2V_edgesIn_pair _ y z hyz,
      Finset.card_filter, Finset.sum_pair hyz] at h2
    by_cases h1 : (p2J_lat 3).Adj x y <;> by_cases h4 : (p2J_lat 3).Adj x z <;>
      by_cases h5 : (p2J_lat 3).Adj y z <;> simp only [h1, h4, h5, ↓reduceIte] at h2
    · exact p2V_conn_path _ x y z h1 h5
    · have h := p2V_conn_path _ y x z h1.symm h4
      rwa [Finset.insert_comm] at h
    · exact p2V_conn_path _ x y z h1 h5
    all_goals first
      | omega
      | (have h := p2V_conn_path _ x z y h4 h5.symm
         rwa [Finset.pair_comm z y] at h)

/-- There are fifteen translation classes of connected sets with three sites (the library's
kernel-checked enumeration `mayerValues_card_paths`). -/
theorem p2V_card_three : ((p2J_classes 3 3).filter fun A ↦ A.card = 3).card = 3 + 12 := by
  rw [p2V_classes_filter 3 3 (by norm_num) le_rfl (fun A ↦ A.card = 3)
    (fun A ↦ (bonds A).card = 2) p2V_conn_three]
  exact mayerValues_card_paths

/-- The translation classes of bent paths: the connected sets of three sites that are not
straight. -/
theorem p2V_card_bent : ((p2J_classes 3 3).filter p2V_bent).card = 12 := by
  have hsb : ((p2J_classes 3 3).filter fun A ↦ A.card = 3) =
      (p2J_classes 3 3).filter p2V_straight ∪ (p2J_classes 3 3).filter p2V_bent := by
    rw [← Finset.filter_or]
    refine Finset.filter_congr fun A hA ↦ ?_
    have h5 := (p2J_mem_classes.1 hA).1
    exact ⟨fun h ↦ (p2V_three_kinds A).1.1 ⟨h5, h⟩, fun h ↦ ((p2V_three_kinds A).1.2 h).2⟩
  have h := p2V_card_three
  rw [hsb, Finset.card_union_of_disjoint, p2V_card_straight] at h
  · omega
  · rw [Finset.disjoint_filter]
    exact fun A _ h1 h2 ↦ (p2V_three_kinds A).2 ⟨h1, h2⟩

/-- **A.36, caption of Table `tab:third-shell`**: "The last row counts translation classes on the
simple cubic lattice": there are `1`, `3`, `3` and `12` translation classes of connected sets with
one site, with two sites, of straight paths and of bent paths; with at most two sites the first two
numbers are the same. -/
theorem p2V_table_classes :
    ((p2J_classes 3 3).filter fun A ↦ A.card = 1).card = 1 ∧
    ((p2J_classes 3 3).filter fun A ↦ A.card = 2).card = 3 ∧
    ((p2J_classes 3 3).filter p2V_straight).card = 3 ∧
    ((p2J_classes 3 3).filter p2V_bent).card = 12 ∧
    ((p2J_classes 3 3).filter fun A ↦ A.card = 3).card = 3 + 12 ∧
    ((p2J_classes 3 2).filter fun A ↦ A.card = 1).card = 1 ∧
    ((p2J_classes 3 2).filter fun A ↦ A.card = 2).card = 3 := by
  refine ⟨?_, ?_, p2V_card_straight, p2V_card_bent, p2V_card_three, ?_, ?_⟩
  · rw [p2V_classes_one 3 (by norm_num)]
    decide +kernel
  · rw [p2V_classes_two 3 (by norm_num)]
    decide +kernel
  · rw [p2V_classes_one 2 (by norm_num)]
    decide +kernel
  · rw [p2V_classes_two 2 le_rfl]
    decide +kernel

/-! ### The support-by-support checks (A.37, A.40) -/

/-- The value of `U_m` on a connected set with at most `m ≤ 3` sites of `ℤ³` only depends on the
number of sites (stated for `m = 3`; "both kinds of path" have the same contribution). -/
theorem p2V_U_three (A : Finset Site) (hA : p2J_conn (p2J_lat 3) A) :
    (A.card = 1 → p2J_U (p2J_wt (p2J_lat 3)) 3 A = X ^ 9) ∧
      (A.card = 2 → p2J_U (p2J_wt (p2J_lat 3)) 3 A = -6 * X ^ 8 * (1 - X)) ∧
      (A.card = 3 → p2J_U (p2J_wt (p2J_lat 3)) 3 A = 3 * X ^ 7 * (1 - X) ^ 2) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 h
    exact (p2V_vertex _ v).2.2
  · obtain ⟨v, w, hvw, rfl⟩ := (p2V_conn_two A).1 ⟨hA, h⟩
    exact p2V_U_edge_three _ v w hvw
  · obtain ⟨i, j, k, rfl, -, -, hik, hij, hjk, hn⟩ := p2J_three_path A hA h
    exact p2V_U_path_three _ i j k hik hij hjk hn

/-- The values of `U_1` and `U_2` on connected sets of `ℤ³`. -/
theorem p2V_U_two (A : Finset Site) (hA : p2J_conn (p2J_lat 3) A) :
    (A.card = 1 → p2J_U (p2J_wt (p2J_lat 3)) 1 A = X ^ 3 ∧
      p2J_U (p2J_wt (p2J_lat 3)) 2 A = -X ^ 6) ∧
      (A.card = 2 → p2J_U (p2J_wt (p2J_lat 3)) 2 A = 2 * X ^ 5 * (1 - X)) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 h
    exact ⟨(p2V_vertex _ v).1, (p2V_vertex _ v).2.1⟩
  · obtain ⟨v, w, hvw, rfl⟩ := (p2V_conn_two A).1 ⟨hA, h⟩
    exact (p2V_pair_edge _ v w hvw).2

/-- Grouping a sum over a family of sets with one, two or three elements by the number of
elements. -/
theorem p2V_sum_by_card {M : Type*} [AddCommMonoid M] (F : Finset (Finset Site))
    (hF : ∀ A ∈ F, 1 ≤ A.card ∧ A.card ≤ 3) (f : Finset Site → M) (a b c : M)
    (h1 : ∀ A ∈ F, A.card = 1 → f A = a) (h2 : ∀ A ∈ F, A.card = 2 → f A = b)
    (h3 : ∀ A ∈ F, A.card = 3 → f A = c) :
    ∑ A ∈ F, f A = (F.filter fun A ↦ A.card = 1).card • a +
      (F.filter fun A ↦ A.card = 2).card • b + (F.filter fun A ↦ A.card = 3).card • c := by
  have h : ∀ A ∈ F, f A = (if A.card = 1 then a else 0) + (if A.card = 2 then b else 0) +
      if A.card = 3 then c else 0 := by
    intro A hA
    obtain ⟨hl, hu⟩ := hF A hA
    have h4 : A.card = 1 ∨ A.card = 2 ∨ A.card = 3 := by omega
    rcases h4 with h | h | h
    · rw [h1 A hA h]; simp [h]
    · rw [h2 A hA h]; simp [h]
    · rw [h3 A hA h]; simp [h]
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const,
    Finset.sum_const, Finset.sum_const]

/-- **A.37** (l.325-338), the check of `G_1` and `G_2` support by support. From
Table `tab:third-shell` the weighted vertex and edge counts are `10 - 15·2 + 3·3 + 3·4 = 1` and
`-15 + 3·2 + 3·4 = 3`; they are the numbers of translation classes. "Hence `G_1 = -y³` and
`G_2 = y⁶ - 3·2y⁵(1 - y)`, in agreement with the cutoff `N = 2`" (`p2V_shell_two`). The
contributions of the single supports are `p2V_vertex`, `p2V_pair_apart`, `p2V_pair_edge`. -/
theorem p2V_check_two :
    ((10 - 15 * 2 + 3 * 3 + 3 * 4 : ℤ) = 1 ∧
        ∑ p ∈ p2J_shellBoxes 3, p2J_omega 3 p.1 p.2.1 p.2.2 * (box ![p.1, p.2.1, p.2.2]).card =
          10 - 15 * 2 + 3 * 3 + 3 * 4 ∧
        ((p2J_classes 3 2).filter fun A ↦ A.card = 1).card = 1) ∧
      ((-15 + 3 * 2 + 3 * 4 : ℤ) = 3 ∧
        ∑ p ∈ p2J_shellBoxes 3,
          p2J_omega 3 p.1 p.2.1 p.2.2 * (bonds (box ![p.1, p.2.1, p.2.2])).card =
            -15 + 3 * 2 + 3 * 4 ∧
        ((p2J_classes 3 2).filter fun A ↦ A.card = 2).card = 3) ∧
      exAE_q 1 = -X ^ 3 ∧
      exAE_q 2 = X ^ 6 - 3 * (2 * X ^ 5 * (1 - X)) ∧
      (X ^ 6 - 3 * (2 * X ^ 5 * (1 - X)) : ℤ[X]) = 7 * X ^ 6 - 6 * X ^ 5 := by
  obtain ⟨-, -, -, -, -, c1, c2⟩ := p2V_table_classes
  obtain ⟨w1, w2, -, -⟩ := p2V_table_weighted
  have hone : ((p2J_classes 3 1).filter fun A ↦ A.card = 1).card = 1 := by
    rw [p2V_classes_one 1 le_rfl]
    decide +kernel
  have g1 : exAE_q 1 = -X ^ 3 := by
    have h := p2J_stable 1 le_rfl
    rw [p2V_sum_by_card (p2J_classes 3 1) (fun A hA ↦ ?_) _ (X ^ 3) 0 0 ?_ ?_ ?_, hone,
      smul_zero, smul_zero, add_zero, add_zero, one_smul] at h
    · rw [← h, neg_neg]
    · intro A hA h1
      exact ((p2V_U_two A (p2J_mem_classes.1 hA).1).1 h1).1
    · intro A hA h1
      have := (p2J_mem_classes.1 hA).2.1
      omega
    · intro A hA h1
      have := (p2J_mem_classes.1 hA).2.1
      omega
    · obtain ⟨h1, h2, -⟩ := p2J_mem_classes.1 hA
      exact ⟨p2J_conn_card_pos h1, h2.trans (by norm_num)⟩
  have g2 : exAE_q 2 = X ^ 6 - 3 * (2 * X ^ 5 * (1 - X)) := by
    have h := p2J_stable 2 (by norm_num)
    rw [p2V_sum_by_card (p2J_classes 3 2) (fun A hA ↦ ?_) _ (-X ^ 6) (2 * X ^ 5 * (1 - X)) 0
      ?_ ?_ ?_, c1, c2, smul_zero, add_zero, one_smul, nsmul_eq_mul] at h
    · rw [← neg_neg (exAE_q 2), h]
      push_cast
      ring
    · intro A hA h1
      exact ((p2V_U_two A (p2J_mem_classes.1 hA).1).1 h1).2
    · intro A hA h1
      exact (p2V_U_two A (p2J_mem_classes.1 hA).1).2 h1
    · intro A hA h1
      have := (p2J_mem_classes.1 hA).2.1
      omega
    · obtain ⟨h1, h2, -⟩ := p2J_mem_classes.1 hA
      exact ⟨p2J_conn_card_pos h1, h2.trans (by norm_num)⟩
  refine ⟨⟨by norm_num, w1.trans (by norm_num), c1⟩, ⟨by norm_num, w2.trans (by norm_num), c2⟩,
    g1, g2, by ring⟩

/-- **A.40** (l.361-364): "The three-vertex box contains one straight path. Deleting any corner of
the square leaves a bent path. The three orientations of each box thus give `3` straight and `12`
bent paths per vertex." -/
theorem p2V_path_placements :
    p2V_straight (box ![1, 1, 3]) ∧ p2V_numStraight (box ![1, 1, 3]) = 1 ∧
      (box ![1, 2, 2]).card = 4 ∧ (∀ v ∈ box ![1, 2, 2], p2V_bent ((box ![1, 2, 2]).erase v)) ∧
      p2V_numBent (box ![1, 2, 2]) = 4 ∧
      p2J_nu 1 1 3 * p2V_numStraight (box ![1, 1, 3]) = 3 ∧
      p2J_nu 1 2 2 * p2V_numBent (box ![1, 2, 2]) = 12 ∧
      ((p2J_classes 3 3).filter p2V_straight).card = 3 ∧
      ((p2J_classes 3 3).filter p2V_bent).card = 12 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, p2V_card_straight, p2V_card_bent⟩

/-- **A.40** (l.364-367): "Summing the vertex, edge and path contributions gives
`-G_3 = y⁹ - 3·6y⁸(1 - y) + (3 + 12)·3y⁷(1 - y)²`, which reproduces (eq:cubic-newton)". The
contributions are `p2V_vertex`, `p2V_U_edge_three`, `p2V_U_path_three`, summed over the translation
classes (eq:stable); the second clause is the comparison with the shell sum `p2V_shell_three`. -/
theorem p2V_support_three :
    -exAE_q 3 = X ^ 9 - 3 * (6 * X ^ 8 * (1 - X)) + (3 + 12) * (3 * X ^ 7 * (1 - X) ^ 2) ∧
      (-(X ^ 9 - 3 * (6 * X ^ 8 * (1 - X)) + (3 + 12) * (3 * X ^ 7 * (1 - X) ^ 2)) : ℤ[X]) =
        -45 * X ^ 7 + 108 * X ^ 8 - 64 * X ^ 9 := by
  obtain ⟨c1, c2, -, -, c3, -, -⟩ := p2V_table_classes
  refine ⟨?_, by ring⟩
  rw [p2J_stable 3 (by norm_num), p2V_sum_by_card (p2J_classes 3 3) (fun A hA ↦ ?_) _ (X ^ 9)
    (-6 * X ^ 8 * (1 - X)) (3 * X ^ 7 * (1 - X) ^ 2) ?_ ?_ ?_, c1, c2, c3, one_smul, nsmul_eq_mul,
    nsmul_eq_mul]
  · push_cast
    ring
  · exact fun A hA ↦ (p2V_U_three A (p2J_mem_classes.1 hA).1).1
  · exact fun A hA ↦ (p2V_U_three A (p2J_mem_classes.1 hA).1).2.1
  · exact fun A hA ↦ (p2V_U_three A (p2J_mem_classes.1 hA).1).2.2
  · obtain ⟨h1, h2, -⟩ := p2J_mem_classes.1 hA
    exact ⟨p2J_conn_card_pos h1, h2⟩

/-! ### The same grouping for every box -/

open Classical in
/-- The placements of connected supports in a finite set `V ⊆ ℤ³` counted by Table
`tab:third-shell`: the connected subsets with one site are the vertices, those with two sites are
the edges, and those with three sites are the straight and the bent paths. -/
theorem p2V_placements (V : Finset Site) :
    (V.powerset.filter fun A ↦ p2J_conn (p2J_lat 3) A ∧ A.card = 1).card = V.card ∧
      (V.powerset.filter fun A ↦ p2J_conn (p2J_lat 3) A ∧ A.card = 2).card = (bonds V).card ∧
      (V.powerset.filter fun A ↦ p2J_conn (p2J_lat 3) A ∧ A.card = 3).card =
        p2V_numStraight V + p2V_numBent V := by
  refine ⟨?_, ?_, ?_⟩
  · have h : (V.powerset.filter fun A ↦ p2J_conn (p2J_lat 3) A ∧ A.card = 1) =
        V.powersetCard 1 := by
      ext A
      rw [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
      refine ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, ?_, h.2⟩⟩
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 h.2
      exact p2J_conn_singleton _ v
    rw [h, Finset.card_powersetCard, Nat.choose_one_right]
  · symm
    have hsum : ∀ (x : Site) (a : Fin 3), ∑ l, (x + unitVec a) l = ∑ l, x l + 1 := by
      intro x a
      simp [unitVec, Finset.sum_add_distrib]
    refine Finset.card_bij (fun b _ ↦ {b.1, b.1 + unitVec b.2}) ?_ ?_ ?_
    · rintro ⟨x, a⟩ hb
      rw [mem_bonds_iff] at hb
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨?_, (p2V_conn_two _).2 ⟨x, x + unitVec a, ⟨a, Or.inl rfl⟩, rfl⟩⟩
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hb.1
      · exact hb.2
    · rintro ⟨x, a⟩ - ⟨y, b⟩ - h
      dsimp only at h
      have h1 : x ∈ ({y, y + unitVec b} : Finset Site) := by rw [← h]; simp
      have h2 : x + unitVec a ∈ ({y, y + unitVec b} : Finset Site) := by rw [← h]; simp
      have hx := hsum x a
      have hy := hsum y b
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      have hxy : x = y := by
        rcases h1 with h1 | h1
        · exact h1
        · rcases h2 with h2 | h2
          · rw [h2] at hx
            rw [← h1] at hy
            omega
          · rw [h2, ← h1] at hx
            omega
      subst hxy
      have hab : x + unitVec a = x + unitVec b := by
        rcases h2 with h2 | h2
        · rw [h2] at hx
          omega
        · exact h2
      have h3 := congrFun (add_left_cancel hab) a
      simp only [unitVec, Pi.single_apply] at h3
      by_cases hne : a = b
      · rw [hne]
      · simp [hne] at h3
    · intro A hA
      rw [Finset.mem_filter, Finset.mem_powerset] at hA
      obtain ⟨v, w, ⟨a, h | h⟩, rfl⟩ := (p2V_conn_two A).1 hA.2
      · refine ⟨(v, a), mem_bonds_iff.2 ⟨hA.1 (by simp), ?_⟩, ?_⟩
        · exact hA.1 (by rw [h]; simp [unitVec])
        · rw [h]; rfl
      · refine ⟨(w, a), mem_bonds_iff.2 ⟨hA.1 (by simp), ?_⟩, ?_⟩
        · exact hA.1 (by rw [h]; simp [unitVec])
        · rw [h, Finset.pair_comm]; rfl
  · rw [p2V_numStraight, p2V_numBent, ← Finset.card_union_of_disjoint, ← Finset.filter_or]
    · congr 1
      exact Finset.filter_congr fun A _ ↦ (p2V_three_kinds A).1
    · rw [Finset.disjoint_filter]
      exact fun A _ h1 h2 ↦ (p2V_three_kinds A).2 ⟨h1, h2⟩

/-- **A.37, A.40, the grouping "by support as in (eq:placement)" in one box**: for every box,
`H_{abc,1} = n_v y³`, `H_{abc,2} = -n_v y⁶ + n_e 2y⁵(1 - y)` and
`H_{abc,3} = n_v y⁹ - n_e 6y⁸(1 - y) + (n_s + n_b) 3y⁷(1 - y)²`, with the numbers `n_v`, `n_e`,
`n_s`, `n_b` of vertices, edges, straight and bent paths of Table `tab:third-shell`. -/
theorem p2V_H_support (a b c : ℕ) :
    p2B_H (p2J_Qbox a b c) 1 = ((box ![a, b, c]).card : ℤ[X]) * X ^ 3 ∧
      p2B_H (p2J_Qbox a b c) 2 = ((box ![a, b, c]).card : ℤ[X]) * -X ^ 6 +
        ((bonds (box ![a, b, c])).card : ℤ[X]) * (2 * X ^ 5 * (1 - X)) ∧
      p2B_H (p2J_Qbox a b c) 3 = ((box ![a, b, c]).card : ℤ[X]) * X ^ 9 +
        ((bonds (box ![a, b, c])).card : ℤ[X]) * (-6 * X ^ 8 * (1 - X)) +
        ((p2V_numStraight (box ![a, b, c]) + p2V_numBent (box ![a, b, c]) : ℕ) : ℤ[X]) *
          (3 * X ^ 7 * (1 - X) ^ 2) := by
  classical
  obtain ⟨n1, n2, n3⟩ := p2V_placements (box ![a, b, c])
  have hF : ∀ m ≤ 3, ∀ A ∈ (box ![a, b, c]).powerset.filter
      (fun A ↦ p2J_conn (p2J_lat 3) A ∧ 1 ≤ A.card ∧ A.card ≤ m),
      p2J_conn (p2J_lat 3) A ∧ 1 ≤ A.card ∧ A.card ≤ m := fun m _ A hA ↦
    (Finset.mem_filter.1 hA).2
  have hcount : ∀ m k, 1 ≤ k → k ≤ m → (((box ![a, b, c]).powerset.filter
      (fun A ↦ p2J_conn (p2J_lat 3) A ∧ 1 ≤ A.card ∧ A.card ≤ m)).filter
        fun A ↦ A.card = k).card = ((box ![a, b, c]).powerset.filter fun A ↦
          p2J_conn (p2J_lat 3) A ∧ A.card = k).card := by
    intro m k hk hkm
    rw [Finset.filter_filter]
    congr 1
    refine Finset.filter_congr fun A _ ↦ ?_
    constructor
    · exact fun h ↦ ⟨h.1.1, h.2⟩
    · exact fun h ↦ ⟨⟨h.1, by omega, by omega⟩, h.2⟩
  refine ⟨?_, ?_, ?_⟩
  · refine (p2J_H_box a b c 1).trans ((p2V_sum_by_card _ (fun A hA ↦ ?_) _ (X ^ 3) 0 0
      (fun A hA h1 ↦ ?_) (fun A hA h1 ↦ ?_) fun A hA h1 ↦ ?_).trans ?_)
    · obtain ⟨-, h2, h3⟩ := hF 1 (by norm_num) A hA
      exact ⟨h2, by omega⟩
    · exact ((p2V_U_two A (hF 1 (by norm_num) A hA).1).1 h1).1
    · have := (hF 1 (by norm_num) A hA).2.2
      omega
    · have := (hF 1 (by norm_num) A hA).2.2
      omega
    · rw [hcount 1 1 le_rfl le_rfl, n1, smul_zero, smul_zero, add_zero, add_zero, nsmul_eq_mul]
  · refine (p2J_H_box a b c 2).trans ((p2V_sum_by_card _ (fun A hA ↦ ?_) _ (-X ^ 6)
      (2 * X ^ 5 * (1 - X)) 0 (fun A hA h1 ↦ ?_) (fun A hA h1 ↦ ?_) fun A hA h1 ↦ ?_).trans ?_)
    · obtain ⟨-, h2, h3⟩ := hF 2 (by norm_num) A hA
      exact ⟨h2, by omega⟩
    · exact ((p2V_U_two A (hF 2 (by norm_num) A hA).1).1 h1).2
    · exact (p2V_U_two A (hF 2 (by norm_num) A hA).1).2 h1
    · have := (hF 2 (by norm_num) A hA).2.2
      omega
    · rw [hcount 2 1 le_rfl (by norm_num), hcount 2 2 (by norm_num) le_rfl, n1, n2, smul_zero,
        add_zero, nsmul_eq_mul, nsmul_eq_mul]
  · refine (p2J_H_box a b c 3).trans ((p2V_sum_by_card _ (fun A hA ↦ (hF 3 le_rfl A hA).2) _
      (X ^ 9) (-6 * X ^ 8 * (1 - X)) (3 * X ^ 7 * (1 - X) ^ 2)
      (fun A hA ↦ (p2V_U_three A (hF 3 le_rfl A hA).1).1)
      (fun A hA ↦ (p2V_U_three A (hF 3 le_rfl A hA).1).2.1)
      fun A hA ↦ (p2V_U_three A (hF 3 le_rfl A hA).1).2.2).trans ?_)
    rw [hcount 3 1 le_rfl (by norm_num), hcount 3 2 (by norm_num) (by norm_num),
      hcount 3 3 (by norm_num) le_rfl, n1, n2, n3, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul]

end Ising3D
