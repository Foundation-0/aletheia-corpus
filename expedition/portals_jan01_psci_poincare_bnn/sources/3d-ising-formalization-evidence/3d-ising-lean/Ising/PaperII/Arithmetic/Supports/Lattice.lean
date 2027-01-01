import Ising.PaperII.Arithmetic.Supports.Support

set_option autoImplicit false

/-!
# Paper II, stage P2J: connected sets of `ℤ^d`, bounding boxes and placement counts

Source: `appendices/A-finite-lattice.tex`, l.111-141 and l.350-351, of the paper in
`IsingNonDFinite_data/evidence/paper2_2026_12_16/source/`. Everything is stated for `ℤ^d`
(the paper has `d = 3`; Appendix H repeats the argument for `d = 4`); the weight of a set of minus
spins is `p2J_gwt d (p2J_lat d) S = y^{d|S| - e(S)}`, for `d = 3` the paper's `y^{3|S| - e(S)}`.

* `p2J_edgesIn_lat_le`: `e(S) ≤ d|S|` on `ℤ^d`;
* `p2J_extent`, `p2J_extent_le` (eq:extent);
* `p2J_classes_unique`: each connected set with at most `m` points has exactly one translate in
  `p2J_classes d m`;
* `p2J_card_place`: the number of translates of `A` contained in the box with sides `a` is
  `∏_i (a_i - r_i + 1)₊`;
* `p2J_placement` (eq:placement), for any translation invariant multiplicative weight, and
  `p2J_placement_lat` for the weight of the model;
* `p2J_three_path`: a connected set of three sites induces a path.
-/

open Polynomial

namespace Ising3D

variable {d : ℕ}

/-! ### Adjacency and weights on `ℤ^d` -/

/-- Adjacency in `ℤ^d` is translation invariant. -/
theorem p2J_lat_adj_add (x y a : Fin d → ℤ) :
    (p2J_lat d).Adj (x + a) (y + a) ↔ (p2J_lat d).Adj x y := by
  show (∃ i, y + a = x + a + Pi.single i 1 ∨ x + a = y + a + Pi.single i 1) ↔
    ∃ i, y = x + Pi.single i 1 ∨ x = y + Pi.single i 1
  simp only [add_right_comm _ a, add_left_inj]

/-- Adjacency in `ℤ^d` is invariant under permutations of the coordinates. -/
theorem p2J_lat_adj_perm (σ : Equiv.Perm (Fin d)) (x y : Fin d → ℤ) :
    (p2J_lat d).Adj (x ∘ σ) (y ∘ σ) ↔ (p2J_lat d).Adj x y := by
  have h1 : ∀ (u v : Fin d → ℤ) (i : Fin d),
      v ∘ σ = u ∘ σ + Pi.single i 1 ↔ v = u + Pi.single (σ i) 1 := by
    intro u v i
    have e : u ∘ σ + Pi.single i 1 = (u + Pi.single (σ i) (1 : ℤ)) ∘ σ := by
      funext j
      simp [Pi.single_apply]
    rw [e]
    exact σ.surjective.injective_comp_right.eq_iff
  show (∃ i, y ∘ σ = x ∘ σ + Pi.single i 1 ∨ x ∘ σ = y ∘ σ + Pi.single i 1) ↔
    ∃ i, y = x + Pi.single i 1 ∨ x = y + Pi.single i 1
  simp only [h1]
  exact σ.surjective.exists (p := fun i ↦ y = x + Pi.single i 1 ∨ x = y + Pi.single i 1) |>.symm

/-- The edges of `ℤ^d` inside `S` are the pairs `(x, i)` with `x ∈ S` and `x + e_i ∈ S`. -/
theorem p2J_edgesIn_lat (S : Finset (Fin d → ℤ)) :
    p2B_edgesIn (p2J_lat d) S =
      ((S ×ˢ (Finset.univ : Finset (Fin d))).filter fun b ↦
        b.1 + Pi.single b.2 1 ∈ S).card := by
  symm
  refine Finset.card_bij (fun b _ ↦ s(b.1, b.1 + Pi.single b.2 1)) ?_ ?_ ?_
  · rintro ⟨x, i⟩ hb
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hb
    simp only [Finset.mem_filter, Finset.mk_mem_sym2_iff, SimpleGraph.mem_edgeSet]
    exact ⟨hb, i, Or.inl rfl⟩
  · rintro ⟨x, i⟩ _ ⟨y, j⟩ _ h
    simp only [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst h1
      have h3 : (Pi.single i 1 : Fin d → ℤ) = Pi.single j 1 := add_left_cancel h2
      have h4 := congrFun h3 i
      rw [Pi.single_eq_same, Pi.single_apply] at h4
      split_ifs at h4 with hij
      · rw [hij]
      · omega
    · have h3 := congrFun h1 i
      have h4 := congrFun h2 i
      simp only [Pi.add_apply, Pi.single_eq_same] at h3 h4
      have h5 : (0 : ℤ) ≤ (Pi.single j 1 : Fin d → ℤ) i := by
        rw [Pi.single_apply]
        split_ifs <;> omega
      omega
  · intro e he
    induction e using Sym2.ind with
    | _ x y =>
      simp only [Finset.mem_filter, Finset.mk_mem_sym2_iff, SimpleGraph.mem_edgeSet] at he
      obtain ⟨⟨hx, hy⟩, i, rfl | rfl⟩ := he
      · exact ⟨(x, i), by simp [hx, hy], rfl⟩
      · exact ⟨(y, i), by simp [hx, hy], Sym2.eq_swap⟩

/-- `e(S) ≤ d|S|` on `ℤ^d` (for `d = 3`, the exponent `3|S| - e(S)` is nonnegative). -/
theorem p2J_edgesIn_lat_le (S : Finset (Fin d → ℤ)) :
    p2B_edgesIn (p2J_lat d) S ≤ d * S.card := by
  rw [p2J_edgesIn_lat]
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]

/-- The weight `y^{d|S| - e(S)}` is translation invariant. -/
theorem p2J_lat_wt_add (c : ℕ) (S : Finset (Fin d → ℤ)) (a : Fin d → ℤ) :
    p2J_gwt c (p2J_lat d) (S.image (· + a)) = p2J_gwt c (p2J_lat d) S := by
  exact p2J_gwt_image c _ _ (· + a) S (add_left_injective a).injOn
    fun u _ v _ ↦ p2J_lat_adj_add u v a

/-- For `d = 3` the weight is the one of the library's `exAH_QV`. -/
theorem p2J_wt_lat3 (S : Finset Site) : p2J_wt (p2J_lat 3) S = exAH_cW unitVec S := by
  rw [p2J_wt, p2J_gwt, p2J_edgesIn_lat]
  rfl

/-! ### Bounding boxes -/

/-- The smallest coordinate is a lower bound. -/
theorem p2J_lo_le {A : Finset (Fin d → ℤ)} {v : Fin d → ℤ} (hv : v ∈ A) (i : Fin d) :
    p2J_lo A i ≤ v i := by
  have h : v i ∈ A.image fun w ↦ w i := Finset.mem_image_of_mem (fun w ↦ w i) hv
  rw [p2J_lo, ← Finset.coe_min' ⟨_, h⟩, WithTop.untopD_coe]
  exact Finset.min'_le _ _ h

/-- The largest coordinate is an upper bound. -/
theorem p2J_le_hi {A : Finset (Fin d → ℤ)} {v : Fin d → ℤ} (hv : v ∈ A) (i : Fin d) :
    v i ≤ p2J_hi A i := by
  have h : v i ∈ A.image fun w ↦ w i := Finset.mem_image_of_mem (fun w ↦ w i) hv
  rw [p2J_hi, ← Finset.coe_max' ⟨_, h⟩, WithBot.unbotD_coe]
  exact Finset.le_max' _ _ h

/-- The smallest coordinate is attained. -/
theorem p2J_exists_lo {A : Finset (Fin d → ℤ)} (hA : A.Nonempty) (i : Fin d) :
    ∃ v ∈ A, v i = p2J_lo A i := by
  have h : (A.image fun w ↦ w i).Nonempty := hA.image _
  rw [p2J_lo, ← Finset.coe_min' h, WithTop.untopD_coe]
  exact Finset.mem_image.1 (Finset.min'_mem _ h)

/-- The largest coordinate is attained. -/
theorem p2J_exists_hi {A : Finset (Fin d → ℤ)} (hA : A.Nonempty) (i : Fin d) :
    ∃ v ∈ A, v i = p2J_hi A i := by
  have h : (A.image fun w ↦ w i).Nonempty := hA.image _
  rw [p2J_hi, ← Finset.coe_max' h, WithBot.unbotD_coe]
  exact Finset.mem_image.1 (Finset.max'_mem _ h)

/-- The smallest coordinate of a translate. -/
theorem p2J_lo_add (A : Finset (Fin d → ℤ)) (hA : A.Nonempty) (a : Fin d → ℤ) (i : Fin d) :
    p2J_lo (A.image (· + a)) i = p2J_lo A i + a i := by
  obtain ⟨v, hv, h1⟩ := p2J_exists_lo hA i
  obtain ⟨w, hw, h2⟩ := p2J_exists_lo (hA.image (· + a)) i
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hw
  have h3 := p2J_lo_le (Finset.mem_image_of_mem (· + a) hv) i
  have h4 := p2J_lo_le hu i
  simp only [Pi.add_apply] at h2 h3
  omega

/-- The largest coordinate of a translate. -/
theorem p2J_hi_add (A : Finset (Fin d → ℤ)) (hA : A.Nonempty) (a : Fin d → ℤ) (i : Fin d) :
    p2J_hi (A.image (· + a)) i = p2J_hi A i + a i := by
  obtain ⟨v, hv, h1⟩ := p2J_exists_hi hA i
  obtain ⟨w, hw, h2⟩ := p2J_exists_hi (hA.image (· + a)) i
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hw
  have h3 := p2J_le_hi (Finset.mem_image_of_mem (· + a) hv) i
  have h4 := p2J_le_hi hu i
  simp only [Pi.add_apply] at h2 h3
  omega

/-- The side lengths of the bounding box are translation invariant. -/
theorem p2J_side_add (A : Finset (Fin d → ℤ)) (hA : A.Nonempty) (a : Fin d → ℤ) (i : Fin d) :
    p2J_side (A.image (· + a)) i = p2J_side A i := by
  rw [p2J_side, p2J_side, p2J_lo_add A hA, p2J_hi_add A hA]
  ring

/-- A proper nonempty part `B` of a connected set `A` is joined by an edge to `A \ B`. -/
theorem p2J_exists_edge_out {W : Type*} (G : SimpleGraph W) (A B : Finset W)
    (hA : p2J_conn G A) (hBA : B ⊆ A) (hB : B.Nonempty) (hne : B ≠ A) :
    ∃ b ∈ B, ∃ c ∈ A, c ∉ B ∧ G.Adj b c := by
  by_contra hno
  push Not at hno
  obtain ⟨a, ha⟩ := hB
  refine hne (Finset.Subset.antisymm hBA fun c hc ↦ ?_)
  have key : ∀ w, Relation.ReflTransGen (fun a b ↦ G.Adj a b ∧ b ∈ A) a w → w ∈ B := by
    intro w hw
    induction hw with
    | refl => exact ha
    | tail _ hbc ih =>
      by_contra hcB
      exact hno _ ih _ hbc.2 hcB hbc.1
  exact key c (((p2J_conn_iff G A).1 hA).2 a (hBA ha) c hc)

/-- The counting behind (eq:extent): a connected set `A` is exhausted one vertex at a time along
edges, and each new vertex enlarges the bounding box by at most one unit in one direction (it
crosses at most one new coordinate cut). -/
theorem p2J_extent_aux (A : Finset (Fin d → ℤ)) (hA : p2J_conn (p2J_lat d) A) :
    ∀ k : ℕ, k + 1 ≤ A.card → ∃ B ⊆ A, B.card = k + 1 ∧ ∃ l h : Fin d → ℤ,
      (∀ v ∈ B, ∀ i, l i ≤ v i ∧ v i ≤ h i) ∧ ∑ i, (h i - l i) ≤ (k : ℤ) := by
  intro k
  induction k with
  | zero =>
    intro _
    obtain ⟨a, ha⟩ := p2J_conn_nonempty hA
    refine ⟨{a}, Finset.singleton_subset_iff.2 ha, Finset.card_singleton a, a, a, ?_, by simp⟩
    intro v hv i
    rw [Finset.mem_singleton.1 hv]
    exact ⟨le_rfl, le_rfl⟩
  | succ k ih =>
    intro hk
    obtain ⟨B, hBA, hcard, l, h, hlh, hsum⟩ := ih (by omega)
    have hB : B.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨b, hb, c, hc, hcB, j, hj⟩ := p2J_exists_edge_out (p2J_lat d) A B hA hBA hB
      (fun h ↦ by rw [h] at hcard; omega)
    have hbc : ∀ i, (i = j → |c i - b i| ≤ 1) ∧ (i ≠ j → c i = b i) := by
      intro i
      rcases hj with rfl | rfl <;> constructor <;> intro hi
      · subst hi
        simp
      · simp [hi]
      · subst hi
        simp
      · simp [hi]
    refine ⟨insert c B, Finset.insert_subset hc hBA, ?_, fun i ↦ min (l i) (c i),
      fun i ↦ max (h i) (c i), ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hcB, hcard]
    · intro v hv i
      rcases Finset.mem_insert.1 hv with rfl | hv
      · exact ⟨min_le_right _ _, le_max_right _ _⟩
      · exact ⟨(min_le_left _ _).trans (hlh v hv i).1, (hlh v hv i).2.trans (le_max_left _ _)⟩
    · have hstep : ∀ i, max (h i) (c i) - min (l i) (c i) ≤
          (h i - l i) + if i = j then 1 else 0 := by
        intro i
        have h1 := hlh b hb i
        have h2 := hbc i
        split_ifs with hi
        · have h3 := abs_le.1 (h2.1 hi)
          omega
        · have h3 := h2.2 hi
          omega
      calc ∑ i, (max (h i) (c i) - min (l i) (c i))
          ≤ ∑ i, ((h i - l i) + if i = j then 1 else 0) :=
            Finset.sum_le_sum fun i _ ↦ hstep i
        _ = ∑ i, (h i - l i) + 1 := by
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ j]
            simp
        _ ≤ ((k + 1 : ℕ) : ℤ) := by
            push_cast
            linarith

/-- **(eq:extent), first inequality.** `Σ_i (r_i(A) - 1) ≤ |A| - 1` for a connected finite set
`A` of `ℤ^d`. -/
theorem p2J_extent (A : Finset (Fin d → ℤ)) (hA : p2J_conn (p2J_lat d) A) :
    ∑ i, (p2J_side A i - 1) ≤ (A.card : ℤ) - 1 := by
  have hpos := p2J_conn_card_pos hA
  obtain ⟨B, hBA, hcard, l, h, hlh, hsum⟩ := p2J_extent_aux A hA (A.card - 1) (by omega)
  have hB : B = A := Finset.eq_of_subset_of_card_le hBA (by omega)
  subst hB
  have hne := p2J_conn_nonempty hA
  calc ∑ i, (p2J_side B i - 1) ≤ ∑ i, (h i - l i) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        obtain ⟨u, hu, hu1⟩ := p2J_exists_lo hne i
        obtain ⟨v, hv, hv1⟩ := p2J_exists_hi hne i
        have h1 := (hlh u hu i).1
        have h2 := (hlh v hv i).2
        rw [p2J_side]
        omega
    _ ≤ ((B.card - 1 : ℕ) : ℤ) := hsum
    _ = (B.card : ℤ) - 1 := by omega

/-- **(eq:extent), second inequality.** `Σ_i r_i(A) ≤ m + d - 1` for a connected set with at most
`m` points; for `d = 3` this is `r_1 + r_2 + r_3 ≤ m + 2`. -/
theorem p2J_extent_le (A : Finset (Fin d → ℤ)) (hA : p2J_conn (p2J_lat d) A) (m : ℕ)
    (hm : A.card ≤ m) : ∑ i, p2J_side A i ≤ (m : ℤ) + d - 1 := by
  have h := p2J_extent A hA
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at h
  have h1 : (A.card : ℤ) ≤ m := by exact_mod_cast hm
  linarith

/-- **(eq:extent)** as displayed, for `ℤ³`. -/
theorem p2J_extent_three (A : Finset Site) (hA : p2J_conn (p2J_lat 3) A) (m : ℕ)
    (hm : A.card ≤ m) :
    ∑ i, (p2J_side A i - 1) ≤ (A.card : ℤ) - 1 ∧
      p2J_side A 0 + p2J_side A 1 + p2J_side A 2 ≤ (m : ℤ) + 2 := by
  have h := p2J_extent_le A hA m hm
  rw [Fin.sum_univ_three] at h
  refine ⟨p2J_extent A hA, ?_⟩
  push_cast at h
  linarith

/-! ### Translation classes and placements -/

/-- Each side of the bounding box of a nonempty set is at least one. -/
theorem p2J_one_le_side (A : Finset (Fin d → ℤ)) (hA : A.Nonempty) (i : Fin d) :
    1 ≤ p2J_side A i := by
  obtain ⟨v, hv⟩ := hA
  have h1 := p2J_lo_le hv i
  have h2 := p2J_le_hi hv i
  rw [p2J_side]
  omega

/-- Each side of the bounding box of a connected set is at most the number of its points. -/
theorem p2J_side_le_card (A : Finset (Fin d → ℤ)) (hA : p2J_conn (p2J_lat d) A) (i : Fin d) :
    p2J_side A i ≤ A.card := by
  have h := p2J_extent A hA
  have h1 := Finset.single_le_sum (f := fun j ↦ p2J_side A j - 1)
    (fun j _ ↦ by have := p2J_one_le_side A (p2J_conn_nonempty hA) j; omega) (Finset.mem_univ i)
  omega

/-- Translates of connected sets are connected. -/
theorem p2J_conn_add (A : Finset (Fin d → ℤ)) (a : Fin d → ℤ) :
    p2J_conn (p2J_lat d) (A.image (· + a)) ↔ p2J_conn (p2J_lat d) A :=
  p2J_conn_image_iff _ _ _ A (add_left_injective a).injOn fun u _ v _ ↦ p2J_lat_adj_add u v a

/-- Translating back and forth. -/
theorem p2J_image_add_neg (A : Finset (Fin d → ℤ)) (a : Fin d → ℤ) :
    (A.image (· + -a)).image (· + a) = A := by
  rw [Finset.image_image]
  have h : ((fun x : Fin d → ℤ ↦ x + a) ∘ fun x ↦ x + -a) = id := by
    funext x
    simp
  rw [h, Finset.image_id]

/-- Translating forth and back. -/
theorem p2J_image_neg_add (A : Finset (Fin d → ℤ)) (a : Fin d → ℤ) :
    (A.image (· + a)).image (· + -a) = A := by
  rw [Finset.image_image]
  have h : ((fun x : Fin d → ℤ ↦ x + -a) ∘ fun x ↦ x + a) = id := by
    funext x
    simp
  rw [h, Finset.image_id]

/-- Membership in `p2J_classes d m`: the connected sets with at most `m` points whose smallest
coordinate is zero on every axis (they lie in `{0, …, m - 1}^d` automatically). -/
theorem p2J_mem_classes {m : ℕ} {A : Finset (Fin d → ℤ)} :
    A ∈ p2J_classes d m ↔ p2J_conn (p2J_lat d) A ∧ A.card ≤ m ∧ ∀ i, p2J_lo A i = 0 := by
  classical
  rw [p2J_classes, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨hsub, _, hm, h0, hA⟩
    refine ⟨hA, hm, fun i ↦ ?_⟩
    obtain ⟨v, hv, hv0⟩ := h0 i
    obtain ⟨w, hw, hw0⟩ := p2J_exists_lo ⟨v, hv⟩ i
    have h1 := p2J_lo_le hv i
    have h2 := Finset.mem_Ico.1 (Fintype.mem_piFinset.1 (hsub hw) i)
    omega
  · rintro ⟨hA, hm, h0⟩
    have hne := p2J_conn_nonempty hA
    refine ⟨fun v hv ↦ Fintype.mem_piFinset.2 fun i ↦ Finset.mem_Ico.2 ?_,
      p2J_conn_card_pos hA, hm, fun i ↦ ?_, hA⟩
    · have h1 := p2J_lo_le hv i
      have h2 := p2J_le_hi hv i
      have h3 := p2J_side_le_card A hA i
      rw [p2J_side] at h3
      have h4 := h0 i
      omega
    · obtain ⟨v, hv, hv0⟩ := p2J_exists_lo hne i
      exact ⟨v, hv, hv0.trans (h0 i)⟩

/-- "The representative is unique": a connected set `A` with at most `m` points is
`A₀ + a` for exactly one `A₀ ∈ p2J_classes d m` and one translation `a`. -/
theorem p2J_classes_unique (m : ℕ) (A : Finset (Fin d → ℤ)) (hA : p2J_conn (p2J_lat d) A)
    (hm : A.card ≤ m) :
    ∃! p : Finset (Fin d → ℤ) × (Fin d → ℤ),
      p.1 ∈ p2J_classes d m ∧ p.1.image (· + p.2) = A := by
  have hne := p2J_conn_nonempty hA
  refine ⟨(A.image (· + -p2J_lo A), p2J_lo A), ⟨?_, p2J_image_add_neg A _⟩, ?_⟩
  · rw [p2J_mem_classes]
    refine ⟨(p2J_conn_add A _).2 hA, ?_, fun i ↦ ?_⟩
    · rwa [Finset.card_image_of_injective _ (add_left_injective _)]
    · rw [p2J_lo_add A hne, Pi.neg_apply, add_neg_cancel]
  · rintro ⟨A₀, a⟩ ⟨h₀, h⟩
    dsimp only at h₀ h
    obtain ⟨hc₀, _, hlo⟩ := p2J_mem_classes.1 h₀
    have ha : a = p2J_lo A := by
      funext i
      rw [← h, p2J_lo_add A₀ (p2J_conn_nonempty hc₀), hlo i, zero_add]
    subst ha
    have h1 := p2J_image_neg_add A₀ (p2J_lo A)
    rw [h] at h1
    rw [h1]

/-- "A translate of `A` fits into the box when its minimum coordinate lies between `0` and
`a - r_1`, inclusive": for `A` with smallest coordinates zero, `A + t` lies in the box with sides
`a` iff `0 ≤ t_i ≤ a_i - r_i` for all `i`. -/
theorem p2J_translate_subset_box (A : Finset (Fin d → ℤ)) (hA : A.Nonempty)
    (h0 : ∀ i, p2J_lo A i = 0) (a t : Fin d → ℤ) :
    A.image (· + t) ⊆ p2J_box a ↔
      t ∈ Fintype.piFinset fun i ↦ Finset.Ico (0 : ℤ) (a i - p2J_side A i + 1) := by
  rw [Fintype.mem_piFinset]
  constructor
  · intro h i
    obtain ⟨u, hu, hu1⟩ := p2J_exists_lo hA i
    obtain ⟨v, hv, hv1⟩ := p2J_exists_hi hA i
    have h1 := Finset.mem_Ico.1 (Fintype.mem_piFinset.1 (h (Finset.mem_image_of_mem _ hu)) i)
    have h2 := Finset.mem_Ico.1 (Fintype.mem_piFinset.1 (h (Finset.mem_image_of_mem _ hv)) i)
    simp only [Pi.add_apply] at h1 h2
    have h3 := h0 i
    rw [Finset.mem_Ico, p2J_side]
    omega
  · intro h w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
    refine Fintype.mem_piFinset.2 fun i ↦ Finset.mem_Ico.2 ?_
    have h1 := Finset.mem_Ico.1 (h i)
    have h2 := p2J_lo_le hv i
    have h3 := p2J_le_hi hv i
    have h4 := h0 i
    rw [p2J_side] at h1
    simp only [Pi.add_apply]
    omega

/-- The number of translates of `A` contained in the box with sides `a` is
`∏_i (a_i - r_i(A) + 1)₊`. -/
theorem p2J_card_place (A : Finset (Fin d → ℤ)) (hA : A.Nonempty) (a : Fin d → ℤ) :
    ({B | B ⊆ p2J_box a ∧ ∃ t, B = A.image (· + t)} : Set (Finset (Fin d → ℤ))).ncard =
      ∏ i, (max (a i - p2J_side A i + 1) 0).toNat := by
  set A₀ := A.image (· + -p2J_lo A) with hA₀
  have hne₀ : A₀.Nonempty := hA.image _
  have h0 : ∀ i, p2J_lo A₀ i = 0 := fun i ↦ by
    rw [hA₀, p2J_lo_add A hA, Pi.neg_apply, add_neg_cancel]
  have hside : ∀ i, p2J_side A₀ i = p2J_side A i := p2J_side_add A hA _
  have hback : A₀.image (· + p2J_lo A) = A := p2J_image_add_neg A _
  set T := Fintype.piFinset fun i ↦ Finset.Ico (0 : ℤ) (a i - p2J_side A₀ i + 1) with hT
  have hset : ({B | B ⊆ p2J_box a ∧ ∃ t, B = A.image (· + t)} : Set (Finset (Fin d → ℤ))) =
      (T.image fun t ↦ A₀.image (· + t) : Finset (Finset (Fin d → ℤ))) := by
    ext B
    rw [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image]
    constructor
    · rintro ⟨hB, t, rfl⟩
      have he : A.image (· + t) = A₀.image (· + (p2J_lo A + t)) := by
        conv_lhs => rw [← hback, Finset.image_image]
        congr 1
        funext x
        simp [add_assoc]
      rw [he] at hB ⊢
      exact ⟨_, (p2J_translate_subset_box A₀ hne₀ h0 a _).1 hB, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      refine ⟨(p2J_translate_subset_box A₀ hne₀ h0 a t).2 ht, -p2J_lo A + t, ?_⟩
      rw [hA₀, Finset.image_image]
      congr 1
      funext x
      simp [add_assoc]
  have hinj : Set.InjOn (fun t ↦ A₀.image (· + t)) (T : Set (Fin d → ℤ)) := by
    intro t _ t' _ htt
    funext i
    have h1 := congrArg (fun B ↦ p2J_lo B i) htt
    simp only [p2J_lo_add A₀ hne₀, h0, zero_add] at h1
    exact h1
  rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injOn hinj, hT, Fintype.card_piFinset]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Int.card_Ico, hside i]
  omega

/-- **(eq:placement)**, for a translation invariant weight on `ℤ^d` that is multiplicative over
unions of two sets joined by no edge, and for integer sides `a_i` of any sign:
`H_{a,m} = Σ_{[A] connected, |A| ≤ m} ∏_i (a_i - r_i + 1)₊ U_m(A)`. -/
theorem p2J_placement {R : Type*} [CommRing R] (ω : Finset (Fin d → ℤ) → R) (hω : ω ∅ = 1)
    (hmul : ∀ S₁ S₂ : Finset (Fin d → ℤ), Disjoint S₁ S₂ →
      (∀ a ∈ S₁, ∀ b ∈ S₂, ¬(p2J_lat d).Adj a b) → ω (S₁ ∪ S₂) = ω S₁ * ω S₂)
    (hinv : ∀ S a, ω (S.image (· + a)) = ω S) (m : ℕ) (a : Fin d → ℤ) :
    p2J_HZ ω m a = ∑ A ∈ p2J_classes d m,
      (∏ i, max (a i - p2J_side A i + 1) 0) • p2J_U ω m A := by
  classical
  rw [p2J_HZ, p2J_H_eq_sum_conn (p2J_lat d) ω hω hmul m (p2J_box a)]
  have hT : ∀ A ∈ p2J_classes d m, (∏ i, max (a i - p2J_side A i + 1) 0) • p2J_U ω m A =
      ∑ t ∈ Fintype.piFinset fun i ↦ Finset.Ico (0 : ℤ) (a i - p2J_side A i + 1),
        p2J_U ω m (A.image (· + t)) := by
    intro A _
    have h1 : ∀ t : Fin d → ℤ, p2J_U ω m (A.image (· + t)) = p2J_U ω m A := fun t ↦
      p2J_U_image ω ω (· + t) A (add_left_injective t).injOn (fun S _ ↦ hinv S t) m
    rw [Finset.sum_congr rfl fun t _ ↦ h1 t, Finset.sum_const, Fintype.card_piFinset,
      ← natCast_zsmul]
    congr 1
    push_cast
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Int.card_Ico, sub_zero, Int.toNat_eq_max]
  rw [Finset.sum_congr rfl hT, Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun B ↦ (⟨B.image (· + -p2J_lo B), p2J_lo B⟩ :
      (_ : Finset (Fin d → ℤ)) × (Fin d → ℤ)))
    (fun q ↦ q.1.image (· + q.2)) ?_ ?_ ?_ ?_ ?_
  · intro B hB
    rw [Finset.mem_filter, Finset.mem_powerset] at hB
    obtain ⟨hBa, hc, _, hm⟩ := hB
    have hne := p2J_conn_nonempty hc
    have h0 : ∀ i, p2J_lo (B.image (· + -p2J_lo B)) i = 0 := fun i ↦ by
      rw [p2J_lo_add B hne, Pi.neg_apply, add_neg_cancel]
    rw [Finset.mem_sigma]
    refine ⟨p2J_mem_classes.2 ⟨(p2J_conn_add B _).2 hc, ?_, h0⟩, ?_⟩
    · rwa [Finset.card_image_of_injective _ (add_left_injective _)]
    · refine (p2J_translate_subset_box _ (hne.image _) h0 a _).1 ?_
      rwa [p2J_image_add_neg]
  · rintro ⟨A, t⟩ hq
    rw [Finset.mem_sigma] at hq
    obtain ⟨hA, ht⟩ := hq
    obtain ⟨hc, hm, h0⟩ := p2J_mem_classes.1 hA
    have hc' := (p2J_conn_add A t).2 hc
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨(p2J_translate_subset_box A (p2J_conn_nonempty hc) h0 a t).2 ht, hc',
      p2J_conn_card_pos hc', ?_⟩
    rwa [Finset.card_image_of_injective _ (add_left_injective _)]
  · intro B _
    exact p2J_image_add_neg B _
  · rintro ⟨A, t⟩ hq
    rw [Finset.mem_sigma] at hq
    obtain ⟨hc, _, h0⟩ := p2J_mem_classes.1 hq.1
    have hlo : p2J_lo (A.image (· + t)) = t := by
      funext i
      rw [p2J_lo_add A (p2J_conn_nonempty hc), h0 i, zero_add]
    dsimp only
    rw [hlo, p2J_image_neg_add]
  · intro B _
    dsimp only
    rw [p2J_image_add_neg]

/-- **(eq:placement)** for the Ising weight `y^{d|S| - e(S)}` on `ℤ^d`. -/
theorem p2J_placement_lat (m : ℕ) (a : Fin d → ℤ) :
    p2J_HZ (p2J_gwt d (p2J_lat d)) m a = ∑ A ∈ p2J_classes d m,
      (∏ i, max (a i - p2J_side A i + 1) 0) • p2J_U (p2J_gwt d (p2J_lat d)) m A :=
  p2J_placement _ (p2J_gwt_empty d _) (p2J_gwt_mul d _ p2J_edgesIn_lat_le)
    (p2J_lat_wt_add d) m a

/-! ### Isotropy -/

/-- The polynomial of a box is invariant under permutations of its side lengths, in every
dimension. -/
theorem p2J_gen_box_perm (c : ℕ) (σ : Equiv.Perm (Fin d)) (a : Fin d → ℤ) :
    exAH_gen (p2J_gwt c (p2J_lat d)) (p2J_box (a ∘ σ)) =
      exAH_gen (p2J_gwt c (p2J_lat d)) (p2J_box a) := by
  have hinj : Function.Injective fun x : Fin d → ℤ ↦ x ∘ σ := σ.surjective.injective_comp_right
  have hbox : p2J_box (a ∘ σ) = (p2J_box a).image fun x ↦ x ∘ σ := by
    ext x
    rw [Finset.mem_image, p2J_box, Fintype.mem_piFinset]
    constructor
    · intro h
      refine ⟨x ∘ σ.symm, Fintype.mem_piFinset.2 fun i ↦ ?_, ?_⟩
      · simpa using h (σ.symm i)
      · funext i
        simp
    · rintro ⟨y, hy, rfl⟩ i
      exact Fintype.mem_piFinset.1 hy (σ i)
  rw [hbox]
  exact p2J_gen_image _ _ _ _ hinj.injOn fun S _ ↦
    p2J_gwt_image c _ _ _ S hinj.injOn fun u _ v _ ↦ p2J_lat_adj_perm σ u v

/-! ### Three connected sites -/

/-- `ℤ^d` has no triangles. -/
theorem p2J_lat_no_triangle (x y z : Fin d → ℤ) (hxy : (p2J_lat d).Adj x y)
    (hyz : (p2J_lat d).Adj y z) : ¬(p2J_lat d).Adj x z := by
  have key : ∀ u v : Fin d → ℤ, (p2J_lat d).Adj u v →
      ∑ i, v i = ∑ i, u i + 1 ∨ ∑ i, u i = ∑ i, v i + 1 := by
    rintro u v ⟨j, rfl | rfl⟩
    · left
      simp [Finset.sum_add_distrib]
    · right
      simp [Finset.sum_add_distrib]
  intro hxz
  have h1 := key x y hxy
  have h2 := key y z hyz
  have h3 := key x z hxz
  omega

/-- **"On the simple cubic lattice, a connected set of three vertices induces a path"**, in every
dimension: such a set is `{i, j, k}` with three distinct sites, `i ∼ j ∼ k`, and `i`, `k` are not
adjacent. -/
theorem p2J_three_path (A : Finset (Fin d → ℤ)) (hA : p2J_conn (p2J_lat d) A)
    (h3 : A.card = 3) : ∃ i j k : Fin d → ℤ, A = {i, j, k} ∧ i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
      (p2J_lat d).Adj i j ∧ (p2J_lat d).Adj j k ∧ ¬(p2J_lat d).Adj i k := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.1 h3
  have hx : x ∈ ({x, y, z} : Finset (Fin d → ℤ)) := by simp
  have hy : y ∈ ({x, y, z} : Finset (Fin d → ℤ)) := by simp
  have hz : z ∈ ({x, y, z} : Finset (Fin d → ℤ)) := by simp
  have nbr : ∀ u ∈ ({x, y, z} : Finset (Fin d → ℤ)), ∀ v ∈ ({x, y, z} : Finset (Fin d → ℤ)),
      u ≠ v → (p2J_lat d).Adj u x ∨ (p2J_lat d).Adj u y ∨ (p2J_lat d).Adj u z := by
    intro u hu v hv huv
    obtain ⟨w, hw, h⟩ := p2J_conn_exists_adj hA hu hv huv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have pyxz : (p2J_lat d).Adj x y → (p2J_lat d).Adj z x →
      ∃ i j k : Fin d → ℤ, ({x, y, z} : Finset (Fin d → ℤ)) = {i, j, k} ∧ i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
        (p2J_lat d).Adj i j ∧ (p2J_lat d).Adj j k ∧ ¬(p2J_lat d).Adj i k := fun h1 h2 ↦
    ⟨y, x, z, Finset.insert_comm x y {z}, hxy.symm, hxz, hyz, h1.symm, h2.symm,
      p2J_lat_no_triangle y x z h1.symm h2.symm⟩
  rcases nbr x hx y hy hxy with h | h | h
  · exact absurd rfl h.ne
  · rcases nbr z hz x hx hxz.symm with h' | h' | h'
    · exact pyxz h h'
    · exact ⟨x, y, z, rfl, hxy, hyz, hxz, h, h'.symm, p2J_lat_no_triangle x y z h h'.symm⟩
    · exact absurd rfl h'.ne
  · rcases nbr y hy x hx hxy.symm with h' | h' | h'
    · exact pyxz h'.symm h.symm
    · exact absurd rfl h'.ne
    · exact ⟨x, z, y, by rw [Finset.pair_comm], hxz, hyz.symm, hxy, h, h'.symm,
        p2J_lat_no_triangle x z y h h'.symm⟩

end Ising3D
