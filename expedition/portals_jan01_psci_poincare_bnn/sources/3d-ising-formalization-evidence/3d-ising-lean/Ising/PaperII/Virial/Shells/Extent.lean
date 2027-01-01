import Ising.PaperII.Virial.Shells.Graphs

set_option autoImplicit false

/-!
# The virial shell identity and the central-inversion join, part 6 of 9: `VirSExtent`

Statements designed on 17 December 2026 for the order-34 pipeline of the hand-off repository
(lemmas L1 and L6 of the research note `report/supporting/numerics_2026_12_17`); the plan is in the
evidence folder `paper2_2026_12_17/design_virial`. Conventions (from the first part):
see `VirSFix`.
-/

open Polynomial

namespace Ising3D

noncomputable section

/-! ## §3 The extent lemma for 2-connected sets (L1.11) -/

section extent

variable {d : ℕ}

/-- Along a lattice edge the coordinates change by one unit in total. -/
private theorem virS_aux_ext_adj {u v : Fin d → ℤ} (h : (p2J_lat d).Adj u v) :
    ∑ i, |v i - u i| = 1 := by
  obtain ⟨j, hj | hj⟩ := h <;> subst hj <;> rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    simp [hi]
  · simp
  · simp
  · intro i _ hi
    simp [hi]
  · simp

/-- The largest coordinate of `insert a S`. -/
private theorem virS_aux_ext_hi_insert (a : Fin d → ℤ) (S : Finset (Fin d → ℤ))
    (hS : S.Nonempty) (i : Fin d) : p2J_hi (insert a S) i = max (a i) (p2J_hi S i) := by
  obtain ⟨w, hw, hw1⟩ := p2J_exists_hi (Finset.insert_nonempty a S) i
  obtain ⟨v, hv, hv1⟩ := p2J_exists_hi hS i
  have h1 := p2J_le_hi (Finset.mem_insert_self a S) i
  have h2 := p2J_le_hi (Finset.mem_insert_of_mem hv : v ∈ insert a S) i
  rcases Finset.mem_insert.1 hw with rfl | hw
  · have := p2J_le_hi hv i
    omega
  · have := p2J_le_hi hw i
    omega

/-- The smallest coordinate of `insert a S`. -/
private theorem virS_aux_ext_lo_insert (a : Fin d → ℤ) (S : Finset (Fin d → ℤ))
    (hS : S.Nonempty) (i : Fin d) : p2J_lo (insert a S) i = min (a i) (p2J_lo S i) := by
  obtain ⟨w, hw, hw1⟩ := p2J_exists_lo (Finset.insert_nonempty a S) i
  obtain ⟨v, hv, hv1⟩ := p2J_exists_lo hS i
  have h1 := p2J_lo_le (Finset.mem_insert_self a S) i
  have h2 := p2J_lo_le (Finset.mem_insert_of_mem hv : v ∈ insert a S) i
  rcases Finset.mem_insert.1 hw with rfl | hw
  · have := p2J_lo_le hv i
    omega
  · have := p2J_lo_le hw i
    omega

/-- The one-dimensional count behind L1.11a, summed over the axes: a lattice path `a :: t` with
end point `z` has at least `Σ_i (2 (max_i - min_i) - |z_i - a_i|)` steps. -/
private theorem virS_aux_ext_chain (t : List (Fin d → ℤ)) : ∀ a : Fin d → ℤ,
    List.IsChain (p2J_lat d).Adj (a :: t) →
    ∑ i, (2 * (p2J_hi (a :: t).toFinset i - p2J_lo (a :: t).toFinset i) -
      |((a :: t).getLast (List.cons_ne_nil a t)) i - a i|) ≤ t.length := by
  induction t with
  | nil =>
    intro a _
    simp [p2J_hi, p2J_lo]
  | cons b t ih =>
    intro a h
    rw [List.isChain_cons_cons] at h
    have h1 := ih b h.2
    have hadj := virS_aux_ext_adj h.1
    rw [List.getLast_cons_cons, List.toFinset_cons]
    set S := (b :: t).toFinset with hSdef
    set z := (b :: t).getLast (List.cons_ne_nil b t) with hzdef
    have hS : S.Nonempty := ⟨b, by simp [S]⟩
    have hz : z ∈ S := List.mem_toFinset.2 (List.getLast_mem _)
    have hb : b ∈ S := by simp [S]
    have key : ∀ i, 2 * (p2J_hi (insert a S) i - p2J_lo (insert a S) i) - |z i - a i| ≤
        2 * (p2J_hi S i - p2J_lo S i) - |z i - b i| + |b i - a i| := by
      intro i
      rw [virS_aux_ext_hi_insert a S hS, virS_aux_ext_lo_insert a S hS]
      have := p2J_le_hi hz i
      have := p2J_lo_le hz i
      have := p2J_le_hi hb i
      have := p2J_lo_le hb i
      rcases abs_cases (z i - a i) with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
      rcases abs_cases (z i - b i) with ⟨h4, _⟩ | ⟨h4, _⟩ <;>
      rcases abs_cases (b i - a i) with ⟨h5, _⟩ | ⟨h5, _⟩ <;> omega
    calc ∑ i, (2 * (p2J_hi (insert a S) i - p2J_lo (insert a S) i) - |z i - a i|)
        ≤ ∑ i, (2 * (p2J_hi S i - p2J_lo S i) - |z i - b i| + |b i - a i|) :=
          Finset.sum_le_sum fun i _ ↦ key i
      _ = ∑ i, (2 * (p2J_hi S i - p2J_lo S i) - |z i - b i|) + 1 := by
          rw [Finset.sum_add_distrib, hadj]
      _ ≤ ((b :: t).length : ℤ) := by
          simp only [List.length_cons] at h1 ⊢
          push_cast at h1 ⊢
          linarith

/-- The two ends of a lattice edge span a box of total extent one. -/
private theorem virS_aux_ext_pair {a c : Fin d → ℤ} (h : (p2J_lat d).Adj a c) :
    2 * ∑ i, (p2J_side ({a, c} : Finset (Fin d → ℤ)) i - 1) ≤ ((2 : ℕ) : ℤ) := by
  have hne : ({a, c} : Finset (Fin d → ℤ)).Nonempty := Finset.insert_nonempty a {c}
  have key : ∀ i, p2J_side ({a, c} : Finset (Fin d → ℤ)) i - 1 ≤ |c i - a i| := by
    intro i
    obtain ⟨u, hu, hu1⟩ := p2J_exists_hi hne i
    obtain ⟨v, hv, hv1⟩ := p2J_exists_lo hne i
    have := p2J_le_hi (Finset.mem_insert_self a {c}) i
    have := p2J_lo_le (Finset.mem_insert_self a {c}) i
    rw [p2J_side]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with hu | hu <;> rcases hv with hv | hv <;> rw [hu] at hu1 <;> rw [hv] at hv1 <;>
      rcases abs_cases (c i - a i) with ⟨h3, _⟩ | ⟨h3, _⟩ <;> omega
  have hsum := virS_aux_ext_adj h
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ key i
  push_cast
  linarith

/-- First hit of a set along a list: some prefix `u :: l ++ [y]` ends at its first point of
`B` after `u`. -/
private theorem virS_aux_ext_hit {W : Type*} (B : Finset W) (L : List W) :
    ∀ u : W, (∃ v ∈ L, v ∈ B) →
      ∃ (l : List W) (y : W), y ∈ B ∧ u :: (l ++ [y]) <+: u :: L ∧ ∀ v ∈ l, v ∉ B := by
  induction L with
  | nil =>
    intro u h
    simp at h
  | cons b L ih =>
    intro u h
    by_cases hb : b ∈ B
    · exact ⟨[], b, hb, by simp, by simp⟩
    · obtain ⟨v, hv, hvB⟩ := h
      have hvL : v ∈ L := by
        rcases List.mem_cons.1 hv with rfl | hv
        · exact absurd hvB hb
        · exact hv
      obtain ⟨l, y, hy, hpre, hl⟩ := ih b ⟨v, hvL, hvB⟩
      refine ⟨b :: l, y, hy, ?_, ?_⟩
      · rw [List.cons_prefix_cons]
        exact ⟨rfl, by simpa using hpre⟩
      · intro w hw
        rcases List.mem_cons.1 hw with rfl | hw
        · exact hb
        · exact hl w hw

/-- **L1.11a, a path leaving a box comes back.** A lattice path `x, l_1, …, l_n, y` between two
distinct points `x ≠ y` of a finite set `B` has `n ≥ 2 Δ`, `Δ` the growth of the bounding box
(`Σ_i r_i(B ∪ l) - r_i(B)`): every excursion beyond a face is travelled out and back, and the
displacement `y - x ≠ 0` needs one more step. -/
theorem virS_path_extent (B : Finset (Fin d → ℤ)) (x y : Fin d → ℤ) (l : List (Fin d → ℤ))
    (hx : x ∈ B) (hy : y ∈ B) (hxy : x ≠ y)
    (hc : List.IsChain (p2J_lat d).Adj (x :: l ++ [y])) :
    2 * ∑ i, (p2J_side (B ∪ l.toFinset) i - p2J_side B i) ≤ l.length := by
  rw [List.cons_append] at hc
  have hch := virS_aux_ext_chain (l ++ [y]) x hc
  have hlast : (x :: (l ++ [y])).getLast (List.cons_ne_nil _ _) = y := by
    simp only [← List.cons_append, List.getLast_append_singleton]
  rw [hlast, List.length_append, List.length_singleton] at hch
  set T := (x :: (l ++ [y])).toFinset with hT
  have hxT : x ∈ T := by simp [T]
  have hyT : y ∈ T := by simp [T]
  have hBl : (B ∪ l.toFinset).Nonempty := ⟨x, Finset.mem_union_left _ hx⟩
  have key : ∀ i, 2 * (p2J_side (B ∪ l.toFinset) i - p2J_side B i) ≤
      2 * (p2J_hi T i - p2J_lo T i) - |y i - x i| - |y i - x i| := by
    intro i
    obtain ⟨u, hu, hu1⟩ := p2J_exists_hi hBl i
    obtain ⟨v, hv, hv1⟩ := p2J_exists_lo hBl i
    have hu2 : u i ≤ p2J_hi B i ∨ u i ≤ p2J_hi T i := by
      rcases Finset.mem_union.1 hu with hu | hu
      · exact Or.inl (p2J_le_hi hu i)
      · exact Or.inr (p2J_le_hi (by simp [T, List.mem_toFinset.1 hu]) i)
    have hv2 : p2J_lo B i ≤ v i ∨ p2J_lo T i ≤ v i := by
      rcases Finset.mem_union.1 hv with hv | hv
      · exact Or.inl (p2J_lo_le hv i)
      · exact Or.inr (p2J_lo_le (by simp [T, List.mem_toFinset.1 hv]) i)
    have := p2J_le_hi hx i
    have := p2J_le_hi hy i
    have := p2J_lo_le hx i
    have := p2J_lo_le hy i
    have := p2J_le_hi hxT i
    have := p2J_le_hi hyT i
    have := p2J_lo_le hxT i
    have := p2J_lo_le hyT i
    rw [p2J_side, p2J_side]
    rcases abs_cases (y i - x i) with ⟨h3, _⟩ | ⟨h3, _⟩ <;> omega
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ y j := Function.ne_iff.1 hxy
  have hj1 : 1 ≤ ∑ i, |y i - x i| :=
    le_trans (by rcases abs_cases (y j - x j) with ⟨h, _⟩ | ⟨h, _⟩ <;> omega)
      (Finset.single_le_sum (fun i _ ↦ abs_nonneg (y i - x i)) (Finset.mem_univ j))
  calc 2 * ∑ i, (p2J_side (B ∪ l.toFinset) i - p2J_side B i)
      = ∑ i, 2 * (p2J_side (B ∪ l.toFinset) i - p2J_side B i) := by rw [Finset.mul_sum]
    _ ≤ ∑ i, (2 * (p2J_hi T i - p2J_lo T i) - |y i - x i| - |y i - x i|) :=
        Finset.sum_le_sum fun i _ ↦ key i
    _ = ∑ i, (2 * (p2J_hi T i - p2J_lo T i) - |y i - x i|) - ∑ i, |y i - x i| := by
        rw [Finset.sum_sub_distrib]
    _ ≤ l.length := by
        push_cast at hch
        linarith

/-- **L1.11b, ears.** In a 2-connected set `A`, every `B ⊊ A` with at least two points has an
ear: a path of new points of `A \ B` between two distinct points of `B`. -/
theorem virS_ear (A B : Finset (Fin d → ℤ)) (hA : virS_biconn (p2J_lat d) A) (hBA : B ⊂ A)
    (hB : 2 ≤ B.card) :
    ∃ (x y : Fin d → ℤ) (l : List (Fin d → ℤ)), x ∈ B ∧ y ∈ B ∧ x ≠ y ∧ l ≠ [] ∧ l.Nodup ∧
      (∀ v ∈ l, v ∈ A \ B) ∧ List.IsChain (p2J_lat d).Adj (x :: l ++ [y]) := by
  obtain ⟨x, hxB, w, hwA, hwB, hxw⟩ := p2J_exists_edge_out (p2J_lat d) A B hA.1 hBA.subset
    (Finset.card_pos.1 (by omega)) hBA.ne
  have h3 : 3 ≤ A.card := by
    have := Finset.card_lt_card hBA
    omega
  have hc := hA.2 h3 x (hBA.subset hxB)
  obtain ⟨y0, hy0B, hy0x⟩ := Finset.exists_mem_ne (by omega : 1 < B.card) x
  have hwx : w ≠ x := fun h ↦ hwB (h ▸ hxB)
  have hwy : w ≠ y0 := fun h ↦ hwB (h ▸ hy0B)
  have hwA' : w ∈ ((A.erase x : Finset _) : Set (Fin d → ℤ)) := by
    simp [hwx, hwA]
  have hyA' : y0 ∈ ((A.erase x : Finset _) : Set (Fin d → ℤ)) := by
    simp [hy0x, hBA.subset hy0B]
  obtain ⟨p⟩ := hc.preconnected ⟨w, hwA'⟩ ⟨y0, hyA'⟩
  have hm : ∀ v ∈ (p.map (SimpleGraph.Embedding.induce _).toHom).support, v ∈ A.erase x := by
    intro v hv
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hv
    obtain ⟨a, _, rfl⟩ := hv
    exact a.2
  obtain ⟨q, hqp, hqs⟩ : ∃ q : (p2J_lat d).Walk w y0, q.IsPath ∧
      ∀ v ∈ q.support, v ∈ A.erase x :=
    ⟨(p.map (SimpleGraph.Embedding.induce _).toHom).bypass,
      SimpleGraph.Walk.bypass_isPath _,
      fun v hv ↦ hm v (SimpleGraph.Walk.support_bypass_subset_support _ hv)⟩
  obtain ⟨l, y, hyB, hpre, hlB⟩ := virS_aux_ext_hit B q.support.tail w
    ⟨y0, SimpleGraph.Walk.end_mem_tail_support_of_ne hwy q, hy0B⟩
  rw [SimpleGraph.Walk.cons_tail_support] at hpre
  have hsub : ∀ v ∈ w :: (l ++ [y]), v ∈ A.erase x := fun v hv ↦ hqs v (hpre.subset hv)
  refine ⟨x, y, w :: l, hxB, hyB, ?_, List.cons_ne_nil _ _, ?_, ?_, ?_⟩
  · intro h
    have := hsub y (by simp)
    simp [h] at this
  · have h1 : List.Sublist (w :: l) (w :: (l ++ [y])) := by
      rw [← List.cons_append]
      exact List.sublist_append_left _ _
    exact (hqp.support_nodup).sublist (h1.trans hpre.sublist)
  · intro v hv
    refine Finset.mem_sdiff.2 ⟨Finset.mem_of_mem_erase (hsub v ?_), ?_⟩
    · rcases List.mem_cons.1 hv with rfl | hv
      · simp
      · simp [hv]
    · rcases List.mem_cons.1 hv with rfl | hv
      · exact hwB
      · exact hlB v hv
  · have hch : List.IsChain (p2J_lat d).Adj (x :: q.support) :=
      SimpleGraph.Walk.isChain_adj_cons_support hxw q
    have hpre' : x :: (w :: (l ++ [y])) <+: x :: q.support :=
      List.cons_prefix_cons.2 ⟨rfl, hpre⟩
    simpa using hch.prefix hpre'

/-- **L1.11, the extent lemma.** A 2-connected finite set `A ⊆ ℤ^d` has
`|A| ≥ 2 Σ_i (r_i(A) - 1)`: start from an edge (`|B| = 2 = 2·1`) and add ears
(`virS_ear`), each adding at least twice the growth of the box (`virS_path_extent`). -/
theorem virS_extent_biconn (A : Finset (Fin d → ℤ)) (hA : virS_biconn (p2J_lat d) A) :
    2 * ∑ i, (p2J_side A i - 1) ≤ (A.card : ℤ) := by
  by_cases h1 : A.card = 1
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h1
    simp [p2J_side, p2J_hi, p2J_lo]
  obtain ⟨a, ha⟩ := p2J_conn_nonempty hA.1
  obtain ⟨b, hb, c, hc, hcb, hbc⟩ := p2J_exists_edge_out _ A {a} hA.1
    (Finset.singleton_subset_iff.2 ha) (Finset.singleton_nonempty a)
    (fun h ↦ h1 (by rw [← h, Finset.card_singleton]))
  rw [Finset.mem_singleton] at hb hcb
  subst hb
  have key : ∀ n : ℕ, ∃ B ⊆ A, 2 ≤ B.card ∧ (n ≤ B.card ∨ B = A) ∧
      2 * ∑ i, (p2J_side B i - 1) ≤ (B.card : ℤ) := by
    intro n
    induction n with
    | zero =>
      refine ⟨{b, c}, Finset.insert_subset ha (Finset.singleton_subset_iff.2 hc), ?_,
        Or.inl (Nat.zero_le _), ?_⟩
      · rw [Finset.card_pair (Ne.symm hcb)]
      · rw [Finset.card_pair (Ne.symm hcb)]
        exact virS_aux_ext_pair hbc
    | succ n ih =>
      obtain ⟨B, hBA, hB2, hn, hB⟩ := ih
      by_cases hBe : B = A
      · exact ⟨B, hBA, hB2, Or.inr hBe, hB⟩
      obtain ⟨x, y, l, hx, hy, hxy, hl, hnd, hlA, hch⟩ :=
        virS_ear A B hA (Finset.ssubset_iff_subset_ne.2 ⟨hBA, hBe⟩) hB2
      have hdisj : Disjoint B l.toFinset := by
        rw [Finset.disjoint_left]
        intro v hvB hvl
        exact (Finset.mem_sdiff.1 (hlA v (List.mem_toFinset.1 hvl))).2 hvB
      have hcard : (B ∪ l.toFinset).card = B.card + l.length := by
        rw [Finset.card_union_of_disjoint hdisj, List.toFinset_card_of_nodup hnd]
      have hlen : 1 ≤ l.length := List.length_pos_iff.2 hl
      have hpath := virS_path_extent B x y l hx hy hxy hch
      refine ⟨B ∪ l.toFinset, Finset.union_subset hBA fun v hv ↦
        (Finset.mem_sdiff.1 (hlA v (List.mem_toFinset.1 hv))).1, by omega, Or.inl ?_, ?_⟩
      · rcases hn with hn | hn
        · omega
        · exact absurd hn hBe
      · have hsplit : ∑ i, (p2J_side (B ∪ l.toFinset) i - 1) = ∑ i, (p2J_side B i - 1) +
            ∑ i, (p2J_side (B ∪ l.toFinset) i - p2J_side B i) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hsplit, hcard]
        push_cast
        linarith
  obtain ⟨B, hBA, _, hn, hB⟩ := key A.card
  have hBe : B = A := by
    rcases hn with hn | hn
    · exact Finset.eq_of_subset_of_card_le hBA hn
    · exact hn
  rw [← hBe]
  exact hB

/-- **L1.12.** `[ρ^k] V(A) = 0` for `k < 2 Σ_i (r_i(A) - 1)` (L1.6, L1.10, L1.11). -/
theorem virS_V_coeff_of_lt_extent {R : Type*} [CommRing R] [Algebra ℚ R] (q : R)
    (A : Finset (Fin d → ℤ)) (k : ℕ) (hk : (k : ℤ) < 2 * ∑ i, (p2J_side A i - 1)) :
    PowerSeries.coeff k (virS_Vg (p2J_lat d) q A) = 0 := by
  by_cases hA : virS_biconn (p2J_lat d) A
  · have h := virS_extent_biconn A hA
    exact virS_V_coeff_of_lt_card (virS_wt (p2J_lat d) q) (virS_wt_empty _ q)
      (virS_wt_single _ q) (fun _ ↦ 1) A k (by omega)
  · rw [virS_V_eq_zero_of_not_biconn _ q A hA, map_zero]

end extent

end

end Ising3D
