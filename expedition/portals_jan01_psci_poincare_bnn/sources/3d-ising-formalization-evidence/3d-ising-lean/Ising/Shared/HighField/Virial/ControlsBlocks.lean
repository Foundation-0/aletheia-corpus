import Ising.Shared.HighField.Virial.Local

/-!
# The scalar block equation, low orders: the blocks on at most four labels (stage K7)

* `blockEq_ctrl_blocks_two`, `blockEq_ctrl_blocks_three`: `D_2` is the single edge and `D_3` the
  triangle.
* `blockEq_ctrl_mem_blocks_four`: a labelled graph on four labels is a block iff it contains one
  of the three spanning 4-cycles (in a block every label keeps a neighbour after deleting any
  other label, `blockEq_ctrl_block_nbr`; on four labels this forces a spanning cycle).
* `blockEq_ctrl_sum_blocks_four`: a sum over `D_4` is the sum over ten explicit graphs (three
  4-cycles, six `K₄` minus an edge, `K₄`), written with six edge indicators
  (`blockEq_ctrl_gr`, `blockEq_ctrl_grEquiv`).
* `blockEq_ctrl_weight_two/three/four`: the weight `Π_{ij ∈ E(H)} f(x_i, x_j)` written out.

The finite facts proved by evaluation are stated before the classical instances are opened
(with those instances in scope `decide` gets stuck on `Classical.choice`).
-/

open Filter Topology Metric
open scoped PowerSeries

namespace Ising3D

noncomputable section

/-! ## Finite facts (decided by evaluation, before classical instances are opened) -/

/-- On two labels, the only label different from `0` is `1`. -/
theorem blockEq_ctrl_fin_two : ∀ w : Fin 2, 0 ≠ w → w = 1 := by decide

set_option synthInstance.maxSize 4096 in
/-- On three labels, a label different from two distinct others is the third one. -/
theorem blockEq_ctrl_fin_three :
    ∀ i j k w' : Fin 3, i ≠ j → i ≠ k → j ≠ k → w' ≠ k → i ≠ w' → w' = j := by decide

/-- On three labels, two distinct labels leave a third one. -/
theorem blockEq_ctrl_fin_three_third : ∀ i j : Fin 3, i ≠ j → ∃ k : Fin 3, i ≠ k ∧ j ≠ k := by
  decide

set_option synthInstance.maxSize 4096 in
/-- On four labels, a label different from two distinct others is one of the remaining two. -/
theorem blockEq_ctrl_fin_four :
    ∀ v w a b w' : Fin 4, v ≠ w → v ≠ a → v ≠ b → w ≠ a → w ≠ b → a ≠ b →
      w' ≠ w → v ≠ w' → w' = a ∨ w' = b := by decide

set_option synthInstance.maxSize 4096 in
/-- Four distinct labels exhaust `Fin 4`. -/
theorem blockEq_ctrl_fin_four_cover :
    ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ∀ v, v = a ∨ v = b ∨ v = c ∨ v = d := by decide

set_option synthInstance.maxSize 4096 in
/-- A propositional fact about six edge indicators on four labels: if every label keeps a
neighbour after deleting any other label, then one of the three spanning 4-cycles is present. -/
theorem blockEq_ctrl_six_bits :
    ∀ p01 p02 p03 p12 p13 p23 : Bool,
      (p02 = true ∨ p03 = true) → (p01 = true ∨ p03 = true) → (p01 = true ∨ p02 = true) →
      (p12 = true ∨ p13 = true) → (p01 = true ∨ p13 = true) → (p01 = true ∨ p12 = true) →
      (p12 = true ∨ p23 = true) → (p02 = true ∨ p23 = true) → (p02 = true ∨ p12 = true) →
      (p13 = true ∨ p23 = true) → (p03 = true ∨ p23 = true) → (p03 = true ∨ p13 = true) →
      (p01 = true ∧ p12 = true ∧ p23 = true ∧ p03 = true) ∨
      (p01 = true ∧ p13 = true ∧ p23 = true ∧ p02 = true) ∨
      (p02 = true ∧ p12 = true ∧ p13 = true ∧ p03 = true) := by
  decide

open Classical

variable {V : Type*}

/-- The complete graph on at least two labels is a block. -/
theorem blockEq_ctrl_top_mem_blocks (n : ℕ) (hn : 2 ≤ n) :
    (⊤ : SimpleGraph (Fin n)) ∈ blockRed_blocks n := by
  have : NeZero n := ⟨by omega⟩
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, SimpleGraph.connected_top, fun v ↦ ?_⟩
  obtain ⟨t, -, ht⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({v} : Finset (Fin n))) (t := Finset.univ) (by simp; omega)
  have : Nonempty (({v}ᶜ : Set (Fin n))) := ⟨⟨t, by simpa using ht⟩⟩
  rw [SimpleGraph.induce_top]
  exact SimpleGraph.connected_top

/-- In a block on at least three labels, every label `v` has a neighbour different from any
prescribed other label `w` (delete `w`: the rest stays connected and has at least two labels). -/
theorem blockEq_ctrl_block_nbr {n : ℕ} (hn : 3 ≤ n) {H : SimpleGraph (Fin n)}
    (hH : H ∈ blockRed_blocks n) {v w : Fin n} (hvw : v ≠ w) : ∃ w', w' ≠ w ∧ H.Adj v w' := by
  have hc := (Finset.mem_filter.1 hH).2.2 w
  obtain ⟨t, -, ht⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({v, w} : Finset (Fin n))) (t := Finset.univ)
    (lt_of_le_of_lt Finset.card_le_two (by simp; omega))
  rw [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
  have hv' : v ∈ ({w}ᶜ : Set (Fin n)) := hvw
  have ht' : t ∈ ({w}ᶜ : Set (Fin n)) := ht.2
  obtain ⟨p⟩ := hc.preconnected ⟨v, hv'⟩ ⟨t, ht'⟩
  obtain ⟨w', h, -⟩ := p.exists_eq_cons_of_ne
    (fun e ↦ ht.1 (congrArg Subtype.val e).symm)
  exact ⟨w'.1, w'.2, h⟩

/-- `D_2` consists of the single edge. -/
theorem blockEq_ctrl_blocks_two : blockRed_blocks 2 = {⊤} := by
  ext H
  rw [Finset.mem_singleton]
  constructor
  · intro hH
    obtain ⟨p⟩ := (Finset.mem_filter.1 hH).2.1.preconnected 0 1
    obtain ⟨w, h, -⟩ := p.exists_eq_cons_of_ne (by decide)
    have hw : w = 1 := blockEq_ctrl_fin_two w h.ne
    subst hw
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h, h.symm]
  · rintro rfl
    exact blockEq_ctrl_top_mem_blocks 2 (le_refl 2)

/-- In a block on three labels any two distinct labels are adjacent. -/
theorem blockEq_ctrl_blocks_three_adj {H : SimpleGraph (Fin 3)} (hH : H ∈ blockRed_blocks 3)
    {i j : Fin 3} (hij : i ≠ j) : H.Adj i j := by
  obtain ⟨k, hik, hjk⟩ := blockEq_ctrl_fin_three_third i j hij
  obtain ⟨w', hw', hadj⟩ := blockEq_ctrl_block_nbr (by norm_num) hH hik
  have h : w' = j := blockEq_ctrl_fin_three i j k w' hij hik hjk hw' hadj.ne
  exact h ▸ hadj

/-- `D_3` consists of the triangle. -/
theorem blockEq_ctrl_blocks_three : blockRed_blocks 3 = {⊤} := by
  ext H
  rw [Finset.mem_singleton]
  constructor
  · intro hH
    ext i j
    rw [SimpleGraph.top_adj]
    exact ⟨fun h ↦ h.ne, fun hij ↦ blockEq_ctrl_blocks_three_adj hH hij⟩
  · rintro rfl
    exact blockEq_ctrl_top_mem_blocks 3 (by norm_num)

/-- Deleting a vertex of a spanning 4-cycle `a - b - c - d - a` leaves a connected graph. -/
theorem blockEq_ctrl_cycle_induce {W : Type*} {H : SimpleGraph W} {a b c d : W}
    (hcov : ∀ v, v = a ∨ v = b ∨ v = c ∨ v = d) (hbc : H.Adj b c) (hcd : H.Adj c d)
    (hac : a ≠ c) : (H.induce ({a}ᶜ : Set W)).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨c, hac.symm⟩, ?_⟩
  rintro ⟨v, hv⟩
  rcases hcov v with rfl | rfl | rfl | rfl
  · exact absurd rfl hv
  · exact SimpleGraph.Adj.reachable (G := H.induce ({a}ᶜ : Set W)) hbc.symm
  · exact SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable (G := H.induce ({a}ᶜ : Set W)) hcd

/-- A labelled graph on four labels containing a spanning 4-cycle is a block. -/
theorem blockEq_ctrl_cycle_mem_blocks {H : SimpleGraph (Fin 4)} {a b c d : Fin 4}
    (hcov : ∀ v, v = a ∨ v = b ∨ v = c ∨ v = d) (hab : H.Adj a b) (hbc : H.Adj b c)
    (hcd : H.Adj c d) (hda : H.Adj d a) (hac : a ≠ c) (hbd : b ≠ d) :
    H ∈ blockRed_blocks 4 := by
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, fun v ↦ ?_⟩
  · rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨a, fun v ↦ ?_⟩
    rcases hcov v with rfl | rfl | rfl | rfl
    · exact SimpleGraph.Reachable.refl _
    · exact hab.reachable
    · exact hab.reachable.trans hbc.reachable
    · exact hda.symm.reachable
  · rcases hcov v with rfl | rfl | rfl | rfl
    · exact blockEq_ctrl_cycle_induce hcov hbc hcd hac
    · exact blockEq_ctrl_cycle_induce (fun v ↦ by have := hcov v; tauto) hcd hda hbd
    · exact blockEq_ctrl_cycle_induce (fun v ↦ by have := hcov v; tauto) hda hab hac.symm
    · exact blockEq_ctrl_cycle_induce (fun v ↦ by have := hcov v; tauto) hab hbc hbd.symm

/-- **Blocks on four labels.** A labelled graph on four labels is a block iff it contains one of
the three spanning 4-cycles `0-1-2-3`, `0-1-3-2`, `0-2-1-3`. -/
theorem blockEq_ctrl_mem_blocks_four (H : SimpleGraph (Fin 4)) :
    H ∈ blockRed_blocks 4 ↔
      (H.Adj 0 1 ∧ H.Adj 1 2 ∧ H.Adj 2 3 ∧ H.Adj 0 3) ∨
      (H.Adj 0 1 ∧ H.Adj 1 3 ∧ H.Adj 2 3 ∧ H.Adj 0 2) ∨
      (H.Adj 0 2 ∧ H.Adj 1 2 ∧ H.Adj 1 3 ∧ H.Adj 0 3) := by
  constructor
  · intro hH
    have key : ∀ v w a b : Fin 4, v ≠ w → v ≠ a → v ≠ b → w ≠ a → w ≠ b → a ≠ b →
        H.Adj v a ∨ H.Adj v b := by
      intro v w a b hvw hva hvb hwa hwb hab
      obtain ⟨w', hw', hadj⟩ := blockEq_ctrl_block_nbr (by norm_num) hH hvw
      have hne := hadj.ne
      have : w' = a ∨ w' = b := blockEq_ctrl_fin_four v w a b w' hvw hva hvb hwa hwb hab hw' hne
      rcases this with rfl | rfl
      · exact Or.inl hadj
      · exact Or.inr hadj
    have h := blockEq_ctrl_six_bits (decide (H.Adj 0 1)) (decide (H.Adj 0 2))
      (decide (H.Adj 0 3)) (decide (H.Adj 1 2)) (decide (H.Adj 1 3)) (decide (H.Adj 2 3))
    simp only [decide_eq_true_eq] at h
    refine h (key 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (key 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (key 0 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      ((key 1 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))
      ((key 1 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).imp_left SimpleGraph.Adj.symm)
      ((key 1 3 0 2 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).imp_left SimpleGraph.Adj.symm)
      ((key 2 0 1 3 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).imp_left SimpleGraph.Adj.symm)
      ((key 2 1 0 3 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).imp_left SimpleGraph.Adj.symm)
      ((key 2 3 0 1 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).imp SimpleGraph.Adj.symm SimpleGraph.Adj.symm)
      ((key 3 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).imp SimpleGraph.Adj.symm SimpleGraph.Adj.symm)
      ((key 3 1 0 2 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).imp SimpleGraph.Adj.symm SimpleGraph.Adj.symm)
      ((key 3 2 0 1 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).imp SimpleGraph.Adj.symm SimpleGraph.Adj.symm)
  · have hcov := blockEq_ctrl_fin_four_cover
    rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
    · exact blockEq_ctrl_cycle_mem_blocks (hcov 0 1 2 3 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)) h1 h2 h3 h4.symm (by decide) (by decide)
    · exact blockEq_ctrl_cycle_mem_blocks (hcov 0 1 3 2 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)) h1 h2 h3.symm h4.symm (by decide) (by decide)
    · exact blockEq_ctrl_cycle_mem_blocks (hcov 0 2 1 3 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)) h1 h2.symm h3 h4.symm (by decide) (by decide)

/-! ## Labelled graphs on four labels as six edge indicators -/

/-- The labelled graph on four labels with prescribed edge indicators (in the order
`01, 02, 03, 12, 13, 23`). -/
def blockEq_ctrl_gr (b01 b02 b03 b12 b13 b23 : Bool) : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun i j ↦
    (i = 0 ∧ j = 1 ∧ b01 = true) ∨ (i = 0 ∧ j = 2 ∧ b02 = true) ∨ (i = 0 ∧ j = 3 ∧ b03 = true) ∨
    (i = 1 ∧ j = 2 ∧ b12 = true) ∨ (i = 1 ∧ j = 3 ∧ b13 = true) ∨ (i = 2 ∧ j = 3 ∧ b23 = true)

/-- The edge `01` of `blockEq_ctrl_gr`. -/
theorem blockEq_ctrl_gr_adj01 (b01 b02 b03 b12 b13 b23 : Bool) :
    (blockEq_ctrl_gr b01 b02 b03 b12 b13 b23).Adj 0 1 ↔ b01 = true := by
  simp [blockEq_ctrl_gr, SimpleGraph.fromRel_adj]

/-- The edge `02` of `blockEq_ctrl_gr`. -/
theorem blockEq_ctrl_gr_adj02 (b01 b02 b03 b12 b13 b23 : Bool) :
    (blockEq_ctrl_gr b01 b02 b03 b12 b13 b23).Adj 0 2 ↔ b02 = true := by
  simp [blockEq_ctrl_gr, SimpleGraph.fromRel_adj]

/-- The edge `03` of `blockEq_ctrl_gr`. -/
theorem blockEq_ctrl_gr_adj03 (b01 b02 b03 b12 b13 b23 : Bool) :
    (blockEq_ctrl_gr b01 b02 b03 b12 b13 b23).Adj 0 3 ↔ b03 = true := by
  simp [blockEq_ctrl_gr, SimpleGraph.fromRel_adj]

/-- The edge `12` of `blockEq_ctrl_gr`. -/
theorem blockEq_ctrl_gr_adj12 (b01 b02 b03 b12 b13 b23 : Bool) :
    (blockEq_ctrl_gr b01 b02 b03 b12 b13 b23).Adj 1 2 ↔ b12 = true := by
  simp [blockEq_ctrl_gr, SimpleGraph.fromRel_adj]

/-- The edge `13` of `blockEq_ctrl_gr`. -/
theorem blockEq_ctrl_gr_adj13 (b01 b02 b03 b12 b13 b23 : Bool) :
    (blockEq_ctrl_gr b01 b02 b03 b12 b13 b23).Adj 1 3 ↔ b13 = true := by
  simp [blockEq_ctrl_gr, SimpleGraph.fromRel_adj]

/-- The edge `23` of `blockEq_ctrl_gr`. -/
theorem blockEq_ctrl_gr_adj23 (b01 b02 b03 b12 b13 b23 : Bool) :
    (blockEq_ctrl_gr b01 b02 b03 b12 b13 b23).Adj 2 3 ↔ b23 = true := by
  simp [blockEq_ctrl_gr, SimpleGraph.fromRel_adj]

/-- Labelled graphs on four labels correspond to six edge indicators. -/
def blockEq_ctrl_grEquiv : (Bool × Bool × Bool × Bool × Bool × Bool) ≃ SimpleGraph (Fin 4) where
  toFun b := blockEq_ctrl_gr b.1 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2.1 b.2.2.2.2.2
  invFun H := (decide (H.Adj 0 1), decide (H.Adj 0 2), decide (H.Adj 0 3), decide (H.Adj 1 2),
    decide (H.Adj 1 3), decide (H.Adj 2 3))
  left_inv := by
    rintro ⟨b01, b02, b03, b12, b13, b23⟩
    simp [blockEq_ctrl_gr_adj01, blockEq_ctrl_gr_adj02, blockEq_ctrl_gr_adj03,
      blockEq_ctrl_gr_adj12, blockEq_ctrl_gr_adj13, blockEq_ctrl_gr_adj23]
  right_inv H := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [blockEq_ctrl_gr, SimpleGraph.fromRel_adj, H.adj_comm 1 0, H.adj_comm 2 0,
        H.adj_comm 3 0, H.adj_comm 2 1, H.adj_comm 3 1, H.adj_comm 3 2]

/-- **Sum over the blocks on four labels**: the three 4-cycles, the six graphs `K₄` minus an
edge, and `K₄`. -/
theorem blockEq_ctrl_sum_blocks_four (T : SimpleGraph (Fin 4) → ℝ) :
    ∑ H ∈ blockRed_blocks 4, T H =
      T (blockEq_ctrl_gr true false true true false true) +
      T (blockEq_ctrl_gr true true false false true true) +
      T (blockEq_ctrl_gr false true true true true false) +
      T (blockEq_ctrl_gr false true true true true true) +
      T (blockEq_ctrl_gr true false true true true true) +
      T (blockEq_ctrl_gr true true false true true true) +
      T (blockEq_ctrl_gr true true true false true true) +
      T (blockEq_ctrl_gr true true true true false true) +
      T (blockEq_ctrl_gr true true true true true false) +
      T (blockEq_ctrl_gr true true true true true true) := by
  have h1 : ∑ H ∈ blockRed_blocks 4, T H = ∑ H : SimpleGraph (Fin 4),
      if (H.Adj 0 1 ∧ H.Adj 1 2 ∧ H.Adj 2 3 ∧ H.Adj 0 3) ∨
        (H.Adj 0 1 ∧ H.Adj 1 3 ∧ H.Adj 2 3 ∧ H.Adj 0 2) ∨
        (H.Adj 0 2 ∧ H.Adj 1 2 ∧ H.Adj 1 3 ∧ H.Adj 0 3) then T H else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (Finset.ext fun H ↦ ?_) fun _ _ ↦ rfl
    exact (blockEq_ctrl_mem_blocks_four H).trans (by simp)
  rw [h1, ← blockEq_ctrl_grEquiv.sum_comp]
  simp only [blockEq_ctrl_grEquiv, Equiv.coe_fn_mk, Fintype.sum_prod_type, Fintype.sum_bool,
    blockEq_ctrl_gr_adj01, blockEq_ctrl_gr_adj02, blockEq_ctrl_gr_adj03,
    blockEq_ctrl_gr_adj12, blockEq_ctrl_gr_adj13, blockEq_ctrl_gr_adj23]
  simp
  ring

/-! ## Weights of small labelled graphs -/

/-- The weight of a labelled graph on two labels. -/
theorem blockEq_ctrl_weight_two (G : SimpleGraph V) (β : ℝ) (H : SimpleGraph (Fin 2)) (o a : V) :
    blockRed_weight G β H (Fin.cons o ![a] : Fin 2 → V) =
      if H.Adj 0 1 then blockRed_mayerF G β o a else 1 := by
  change blockRed_weight G β H ![o, a] = _
  conv_lhs => simp [-mul_ite, -ite_mul, blockRed_weight, Fin.prod_univ_two]

/-- The weight of a labelled graph on three labels. -/
theorem blockEq_ctrl_weight_three (G : SimpleGraph V) (β : ℝ) (H : SimpleGraph (Fin 3))
    (o a b : V) :
    blockRed_weight G β H (Fin.cons o ![a, b] : Fin 3 → V) =
      (if H.Adj 0 1 then blockRed_mayerF G β o a else 1) *
      (if H.Adj 0 2 then blockRed_mayerF G β o b else 1) *
      (if H.Adj 1 2 then blockRed_mayerF G β a b else 1) := by
  change blockRed_weight G β H ![o, a, b] = _
  conv_lhs => simp [-mul_ite, -ite_mul, blockRed_weight, Fin.prod_univ_three]

/-- The weight of a labelled graph on four labels. -/
theorem blockEq_ctrl_weight_four (G : SimpleGraph V) (β : ℝ) (H : SimpleGraph (Fin 4))
    (o a b c : V) :
    blockRed_weight G β H (Fin.cons o ![a, b, c] : Fin 4 → V) =
      (if H.Adj 0 1 then blockRed_mayerF G β o a else 1) *
      (if H.Adj 0 2 then blockRed_mayerF G β o b else 1) *
      (if H.Adj 0 3 then blockRed_mayerF G β o c else 1) *
      (if H.Adj 1 2 then blockRed_mayerF G β a b else 1) *
      (if H.Adj 1 3 then blockRed_mayerF G β a c else 1) *
      (if H.Adj 2 3 then blockRed_mayerF G β b c else 1) := by
  change blockRed_weight G β H ![o, a, b, c] = _
  conv_lhs => simp [-mul_ite, -ite_mul, blockRed_weight, Fin.prod_univ_four]
  ring

end

end Ising3D
