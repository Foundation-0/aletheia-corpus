import Ising.PaperII.Arithmetic.SpinReversal.Definitions

set_option autoImplicit false

/-!
# Paper II, stage P2N: the directional polynomials `Q_G^{(d)}`, `G_m^{(d)}`, `C_n^{(d)}`

Source: Appendix G of the paper, l.26-132 (`appendices/G-dimensional-reduction.tex`).

* The edge boundary of `S` has `2 p_i(S)` edges in direction `i` (`p2N_boundary_*`, G.03).
* `Q_G^{(d)}` is the partition function divided by the all-plus weight, on the torus and with plus
  boundary (`p2N_normalization_*`, G.04); agreement with `p2A_QDir` (`p2N_QT_eq_QDir`,
  `p2N_QB_eq_QDir`).
* The Kummer trace of `Φ_G^{(d)}` (`p2N_trace_*`, G.05).
* The recursion of the occupation ratio (`p2N_ratio_rec`, G.06), its locality
  (`p2N_ratio_local`, G.07), `G_m^{(d)} ∈ ℤ[𝐲]` (`p2N_G_spec`, G.08).
* Degrees (`p2N_degree_*`, G.12), the parity remark (`p2N_C_eq`, G.13) and `C_1^{(d)} = 1 - Y_d`
  (`p2N_C_one`, G.15).
-/

open Polynomial
open scoped PowerSeries

namespace Ising3D

/-! ### The edge boundary (G.03) -/

/-- The number of `z ∈ S` with `z - v ∈ S` is the number of `x ∈ S` with `x + v ∈ S`. -/
theorem p2N_card_sub_mem {H : Type*} [AddCommGroup H] [DecidableEq H] (v : H) (S : Finset H) :
    (S.filter fun z ↦ z - v ∈ S).card = (S.filter fun x ↦ x + v ∈ S).card := by
  refine Finset.card_bij' (fun z _ ↦ z - v) (fun x _ ↦ x + v) ?_ ?_ ?_ ?_
  · intro z hz
    rw [Finset.mem_filter] at hz ⊢
    exact ⟨hz.2, by rw [sub_add_cancel]; exact hz.1⟩
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.2, by rw [add_sub_cancel_right]; exact hx.1⟩
  · intro z _
    exact sub_add_cancel z v
  · intro x _
    exact add_sub_cancel_right x v

/-- The set of the `x` such that exactly one of `x`, `x + v` lies in the finite set `S` is finite.
-/
theorem p2N_cut_eq {H : Type*} [AddCommGroup H] [DecidableEq H] (v : H) (S : Finset H) :
    {x : H | ¬(x ∈ S ↔ x + v ∈ S)} =
      (((S.filter fun x ↦ x + v ∉ S) ∪ ((S.filter fun z ↦ z - v ∉ S).image fun z ↦ z - v) :
        Finset H) : Set H) := by
  ext x
  rw [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_coe, Finset.mem_filter,
    Finset.mem_image]
  change ¬(x ∈ S ↔ x + v ∈ S) ↔ _
  constructor
  · intro h
    by_cases hx : x ∈ S
    · exact Or.inl ⟨hx, fun h1 ↦ h ⟨fun _ ↦ h1, fun _ ↦ hx⟩⟩
    · have h1 : x + v ∈ S := by
        by_contra h1
        exact h ⟨fun h2 ↦ absurd h2 hx, fun h2 ↦ absurd h2 h1⟩
      refine Or.inr ⟨x + v, Finset.mem_filter.2 ⟨h1, ?_⟩, add_sub_cancel_right x v⟩
      rw [add_sub_cancel_right]
      exact hx
  · rintro (⟨h1, h2⟩ | ⟨z, hz, rfl⟩) h
    · exact h2 (h.1 h1)
    · rw [Finset.mem_filter] at hz
      exact hz.2 (h.2 (by rw [sub_add_cancel]; exact hz.1))

/-- The number of the `x` such that exactly one of `x`, `x + v` lies in `S` is
`2 (|S| - #{x ∈ S | x + v ∈ S})`: each vertex of `S` has two incidences, each internal edge accounts
for two of them. -/
theorem p2N_cut_ncard {H : Type*} [AddCommGroup H] [DecidableEq H] (v : H) (S : Finset H) :
    {x : H | ¬(x ∈ S ↔ x + v ∈ S)}.ncard = 2 * (S.card - (S.filter fun x ↦ x + v ∈ S).card) := by
  rw [p2N_cut_eq, Set.ncard_coe_finset, Finset.card_union_of_disjoint,
    Finset.card_image_of_injective]
  · have h1 := Finset.card_filter_add_card_filter_not (s := S) (fun x ↦ x + v ∈ S)
    have h2 := Finset.card_filter_add_card_filter_not (s := S) (fun x ↦ x - v ∈ S)
    rw [p2N_card_sub_mem] at h2
    omega
  · exact sub_left_injective
  · rw [Finset.disjoint_left]
    intro x hx hx'
    rw [Finset.mem_filter] at hx
    rw [Finset.mem_image] at hx'
    obtain ⟨z, hz, rfl⟩ := hx'
    exact (Finset.mem_filter.1 hz).2 hx.1

/-- `e_i(S) ≤ |S|`. -/
theorem p2N_ei_le {H : Type*} [AddCommGroup H] [DecidableEq H] {d : ℕ} (u : Fin d → H)
    (S : Finset H) (i : Fin d) : p2N_ei u S i ≤ S.card :=
  Finset.card_filter_le _ _

/-- `p_i(S) + e_i(S) = |S|`. -/
theorem p2N_pi_add_ei {H : Type*} [AddCommGroup H] [DecidableEq H] {d : ℕ} (u : Fin d → H)
    (S : Finset H) (i : Fin d) : p2N_pi u S i + p2N_ei u S i = S.card :=
  Nat.sub_add_cancel (p2N_ei_le u S i)

/-- `p_i(∅) = 0`. -/
theorem p2N_pi_empty {H : Type*} [AddCommGroup H] [DecidableEq H] {d : ℕ} (u : Fin d → H)
    (i : Fin d) : p2N_pi u ∅ i = 0 := by
  rw [p2N_pi, Finset.card_empty, Nat.zero_sub]

/-- "Each vertex in `S` is incident to two edges parallel to axis `i`" (Appendix G l.43-46), for the
bonds `(x, i) = {x, x + e_i}` of the torus, any side lengths `N_i ≥ 1`: the number of bonds in
direction `i` with exactly one endpoint in `S` is `2 p_i(S)`. -/
theorem p2N_boundary_torus {d : ℕ} (N : Fin d → ℕ) [∀ i, NeZero (N i)]
    (S : Finset (p2A_TorusSite N)) (i : Fin d) :
    (Finset.univ.filter fun x : p2A_TorusSite N ↦ ¬(x ∈ S ↔ x + p2N_tu N i ∈ S)).card =
      2 * p2N_pi (p2N_tu N) S i := by
  have h := p2N_cut_ncard (p2N_tu N i) S
  rw [← Set.ncard_coe_finset, Finset.coe_filter]
  simp only [Finset.mem_univ, true_and]
  exact h

/-- Edges in direction `v`, as unordered pairs, correspond to their first ends when `2v ≠ 0`. -/
theorem p2N_edges_ncard {H : Type*} [AddCommGroup H] [DecidableEq H] {d : ℕ} (u : Fin d → H)
    (i : Fin d) (h0 : u i ≠ 0) (h2 : u i + u i ≠ 0) (P : H → Prop) :
    {e ∈ (p2G_stepGraph u).edgeSet | ∃ x, e = s(x, x + u i) ∧ P x}.ncard = {x | P x}.ncard := by
  have h : {e ∈ (p2G_stepGraph u).edgeSet | ∃ x, e = s(x, x + u i) ∧ P x} =
      (fun x ↦ s(x, x + u i)) '' {x | P x} := by
    ext e
    constructor
    · rintro ⟨-, x, rfl, hx⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨?_, x, rfl, hx⟩
      rw [SimpleGraph.mem_edgeSet]
      exact ⟨fun h ↦ h0 (left_eq_add.1 h), i, Or.inl rfl⟩
  rw [h, Set.ncard_image_of_injective]
  intro x y hxy
  rcases Sym2.eq_iff.1 hxy with ⟨h1, -⟩ | ⟨h1, h3⟩
  · exact h1
  · exfalso
    apply h2
    have h4 : y + (u i + u i) = y := by rw [← add_assoc, ← h1, h3]
    exact add_eq_left.1 h4

/-- (G.03, torus) For side lengths at least three, "the edge boundary of `S` contains `2 p_i(S)`
edges in direction `i`, where `p_i(S) = |S| - e_i(S)`": edges are unordered pairs `{x, x + e_i}`
of the graph of the torus, and `e_i(S)` counts those with both endpoints in `S`. -/
theorem p2N_boundary_torus_edges {d : ℕ} (N : Fin d → ℕ) [∀ i, NeZero (N i)]
    (hN : ∀ i, 3 ≤ N i) (S : Finset (p2A_TorusSite N)) (i : Fin d) :
    {e ∈ (p2G_stepGraph (p2N_tu N)).edgeSet | ∃ x, e = s(x, x + p2N_tu N i) ∧
        ¬(x ∈ S ↔ x + p2N_tu N i ∈ S)}.ncard = 2 * p2N_pi (p2N_tu N) S i ∧
      {e ∈ (p2G_stepGraph (p2N_tu N)).edgeSet | ∃ x, e = s(x, x + p2N_tu N i) ∧
        x ∈ S ∧ x + p2N_tu N i ∈ S}.ncard = p2N_ei (p2N_tu N) S i ∧
      p2N_ei (p2N_tu N) S i ≤ S.card := by
  have hs := p2G_torus_steps N hN
  have h2 : p2N_tu N i + p2N_tu N i ≠ 0 := hs.2 i i
  have h0 : p2N_tu N i ≠ 0 := fun h ↦ h2 (by rw [h, add_zero])
  refine ⟨?_, ?_, p2N_ei_le _ _ _⟩
  · rw [p2N_edges_ncard _ i h0 h2 fun x ↦ ¬(x ∈ S ↔ x + p2N_tu N i ∈ S)]
    exact p2N_cut_ncard _ S
  · rw [p2N_edges_ncard _ i h0 h2 fun x ↦ x ∈ S ∧ x + p2N_tu N i ∈ S, p2N_ei,
      ← Set.ncard_coe_finset, Finset.coe_filter]

/-- (G.03, plus boundary) "For a box we take the edge boundary in the full lattice, including edges
joining `S` to the exterior": for every finite `S ⊆ ℤ^d` the edge boundary of `S` in `ℤ^d` contains
`2 p_i(S)` edges in direction `i`, `p_i(S) = |S| - e_i(S)`. -/
theorem p2N_boundary_box {d : ℕ} (S : Finset (Fin d → ℤ)) (i : Fin d) :
    {e ∈ (p2G_stepGraph (p2N_lu d)).edgeSet | ∃ x, e = s(x, x + p2N_lu d i) ∧
        ¬(x ∈ S ↔ x + p2N_lu d i ∈ S)}.ncard = 2 * p2N_pi (p2N_lu d) S i ∧
      {e ∈ (p2G_stepGraph (p2N_lu d)).edgeSet | ∃ x, e = s(x, x + p2N_lu d i) ∧
        x ∈ S ∧ x + p2N_lu d i ∈ S}.ncard = p2N_ei (p2N_lu d) S i ∧
      p2N_ei (p2N_lu d) S i ≤ S.card := by
  have hs := p2G_lat_steps d
  have h2 : p2N_lu d i + p2N_lu d i ≠ 0 := hs.2 i i
  have h0 : p2N_lu d i ≠ 0 := fun h ↦ h2 (by rw [h, add_zero])
  refine ⟨?_, ?_, p2N_ei_le _ _ _⟩
  · rw [p2N_edges_ncard _ i h0 h2 fun x ↦ ¬(x ∈ S ↔ x + p2N_lu d i ∈ S)]
    exact p2N_cut_ncard _ S
  · rw [p2N_edges_ncard _ i h0 h2 fun x ↦ x ∈ S ∧ x + p2N_lu d i ∈ S, p2N_ei,
      ← Set.ncard_coe_finset, Finset.coe_filter]

/-! ### The normalized partition function (G.04) -/

/-- `e_i(S)` counts the bonds `(x, i)` inside `S`. -/
theorem p2N_ei_eq {H : Type*} [AddCommGroup H] [DecidableEq H] {d : ℕ} (u : Fin d → H)
    (S : Finset H) (i : Fin d) :
    ((p2G_stepBonds u S).filter fun b ↦ b.2 = i).card = p2N_ei u S i := by
  refine Finset.card_bij' (fun b _ ↦ b.1) (fun x _ ↦ (x, i)) ?_ ?_ ?_ ?_
  · intro b hb
    rw [Finset.mem_filter, p2G_mem_stepBonds] at hb
    rw [Finset.mem_filter, ← hb.2]
    exact hb.1
  · intro x hx
    rw [Finset.mem_filter] at hx
    rw [Finset.mem_filter, p2G_mem_stepBonds]
    exact ⟨hx, rfl⟩
  · intro b hb
    exact Prod.ext rfl (Finset.mem_filter.1 hb).2.symm
  · intro x _
    rfl

/-- The directional polynomial of the torus is the polynomial `p2A_QDir` of stage P2A. -/
theorem p2N_QT_eq_QDir {d : ℕ} (N : Fin d → ℕ) [∀ i, NeZero (N i)] {R : Type*} [CommRing R]
    (t : R) (y : Fin d → R) :
    p2N_QT N t y = p2A_QDir (p2A_torusdSrc N) (p2A_torusdDst N) (p2A_torusdDir N) t y := by
  rw [p2N_QT, p2N_Q, p2A_QDir, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S _ ↦ congrArg (t ^ S.card * ·)
    (Finset.prod_congr rfl fun i _ ↦ congrArg (fun n ↦ y i ^ (S.card - n)) ?_)
  rw [← p2N_ei_eq]
  refine congrArg Finset.card ?_
  ext b
  rw [Finset.mem_filter, Finset.mem_filter, p2G_mem_stepBonds, p2A_inner, Finset.mem_filter]
  exact ⟨fun h ↦ ⟨⟨Finset.mem_univ _, h.1⟩, h.2⟩, fun h ↦ ⟨h.1.2, h.2⟩⟩

/-- The directional polynomial of a finite `V ⊆ ℤ^d` is the polynomial `p2A_QDir` of stage P2A. -/
theorem p2N_QB_eq_QDir {d : ℕ} (V : Finset (Fin d → ℤ)) {R : Type*} [CommRing R]
    (t : R) (y : Fin d → R) :
    p2N_QB V t y = p2A_QDir (p2A_latSrc V) (p2A_latDst V) (p2A_latDir V) t y := by
  rw [p2N_QB, p2N_Q, p2A_QDir]
  symm
  refine Finset.sum_bij (fun S _ ↦ S.map (Function.Embedding.subtype _)) ?_ ?_ ?_ ?_
  · intro S _
    rw [Finset.mem_powerset]
    intro x hx
    obtain ⟨z, -, rfl⟩ := Finset.mem_map.1 hx
    exact z.2
  · intro S _ T _ h
    exact Finset.map_injective _ h
  · intro S hS
    refine ⟨S.subtype (· ∈ V), Finset.mem_univ _, ?_⟩
    rw [Finset.subtype_map]
    exact Finset.filter_true_of_mem fun x hx ↦ Finset.mem_powerset.1 hS hx
  · intro S _
    rw [Finset.card_map]
    refine congrArg (t ^ S.card * ·) (Finset.prod_congr rfl fun i _ ↦ ?_)
    rw [p2N_pi, Finset.card_map]
    refine congrArg (fun n ↦ y i ^ (S.card - n)) ?_
    have hm : ∀ x : {x // x ∈ V}, (x : Fin d → ℤ) ∈ S.map (Function.Embedding.subtype _) ↔
        x ∈ S := fun x ↦ Finset.mem_map' (Function.Embedding.subtype (· ∈ V))
    refine Finset.card_bij (fun b _ ↦ (b.1.1 : Fin d → ℤ)) ?_ ?_ ?_
    · intro b hb
      rw [Finset.mem_filter, p2A_inner, Finset.mem_filter] at hb
      obtain ⟨⟨-, h1, h2⟩, h3⟩ := hb
      rw [Finset.mem_filter]
      refine ⟨(hm _).2 h1, ?_⟩
      have h4 := (hm _).2 h2
      have h5 : b.1.2 = i := h3
      rw [← h5]
      exact h4
    · intro b hb b' hb' h
      rw [Finset.mem_filter] at hb hb'
      exact Subtype.ext (Prod.ext h (hb.2.trans hb'.2.symm))
    · intro x hx
      rw [Finset.mem_filter] at hx
      obtain ⟨x1, hx1, rfl⟩ := Finset.mem_map.1 hx.1
      obtain ⟨x2, hx2, hx2'⟩ := Finset.mem_map.1 hx.2
      have hV2 : (x1 : Fin d → ℤ) + Pi.single i 1 ∈ V := by
        have h : (x2 : Fin d → ℤ) = (x1 : Fin d → ℤ) + Pi.single i 1 := hx2'
        rw [← h]
        exact x2.2
      refine ⟨⟨((x1 : Fin d → ℤ), i), Finset.mem_filter.2
        ⟨Finset.mem_product.2 ⟨x1.2, Finset.mem_univ _⟩, hV2⟩⟩, ?_, rfl⟩
      rw [Finset.mem_filter, p2A_inner, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, ?_, ?_⟩, rfl⟩
      · exact hx1
      · have h4 : p2A_latDst V ⟨((x1 : Fin d → ℤ), i), Finset.mem_filter.2
            ⟨Finset.mem_product.2 ⟨x1.2, Finset.mem_univ _⟩, hV2⟩⟩ = x2 := Subtype.ext hx2'.symm
        rw [h4]
        exact hx2

/-- `s_x s_y = 1 - 2 [exactly one of x, y is a minus spin]`. -/
theorem p2N_spin_mul {α : Type*} [DecidableEq α] (S : Finset α) (x y : α) :
    spin S x * spin S y = 1 - 2 * if ¬(x ∈ S ↔ y ∈ S) then (1 : ℝ) else 0 := by
  unfold spin
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> norm_num [hx, hy]

/-- `s_x = 1 - 2 [x ∈ S]`. -/
theorem p2N_spin_eq {α : Type*} [DecidableEq α] (S : Finset α) (x : α) :
    spin S x = 1 - 2 * if x ∈ S then (1 : ℝ) else 0 := by
  unfold spin
  by_cases hx : x ∈ S <;> norm_num [hx]

/-- `Σ_{x ∈ V} s_x = |V| - 2|S|` for `S ⊆ V`. -/
theorem p2N_sum_spin {α : Type*} [DecidableEq α] (V S : Finset α) (hS : S ⊆ V) :
    ∑ x ∈ V, spin S x = (V.card : ℝ) - 2 * S.card := by
  simp only [p2N_spin_eq]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const,
    nsmul_eq_mul, mul_one, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hS]

/-- The volume of the torus is `∏ N_i`. -/
theorem p2N_card_torus {d : ℕ} (N : Fin d → ℕ) [∀ i, NeZero (N i)] :
    Fintype.card (p2A_TorusSite N) = ∏ i, N i := by
  rw [Fintype.card_pi]
  exact Finset.prod_congr rfl fun i _ ↦ ZMod.card (N i)

/-- The energy of a configuration on the torus. -/
theorem p2N_energy_torus {d : ℕ} (N : Fin d → ℕ) [∀ i, NeZero (N i)] (K : Fin d → ℝ)
    (S : Finset (p2A_TorusSite N)) :
    ∑ b : p2A_TorusSite N × Fin d, K b.2 * (spin S b.1 * spin S (b.1 + p2N_tu N b.2)) =
      ((∏ i, N i : ℕ) : ℝ) * ∑ i, K i - 4 * ∑ i, K i * p2N_pi (p2N_tu N) S i := by
  rw [Fintype.sum_prod_type_right]
  have h : ∀ i, ∑ x, K i * (spin S x * spin S (x + p2N_tu N i)) =
      ((∏ i, N i : ℕ) : ℝ) * K i - 4 * (K i * p2N_pi (p2N_tu N) S i) := by
    intro i
    simp only [p2N_spin_mul]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole,
      p2N_boundary_torus, Finset.sum_const, Finset.card_univ, p2N_card_torus, nsmul_eq_mul,
      mul_one]
    push_cast
    ring
  rw [Finset.sum_congr rfl fun i _ ↦ h i, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum]

/-- The Boltzmann weight of `S` on the torus is the all-plus weight times
`t^{|S|} ∏_i y_i^{p_i(S)}`. -/
theorem p2N_wT_eq {d : ℕ} (N : Fin d → ℕ) [∀ i, NeZero (N i)] (K : Fin d → ℝ) (h : ℝ)
    (S : Finset (p2A_TorusSite N)) :
    p2N_wT N K h S = Real.exp (((∏ i, N i : ℕ) : ℝ) * (h + ∑ i, K i)) *
      (Real.exp (-2 * h) ^ S.card * ∏ i, p2N_y K i ^ p2N_pi (p2N_tu N) S i) := by
  have h1 : ∑ x : p2A_TorusSite N, spin S x = ((∏ i, N i : ℕ) : ℝ) - 2 * S.card := by
    rw [p2N_sum_spin _ _ (Finset.subset_univ S), Finset.card_univ, p2N_card_torus]
  have h2 : ∏ i, p2N_y K i ^ p2N_pi (p2N_tu N) S i =
      Real.exp (-4 * ∑ i, K i * p2N_pi (p2N_tu N) S i) := by
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [p2N_y, ← Real.exp_natCast_mul]
    congr 1
    ring
  rw [p2N_wT, p2N_energy_torus, h1, h2, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- The all-plus weight on the torus. -/
theorem p2N_wT_empty {d : ℕ} (N : Fin d → ℕ) [∀ i, NeZero (N i)] (K : Fin d → ℝ) (h : ℝ) :
    p2N_wT N K h ∅ = Real.exp (((∏ i, N i : ℕ) : ℝ) * (h + ∑ i, K i)) := by
  rw [p2N_wT_eq]
  simp [p2N_pi_empty]

/-- `Z_V = exp[V(h + Σ K_i)] Q_V(e^{-2h}, 𝐲)` on the torus. -/
theorem p2N_ZT_eq {d : ℕ} (N : Fin d → ℕ) [∀ i, NeZero (N i)] (K : Fin d → ℝ) (h : ℝ) :
    p2N_ZT N K h = Real.exp (((∏ i, N i : ℕ) : ℝ) * (h + ∑ i, K i)) *
      p2N_QT N (Real.exp (-2 * h)) (p2N_y K) := by
  rw [p2N_ZT, p2N_QT, p2N_Q, Finset.powerset_univ, Finset.mul_sum]
  exact Finset.sum_congr rfl fun S _ ↦ p2N_wT_eq N K h S

/-- (eq:directional-Q) on the torus: "dividing the partition function by the Boltzmann weight of
the all-plus configuration gives the normalized partition function" `Q_V^{(d)}(t, 𝐲)`,
`t = e^{-2h}`, `y_i = e^{-4K_i}`; the all-plus weight is `exp[V(h + Σ_i K_i)]` (l.160-161). -/
theorem p2N_normalization_torus {d : ℕ} (N : Fin d → ℕ) [∀ i, NeZero (N i)] (K : Fin d → ℝ)
    (h : ℝ) :
    p2N_ZT N K h / p2N_wT N K h ∅ = p2N_QT N (Real.exp (-2 * h)) (p2N_y K) ∧
      p2N_wT N K h ∅ = Real.exp (((∏ i, N i : ℕ) : ℝ) * (h + ∑ i, K i)) := by
  refine ⟨?_, p2N_wT_empty N K h⟩
  rw [p2N_wT_empty, p2N_ZT_eq, mul_div_cancel_left₀ _ (Real.exp_pos _).ne']

/-- A bond `(x, i)` touches `V` iff `x ∈ V` or `x + e_i ∈ V`. -/
theorem p2N_mem_touch {d : ℕ} (V : Finset (Fin d → ℤ)) (b : (Fin d → ℤ) × Fin d) :
    b ∈ p2N_touch V ↔ b.1 ∈ V ∨ b.1 + p2N_lu d b.2 ∈ V := by
  rw [p2N_touch, Finset.mem_union, Finset.mem_product, Finset.mem_image]
  refine or_congr ⟨fun h ↦ h.1, fun h ↦ ⟨h, Finset.mem_univ _⟩⟩ ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨c, hc, rfl⟩
    rw [sub_add_cancel]
    exact (Finset.mem_product.1 hc).1
  · exact ⟨(b.1 + p2N_lu d b.2, b.2), Finset.mem_product.2 ⟨h, Finset.mem_univ _⟩,
      Prod.ext (add_sub_cancel_right _ _) rfl⟩

/-- The bonds in direction `i` touching `V ⊇ S` with exactly one end in `S` are `2 p_i(S)` in
number. -/
theorem p2N_card_touch_cut {d : ℕ} (V S : Finset (Fin d → ℤ)) (hS : S ⊆ V) (i : Fin d) :
    ((p2N_touch V).filter fun b ↦ b.2 = i ∧ ¬(b.1 ∈ S ↔ b.1 + p2N_lu d b.2 ∈ S)).card =
      2 * p2N_pi (p2N_lu d) S i := by
  rw [p2N_pi, p2N_ei, ← p2N_cut_ncard (p2N_lu d i) S, ← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun b _ ↦ b.1) ?_ ?_ ?_
  · intro b hb
    obtain ⟨-, rfl, h⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hb)
    exact h
  · intro b b' hb hb' h
    have h1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hb)).2.1
    have h2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hb')).2.1
    exact Prod.ext h (h1.trans h2.symm)
  · intro x hx
    have hx' : ¬(x ∈ S ↔ x + p2N_lu d i ∈ S) := hx
    refine ⟨(x, i), Finset.mem_coe.2 (Finset.mem_filter.2 ⟨(p2N_mem_touch V _).2 ?_, rfl, hx'⟩),
      rfl⟩
    by_cases h1 : x ∈ S
    · exact Or.inl (hS h1)
    · refine Or.inr (hS ?_)
      by_contra h2
      exact hx' ⟨fun h ↦ absurd h h1, fun h ↦ absurd h h2⟩

/-- The Boltzmann weight of `S ⊆ V` with plus boundary is the all-plus weight times
`t^{|S|} ∏_i y_i^{p_i(S)}`. -/
theorem p2N_wP_eq {d : ℕ} (V : Finset (Fin d → ℤ)) (K : Fin d → ℝ) (h : ℝ)
    (S : Finset (Fin d → ℤ)) (hS : S ⊆ V) :
    p2N_wP V K h S = Real.exp ((V.card : ℝ) * h + ∑ b ∈ p2N_touch V, K b.2) *
      (Real.exp (-2 * h) ^ S.card * ∏ i, p2N_y K i ^ p2N_pi (p2N_lu d) S i) := by
  have h2 : ∏ i, p2N_y K i ^ p2N_pi (p2N_lu d) S i =
      Real.exp (-4 * ∑ i, K i * p2N_pi (p2N_lu d) S i) := by
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [p2N_y, ← Real.exp_natCast_mul]
    congr 1
    ring
  have h3 : ∑ b ∈ p2N_touch V, K b.2 * (spin S b.1 * spin S (b.1 + p2N_lu d b.2)) =
      ∑ b ∈ p2N_touch V, K b.2 - 4 * ∑ i, K i * p2N_pi (p2N_lu d) S i := by
    simp only [p2N_spin_mul, mul_sub, mul_one]
    rw [Finset.sum_sub_distrib, ← Finset.sum_fiberwise (p2N_touch V) (fun b ↦ b.2)
      (fun b ↦ K b.2 * (2 * if ¬(b.1 ∈ S ↔ b.1 + p2N_lu d b.2 ∈ S) then (1 : ℝ) else 0)),
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h4 : ∀ b ∈ (p2N_touch V).filter (fun b ↦ b.2 = i),
        K b.2 * (2 * if ¬(b.1 ∈ S ↔ b.1 + p2N_lu d b.2 ∈ S) then (1 : ℝ) else 0) =
          K i * 2 * if ¬(b.1 ∈ S ↔ b.1 + p2N_lu d b.2 ∈ S) then (1 : ℝ) else 0 := by
      intro b hb
      rw [(Finset.mem_filter.1 hb).2, mul_assoc]
    rw [Finset.sum_congr rfl h4, ← Finset.mul_sum, Finset.sum_boole, Finset.filter_filter,
      p2N_card_touch_cut V S hS i]
    push_cast
    ring
  rw [p2N_wP, h3, p2N_sum_spin V S hS, h2, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- (eq:directional-Q) with plus boundary conditions on a finite `V ⊆ ℤ^d` (a box): the partition
function divided by the weight of the all-plus configuration is `Q_V^{(d)}(t, 𝐲)`. -/
theorem p2N_normalization_box {d : ℕ} (V : Finset (Fin d → ℤ)) (K : Fin d → ℝ) (h : ℝ) :
    p2N_ZP V K h / p2N_wP V K h ∅ = p2N_QB V (Real.exp (-2 * h)) (p2N_y K) ∧
      p2N_wP V K h ∅ = Real.exp ((V.card : ℝ) * h + ∑ b ∈ p2N_touch V, K b.2) := by
  have h0 : p2N_wP V K h ∅ = Real.exp ((V.card : ℝ) * h + ∑ b ∈ p2N_touch V, K b.2) := by
    rw [p2N_wP_eq V K h ∅ (Finset.empty_subset V)]
    simp [p2N_pi_empty]
  refine ⟨?_, h0⟩
  have h1 : p2N_ZP V K h = Real.exp ((V.card : ℝ) * h + ∑ b ∈ p2N_touch V, K b.2) *
      p2N_QB V (Real.exp (-2 * h)) (p2N_y K) := by
    rw [p2N_ZP, p2N_QB, p2N_Q, Finset.mul_sum]
    exact Finset.sum_congr rfl fun S hS ↦ p2N_wP_eq V K h S (Finset.mem_powerset.1 hS)
  rw [h0, h1, mul_div_cancel_left₀ _ (Real.exp_pos _).ne']

/-! ### The Kummer trace (G.05) -/

/-- (Appendix G l.47-59) For `d ≤ 3` the normalized Kummer trace `T_7` of (eq:trace) extracts the
constant term of
`Φ_G^{(d)} = ∏_v (1 + t Y_d z_v^{-d_v}) ∏_i ∏_{{v,w} ∈ E_i} (1 + z_v + z_w + y_i⁻¹ z_v z_w)`,
and this constant term is `Q_G^{(d)}(t, 𝐲)`, over `ℚ(ζ_7, t, y_1, …, y_d)`: the torus. -/
theorem p2N_trace_torus {d : ℕ} (hd : d ≤ 3) (N : Fin d → ℕ) [∀ i, NeZero (N i)] :
    p2A_Tq (p2A_kd d 7) (p2A_TorusSite N) 7
        (p2A_PhiDir (p2A_torusdSrc N) (p2A_torusdDst N) (p2A_torusdDir N) (p2A_td d 7)
          (p2A_yd d 7)) =
      algebraMap (p2A_kd d 7) (p2A_Estar (p2A_kd d 7) (p2A_TorusSite N) 7)
        (p2A_CT (p2A_PhiL (p2A_torusdSrc N) (p2A_torusdDst N)
          (p2A_dirA (p2A_td d 7) (p2A_yd d 7)) (p2A_dirW (p2A_torusdDir N) (p2A_yd d 7)))) ∧
    p2A_CT (p2A_PhiL (p2A_torusdSrc N) (p2A_torusdDst N)
        (p2A_dirA (p2A_td d 7) (p2A_yd d 7)) (p2A_dirW (p2A_torusdDir N) (p2A_yd d 7))) =
      p2N_QT N (p2A_td d 7) (p2A_yd d 7) := by
  rw [p2N_QT_eq_QDir]
  exact p2A_trace4_general (p2A_zetad_primitive d 7) _ _ _ (p2A_torusd_hsrc N) _ _
    (p2A_yd_ne_zero d 7) (fun v ↦ by rw [p2A_torusd_deg]; omega)

/-- (Appendix G l.47-59) The same for a finite `V ⊆ ℤ^d`, `d ≤ 3`, with plus boundary conditions
(a box); `d_v` is the degree inside `V`. -/
theorem p2N_trace_box {d : ℕ} (hd : d ≤ 3) (V : Finset (Fin d → ℤ)) :
    p2A_Tq (p2A_kd d 7) {x // x ∈ V} 7
        (p2A_PhiDir (p2A_latSrc V) (p2A_latDst V) (p2A_latDir V) (p2A_td d 7) (p2A_yd d 7)) =
      algebraMap (p2A_kd d 7) (p2A_Estar (p2A_kd d 7) {x // x ∈ V} 7)
        (p2A_CT (p2A_PhiL (p2A_latSrc V) (p2A_latDst V)
          (p2A_dirA (p2A_td d 7) (p2A_yd d 7)) (p2A_dirW (p2A_latDir V) (p2A_yd d 7)))) ∧
    p2A_CT (p2A_PhiL (p2A_latSrc V) (p2A_latDst V)
        (p2A_dirA (p2A_td d 7) (p2A_yd d 7)) (p2A_dirW (p2A_latDir V) (p2A_yd d 7))) =
      p2N_QB V (p2A_td d 7) (p2A_yd d 7) := by
  rw [p2N_QB_eq_QDir]
  exact p2A_trace4_general (p2A_zetad_primitive d 7) _ _ _ (p2A_lat_hsrc V) _ _
    (p2A_yd_ne_zero d 7) (fun v ↦ by have h := p2A_lat_deg_le V v; omega)

/-- (Appendix G l.58-59) "The vertex and edge factors selected by `S` yield
`t^{|S|} Y_d^{|S|} ∏_i y_i^{-e_i(S)}` as required": summed over `S ⊆ W` these products are
`Q^{(d)}(t, 𝐲)`, for a finite part `W` of any lattice, when the `y_i` are units. -/
theorem p2N_Q_factors {H : Type*} [AddCommGroup H] [DecidableEq H] {d : ℕ} (u : Fin d → H)
    (W : Finset H) {k : Type*} [Field k] (t : k) (y : Fin d → k) (hy : ∀ i, y i ≠ 0) :
    ∑ S ∈ W.powerset, t ^ S.card * (∏ i, y i) ^ S.card * ∏ i, ((y i)⁻¹) ^ p2N_ei u S i =
      p2N_Q u W t y := by
  rw [p2N_Q]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [mul_assoc, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine congrArg (t ^ S.card * ·) (Finset.prod_congr rfl fun i _ ↦ ?_)
  conv_lhs => rw [← p2N_pi_add_ei u S i]
  rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ (hy i), one_pow, mul_one]

/-! ### The occupation ratio (G.06, G.07) and `G_m^{(d)}` (G.08) -/

/-- `ℤ[𝐲] → ℚ(𝐲)` is injective. -/
theorem p2N_emb_injective (d : ℕ) : Function.Injective (p2N_emb d) := by
  rw [p2N_emb, RingHom.coe_comp]
  exact (IsFractionRing.injective _ _).comp (MvPolynomial.map_injective _ Int.cast_injective)

/-- `y_i ≠ 0` in `ℚ(𝐲)`. -/
theorem p2N_yE_ne_zero (d : ℕ) (i : Fin d) : p2N_yE d i ≠ 0 := by
  rw [p2N_yE, Ne, map_eq_zero_iff _ (p2N_emb_injective d)]
  exact MvPolynomial.X_ne_zero i

/-- The activity `t Y_d` has positive order. -/
theorem p2N_act_constantCoeff {d : ℕ} :
    PowerSeries.constantCoeff
      (PowerSeries.X * PowerSeries.C (∏ i, p2N_yE d i) : (p2N_E d)⟦X⟧) = 0 := by
  rw [map_mul, PowerSeries.constantCoeff_X, zero_mul]

/-- The root ratio `𝓡_o` has constant term zero. -/
theorem p2N_R_constantCoeff {d : ℕ} (N : Fin d → ℕ) [∀ i, NeZero (N i)] (o : p2A_TorusSite N) :
    PowerSeries.constantCoeff (p2N_R N o) = 0 := by
  exact p2G_ratio_constantCoeff _ _ _ _ (fun _ _ ↦ p2N_act_constantCoeff) o (Finset.mem_univ o)

/-- (Appendix G l.61-74) The recursion of the occupation ratio with one weight per axis. On any
part `W` of the torus (sides at least three), with activities `λ_x ∈ ℚ(𝐲)⟦t⟧` of positive order,
for an ordering `w_1, …, w_k` of the neighbours of `v` in `W`, `w_j` in direction `i(j)`:
`𝓡_v = λ_v ∏_j (1 + q_{i(j)} 𝓡_{w_j}^{(j)})/(1 + 𝓡_{w_j}^{(j)})`, `q_i = y_i⁻¹`, where `𝓡^{(j)}`
is the ratio on `W - v` with the activities shifted by the preceding edges. "Every shifted activity
remains proportional to `t`" is the second clause. -/
theorem p2N_ratio_rec {d : ℕ} (N : Fin d → ℕ) [∀ i, NeZero (N i)] (hN : ∀ i, 3 ≤ N i)
    (W : Finset (p2A_TorusSite N)) (a : p2A_TorusSite N → (p2N_E d)⟦X⟧) (v : p2A_TorusSite N)
    (hv : v ∈ W) {k : ℕ} (nb : Fin k → p2A_TorusSite N)
    (hnb : p2G_Enum (p2G_stepGraph (p2N_tu N)) W v nb) (ax : Fin k → Fin d)
    (hax : ∀ j, nb j = v + p2N_tu N (ax j) ∨ v = nb j + p2N_tu N (ax j)) :
    ((∀ x ∈ W, PowerSeries.constantCoeff (a x) = 0) →
      p2G_ratio (p2G_stepGraph (p2N_tu N))
          (p2G_stepW (p2N_tu N) fun i ↦ PowerSeries.C (p2N_yE d i)⁻¹) W a v =
        a v * ∏ j : Fin k, p2G_factor (PowerSeries.C (p2N_yE d (ax j))⁻¹)
          (p2G_ratio (p2G_stepGraph (p2N_tu N))
            (p2G_stepW (p2N_tu N) fun i ↦ PowerSeries.C (p2N_yE d i)⁻¹) (W.erase v)
            (p2G_shift (p2G_stepW (p2N_tu N) fun i ↦ PowerSeries.C (p2N_yE d i)⁻¹) v nb j a)
            (nb j))) ∧
    ((∀ x ∈ W, ∃ c : p2N_E d, a x = PowerSeries.C c * PowerSeries.X) →
      ∀ (j : ℕ), ∀ x ∈ W, ∃ c : p2N_E d,
        p2G_shift (p2G_stepW (p2N_tu N) fun i ↦ PowerSeries.C (p2N_yE d i)⁻¹) v nb j a x =
          PowerSeries.C c * PowerSeries.X) := by
  refine ⟨fun ha ↦ ?_, fun ha j x hx ↦ ?_⟩
  · have hs := p2G_torus_steps N hN
    exact p2G_step_rec (p2N_tu N) hs.1 hs.2 (fun i ↦ PowerSeries.C (p2N_yE d i)⁻¹) W a ha v hv nb
      hnb ax hax
  · obtain ⟨c, hc⟩ := ha x hx
    unfold p2G_shift
    split_ifs with h
    · refine ⟨p2G_stepW (p2N_tu N) (fun i ↦ (p2N_yE d i)⁻¹) s(v, x) * c, ?_⟩
      rw [hc, map_mul, p2G_stepW_map, mul_assoc]
    · exact ⟨c, hc⟩

/-- A finite set containing the lattice ball of radius `r`. -/
theorem p2N_ball_subset {d : ℕ} (r : ℕ) (x : Fin d → ℤ) (hx : ∑ i, |x i| ≤ (r : ℤ)) :
    x ∈ Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(r : ℤ)) r := by
  rw [Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Icc, ← abs_le]
  exact (p2G_l1_coord x i).trans hx

/-- (Appendix G l.75-79) "The occupation ratios at the root agree modulo `t^{m+1}` in `ℚ(𝐲)⟦t⟧`",
for any two tori with all sides at least `2m` and any roots; and "reduction modulo `L` of a lattice
ball of radius `m - 1` preserves each edge direction": it is injective on the ball and maps the
edges in direction `i` exactly to the edges in direction `i`. -/
theorem p2N_ratio_local {d : ℕ} (N N' : Fin d → ℕ) [∀ i, NeZero (N i)] [∀ i, NeZero (N' i)]
    (m : ℕ) (hm : 1 ≤ m) (hN : ∀ i, 2 * m ≤ N i) (hN' : ∀ i, 2 * m ≤ N' i)
    (o : p2A_TorusSite N) (o' : p2A_TorusSite N') :
    (∀ k ≤ m, PowerSeries.coeff k (p2N_R N o) = PowerSeries.coeff k (p2N_R N' o')) ∧
    ∀ x x' : Fin d → ℤ, ∑ i, |x i| ≤ ((m - 1 : ℕ) : ℤ) → ∑ i, |x' i| ≤ ((m - 1 : ℕ) : ℤ) →
      (p2G_chart N o x = p2G_chart N o x' → x = x') ∧
      ∀ i, p2G_chart N o x' = p2G_chart N o x + p2N_tu N i ↔ x' = x + p2N_lu d i := by
  refine ⟨fun k hk ↦ ?_, fun x x' hx hx' ↦ ⟨fun h ↦ ?_, fun i ↦ ⟨fun h ↦ ?_, ?_⟩⟩⟩
  · have hV := p2N_ball_subset (d := d) (m - 1)
    exact (p2G_dir_torus_local N m hm hN (fun i ↦ PowerSeries.C (p2N_yE d i)⁻¹) _
      p2N_act_constantCoeff _ hV o k hk).trans
      (p2G_dir_torus_local N' m hm hN' (fun i ↦ PowerSeries.C (p2N_yE d i)⁻¹) _
        p2N_act_constantCoeff _ hV o' k hk).symm
  · refine p2G_chart_eq N o x x' (fun i ↦ ?_) h
    have h1 := (p2G_l1_coord x i).trans hx
    have h2 := (p2G_l1_coord x' i).trans hx'
    have h3 := hN i
    rw [abs_le] at h1 h2
    rw [abs_lt]
    omega
  · exact p2G_chart_refl N m hm hN o x x' hx hx' i h
  · rintro rfl
    exact p2G_chart_step N o x i

/-- Ring homomorphisms commute with the directional polynomial. -/
theorem p2N_Q_map {H : Type*} [AddCommGroup H] [DecidableEq H] {d : ℕ} (u : Fin d → H)
    (W : Finset H) {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (t : R) (y : Fin d → R) :
    f (p2N_Q u W t y) = p2N_Q u W (f t) fun i ↦ f (y i) := by
  simp only [p2N_Q, map_sum, map_mul, map_pow, map_prod]

/-- `Q_V` with coefficients mapped by a ring homomorphism of `ℤ[𝐲]`. -/
theorem p2N_QTX_map {d : ℕ} (N : Fin d → ℕ) [∀ i, NeZero (N i)] {S : Type*} [CommRing S]
    (f : MvPolynomial (Fin d) ℤ →+* S) :
    (p2N_QTX N).map f = p2N_QT N (X : S[X]) fun i ↦ C (f (MvPolynomial.X i)) := by
  rw [← coe_mapRingHom, p2N_QTX, p2N_QT, p2N_Q_map]
  simp [p2N_QT]

/-- The directional polynomial has constant term one in `t`. -/
theorem p2N_Q_coeff_zero {H : Type*} [AddCommGroup H] [DecidableEq H] {d : ℕ} (u : Fin d → H)
    (W : Finset H) {R : Type*} [CommRing R] (y : Fin d → R) :
    (p2N_Q u W (X : R[X]) fun i ↦ C (y i)).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, ← coe_evalRingHom, p2N_Q_map, p2N_Q,
    Finset.sum_eq_single ∅]
  · simp [p2N_pi_empty]
  · intro S _ hS
    rw [coe_evalRingHom, eval_X,
      zero_pow (Finset.card_ne_zero.2 (Finset.ne_empty_iff_nonempty.1 hS)), zero_mul]
  · exact fun h ↦ absurd (Finset.empty_mem_powerset W) h

/-- `Q_V ∈ ℤ[𝐲][t]` has constant term one. -/
theorem p2N_QTX_coeff_zero {d : ℕ} (N : Fin d → ℕ) [∀ i, NeZero (N i)] :
    (p2N_QTX N).coeff 0 = 1 :=
  p2N_Q_coeff_zero _ _ _

/-- The inverse of a series with constant term one commutes with ring homomorphisms. -/
theorem p2N_map_invOfUnit {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (F : R⟦X⟧)
    (hF : PowerSeries.constantCoeff F = 1) :
    PowerSeries.map f (PowerSeries.invOfUnit F 1) =
      PowerSeries.invOfUnit (PowerSeries.map f F) 1 := by
  have h1 : PowerSeries.constantCoeff (PowerSeries.map f F) = ((1 : Sˣ) : S) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hF, map_one, Units.val_one]
  have h2 := PowerSeries.mul_invOfUnit (PowerSeries.map f F) 1 h1
  have h3 := PowerSeries.invOfUnit_mul F 1 (by rw [hF, Units.val_one])
  have h4 : PowerSeries.map f (PowerSeries.invOfUnit F 1) * PowerSeries.map f F = 1 := by
    rw [← map_mul, h3, map_one]
  calc PowerSeries.map f (PowerSeries.invOfUnit F 1)
      = PowerSeries.map f (PowerSeries.invOfUnit F 1) *
          (PowerSeries.map f F * PowerSeries.invOfUnit (PowerSeries.map f F) 1) := by
        rw [h2, mul_one]
    _ = _ := by rw [← mul_assoc, h4, one_mul]

/-- The term of `S` as a lattice-gas weight, over `ℚ(𝐲)⟦t⟧`. -/
theorem p2N_term_wt {d : ℕ} (N : Fin d → ℕ) [∀ i, NeZero (N i)] (hN : ∀ i, 2 ≤ N i)
    (S : Finset (p2A_TorusSite N)) :
    ((((X : (p2N_E d)[X]) ^ S.card * ∏ i, C (p2N_yE d i) ^ p2N_pi (p2N_tu N) S i) : (p2N_E d)[X]) :
        (p2N_E d)⟦X⟧) =
      p2G_wt (p2G_stepGraph (p2N_tu N))
        (p2G_stepW (p2N_tu N) fun i ↦ PowerSeries.C (p2N_yE d i)⁻¹)
        (fun _ ↦ PowerSeries.X * PowerSeries.C (∏ i, p2N_yE d i)) S := by
  have hu : ∀ i : Fin d, p2N_tu N i ≠ 0 := fun i h ↦ by
    have h1 := congrFun h i
    rw [p2N_tu, Pi.single_eq_same, Pi.zero_apply] at h1
    have h2 := (ZMod.natCast_eq_zero_iff 1 (N i)).1 (by rw [Nat.cast_one]; exact h1)
    have h3 := Nat.le_of_dvd Nat.one_pos h2
    have h4 := hN i
    omega
  have h := p2G_dir_term (p2N_tu N) S (PowerSeries.X : (p2N_E d)⟦X⟧)
    (fun i ↦ PowerSeries.C (p2N_yE d i)) (fun i ↦ PowerSeries.C (p2N_yE d i)⁻¹)
    (fun i ↦ by rw [← map_mul, mul_inv_cancel₀ (p2N_yE_ne_zero d i), map_one])
  rw [p2G_wt, ← p2G_stepBonds_prod _ hu, map_prod, ← h, Polynomial.coe_mul, Polynomial.coe_pow,
    Polynomial.coe_X]
  refine congrArg (PowerSeries.X ^ S.card * ·) ?_
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [map_pow, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, p2N_ei_eq]
  rfl

/-- `Q_V` over `ℚ(𝐲)⟦t⟧` is the lattice-gas partition function of the torus. -/
theorem p2N_QTX_gas {d : ℕ} (N : Fin d → ℕ) [∀ i, NeZero (N i)] (hN : ∀ i, 2 ≤ N i) :
    PowerSeries.map (p2N_emb d) ((p2N_QTX N : (MvPolynomial (Fin d) ℤ)[X]) :
        (MvPolynomial (Fin d) ℤ)⟦X⟧) =
      p2G_P (p2G_stepGraph (p2N_tu N))
        (p2G_stepW (p2N_tu N) fun i ↦ PowerSeries.C (p2N_yE d i)⁻¹) Finset.univ
        (fun _ ↦ PowerSeries.X * PowerSeries.C (∏ i, p2N_yE d i)) := by
  rw [← Polynomial.polynomial_map_coe, p2N_QTX_map, p2N_QT, p2N_Q, p2G_P,
    ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
  exact Finset.sum_congr rfl fun S _ ↦ p2N_term_wt N hN S

/-- `Q_{V,o}` over `ℚ(𝐲)⟦t⟧` is the occupied part of the lattice-gas partition function. -/
theorem p2N_QTo_gas {d : ℕ} (N : Fin d → ℕ) [∀ i, NeZero (N i)] (hN : ∀ i, 2 ≤ N i)
    (o : p2A_TorusSite N) :
    PowerSeries.map (p2N_emb d) ((p2N_QTo N o : (MvPolynomial (Fin d) ℤ)[X]) :
        (MvPolynomial (Fin d) ℤ)⟦X⟧) =
      p2G_occ (p2G_stepGraph (p2N_tu N))
        (p2G_stepW (p2N_tu N) fun i ↦ PowerSeries.C (p2N_yE d i)⁻¹) Finset.univ
        (fun _ ↦ PowerSeries.X * PowerSeries.C (∏ i, p2N_yE d i)) o := by
  rw [← Polynomial.polynomial_map_coe, p2N_QTo, Polynomial.map_sum, p2G_occ,
    ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [← p2N_term_wt N hN S, Polynomial.coeToPowerSeries.ringHom_apply]
  congr 1
  rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_prod]
  simp only [Polynomial.map_pow, Polynomial.map_C]
  rfl

/-- `Q_{V,o}/Q_V = 𝓡_o/(1 + 𝓡_o)` in `ℚ(𝐲)⟦t⟧`. -/
theorem p2N_occ_quot {d : ℕ} (N : Fin d → ℕ) [∀ i, NeZero (N i)] (hN : ∀ i, 2 ≤ N i)
    (o : p2A_TorusSite N) :
    PowerSeries.map (p2N_emb d)
        (((p2N_QTo N o : (MvPolynomial (Fin d) ℤ)[X]) : (MvPolynomial (Fin d) ℤ)⟦X⟧) *
          PowerSeries.invOfUnit
            ((p2N_QTX N : (MvPolynomial (Fin d) ℤ)[X]) : (MvPolynomial (Fin d) ℤ)⟦X⟧) 1) =
      p2N_R N o * PowerSeries.invOfUnit (1 + p2N_R N o) 1 := by
  rw [map_mul, p2N_map_invOfUnit, p2N_QTX_gas N hN, p2N_QTo_gas N hN]
  · exact p2G_occ_quot _ _ _ _ (fun _ _ ↦ p2N_act_constantCoeff) o (Finset.mem_univ o)
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe]
    exact p2N_Q_coeff_zero _ _ _

/-- `H_m[Q_V] = V [t^m] 𝓡_o/(1 + 𝓡_o)` in `ℚ(𝐲)`. -/
theorem p2N_H_ratio {d : ℕ} (N : Fin d → ℕ) [∀ i, NeZero (N i)] (hN : ∀ i, 2 ≤ N i)
    (o : p2A_TorusSite N) (m : ℕ) :
    p2N_emb d (p2B_H (p2N_QTX N) m) = ((∏ i, N i : ℕ) : p2N_E d) *
      PowerSeries.coeff m (p2N_R N o * PowerSeries.invOfUnit (1 + p2N_R N o) 1) := by
  rw [← p2B_H_map _ _ (p2N_QTX_coeff_zero N), p2N_QTX_map, p2N_QT_eq_QDir]
  have h := p2G_dir_torus_ratio N hN (p2N_yE d) (fun i ↦ (p2N_yE d i)⁻¹)
    (fun i ↦ mul_inv_cancel₀ (p2N_yE_ne_zero d i)) o (p2N_R N o) rfl
  rw [p2B_H]
  refine (congrArg (PowerSeries.coeff m) h).trans ?_
  rw [← PowerSeries.coeff_C_mul, map_natCast]

/-- (Appendix G l.79-87) `G_m^{(d)} = -[t^m] 𝓡_o/(1 + 𝓡_o) = -[t^m] Q_{V,o}^{(d)}/Q_V^{(d)} ∈ ℤ[𝐲]`
for every torus with sides at least `2m` (the paper: a cube with `L > 2m`) and every root `o`. The
second equality is an identity in `ℤ[𝐲]`: `Q_V^{(d)}` has constant term one, so that its formal
inverse has coefficients in `ℤ[𝐲]`. The last clause is `V G_m^{(d)} = -[t^m] t∂_t Q_V/Q_V`. -/
theorem p2N_G_spec {d : ℕ} (N : Fin d → ℕ) [∀ i, NeZero (N i)] (m : ℕ) (hm : 1 ≤ m)
    (hN : ∀ i, 2 * m ≤ N i) (o : p2A_TorusSite N) :
    p2N_emb d (p2N_G d m) =
        -PowerSeries.coeff m (p2N_R N o * PowerSeries.invOfUnit (1 + p2N_R N o) 1) ∧
      (p2N_QTX N).coeff 0 = 1 ∧
      p2N_G d m = -PowerSeries.coeff m
        (((p2N_QTo N o : (MvPolynomial (Fin d) ℤ)[X]) : (MvPolynomial (Fin d) ℤ)⟦X⟧) *
          PowerSeries.invOfUnit
            ((p2N_QTX N : (MvPolynomial (Fin d) ℤ)[X]) : (MvPolynomial (Fin d) ℤ)⟦X⟧) 1) ∧
      p2B_H (p2N_QTX N) m = -(((∏ i, N i : ℕ) : MvPolynomial (Fin d) ℤ) * p2N_G d m) := by
  have hN2 : ∀ i, 2 ≤ N i := fun i ↦ by have := hN i; omega
  have h1 : p2N_emb d (p2N_G d m) =
      -PowerSeries.coeff m (p2N_R N o * PowerSeries.invOfUnit (1 + p2N_R N o) 1) := by
    rw [p2N_G, map_neg, ← PowerSeries.coeff_map, p2N_occ_quot _ (fun _ ↦ by omega)]
    congr 1
    exact p2G_quot_congr m (p2N_ratio_local (fun _ ↦ 2 * m + 1) N m hm (fun _ ↦ by omega) hN 0 o).1
      m le_rfl
  refine ⟨h1, p2N_Q_coeff_zero _ _ _, ?_, ?_⟩
  · apply p2N_emb_injective d
    rw [h1, map_neg, ← PowerSeries.coeff_map, p2N_occ_quot N hN2 o]
  · apply p2N_emb_injective d
    rw [p2N_H_ratio N hN2 o, map_neg, RingHom.map_mul, map_natCast (p2N_emb d), h1, mul_neg,
      neg_neg]

/-! ### Degrees, integrality, the first coefficient (G.12, G.13, G.15) -/

/-- Degree of a sum of monomials `t^{|S|} ∏ y_i^{p_i(S)}`: the coefficient of `t^j` has degree at
most `j` in each `y_i`. -/
theorem p2N_degree_sum {H : Type*} [AddCommGroup H] [DecidableEq H] {d : ℕ} (u : Fin d → H)
    (T : Finset (Finset H)) (i : Fin d) (j : ℕ) :
    ((∑ S ∈ T, (X : (MvPolynomial (Fin d) ℤ)[X]) ^ S.card *
      ∏ i, C (MvPolynomial.X i) ^ p2N_pi u S i).coeff j).degreeOf i ≤ j := by
  rw [finsetSum_coeff]
  refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun S _ ↦ ?_)
  have h1 : (∏ i, C (MvPolynomial.X i) ^ p2N_pi u S i : (MvPolynomial (Fin d) ℤ)[X]) =
      C (∏ i, MvPolynomial.X i ^ p2N_pi u S i) := by
    rw [map_prod]
    exact Finset.prod_congr rfl fun k _ ↦ (map_pow _ _ _).symm
  rw [h1, mul_comm, coeff_C_mul_X_pow]
  split_ifs with h
  · refine (MvPolynomial.degreeOf_prod_le _ _ _).trans ?_
    rw [Finset.sum_eq_single i]
    · rw [MvPolynomial.degreeOf_X_self_pow, h]
      exact Nat.sub_le _ _
    · intro k _ hk
      exact MvPolynomial.degreeOf_X_pow_of_ne _ hk.symm
    · exact fun h ↦ absurd (Finset.mem_univ i) h
  · rw [MvPolynomial.degreeOf_zero]
    exact Nat.zero_le _

/-- (Appendix G l.117-118) "Since `0 ≤ p_i(S) ≤ |S|`, the degree in each `y_i` of `[t^j] Q_G^{(d)}`
is at most `j`", for the torus and for plus boundary conditions. -/
theorem p2N_degree_Q {d : ℕ} (i : Fin d) (j : ℕ) :
    (∀ (N : Fin d → ℕ) [∀ i, NeZero (N i)], ((p2N_QTX N).coeff j).degreeOf i ≤ j) ∧
      ∀ V : Finset (Fin d → ℤ), ((p2N_QBX V).coeff j).degreeOf i ≤ j := by
  exact ⟨fun N _ ↦ p2N_degree_sum _ _ i j, fun V ↦ p2N_degree_sum _ _ i j⟩

/-- "Each product in `[t^m] log Q` has indices adding to `m`": if the coefficients of `t^j` in two
series have degree at most `j` in `y_i`, so do those of the product. -/
theorem p2N_degree_mul {d : ℕ} (i : Fin d) (f g : (MvPolynomial (Fin d) ℤ)⟦X⟧)
    (hf : ∀ j, (PowerSeries.coeff j f).degreeOf i ≤ j)
    (hg : ∀ j, (PowerSeries.coeff j g).degreeOf i ≤ j) (j : ℕ) :
    (PowerSeries.coeff j (f * g)).degreeOf i ≤ j := by
  rw [PowerSeries.coeff_mul]
  refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun p hp ↦ ?_)
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have h1 := MvPolynomial.degreeOf_mul_le i (PowerSeries.coeff p.1 f) (PowerSeries.coeff p.2 g)
  have h2 := hf p.1
  have h3 := hg p.2
  omega

/-- The same for the inverse of a series with constant term one. -/
theorem p2N_degree_inv {d : ℕ} (i : Fin d) (f : (MvPolynomial (Fin d) ℤ)⟦X⟧)
    (h0 : PowerSeries.constantCoeff f = 1)
    (hf : ∀ j, (PowerSeries.coeff j f).degreeOf i ≤ j) (j : ℕ) :
    (PowerSeries.coeff j (PowerSeries.invOfUnit f 1)).degreeOf i ≤ j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_invOfUnit,
        inv_one, Units.val_one, MvPolynomial.degreeOf_one]
    · have h1 := congrArg (PowerSeries.coeff j)
        (PowerSeries.mul_invOfUnit f 1 (by rw [h0, Units.val_one]))
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_one] at h1
      simp only [hj.ne', ↓reduceIte] at h1
      rw [← Finset.add_sum_erase _ _ (show ((0, j) : ℕ × ℕ) ∈ _ from
        Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add j)),
        PowerSeries.coeff_zero_eq_constantCoeff_apply, h0, one_mul] at h1
      rw [eq_neg_of_add_eq_zero_left h1, MvPolynomial.degreeOf_neg]
      refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun p hp ↦ ?_)
      rw [Finset.mem_erase, Finset.HasAntidiagonal.mem_antidiagonal] at hp
      have hp1 : p.1 ≠ 0 := fun h ↦ hp.1 (Prod.ext h (by simpa [h] using hp.2))
      have h2 := MvPolynomial.degreeOf_mul_le i (PowerSeries.coeff p.1 f)
        (PowerSeries.coeff p.2 (PowerSeries.invOfUnit f 1))
      have h3 := hf p.1
      have h4 := ih p.2 (by omega)
      omega

/-- (Appendix G l.119-121) `deg_{y_i} G_m^{(d)} ≤ m`. -/
theorem p2N_degree_G {d : ℕ} (i : Fin d) (m : ℕ) : (p2N_G d m).degreeOf i ≤ m := by
  rw [p2N_G, MvPolynomial.degreeOf_neg]
  refine p2N_degree_mul i _ _ (fun j ↦ ?_) (p2N_degree_inv i _ ?_ fun j ↦ ?_) m
  · rw [Polynomial.coeff_coe]
    exact p2N_degree_sum _ _ i j
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe]
    exact p2N_QTX_coeff_zero _
  · rw [Polynomial.coeff_coe]
    exact p2N_degree_sum _ _ i j

/-- (Appendix G l.121) `deg_{y_i} C_n^{(d)} ≤ n`. -/
theorem p2N_degree_C {d : ℕ} (i : Fin d) (n : ℕ) : (p2N_C d n).degreeOf i ≤ n := by
  rw [p2N_C, p2D_fwd]
  refine (MvPolynomial.degreeOf_add_le _ _ _).trans (max_le ?_ ?_)
  · rw [← map_natCast (MvPolynomial.C : ℤ →+* MvPolynomial (Fin d) ℤ), MvPolynomial.degreeOf_C]
    exact Nat.zero_le _
  · refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun m hm ↦ ?_)
    rw [← map_natCast (MvPolynomial.C : ℤ →+* MvPolynomial (Fin d) ℤ)]
    exact (MvPolynomial.degreeOf_C_mul_le _ _ _).trans
      ((p2N_degree_G i m).trans (Finset.mem_Icc.1 hm).2)

/-- (Appendix G l.121-123) The transform (eq:directional-C) has integer coefficients, since
`½ binom(2n, n) = binom(2n-1, n-1)`: `C_n^{(d)}` is given by it in `ℤ[𝐲]`. -/
theorem p2N_C_eq (d n : ℕ) (hn : 1 ≤ n) :
    p2N_C d n = (Nat.choose (2 * n - 1) (n - 1) : MvPolynomial (Fin d) ℤ) +
        ∑ m ∈ Finset.Icc 1 n, (Nat.choose (2 * n) (n + m) : MvPolynomial (Fin d) ℤ) * p2N_G d m ∧
      Nat.choose (2 * n) n = 2 * Nat.choose (2 * n - 1) (n - 1) := by
  have h : Nat.choose (2 * n) n = 2 * Nat.choose (2 * n - 1) (n - 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h1 := Nat.choose_symm_half k
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
    rw [h2, Nat.choose_succ_succ, Nat.add_sub_cancel, Nat.add_sub_cancel, h1]
    ring
  refine ⟨?_, h⟩
  rw [p2N_C, p2D_fwd, Nat.centralBinom_eq_two_mul_choose, h, Nat.mul_div_cancel_left _ two_pos]

/-- `G_1^{(d)} = -y_1 ⋯ y_d`. -/
theorem p2N_G_one (d : ℕ) : p2N_G d 1 = -∏ i, MvPolynomial.X i := by
  have h := (p2N_G_spec (fun _ : Fin d ↦ 3) 1 le_rfl (fun _ ↦ by norm_num) 0).2.2.2
  have h1 := p2B_newton (p2N_QTX fun _ : Fin d ↦ 3) (p2N_QTX_coeff_zero _) 1
  rw [Finset.Ico_self, Finset.sum_empty, add_zero, Nat.cast_one, one_mul] at h1
  have h2 : (p2N_QTX fun _ : Fin d ↦ 3).coeff 1 =
      ((∏ _i : Fin d, 3 : ℕ) : MvPolynomial (Fin d) ℤ) * ∏ i, MvPolynomial.X i := by
    rw [p2N_QTX, p2N_QT, p2N_Q, finsetSum_coeff, Finset.powerset_univ]
    have h3 : ∀ S : Finset (p2A_TorusSite fun _ : Fin d ↦ 3),
        ((X : (MvPolynomial (Fin d) ℤ)[X]) ^ S.card * ∏ i, C (MvPolynomial.X i) ^
          p2N_pi (p2N_tu fun _ : Fin d ↦ 3) S i).coeff 1 =
        if S.card = 1 then ∏ i, MvPolynomial.X i else 0 := by
      intro S
      have h4 : (∏ i, C (MvPolynomial.X i) ^ p2N_pi (p2N_tu fun _ : Fin d ↦ 3) S i :
          (MvPolynomial (Fin d) ℤ)[X]) =
          C (∏ i, MvPolynomial.X i ^ p2N_pi (p2N_tu fun _ : Fin d ↦ 3) S i) := by
        rw [map_prod]
        exact Finset.prod_congr rfl fun k _ ↦ (map_pow _ _ _).symm
      rw [h4, mul_comm, coeff_C_mul_X_pow]
      by_cases hS : S.card = 1
      · simp only [hS, ↓reduceIte]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 hS
        have h5 : p2N_ei (p2N_tu fun _ : Fin d ↦ 3) {x} i = 0 := by
          rw [p2N_ei, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro z hz h6
          rw [Finset.mem_singleton] at hz h6
          rw [hz] at h6
          have h7 := congrFun (add_eq_left.1 h6) i
          rw [p2N_tu, Pi.single_eq_same, Pi.zero_apply] at h7
          exact absurd h7 (by decide : (1 : ZMod 3) ≠ 0)
        rw [p2N_pi, h5, Finset.card_singleton, Nat.sub_zero, pow_one]
      · have hS' : ¬1 = S.card := fun h ↦ hS h.symm
        simp only [hS, hS', ↓reduceIte]
    rw [Finset.sum_congr rfl fun S _ ↦ h3 S, ← Finset.sum_filter, Finset.sum_const,
      p2E_card_filter_card_one, p2N_card_torus, nsmul_eq_mul]
  rw [← h1, h2, ← mul_neg] at h
  have h0 : ((∏ _i : Fin d, 3 : ℕ) : MvPolynomial (Fin d) ℤ) ≠ 0 := by
    rw [Nat.cast_ne_zero]
    exact Finset.prod_ne_zero_iff.2 fun _ _ ↦ by norm_num
  rw [mul_left_cancel₀ h0 h, neg_neg]

/-- (Appendix G l.130) `C_1^{(d)} = 1 - y_1 ⋯ y_d`; for `d = 3` this is
`C_1^{(3)} = 1 - y_1 y_2 y_3`. -/
theorem p2N_C_one (d : ℕ) : p2N_C d 1 = 1 - ∏ i, MvPolynomial.X i := by
  rw [(p2N_C_eq d 1 le_rfl).1, Finset.Icc_self, Finset.sum_singleton, p2N_G_one]
  norm_num
  ring

/-- (Appendix G l.130-132) `C_1^{(3)} = 1 - y_1 y_2 y_3` "need not vanish at `y_3 = 1`": the value
at `y_3 = 1` is `1 - y_1 y_2 ≠ 0`, so it is not a multiple of `1 - y_3`, and the specialization has
to be made before any division by a power of `1 - y`. -/
theorem p2N_C_one_three :
    p2N_C 3 1 = 1 - MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 ∧
      p2N_ev ![(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ), MvPolynomial.X 1, 1] (p2N_C 3 1) =
        1 - MvPolynomial.X 0 * MvPolynomial.X 1 ∧
      (1 - MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) ≠ 0 ∧
      ¬(1 - MvPolynomial.X 2 : MvPolynomial (Fin 3) ℤ) ∣ p2N_C 3 1 := by
  have h1 : p2N_C 3 1 = 1 - MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 := by
    rw [p2N_C_one, Fin.prod_univ_three]
  have h2 : p2N_ev ![(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ), MvPolynomial.X 1, 1]
      (p2N_C 3 1) = 1 - MvPolynomial.X 0 * MvPolynomial.X 1 := by
    rw [h1]
    simp [p2N_ev]
  have h3 : (1 - MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) ≠ 0 := by
    intro h
    have h4 := congrArg (MvPolynomial.eval fun _ ↦ (0 : ℤ)) h
    simp at h4
  refine ⟨h1, h2, h3, ?_⟩
  rintro ⟨q, hq⟩
  have h4 := congrArg (MvPolynomial.aeval
    ![(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ), MvPolynomial.X 1, 1]) hq
  apply h3
  rw [← h2]
  refine h4.trans ?_
  rw [map_mul]
  simp

end Ising3D
