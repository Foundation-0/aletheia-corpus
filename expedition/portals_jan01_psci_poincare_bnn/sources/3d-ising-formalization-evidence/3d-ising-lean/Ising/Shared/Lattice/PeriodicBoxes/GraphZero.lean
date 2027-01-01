import Ising.Shared.Lattice.Determinants.Definitions

/-!
# A zero-free disc for the even-subgraph polynomial of a graph of bounded degree

Let `(V, E)` be a finite simple graph of maximal degree at most `Δ ≥ 1` and `|z| ≤ (8Δ²)⁻¹`.
For an edge set `G` and a vertex set `A` let `W_G^A(z) = Σ z^{|S|}`, the sum over the `S ⊆ G`
whose set of odd vertices is `A` (`combR_gsrc_sum`), so that `W_G^∅ = D_G` is the even-subgraph
polynomial. Deleting an edge `s(x, y)` gives the recursion
`W_G^A = W_{G - xy}^A + z W_{G - xy}^{A ∆ {x, y}}`, and an induction on `|G|` gives, with
`(1 - |z|) q = 1` and `q^Δ ≤ 2`,

`W_G^∅ ≠ 0` and `|W_G^{xy}| ≤ (q^{deg_G x} - 1) |W_G^∅|`  (`combR_gsrc_two_point`).

Adding back the `d ≤ Δ` edges at a vertex `v` one at a time then gives
`|D_G - D_{G - v}| ≤ ((1 + |z|)^d - 1) |D_{G - v}| ≤ |D_{G - v}| / 7` (`combR_gsrc_delete_le`,
`combR_gsrc_ratio`), and the principal logarithm of the ratio is at most `log (3/2)`. The
telescoped sum of these logarithms over all vertices (`combR_gsrc_logChain`) is a continuous
logarithm of `D_E` on the disc, vanishing at `0` and bounded by `|V| log (3/2)`
(`combR_gsrc_logChain_spec`).
-/

open Finset

namespace Ising3D

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The degree of the vertex `x` in the edge set `G`: the number of edges of `G` containing
`x`. -/
def combR_gsrc_deg (G : Finset (Sym2 V)) (x : V) : ℕ :=
  (G.filter fun e ↦ x ∈ e).card

/-- The set of vertices of odd degree in the edge set `S`. -/
def combR_gsrc_odd (S : Finset (Sym2 V)) : Finset V :=
  Finset.univ.filter fun x ↦ Odd (combR_gsrc_deg S x)

/-- The source sum `W_G^A(z) = Σ z^{|S|}`, the sum over the subsets `S ⊆ G` whose set of
vertices of odd degree is `A`. -/
def combR_gsrc_sum (G : Finset (Sym2 V)) (A : Finset V) (z : ℂ) : ℂ :=
  ∑ S ∈ G.powerset.filter (fun S ↦ combR_gsrc_odd S = A), z ^ S.card

omit [Fintype V] in
/-- Removing an edge `b ∈ G` lowers the degree of each vertex of `b` by one and leaves the
other degrees unchanged. -/
theorem combR_gsrc_deg_erase (G : Finset (Sym2 V)) (b : Sym2 V) (hb : b ∈ G) (x : V) :
    combR_gsrc_deg G x = combR_gsrc_deg (G.erase b) x + if x ∈ b then 1 else 0 := by
  unfold combR_gsrc_deg
  rw [Finset.filter_erase]
  split_ifs with h
  · exact (Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hb, h⟩)).symm
  · rw [Finset.erase_eq_of_notMem (s := G.filter fun e ↦ x ∈ e)
      fun hm ↦ h (Finset.mem_filter.mp hm).2, add_zero]

omit [Fintype V] in
/-- Degrees are monotone in the edge set. -/
theorem combR_gsrc_deg_mono {G H : Finset (Sym2 V)} (h : G ⊆ H) (x : V) :
    combR_gsrc_deg G x ≤ combR_gsrc_deg H x :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

/-- Adding a new edge `s(x, y)` toggles the parity of the degrees at `x` and at `y`. -/
theorem combR_gsrc_odd_insert (S : Finset (Sym2 V)) (x y : V) (hb : s(x, y) ∉ S) :
    combR_gsrc_odd (insert s(x, y) S) = symmDiff (combR_gsrc_odd S) {x, y} := by
  ext w
  have hdeg := combR_gsrc_deg_erase (insert s(x, y) S) s(x, y) (Finset.mem_insert_self _ S) w
  rw [Finset.erase_insert hb] at hdeg
  simp only [combR_gsrc_odd, Finset.mem_symmDiff, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  rw [hdeg]
  split_ifs with h
  · rw [Sym2.mem_iff] at h
    rw [Nat.odd_add_one]
    tauto
  · rw [Sym2.mem_iff] at h
    rw [add_zero]
    tauto

/-- Edge recursion: split the subsets of `G` according to whether they contain `s(x, y)`. -/
theorem combR_gsrc_sum_erase (G : Finset (Sym2 V)) (x y : V) (hb : s(x, y) ∈ G) (A : Finset V)
    (z : ℂ) : combR_gsrc_sum G A z = combR_gsrc_sum (G.erase s(x, y)) A z +
      z * combR_gsrc_sum (G.erase s(x, y)) (symmDiff A {x, y}) z := by
  simp only [combR_gsrc_sum, Finset.sum_filter]
  conv_lhs => rw [← Finset.insert_erase hb]
  rw [Finset.sum_powerset_insert (Finset.notMem_erase _ G), Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hbS : s(x, y) ∉ S := fun h ↦ Finset.notMem_erase _ G (Finset.mem_powerset.mp hS h)
  have hiff : symmDiff (combR_gsrc_odd S) {x, y} = A ↔
      combR_gsrc_odd S = symmDiff A {x, y} := by
    constructor
    · rintro rfl
      rw [symmDiff_symmDiff_cancel_right]
    · rintro h
      rw [h, symmDiff_symmDiff_cancel_right]
  rw [combR_gsrc_odd_insert S x y hbS, Finset.card_insert_of_notMem hbS, pow_succ]
  simp only [hiff]
  split_ifs <;> ring

/-- A vertex of degree zero in `G` is never odd in a subset of `G`. -/
theorem combR_gsrc_sum_eq_zero (G : Finset (Sym2 V)) (A : Finset V) (x : V) (hx : x ∈ A)
    (h : combR_gsrc_deg G x = 0) (z : ℂ) : combR_gsrc_sum G A z = 0 := by
  unfold combR_gsrc_sum
  refine Finset.sum_eq_zero fun S hS ↦ ?_
  exfalso
  obtain ⟨hSG, hSA⟩ := Finset.mem_filter.mp hS
  have hle := combR_gsrc_deg_mono (Finset.mem_powerset.mp hSG) x
  rw [← hSA] at hx
  simp only [combR_gsrc_odd, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  rw [show combR_gsrc_deg S x = 0 by omega] at hx
  exact Nat.not_odd_zero hx

/-- The source sum without sources is the value of the even-subgraph polynomial. -/
theorem combR_gsrc_sum_empty_eq (G : Finset (Sym2 V)) (z : ℂ) :
    combR_gsrc_sum G ∅ z = (evenDetEnum ℂ G).eval z := by
  rw [evenDetEnum, Polynomial.eval_finsetSum, combR_gsrc_sum]
  simp only [Polynomial.eval_pow, Polynomial.eval_X]
  refine Finset.sum_congr (Finset.filter_congr fun S _ ↦ ?_) fun _ _ ↦ rfl
  rw [combR_gsrc_odd, Finset.filter_eq_empty_iff]
  simp only [Finset.mem_univ, true_implies, Nat.not_odd_iff_even, combR_gsrc_deg]

/-- The empty graph has the single even subgraph `∅`. -/
theorem combR_gsrc_sum_empty_empty (z : ℂ) :
    combR_gsrc_sum (∅ : Finset (Sym2 V)) ∅ z = 1 := by
  rw [combR_gsrc_sum, Finset.powerset_empty, Finset.sum_filter, Finset.sum_singleton]
  simp [combR_gsrc_odd, combR_gsrc_deg]

/-- At `z = 0` only the empty subgraph contributes. -/
theorem combR_gsrc_eval_zero (G : Finset (Sym2 V)) : (evenDetEnum ℂ G).eval 0 = 1 := by
  rw [← combR_gsrc_sum_empty_eq, combR_gsrc_sum, Finset.sum_eq_single ∅]
  · simp
  · intro S _ hS
    rw [zero_pow (Finset.card_ne_zero.2 (Finset.ne_empty_iff_nonempty.1 hS))]
  · intro h
    exfalso
    refine h (Finset.mem_filter.2 ⟨Finset.empty_mem_powerset G, ?_⟩)
    simp [combR_gsrc_odd, combR_gsrc_deg]

omit [Fintype V] in
/-- The symmetric difference of two pairs sharing the point `x`. -/
theorem combR_gsrc_symmDiff_pair (x y w : V) (hxy : x ≠ y) (hxw : x ≠ w) :
    symmDiff ({x, y} : Finset V) {x, w} = if w = y then ∅ else {y, w} := by
  ext u
  split_ifs with h
  · subst h
    simp
  · simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
    by_cases hux : u = x
    · subst hux
      tauto
    · by_cases huy : u = y
      · subst huy
        have huw : u ≠ w := fun e ↦ h e.symm
        tauto
      · tauto

omit [Fintype V] [DecidableEq V] in
/-- An edge which is not a loop and contains `x` is `s(x, w)` for some `w ≠ x`. -/
theorem combR_gsrc_exists_eq_mk (b : Sym2 V) (x : V) (hx : x ∈ b) (hb : ¬ b.IsDiag) :
    ∃ w, x ≠ w ∧ b = s(x, w) := by
  obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 hx
  exact ⟨w, fun h ↦ hb (Sym2.mk_isDiag_iff.2 h), rfl⟩

omit [Fintype V] [DecidableEq V] in
/-- An edge which is not a loop is `s(x, y)` with `x ≠ y`. -/
theorem combR_gsrc_exists_mk (b : Sym2 V) (hb : ¬ b.IsDiag) :
    ∃ x y, x ≠ y ∧ b = s(x, y) := by
  induction b using Sym2.ind with
  | h x y => exact ⟨x, y, fun h ↦ hb (Sym2.mk_isDiag_iff.2 h), rfl⟩

/-- **The two-point bound.** Let `(1 - |z|) q = 1`, `q ≥ 1` and `q^Δ ≤ 2`. For every loopless
edge set `G` of maximal degree at most `Δ`, `W_G^∅(z) ≠ 0` and
`|W_G^{x y}(z)| ≤ (q^{deg_G x} - 1) |W_G^∅(z)|` for `x ≠ y`; by strong induction on `|G|`. -/
theorem combR_gsrc_two_point (z : ℂ) (q : ℝ) (Δ : ℕ) (hq : (1 - ‖z‖) * q = 1) (hq1 : 1 ≤ q)
    (hqΔ : q ^ Δ ≤ 2) (n : ℕ) : ∀ G : Finset (Sym2 V), G.card = n →
    (∀ e ∈ G, ¬ e.IsDiag) → (∀ x, combR_gsrc_deg G x ≤ Δ) →
    combR_gsrc_sum G ∅ z ≠ 0 ∧ ∀ x y : V, x ≠ y →
      ‖combR_gsrc_sum G {x, y} z‖ ≤ (q ^ combR_gsrc_deg G x - 1) * ‖combR_gsrc_sum G ∅ z‖ := by
  induction n using Nat.strong_induction_on with
  | _ n ih => ?_
  intro G hG hdiag hdegG
  have ha : 0 ≤ ‖z‖ := norm_nonneg z
  have hdom : ∀ (d : ℕ) (s w : ℝ), d ≤ Δ → 0 ≤ w → s ≤ (q ^ d - 1) * w → s ≤ w := by
    intro d s w hd hw hs
    have : q ^ d ≤ q ^ Δ := pow_le_pow_right₀ hq1 hd
    nlinarith
  have hdeg' : ∀ b x, combR_gsrc_deg (G.erase b) x ≤ Δ := fun b x ↦
    (combR_gsrc_deg_mono (Finset.erase_subset b G) x).trans (hdegG x)
  have hIH : ∀ b ∈ G, combR_gsrc_sum (G.erase b) ∅ z ≠ 0 ∧ ∀ x y : V, x ≠ y →
      ‖combR_gsrc_sum (G.erase b) {x, y} z‖ ≤
        (q ^ combR_gsrc_deg (G.erase b) x - 1) * ‖combR_gsrc_sum (G.erase b) ∅ z‖ := by
    intro b hb
    have hpos := Finset.card_pos.mpr ⟨b, hb⟩
    exact ih _ (by rw [Finset.card_erase_of_mem hb]; omega) _ rfl
      (fun e he ↦ hdiag e (Finset.mem_of_mem_erase he)) (hdeg' b)
  have hstar : ∀ x y : V, s(x, y) ∈ G → x ≠ y →
      (1 - ‖z‖) * ‖combR_gsrc_sum (G.erase s(x, y)) ∅ z‖ ≤ ‖combR_gsrc_sum G ∅ z‖ := by
    intro x y hb hxy
    have h := hdom _ _ _ (hdeg' _ x) (norm_nonneg _) ((hIH _ hb).2 x y hxy)
    have hsd : symmDiff (∅ : Finset V) {x, y} = {x, y} := bot_symmDiff _
    rw [combR_gsrc_sum_erase G x y hb ∅ z, hsd]
    set S := combR_gsrc_sum (G.erase s(x, y)) {x, y} z
    set W := combR_gsrc_sum (G.erase s(x, y)) ∅ z
    have h1 := norm_sub_le (W + z * S) (z * S)
    rw [add_sub_cancel_right, norm_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left h ha
    linarith
  have hne : combR_gsrc_sum G ∅ z ≠ 0 := by
    rcases G.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
    · rw [combR_gsrc_sum_empty_empty]
      exact one_ne_zero
    · obtain ⟨x, y, hxy, rfl⟩ := combR_gsrc_exists_mk b (hdiag b hb)
      intro h0
      have h1 := hstar x y hb hxy
      rw [h0, norm_zero] at h1
      have h2 := norm_pos_iff.mpr (hIH _ hb).1
      have h3 : 0 < 1 - ‖z‖ := by
        by_contra hc
        have : (1 - ‖z‖) * q ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
        linarith
      nlinarith
  refine ⟨hne, fun x y hxy ↦ ?_⟩
  rcases Nat.eq_zero_or_pos (combR_gsrc_deg G x) with h0 | hpos
  · rw [combR_gsrc_sum_eq_zero G {x, y} x (Finset.mem_insert_self x {y}) h0 z, h0]
    simp
  obtain ⟨b, hb⟩ : (G.filter fun e ↦ x ∈ e).Nonempty := by
    rw [← Finset.card_pos]
    exact hpos
  obtain ⟨hbG, hbx⟩ := Finset.mem_filter.mp hb
  obtain ⟨w, hxw, rfl⟩ := combR_gsrc_exists_eq_mk b x hbx (hdiag b hbG)
  have hdeg : combR_gsrc_deg G x = combR_gsrc_deg (G.erase s(x, w)) x + 1 := by
    rw [combR_gsrc_deg_erase G _ hbG x]
    simp only [hbx, ↓reduceIte]
  obtain ⟨-, hP⟩ := hIH _ hbG
  have hS : ‖combR_gsrc_sum (G.erase s(x, w)) (symmDiff {x, y} {x, w}) z‖ ≤
      ‖combR_gsrc_sum (G.erase s(x, w)) ∅ z‖ := by
    rw [combR_gsrc_symmDiff_pair x y w hxy hxw]
    split_ifs with hwy
    · exact le_rfl
    · exact hdom _ _ _ (hdeg' _ y) (norm_nonneg _) (hP y w (Ne.symm hwy))
  have hxy' := hP x y hxy
  have hst := hstar x w hbG hxw
  rw [combR_gsrc_sum_erase G x w hbG {x, y} z, hdeg]
  set S := combR_gsrc_sum (G.erase s(x, w)) (symmDiff {x, y} {x, w}) z
  set j := combR_gsrc_deg (G.erase s(x, w)) x
  set w' := ‖combR_gsrc_sum (G.erase s(x, w)) ∅ z‖
  set W := ‖combR_gsrc_sum G ∅ z‖
  have hw' : w' ≤ q * W := by
    have h3 := mul_le_mul_of_nonneg_left hst (by linarith : (0 : ℝ) ≤ q)
    calc w' = q * ((1 - ‖z‖) * w') := by rw [← mul_assoc, mul_comm q, hq, one_mul]
      _ ≤ q * W := h3
  have hQ : 1 ≤ q ^ j := one_le_pow₀ hq1
  have h4 := mul_le_mul_of_nonneg_left hw' (by linarith : 0 ≤ q ^ j - 1 + ‖z‖)
  have h5 := mul_le_mul_of_nonneg_left hS ha
  have h1 := norm_add_le (combR_gsrc_sum (G.erase s(x, w)) {x, y} z) (z * S)
  rw [norm_mul] at h1
  have heq : (q ^ j - 1 + ‖z‖) * (q * W) = (q ^ (j + 1) - 1) * W := by
    rw [pow_succ]
    linear_combination (-W) * hq
  linarith

/-- **Deleting a vertex.** Under the hypotheses of `combR_gsrc_two_point`, adding back the `j`
edges at `v` one at a time changes the even-subgraph sum by at most
`((1 + |z|)^j - 1) |D_{G - v}|`. -/
theorem combR_gsrc_delete_le (z : ℂ) (q : ℝ) (Δ : ℕ) (hq : (1 - ‖z‖) * q = 1) (hq1 : 1 ≤ q)
    (hqΔ : q ^ Δ ≤ 2) (v : V) (j : ℕ) : ∀ G : Finset (Sym2 V), combR_gsrc_deg G v = j →
    (∀ e ∈ G, ¬ e.IsDiag) → (∀ x, combR_gsrc_deg G x ≤ Δ) →
    ‖combR_gsrc_sum G ∅ z - combR_gsrc_sum (G.filter fun e ↦ v ∉ e) ∅ z‖ ≤
      ((1 + ‖z‖) ^ j - 1) * ‖combR_gsrc_sum (G.filter fun e ↦ v ∉ e) ∅ z‖ := by
  induction j with
  | zero =>
    intro G hG _ _
    have hG' : G.filter (fun e ↦ v ∉ e) = G := by
      refine Finset.filter_true_of_mem fun e he hv ↦ ?_
      rw [combR_gsrc_deg, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hG
      exact hG he hv
    rw [hG', sub_self, norm_zero, pow_zero, sub_self, zero_mul]
  | succ j ih =>
    intro G hG hdiag hdeg
    obtain ⟨b, hb⟩ : (G.filter fun e ↦ v ∈ e).Nonempty := by
      rw [← Finset.card_pos]
      unfold combR_gsrc_deg at hG
      omega
    obtain ⟨hbG, hvb⟩ := Finset.mem_filter.1 hb
    obtain ⟨y, hvy, rfl⟩ := combR_gsrc_exists_eq_mk b v hvb (hdiag b hbG)
    have hjG : combR_gsrc_deg (G.erase s(v, y)) v = j := by
      have h := combR_gsrc_deg_erase G _ hbG v
      simp only [hvb, ↓reduceIte] at h
      omega
    have hfilt : (G.erase s(v, y)).filter (fun e ↦ v ∉ e) = G.filter (fun e ↦ v ∉ e) := by
      rw [Finset.filter_erase]
      exact Finset.erase_eq_of_notMem fun h ↦ (Finset.mem_filter.1 h).2 hvb
    have hdiag' : ∀ e ∈ G.erase s(v, y), ¬ e.IsDiag := fun e he ↦
      hdiag e (Finset.mem_of_mem_erase he)
    have hdeg' : ∀ x, combR_gsrc_deg (G.erase s(v, y)) x ≤ Δ := fun x ↦
      (combR_gsrc_deg_mono (Finset.erase_subset _ G) x).trans (hdeg x)
    have h1 := ih _ hjG hdiag' hdeg'
    rw [hfilt] at h1
    have htp := (combR_gsrc_two_point z q Δ hq hq1 hqΔ _ _ rfl hdiag' hdeg').2 v y hvy
    have hS : ‖combR_gsrc_sum (G.erase s(v, y)) {v, y} z‖ ≤
        ‖combR_gsrc_sum (G.erase s(v, y)) ∅ z‖ := by
      have h3 : q ^ combR_gsrc_deg (G.erase s(v, y)) v ≤ q ^ Δ :=
        pow_le_pow_right₀ hq1 (hdeg' v)
      have h4 := norm_nonneg (combR_gsrc_sum (G.erase s(v, y)) ∅ z)
      nlinarith
    have hsd : symmDiff (∅ : Finset V) {v, y} = {v, y} := bot_symmDiff _
    rw [combR_gsrc_sum_erase G v y hbG ∅ z, hsd]
    set W' := combR_gsrc_sum (G.erase s(v, y)) ∅ z
    set S := combR_gsrc_sum (G.erase s(v, y)) {v, y} z
    set Wv := combR_gsrc_sum (G.filter fun e ↦ v ∉ e) ∅ z
    have ha := norm_nonneg z
    have hW' : ‖W'‖ ≤ (1 + ((1 + ‖z‖) ^ j - 1)) * ‖Wv‖ := by
      have := norm_le_insert' W' Wv
      linarith
    have h5 : ‖W' + z * S - Wv‖ ≤ ‖W' - Wv‖ + ‖z‖ * ‖S‖ := by
      rw [add_sub_right_comm, ← norm_mul]
      exact norm_add_le _ _
    have h6 := mul_le_mul_of_nonneg_left (hS.trans hW') ha
    have h7 : ((1 + ‖z‖) ^ (j + 1) - 1) * ‖Wv‖ =
        ((1 + ‖z‖) ^ j - 1) * ‖Wv‖ + ‖z‖ * ((1 + ((1 + ‖z‖) ^ j - 1)) * ‖Wv‖) := by
      ring
    rw [h7]
    linarith

/-- The elementary estimates behind the radius `(8Δ²)⁻¹`: for `0 ≤ a ≤ (8Δ²)⁻¹`, `Δ ≥ 1`,
`(1 - a)^Δ ≥ 7/8` and `(1 + a)^Δ ≤ 8/7`. -/
theorem combR_gsrc_numeric {Δ : ℕ} (hΔ : 1 ≤ Δ) {a : ℝ} (ha0 : 0 ≤ a)
    (ha : a ≤ 1 / (8 * (Δ : ℝ) ^ 2)) : (7 / 8 : ℝ) ≤ (1 - a) ^ Δ ∧ (1 + a) ^ Δ ≤ 8 / 7 := by
  have hΔr : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have hΔa : (Δ : ℝ) * a ≤ 1 / 8 := by
    have h1 : (Δ : ℝ) * a ≤ Δ * (1 / (8 * (Δ : ℝ) ^ 2)) :=
      mul_le_mul_of_nonneg_left ha (by linarith)
    have h2 : (Δ : ℝ) * (1 / (8 * (Δ : ℝ) ^ 2)) = 1 / (8 * Δ) := by
      field_simp
    have h3 : 1 / (8 * (Δ : ℝ)) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have h1 : 1 + (Δ : ℝ) * (-a) ≤ (1 + -a) ^ Δ := one_add_mul_le_pow (by nlinarith) Δ
  have hlow : (7 / 8 : ℝ) ≤ (1 - a) ^ Δ := by
    rw [sub_eq_add_neg]
    linarith
  have ha1 : a ≤ 1 / 8 := by nlinarith
  have hprod : ((1 + a) * (1 - a)) ^ Δ ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)
  rw [mul_pow] at hprod
  refine ⟨hlow, ?_⟩
  have h2 := mul_le_mul_of_nonneg_left hlow (pow_nonneg (by linarith : (0 : ℝ) ≤ 1 + a) Δ)
  nlinarith

/-- For `|u| ≤ 1/7` the principal logarithm satisfies `|log (1 + u)| ≤ log (3/2)`. -/
theorem combR_gsrc_norm_log_le (u : ℂ) (hu : ‖u‖ ≤ 1 / 7) :
    ‖Complex.log (1 + u)‖ ≤ Real.log (3 / 2) := by
  have h0 := norm_nonneg u
  have h1 := Complex.norm_log_one_add_le (z := u) (by linarith)
  have h2 : (1 - ‖u‖)⁻¹ ≤ 7 / 6 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have h3 : ‖u‖ ^ 2 * (1 - ‖u‖)⁻¹ ≤ (1 / 7) ^ 2 * (7 / 6) := by
    have h4 : ‖u‖ ^ 2 ≤ (1 / 7) ^ 2 := pow_le_pow_left₀ h0 hu 2
    have h5 : 0 ≤ (1 - ‖u‖)⁻¹ := inv_nonneg.2 (by linarith)
    calc ‖u‖ ^ 2 * (1 - ‖u‖)⁻¹ ≤ (1 / 7) ^ 2 * (1 - ‖u‖)⁻¹ :=
          mul_le_mul_of_nonneg_right h4 h5
      _ ≤ (1 / 7) ^ 2 * (7 / 6) := mul_le_mul_of_nonneg_left h2 (by norm_num)
  have h6 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
  norm_num at h6 h3 ⊢
  linarith

/-- **The vertex-deletion ratio.** For a loopless graph of maximal degree at most `Δ ≥ 1` and
`|z| ≤ (8Δ²)⁻¹`, the even-subgraph polynomial of `E` with the edges at `v` removed does not
vanish at `z`, and the ratio `D_E(z) / D_{E - v}(z)` lies within `1/7` of `1`. -/
theorem combR_gsrc_ratio {E : Finset (Sym2 V)} (hE : ∀ e ∈ E, ¬ e.IsDiag) {Δ : ℕ}
    (hΔ : 1 ≤ Δ) (hdeg : ∀ v : V, (E.filter fun e ↦ v ∈ e).card ≤ Δ) {z : ℂ}
    (hz : ‖z‖ ≤ 1 / (8 * (Δ : ℝ) ^ 2)) (v : V) :
    (evenDetEnum ℂ (E.filter fun e ↦ v ∉ e)).eval z ≠ 0 ∧
      ‖(evenDetEnum ℂ E).eval z / (evenDetEnum ℂ (E.filter fun e ↦ v ∉ e)).eval z - 1‖ ≤
        1 / 7 := by
  obtain ⟨hlow, hup⟩ := combR_gsrc_numeric hΔ (norm_nonneg z) hz
  have ha := norm_nonneg z
  have h1a : 0 < 1 - ‖z‖ := by
    have : (1 : ℝ) ≤ (Δ : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hΔ)
    have h6 : ‖z‖ ≤ 1 / 8 := by
      refine hz.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  set q := (1 - ‖z‖)⁻¹ with hqdef
  have hq : (1 - ‖z‖) * q = 1 := mul_inv_cancel₀ h1a.ne'
  have hq1 : 1 ≤ q := (one_le_inv₀ h1a).2 (by linarith)
  have hqΔ : q ^ Δ ≤ 2 := by
    rw [hqdef, inv_pow]
    have h7 : 0 < (1 - ‖z‖) ^ Δ := pow_pos h1a Δ
    rw [inv_le_comm₀ h7 (by norm_num)]
    linarith
  have hdeg' : ∀ x, combR_gsrc_deg E x ≤ Δ := hdeg
  have hdiagv : ∀ e ∈ E.filter (fun e ↦ v ∉ e), ¬ e.IsDiag := fun e he ↦
    hE e (Finset.mem_of_mem_filter e he)
  have hdegv : ∀ x, combR_gsrc_deg (E.filter fun e ↦ v ∉ e) x ≤ Δ := fun x ↦
    (combR_gsrc_deg_mono (Finset.filter_subset _ E) x).trans (hdeg x)
  have hne := (combR_gsrc_two_point z q Δ hq hq1 hqΔ _ _ rfl hdiagv hdegv).1
  rw [combR_gsrc_sum_empty_eq] at hne
  refine ⟨hne, ?_⟩
  have hdel := combR_gsrc_delete_le z q Δ hq hq1 hqΔ v _ E rfl hE hdeg'
  rw [combR_gsrc_sum_empty_eq, combR_gsrc_sum_empty_eq] at hdel
  have hpow : (1 + ‖z‖) ^ combR_gsrc_deg E v ≤ (1 + ‖z‖) ^ Δ :=
    pow_le_pow_right₀ (by linarith) (hdeg v)
  have hpos := norm_pos_iff.2 hne
  rw [div_sub_one hne, norm_div, div_le_iff₀ hpos]
  nlinarith

/-- The telescoped logarithm `Σ_i log (D_{E_i}(z) / D_{E_{i+1}}(z))`, where `E_0 = E` and
`E_{i+1}` is `E_i` with the edges at the `i`-th vertex of the list removed. -/
def combR_gsrc_logChain : List V → Finset (Sym2 V) → ℂ → ℂ
  | [], _, _ => 0
  | v :: l, E, z => Complex.log ((evenDetEnum ℂ E).eval z /
      (evenDetEnum ℂ (E.filter fun e ↦ v ∉ e)).eval z) +
      combR_gsrc_logChain l (E.filter fun e ↦ v ∉ e) z

/-- **The telescoped logarithm on the disc.** For a loopless graph of maximal degree at most
`Δ ≥ 1` and a list `l` of vertices, the telescoped logarithm vanishes at `0`, is continuous on
`|z| ≤ (8Δ²)⁻¹`, and there `exp` of it times the even-subgraph polynomial of the graph with the
vertices of `l` deleted is `D_E(z)`; its modulus is at most `|l| log (3/2)`. -/
theorem combR_gsrc_logChain_spec {Δ : ℕ} (hΔ : 1 ≤ Δ) (l : List V) :
    ∀ E : Finset (Sym2 V), (∀ e ∈ E, ¬ e.IsDiag) →
    (∀ v : V, (E.filter fun e ↦ v ∈ e).card ≤ Δ) →
    combR_gsrc_logChain l E 0 = 0 ∧
    ContinuousOn (combR_gsrc_logChain l E) (Metric.closedBall 0 (1 / (8 * (Δ : ℝ) ^ 2))) ∧
    ∀ z ∈ Metric.closedBall (0 : ℂ) (1 / (8 * (Δ : ℝ) ^ 2)),
      Complex.exp (combR_gsrc_logChain l E z) *
          (evenDetEnum ℂ (E.filter fun e ↦ ∀ w ∈ l, w ∉ e)).eval z =
        (evenDetEnum ℂ E).eval z ∧
      ‖combR_gsrc_logChain l E z‖ ≤ l.length * Real.log (3 / 2) := by
  induction l with
  | nil =>
    intro E _ _
    refine ⟨rfl, continuousOn_const, fun z _ ↦ ⟨?_, ?_⟩⟩
    · have hf : E.filter (fun e ↦ ∀ w ∈ ([] : List V), w ∉ e) = E :=
        Finset.filter_true_of_mem fun e _ w hw ↦ absurd hw List.not_mem_nil
      rw [hf]
      simp [combR_gsrc_logChain]
    · simp [combR_gsrc_logChain]
  | cons v l ih =>
    intro E hE hdeg
    have hdiagv : ∀ e ∈ E.filter (fun e ↦ v ∉ e), ¬ e.IsDiag := fun e he ↦
      hE e (Finset.mem_of_mem_filter e he)
    have hdegv : ∀ x, ((E.filter fun e ↦ v ∉ e).filter fun e ↦ x ∈ e).card ≤ Δ := fun x ↦
      (combR_gsrc_deg_mono (Finset.filter_subset _ E) x).trans (hdeg x)
    obtain ⟨h0, hcont, hball⟩ := ih _ hdiagv hdegv
    have heq : combR_gsrc_logChain (v :: l) E = fun z ↦
        Complex.log ((evenDetEnum ℂ E).eval z / (evenDetEnum ℂ (E.filter fun e ↦ v ∉ e)).eval z)
          + combR_gsrc_logChain l (E.filter fun e ↦ v ∉ e) z := by
      funext z
      rfl
    have hrat : ∀ z ∈ Metric.closedBall (0 : ℂ) (1 / (8 * (Δ : ℝ) ^ 2)),
        (evenDetEnum ℂ (E.filter fun e ↦ v ∉ e)).eval z ≠ 0 ∧
        ‖(evenDetEnum ℂ E).eval z / (evenDetEnum ℂ (E.filter fun e ↦ v ∉ e)).eval z - 1‖ ≤
          1 / 7 := fun z hz ↦
      combR_gsrc_ratio hE hΔ hdeg (by simpa using hz) v
    rw [heq]
    refine ⟨?_, ?_, fun z hz ↦ ⟨?_, ?_⟩⟩
    · simp only [combR_gsrc_eval_zero, div_one, Complex.log_one, zero_add]
      exact h0
    · refine ContinuousOn.add (ContinuousOn.clog ?_ fun z hz ↦ ?_) hcont
      · exact (Polynomial.continuous _).continuousOn.div (Polynomial.continuous _).continuousOn
          fun z hz ↦ (hrat z hz).1
      · rw [← add_sub_cancel (1 : ℂ) ((evenDetEnum ℂ E).eval z /
          (evenDetEnum ℂ (E.filter fun e ↦ v ∉ e)).eval z)]
        exact Complex.mem_slitPlane_of_norm_lt_one (by linarith [(hrat z hz).2])
    · obtain ⟨hne, hr⟩ := hrat z hz
      have hr0 : (evenDetEnum ℂ E).eval z / (evenDetEnum ℂ (E.filter fun e ↦ v ∉ e)).eval z ≠
          0 := by
        intro h
        rw [h, zero_sub, norm_neg, norm_one] at hr
        linarith
      have hf : (E.filter fun e ↦ v ∉ e).filter (fun e ↦ ∀ w ∈ l, w ∉ e) =
          E.filter (fun e ↦ ∀ w ∈ v :: l, w ∉ e) := by
        rw [Finset.filter_filter]
        refine Finset.filter_congr fun e _ ↦ ?_
        rw [List.forall_mem_cons]
      rw [Complex.exp_add, Complex.exp_log hr0, mul_assoc, ← hf, (hball z hz).1,
        div_mul_cancel₀ _ hne]
    · obtain ⟨hne, hr⟩ := hrat z hz
      have hlog := combR_gsrc_norm_log_le _ hr
      rw [add_sub_cancel] at hlog
      have h2 := (hball z hz).2
      have h3 := norm_add_le (Complex.log ((evenDetEnum ℂ E).eval z /
        (evenDetEnum ℂ (E.filter fun e ↦ v ∉ e)).eval z))
        (combR_gsrc_logChain l (E.filter fun e ↦ v ∉ e) z)
      rw [List.length_cons]
      push_cast
      linarith

end

end Ising3D
