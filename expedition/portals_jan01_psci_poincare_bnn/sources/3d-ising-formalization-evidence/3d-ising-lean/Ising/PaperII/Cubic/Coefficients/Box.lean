import Ising.PaperII.Cubic.Coefficients.Definitions
import Ising.PaperII.Cubic.FiniteGraphs.Spin
import Ising.Shared.Pressure.Convergence.IsoPolyBridge
import Ising.Shared.Lattice.Series.HtLogBridge
import Ising.Shared.Foundations.BondsDensity
import Ising.Shared.Lattice.Graphs.LatticeGibbsBridge

/-!
# Explicit integer box coefficients (stage AG, Lemma 7.1)

`manuscript/cubic_ising_ams.tex`, tex 1339-1419 (`bulk:box-coefficients`).

* Counting: `|C_m| = v_m` (`cubAG_card_box`), the box has `M_m` edges (`cubAG_card_boxEdges`),
  the labelling `ρ` is a bijection of `C_m` onto `{0, …, v_m - 1}` (`cubAG_label_bijOn`), the
  digits `b_r(s)` are the binary digits (`cubAG_digit_eq`), `0 ≤ q_m(s) ≤ M_m` (`cubAG_q_le`).
* The spin formula `P_m(z) = 2^{-v_m} Σ_s (1 - z)^{q_m(s)} (1 + z)^{M_m - q_m(s)}`
  (`cubAG_Pm_spin`).
* Bipartite parity: `P_m(z) = A_m(z²)` with `A_m = isoPoly (bonds (box m))`, the library's
  isotropic even-subgraph polynomial (`cubAG_Pm_eq_expand_isoPoly`).
* `A_j(m) = [z^{2j}] P_m`, `A₀(m) = 1`, `A_j(m) ∈ ℕ`, `P_m(z) = Σ_{j ≤ ⌊M_m/2⌋} A_j(m) z^{2j}`.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open Finset

/-- The box `C_m` has `v_m = m₁ m₂ m₃` vertices. -/
theorem cubAG_card_box (m : Fin 3 → ℕ) : (cubAB_box 3 m).card = cubAG_v m := by
  rw [cubAB_card_box, Fin.prod_univ_three]
  rfl

/-- The box `C_m` has `M_m` edges. -/
theorem cubAG_card_boxEdges (m : Fin 3 → ℕ) : (cubAB_boxEdges 3 m).card = cubAG_M m := by
  rw [cubAB_boxEdges_three, latticeEdges, Finset.card_image_of_injective _ bond_sym2_injective,
    card_bonds_box]
  simp [Fin.sum_univ_three, Fin.prod_univ_three, cubAG_M]

/-- On the box `C_m`, the integer label `x₀ + m₁ x₁ + m₁ m₂ x₂` lies in `[0, v_m)`. -/
theorem cubAG_bx_label_lt (m : Fin 3 → ℕ) {x : Fin 3 → ℤ} (hx : x ∈ cubAB_box 3 m) :
    0 ≤ x 0 + m 0 * x 1 + m 0 * m 1 * x 2 ∧
      x 0 + m 0 * x 1 + m 0 * m 1 * x 2 < ((cubAG_v m : ℕ) : ℤ) := by
  rw [cubAB_mem_box] at hx
  obtain ⟨h0, h0'⟩ := hx 0
  obtain ⟨h1, h1'⟩ := hx 1
  obtain ⟨h2, h2'⟩ := hx 2
  have hm0 : (0 : ℤ) ≤ m 0 := Nat.cast_nonneg _
  have hm1 : (0 : ℤ) ≤ m 1 := Nat.cast_nonneg _
  refine ⟨by positivity, ?_⟩
  have hA : x 1 + m 1 * x 2 + 1 ≤ (m 1 : ℤ) * m 2 := by nlinarith
  have hB : x 0 + m 0 * (x 1 + m 1 * x 2) + 1 ≤ (m 0 : ℤ) * (m 1 * m 2) := by nlinarith
  simp only [cubAG_v]
  push_cast
  nlinarith

/-- Every `r < v_m` is a label: `r = ρ(r mod m₁, ⌊r / m₁⌋ mod m₂, ⌊r / (m₁ m₂)⌋)`. -/
theorem cubAG_bx_label_surj (m : Fin 3 → ℕ) {r : ℕ} (hr : r < cubAG_v m) :
    ∃ x ∈ cubAB_box 3 m, cubAG_label m x = r := by
  simp only [cubAG_v] at hr
  have hm0 : 0 < m 0 := by
    rcases Nat.eq_zero_or_pos (m 0) with h | h
    · simp [h] at hr
    · exact h
  have hm1 : 0 < m 1 := by
    rcases Nat.eq_zero_or_pos (m 1) with h | h
    · simp [h] at hr
    · exact h
  refine ⟨![((r % m 0 : ℕ) : ℤ), ((r / m 0 % m 1 : ℕ) : ℤ), ((r / m 0 / m 1 : ℕ) : ℤ)], ?_, ?_⟩
  · rw [cubAB_mem_box]
    intro i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      exact ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.mod_lt _ hm0⟩
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.mod_lt _ hm1⟩
    · simp only [Fin.reduceFinMk, Matrix.cons_val]
      refine ⟨Nat.cast_nonneg _, ?_⟩
      have : r / m 0 / m 1 < m 2 := by
        rw [Nat.div_lt_iff_lt_mul hm1, Nat.div_lt_iff_lt_mul hm0]
        calc r < m 0 * m 1 * m 2 := hr
          _ = m 2 * m 1 * m 0 := by ring
      exact_mod_cast this
  · have h1 : r / m 0 % m 1 + m 1 * (r / m 0 / m 1) = r / m 0 := Nat.mod_add_div _ _
    have h2 : r % m 0 + m 0 * (r / m 0) = r := Nat.mod_add_div _ _
    have h3 : r % m 0 + m 0 * (r / m 0 % m 1) + m 0 * m 1 * (r / m 0 / m 1) = r := by
      calc _ = r % m 0 + m 0 * (r / m 0 % m 1 + m 1 * (r / m 0 / m 1)) := by ring
        _ = r := by rw [h1, h2]
    have h4 : ((r % m 0 : ℕ) : ℤ) + (m 0 : ℤ) * ((r / m 0 % m 1 : ℕ) : ℤ) +
        (m 0 : ℤ) * (m 1) * ((r / m 0 / m 1 : ℕ) : ℤ) = (r : ℤ) := by exact_mod_cast h3
    simp only [cubAG_label, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [h4, Int.toNat_natCast]

/-- The labelling `ρ` is a bijection of the box `C_m` onto `{0, …, v_m - 1}` (tex 1347). -/
theorem cubAG_label_bijOn (m : Fin 3 → ℕ) :
    Set.BijOn (cubAG_label m) (cubAB_box 3 m : Set (Fin 3 → ℤ))
      (Finset.range (cubAG_v m) : Set ℕ) := by
  have hmaps : Set.MapsTo (cubAG_label m) (cubAB_box 3 m : Set (Fin 3 → ℤ))
      (Finset.range (cubAG_v m) : Set ℕ) := by
    intro x hx
    obtain ⟨h1, h2⟩ := cubAG_bx_label_lt m (Finset.mem_coe.1 hx)
    rw [Finset.coe_range, Set.mem_Iio, cubAG_label]
    omega
  have hsurj : Set.SurjOn (cubAG_label m) (cubAB_box 3 m : Set (Fin 3 → ℤ))
      (Finset.range (cubAG_v m) : Set ℕ) := by
    intro r hr
    obtain ⟨x, hx, hxr⟩ := cubAG_bx_label_surj m (Finset.mem_range.1 (Finset.mem_coe.1 hr))
    exact ⟨x, Finset.mem_coe.2 hx, hxr⟩
  refine ⟨hmaps, Finset.injOn_of_surjOn_of_card_le _ hmaps hsurj ?_, hsurj⟩
  rw [cubAG_card_box, Finset.card_range]

/-- `b_r(s)` is the `r`-th binary digit of `s`. -/
theorem cubAG_digit_eq (r s : ℕ) : cubAG_digit r s = s / 2 ^ r % 2 := by
  rw [cubAG_digit, pow_succ, ← Nat.div_div_eq_div_mul]
  generalize s / 2 ^ r = n
  omega

/-- The subtraction in `b_r(s) = ⌊s / 2^r⌋ - 2 ⌊s / 2^{r+1}⌋` does not truncate. -/
theorem cubAG_digit_cast (r s : ℕ) :
    (cubAG_digit r s : ℤ) = ((s / 2 ^ r : ℕ) : ℤ) - 2 * ((s / 2 ^ (r + 1) : ℕ) : ℤ) := by
  rw [cubAG_digit, pow_succ, ← Nat.div_div_eq_div_mul]
  generalize s / 2 ^ r = n
  omega

/-- A binary digit is `0` or `1`: `b_r(s) < 2`. -/
theorem cubAG_bx_digit_lt (r s : ℕ) : cubAG_digit r s < 2 := by
  rw [cubAG_digit_eq]
  exact Nat.mod_lt _ two_pos

/-- The summand of the cut number is the integer `b_u(s) + b_v(s) - 2 b_u(s) b_v(s)` (no
truncation), which is `1` if the two digits differ and `0` otherwise. -/
theorem cubAG_cutTerm_mk (s u v : ℕ) :
    (cubAG_cutTerm s s(u, v) : ℤ) =
      (cubAG_digit u s : ℤ) + cubAG_digit v s - 2 * (cubAG_digit u s * cubAG_digit v s) ∧
    cubAG_cutTerm s s(u, v) = if cubAG_digit u s = cubAG_digit v s then 0 else 1 := by
  have hu := cubAG_bx_digit_lt u s
  have hv := cubAG_bx_digit_lt v s
  simp only [cubAG_cutTerm, Sym2.lift_mk]
  generalize cubAG_digit u s = a at *
  generalize cubAG_digit v s = b at *
  interval_cases a <;> interval_cases b <;> simp

/-- Each summand of the cut number is at most `1`. -/
theorem cubAG_bx_cutTerm_le_one (s : ℕ) (e : Sym2 ℕ) : cubAG_cutTerm s e ≤ 1 := by
  induction e using Sym2.ind with
  | h u v =>
    rw [(cubAG_cutTerm_mk s u v).2]
    split_ifs <;> simp

/-- The cut number is at most the number of edges: `0 ≤ q_m(s) ≤ M_m` (tex 1365-1367). -/
theorem cubAG_q_le (m : Fin 3 → ℕ) (s : ℕ) : cubAG_q m s ≤ cubAG_M m := by
  calc cubAG_q m s ≤ ∑ _e ∈ cubAG_edgeLabels m, 1 :=
        Finset.sum_le_sum fun e _ ↦ cubAG_bx_cutTerm_le_one s e
    _ = (cubAG_edgeLabels m).card := by rw [Finset.card_eq_sum_ones]
    _ ≤ (cubAB_boxEdges 3 m).card := Finset.card_image_le
    _ = cubAG_M m := cubAG_card_boxEdges m

/-- The set `T_s` of box vertices whose label has binary digit `1` in `s`. -/
def cubAG_bx_spinSet (m : Fin 3 → ℕ) (s : ℕ) : Finset (Fin 3 → ℤ) :=
  (cubAB_box 3 m).filter fun x ↦ cubAG_digit (cubAG_label m x) s = 1

/-- Distinct `s < 2^{v_m}` give distinct sets `T_s`: the labels exhaust the digits below
`v_m`, the higher digits vanish, and binary expansions are unique. -/
theorem cubAG_bx_spinSet_injOn (m : Fin 3 → ℕ) :
    Set.InjOn (cubAG_bx_spinSet m) (range (2 ^ cubAG_v m) : Set ℕ) := by
  intro s hs s' hs' h
  simp only [Finset.coe_range, Set.mem_Iio] at hs hs'
  apply Nat.eq_of_testBit_eq
  intro r
  have key : cubAG_digit r s = cubAG_digit r s' := by
    rcases lt_or_ge r (cubAG_v m) with hr | hr
    · obtain ⟨x, hx, rfl⟩ := cubAG_bx_label_surj m hr
      have hmem : x ∈ cubAG_bx_spinSet m s ↔ x ∈ cubAG_bx_spinSet m s' := by rw [h]
      simp only [cubAG_bx_spinSet, Finset.mem_filter, hx, true_and] at hmem
      have := cubAG_bx_digit_lt (cubAG_label m x) s
      have := cubAG_bx_digit_lt (cubAG_label m x) s'
      omega
    · have h1 : s < 2 ^ r := lt_of_lt_of_le hs (Nat.pow_le_pow_right two_pos hr)
      have h2 : s' < 2 ^ r := lt_of_lt_of_le hs' (Nat.pow_le_pow_right two_pos hr)
      rw [cubAG_digit_eq, cubAG_digit_eq, Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2]
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, ← cubAG_digit_eq,
    ← cubAG_digit_eq, key]

/-- `s ↦ T_s` maps `{0, …, 2^{v_m} - 1}` onto the subsets of the box: it is injective
between two sets with `2^{v_m}` elements. -/
theorem cubAG_bx_image_spinSet (m : Fin 3 → ℕ) :
    (range (2 ^ cubAG_v m)).image (cubAG_bx_spinSet m) = (cubAB_box 3 m).powerset := by
  refine Finset.eq_of_subset_of_card_le (fun T hT ↦ ?_) ?_
  · obtain ⟨s, _, rfl⟩ := Finset.mem_image.1 hT
    exact Finset.mem_powerset.2 (Finset.filter_subset _ _)
  · rw [Finset.card_powerset, Finset.card_image_of_injOn (cubAG_bx_spinSet_injOn m),
      Finset.card_range, cubAG_card_box]

/-- Both ends of an edge of the box `C_m` lie in the box. -/
theorem cubAG_bx_mem_of_mem_boxEdges (m : Fin 3 → ℕ) {e : Sym2 (Fin 3 → ℤ)}
    (he : e ∈ cubAB_boxEdges 3 m) {x : Fin 3 → ℤ} (hx : x ∈ e) : x ∈ cubAB_box 3 m :=
  (latticeEdges_valid (box m) e he).2 x hx

/-- Relabelling the vertices of an edge by `ρ` is injective on the edges of the box. -/
theorem cubAG_bx_map_injOn (m : Fin 3 → ℕ) :
    Set.InjOn (Sym2.map (cubAG_label m)) (cubAB_boxEdges 3 m : Set (Sym2 (Fin 3 → ℤ))) := by
  intro e₁ he₁ e₂ he₂ h
  have hv₁ := fun x hx ↦ cubAG_bx_mem_of_mem_boxEdges m (Finset.mem_coe.1 he₁) (x := x) hx
  have hv₂ := fun x hx ↦ cubAG_bx_mem_of_mem_boxEdges m (Finset.mem_coe.1 he₂) (x := x) hx
  have hinj := (cubAG_label_bijOn m).injOn
  induction e₁ using Sym2.ind with
  | h a b =>
    induction e₂ using Sym2.ind with
    | h c d =>
      have ha := Finset.mem_coe.2 (hv₁ a (Sym2.mem_mk_left a b))
      have hb := Finset.mem_coe.2 (hv₁ b (Sym2.mem_mk_right a b))
      have hc := Finset.mem_coe.2 (hv₂ c (Sym2.mem_mk_left c d))
      have hd := Finset.mem_coe.2 (hv₂ d (Sym2.mem_mk_right c d))
      rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hinj ha hc h1, hinj hb hd h2]
      · rw [hinj ha hd h1, hinj hb hc h2, Sym2.eq_swap]

/-- For the spins `σ_x = (-1)^{b_{ρ(x)}(s)}` (minus spins `T_s`), the edge factor
`1 + σ_u σ_v z` is `1 - z` on a cut edge and `1 + z` otherwise. -/
theorem cubAG_bx_edge_factor (m : Fin 3 → ℕ) (s : ℕ) {e : Sym2 (Fin 3 → ℤ)}
    (he : e ∈ cubAB_boxEdges 3 m) :
    (1 + Polynomial.C (pairSpin (cubAG_bx_spinSet m s) e) * Polynomial.X : Polynomial ℝ) =
      if cubAG_cutTerm s (Sym2.map (cubAG_label m) e) = 1 then 1 - Polynomial.X
      else 1 + Polynomial.X := by
  have hv := fun x hx ↦ cubAG_bx_mem_of_mem_boxEdges m he (x := x) hx
  induction e using Sym2.ind with
  | h x y =>
    have hx := hv x (Sym2.mem_mk_left x y)
    have hy := hv y (Sym2.mem_mk_right x y)
    simp only [pairSpin, Sym2.lift_mk, Sym2.map_mk, spin, cubAG_bx_spinSet,
      Finset.mem_filter, hx, hy, true_and]
    simp only [(cubAG_cutTerm_mk s _ _).2]
    have ha := cubAG_bx_digit_lt (cubAG_label m x) s
    have hb := cubAG_bx_digit_lt (cubAG_label m y) s
    generalize cubAG_digit (cubAG_label m x) s = a at *
    generalize cubAG_digit (cubAG_label m y) s = b at *
    interval_cases a <;> interval_cases b <;> simp [sub_eq_add_neg]

/-- The cut number `q_m(s)` is the number of box edges whose end labels have different
digits in `s`. -/
theorem cubAG_bx_q_eq_card (m : Fin 3 → ℕ) (s : ℕ) :
    cubAG_q m s = ((cubAB_boxEdges 3 m).filter
      fun e ↦ cubAG_cutTerm s (Sym2.map (cubAG_label m) e) = 1).card := by
  rw [cubAG_q, cubAG_edgeLabels, Finset.sum_image (cubAG_bx_map_injOn m), Finset.card_filter]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have := cubAG_bx_cutTerm_le_one s (Sym2.map (cubAG_label m) e)
  split_ifs <;> omega

/-- The product of the edge factors of the spin configuration `T_s` is
`(1 - z)^{q_m(s)} (1 + z)^{M_m - q_m(s)}`. -/
theorem cubAG_bx_prod_edge (m : Fin 3 → ℕ) (s : ℕ) :
    ∏ e ∈ cubAB_boxEdges 3 m,
        (1 + Polynomial.C (pairSpin (cubAG_bx_spinSet m s) e) * Polynomial.X : Polynomial ℝ) =
      (1 - Polynomial.X) ^ cubAG_q m s * (1 + Polynomial.X) ^ (cubAG_M m - cubAG_q m s) := by
  rw [Finset.prod_congr rfl fun e he ↦ cubAG_bx_edge_factor m s he, Finset.prod_ite,
    Finset.prod_const, Finset.prod_const, cubAG_bx_q_eq_card]
  congr 2
  have h := Finset.card_filter_add_card_filter_not (s := cubAB_boxEdges 3 m)
    (fun e ↦ cubAG_cutTerm s (Sym2.map (cubAG_label m) e) = 1)
  rw [cubAG_card_boxEdges] at h
  omega

/-- Reindexing the spin configurations `T ⊆ C_m` by `s < 2^{v_m}`:
`Σ_T Π_e (1 + σ_u σ_v z) = Σ_s (1 - z)^{q_m(s)} (1 + z)^{M_m - q_m(s)}`. -/
theorem cubAG_bx_spin_sum (m : Fin 3 → ℕ) :
    ∑ T ∈ (cubAB_box 3 m).powerset, ∏ e ∈ cubAB_boxEdges 3 m,
        (1 + Polynomial.C (pairSpin T e) * Polynomial.X : Polynomial ℝ) =
      ∑ s ∈ range (2 ^ cubAG_v m),
        (1 - Polynomial.X) ^ cubAG_q m s * (1 + Polynomial.X) ^ (cubAG_M m - cubAG_q m s) := by
  rw [← cubAG_bx_image_spinSet, Finset.sum_image (cubAG_bx_spinSet_injOn m)]
  exact Finset.sum_congr rfl fun s _ ↦ cubAG_bx_prod_edge m s

/-- `P_m(z) = Σ_{A ⊆ E(C_m), ∂A = ∅} z^{|A|}`, the even-subgraph sum of the box. -/
theorem cubAG_bx_Pm_eq_sum (m : Fin 3 → ℕ) :
    cubAG_Pm m = ∑ A ∈ (cubAB_boxEdges 3 m).powerset.filter (fun A ↦ cubAA_bdry A = ∅),
      (Polynomial.X : Polynomial ℤ) ^ A.card := by
  rw [cubAG_Pm, cubAB_boxPoly, MvPolynomial.aeval_rename, cubAA_P, map_sum]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [map_prod]
  simp only [Function.comp_apply, MvPolynomial.aeval_X, Finset.prod_const]

/-- The spin formula of the proof of Lemma 7.1 (tex 1392-1408):
`P_m(z) = 2^{-v_m} Σ_{s=0}^{2^{v_m}-1} (1 - z)^{q_m(s)} (1 + z)^{M_m - q_m(s)}`. -/
theorem cubAG_Pm_spin (m : Fin 3 → ℕ) :
    (cubAG_Pm m).map (Int.castRingHom ℚ) =
      Polynomial.C ((2 : ℚ) ^ cubAG_v m)⁻¹ *
        ∑ s ∈ range (2 ^ cubAG_v m), (1 - Polynomial.X) ^ cubAG_q m s *
          (1 + Polynomial.X) ^ (cubAG_M m - cubAG_q m s) := by
  have h := congrArg (MvPolynomial.aeval fun _ : Sym2 (Fin 3 → ℤ) ↦ (Polynomial.X : Polynomial ℝ))
    (cubAA_N_eq_spin_sum (cubAB_box 3 m) (cubAB_boxEdges 3 m) (latticeEdges_valid (box m)) ∅
      (Finset.empty_subset _))
  simp only [cubAA_N, map_sum, map_prod, MvPolynomial.map_X, MvPolynomial.aeval_X,
    Finset.prod_const, map_smul, map_mul, map_add, map_one, MvPolynomial.aeval_C,
    Finset.prod_empty, one_mul, Polynomial.algebraMap_eq, cubAG_bx_spin_sum,
    cubAG_card_box] at h
  apply Polynomial.map_injective (algebraMap ℚ ℝ) (algebraMap ℚ ℝ).injective
  rw [Polynomial.map_map, cubAG_bx_Pm_eq_sum]
  simp only [Polynomial.map_sum, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_one, h,
    Polynomial.smul_eq_C_mul, map_inv₀, map_pow, map_ofNat]

/-- Bipartite parity (tex 1410-1416): `P_m(z) = A_m(z²)`, where `A_m` is the library's isotropic
even-subgraph polynomial `isoPoly (bonds (box m)) = Σ_{E even} u^{|E|/2}`. -/
theorem cubAG_Pm_eq_expand_isoPoly (m : Fin 3 → ℕ) :
    cubAG_Pm m = Polynomial.expand ℤ 2 (isoPoly (bonds (box m))) := by
  rw [cubAG_Pm, cubAB_boxPoly_three, htPolynomial, evenSubgraphs_eq_evenSubsets, isoPoly,
    map_sum, map_sum]
  refine Finset.sum_congr rfl fun E hE ↦ ?_
  rw [map_prod]
  simp only [MvPolynomial.aeval_X, Finset.prod_const, map_pow, Polynomial.expand_X, ← pow_mul]
  rw [Nat.mul_div_cancel' (even_iff_two_dvd.mp (isoPoly_even_card (mem_evenSubsets.mp hE).2))]

/-- The binomial coefficients of `(1 - z)^n`: `[z^k] (1 - z)^n = (-1)^k C(n, k)`. -/
theorem cubAG_bx_coeff_one_sub_X_pow {R : Type*} [CommRing R] (n k : ℕ) :
    (((1 : Polynomial R) - Polynomial.X) ^ n).coeff k = (-1) ^ k * (n.choose k : R) := by
  induction n generalizing k with
  | zero => cases k <;> simp [Polynomial.coeff_one]
  | succ n ih =>
    rw [pow_succ, mul_sub, mul_one, Polynomial.coeff_sub, ih]
    cases k with
    | zero => simp
    | succ k =>
      rw [Polynomial.coeff_mul_X, ih, Nat.choose_succ_succ']
      push_cast
      ring

/-- `[z^k] (1 - z)^q (1 + z)^N = Σ_{l ≤ k} (-1)^l C(q, l) C(N, k - l)`. -/
theorem cubAG_bx_coeff_prod (q N k : ℕ) :
    (((1 : Polynomial ℚ) - Polynomial.X) ^ q * (1 + Polynomial.X) ^ N).coeff k =
      ∑ l ∈ range (k + 1), (-1 : ℚ) ^ l * (q.choose l : ℚ) * (N.choose (k - l) : ℚ) := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [cubAG_bx_coeff_one_sub_X_pow, Polynomial.coeff_one_add_X_pow]

/-- `A_j(m) = [z^{2j}] P_m(z)`: the spin formula and the binomial theorem. -/
theorem cubAG_bx_A_eq_coeff_Pm (m : Fin 3 → ℕ) (j : ℕ) :
    cubAG_A m j = ((cubAG_Pm m).map (Int.castRingHom ℚ)).coeff (2 * j) := by
  rw [cubAG_Pm_spin, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
  simp only [cubAG_bx_coeff_prod]
  rfl

/-- `A_j(m)` is the `j`-th coefficient of `isoPoly (bonds (box m))`, the number of even
subgraphs of `C_m` with `2j` edges. -/
theorem cubAG_A_eq_coeff_isoPoly (m : Fin 3 → ℕ) (j : ℕ) :
    cubAG_A m j = ((isoPoly (bonds (box m))).coeff j : ℚ) := by
  rw [cubAG_bx_A_eq_coeff_Pm, Polynomial.coeff_map, cubAG_Pm_eq_expand_isoPoly,
    Polynomial.coeff_expand two_pos]
  simp

/-- The coefficients of `P_m(z)`: `[z^k] P_m = A_{k/2}(m)` for even `k` and `0` for odd `k`. -/
theorem cubAG_coeff_Pm (m : Fin 3 → ℕ) (k : ℕ) :
    ((cubAG_Pm m).map (Int.castRingHom ℚ)).coeff k =
      if 2 ∣ k then cubAG_A m (k / 2) else 0 := by
  rw [Polynomial.coeff_map, cubAG_Pm_eq_expand_isoPoly, Polynomial.coeff_expand two_pos]
  split_ifs
  · rw [cubAG_A_eq_coeff_isoPoly]
    simp
  · simp

/-- `A₀(m) = 1` (tex 1416-1418). -/
theorem cubAG_A_zero (m : Fin 3 → ℕ) : cubAG_A m 0 = 1 := by
  rw [cubAG_A_eq_coeff_isoPoly, coeff_zero_isoPoly]
  simp

/-- Every `A_j(m)` is a nonnegative integer. -/
theorem cubAG_A_nat (m : Fin 3 → ℕ) (j : ℕ) : ∃ N : ℕ, cubAG_A m j = N := by
  have h0 : 0 ≤ (isoPoly (bonds (box m))).coeff j := by
    rw [isoPoly, Polynomial.finsetSum_coeff]
    refine Finset.sum_nonneg fun E _ ↦ ?_
    rw [Polynomial.coeff_X_pow]
    split_ifs <;> simp
  refine ⟨((isoPoly (bonds (box m))).coeff j).toNat, ?_⟩
  rw [cubAG_A_eq_coeff_isoPoly]
  exact_mod_cast (Int.toNat_of_nonneg h0).symm

/-- The box `C_m` has `M_m` bonds. -/
theorem cubAG_bx_card_bonds (m : Fin 3 → ℕ) : (bonds (box m)).card = cubAG_M m := by
  rw [← cubAG_card_boxEdges, cubAB_boxEdges_three, latticeEdges,
    Finset.card_image_of_injective _ bond_sym2_injective]

/-- `A_j(m) = 0` for `2j > M_m`. -/
theorem cubAG_A_eq_zero_of_lt (m : Fin 3 → ℕ) {j : ℕ} (h : cubAG_M m < 2 * j) :
    cubAG_A m j = 0 := by
  rw [cubAG_A_eq_coeff_isoPoly, isoPoly, Polynomial.finsetSum_coeff, Finset.sum_eq_zero]
  · simp
  intro E hE
  have hc : E.card ≤ cubAG_M m :=
    cubAG_bx_card_bonds m ▸ Finset.card_le_card (mem_evenSubsets.mp hE).1
  rw [Polynomial.coeff_X_pow, ite_eq_right_iff]
  intro hj
  omega

/-- `P_m(z) = Σ_{j=0}^{⌊M_m/2⌋} A_j(m) z^{2j}` (Lemma 7.1, tex 1387-1389). -/
theorem cubAG_Pm_eq_sum (m : Fin 3 → ℕ) :
    (cubAG_Pm m).map (Int.castRingHom ℚ) =
      ∑ j ∈ range (cubAG_M m / 2 + 1), Polynomial.C (cubAG_A m j) * Polynomial.X ^ (2 * j) := by
  ext k
  rw [cubAG_coeff_Pm, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with hk
  · obtain ⟨i, rfl⟩ := hk
    rw [Nat.mul_div_cancel_left i two_pos]
    by_cases hi : i ∈ range (cubAG_M m / 2 + 1)
    · rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        rw [ite_eq_right_iff]
        intro hj
        omega
      · exact fun h ↦ absurd hi h
    · rw [Finset.mem_range] at hi
      rw [cubAG_A_eq_zero_of_lt m (by omega), Finset.sum_eq_zero]
      intro j hj
      rw [Finset.mem_range] at hj
      rw [ite_eq_right_iff]
      intro hij
      omega
  · refine (Finset.sum_eq_zero fun j _ ↦ ?_).symm
    rw [ite_eq_right_iff]
    rintro rfl
    exact absurd (dvd_mul_right 2 j) hk

/-- `A_m(u) = 1 + Σ_{j ≥ 1} A_j(m) u^j` is the library polynomial `isoPoly (bonds (box m))`. -/
theorem cubAG_Au_eq_isoPoly (m : Fin 3 → ℕ) :
    cubAG_Au m =
      (((isoPoly (bonds (box m))).map (Int.castRingHom ℚ) : Polynomial ℚ) : PowerSeries ℚ) := by
  ext j
  rw [cubAG_Au, cubAG_Aser, PowerSeries.coeff_mk, Polynomial.coeff_coe, Polynomial.coeff_map]
  split_ifs with h
  · rw [h, coeff_zero_isoPoly]
    simp
  · rw [cubAG_A_eq_coeff_isoPoly]
    simp

end

end Ising3D
