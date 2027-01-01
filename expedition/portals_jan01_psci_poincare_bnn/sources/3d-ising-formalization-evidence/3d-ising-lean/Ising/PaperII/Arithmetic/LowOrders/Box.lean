import Ising.PaperII.Arithmetic.Supports.Main
import Ising.PaperII.Pressure.Analyticity.Layers

set_option autoImplicit false

/-!
# Paper II, stage P2V: the worked examples of the finite-shell formula at the cutoffs two and three

Source: `appendices/A-finite-lattice.tex`, l.258-303 (A.34, A.35) of the paper in
`IsingNonDFinite_data/evidence/paper2_2026_12_16/source/`.

The boxes that occur have at most four sites. The multiset of the pairs `(|S|, 3|S| - e(S))` over
the subsets `S` of a box with `|S| ≤ d` is enumerated by the kernel (`p2V_profile`), which gives
the displayed polynomials; everything else is the recursion (eq:cubic-logarithm) and Theorem
`thm:shell` (stage J).

* `p2V_boxes_two`, `p2V_Q111`, `p2V_Q112`, `p2V_pair_weight`, `p2V_shell_two` (A.34);
* `p2V_boxes_three`, `p2V_box_graphs`, `p2V_set_weights`, `p2V_Q113`, `p2V_Q122_trunc`,
  `p2V_H_three`, `p2V_shell_three` (A.35, with (eq:cubic-newton)).

Notation: `y` is `X : ℤ[X]`, `t` is `X : (ℤ[X])[X]`, `Q_{abc} = p2J_Qbox a b c`,
`H_{abc,m} = p2B_H (p2J_Qbox a b c) m`, `G_m = exAE_q m`, `ω_{abc} = p2J_omega N a b c`.
-/

open Polynomial

namespace Ising3D

/-! ### Enumeration of the subsets of a box -/

/-- The multiset of the pairs `(|S|, 3|S| - e(S))` over the subsets `S ⊆ V` with `|S| ≤ d`: the
exponents of `t` and of `y` in the terms of `Q_V(t, y)` of degree at most `d` in `t`. -/
def p2V_profile (V : Finset Site) (d : ℕ) : Multiset (ℕ × ℕ) :=
  (V.powerset.filter fun S ↦ S.card ≤ d).val.map fun S ↦ (S.card, 3 * S.card - (bonds S).card)

/-- The truncation `Σ_{j ≤ d} t^j [t^j] Q_V` is the sum of `t^a y^b` over the pairs `(a, b)` of
`p2V_profile V d`. -/
theorem p2V_trunc_eq (V : Finset Site) (d : ℕ) :
    ∑ j ∈ Finset.range (d + 1), X ^ j * C ((exAH_QV V).coeff j) =
      ((p2V_profile V d).map fun q ↦ (C ((X : ℤ[X]) ^ q.2) * X ^ q.1 : (ℤ[X])[X])).sum := by
  rw [p2V_profile, Multiset.map_map, exAH_QV]
  change _ = ∑ S ∈ V.powerset.filter fun S ↦ S.card ≤ d,
    (C ((X : ℤ[X]) ^ (3 * S.card - (bonds S).card)) * X ^ S.card : (ℤ[X])[X])
  simp only [finsetSum_coeff, map_sum, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  simp only [coeff_monomial_apply, apply_ite C, map_zero, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range, Nat.lt_succ_iff, mul_comm]

/-- The coefficients of `1 + a X + b X² + c X³`. -/
theorem p2V_cubic_coeff {R : Type*} [CommRing R] (a b c : R) :
    (1 + C a * X + C b * X ^ 2 + C c * X ^ 3 : R[X]).coeff 0 = 1 ∧
      (1 + C a * X + C b * X ^ 2 + C c * X ^ 3 : R[X]).coeff 1 = a ∧
      (1 + C a * X + C b * X ^ 2 + C c * X ^ 3 : R[X]).coeff 2 = b ∧
      (1 + C a * X + C b * X ^ 2 + C c * X ^ 3 : R[X]).coeff 3 = c := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [coeff_one, coeff_X]

/-- The coefficients of a polynomial `Q` whose truncation at degree three is
`1 + a X + b X² + c X³`. -/
theorem p2V_trunc_coeff {R : Type*} [CommRing R] (Q : R[X]) (a b c : R)
    (h : ∑ j ∈ Finset.range 4, X ^ j * C (Q.coeff j) =
      1 + C a * X + C b * X ^ 2 + C c * X ^ 3) :
    Q.coeff 0 = 1 ∧ Q.coeff 1 = a ∧ Q.coeff 2 = b ∧ Q.coeff 3 = c := by
  have h1 : ∀ j < 4, (∑ j ∈ Finset.range 4, X ^ j * C (Q.coeff j) : R[X]).coeff j = Q.coeff j := by
    intro j hj
    rw [finsetSum_coeff, Finset.sum_eq_single j]
    · rw [coeff_mul_C, coeff_X_pow_self, one_mul]
    · intro i _ hi
      rw [coeff_mul_C, coeff_X_pow, ite_eq_right hi.symm, zero_mul]
    · exact fun hn ↦ absurd (Finset.mem_range.2 hj) hn
  obtain ⟨e0, e1, e2, e3⟩ := p2V_cubic_coeff a b c
  rw [h] at h1
  exact ⟨(h1 0 (by norm_num)).symm.trans e0, (h1 1 (by norm_num)).symm.trans e1,
    (h1 2 (by norm_num)).symm.trans e2, (h1 3 (by norm_num)).symm.trans e3⟩

/-- `H_1`, `H_2`, `H_3` of a polynomial with coefficients `1, a, b, c` in the degrees `0, 1, 2, 3`
((eq:cubic-logarithm)). -/
theorem p2V_H_of_coeff {R : Type*} [CommRing R] (Q : R[X]) (a b c : R)
    (h : Q.coeff 0 = 1 ∧ Q.coeff 1 = a ∧ Q.coeff 2 = b ∧ Q.coeff 3 = c) :
    p2B_H Q 1 = a ∧ p2B_H Q 2 = 2 * b - a ^ 2 ∧ p2B_H Q 3 = 3 * c - 3 * a * b + a ^ 3 := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  obtain ⟨e1, e2, e3⟩ := p2J_cubic_log Q h0
  rw [h1] at e1
  rw [h1, h2] at e2
  rw [h1, h2, h3] at e3
  exact ⟨e1, e2, e3⟩

/-- If `V` has at most `d` sites, the sum over `p2V_profile V d` is the whole polynomial
`Q_V(t, y)`. -/
theorem p2V_QV_eq (V : Finset Site) (d : ℕ) (hd : V.card ≤ d) :
    exAH_QV V =
      ((p2V_profile V d).map fun q ↦ (C ((X : ℤ[X]) ^ q.2) * X ^ q.1 : (ℤ[X])[X])).sum := by
  rw [p2V_profile, Multiset.map_map, exAH_QV, Finset.filter_true_of_mem fun S hS ↦
    (Finset.card_le_card (Finset.mem_powerset.1 hS)).trans hd]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  simp only [Function.comp_apply, C_mul_X_pow_eq_monomial]

/-! ### The cutoff `N = 2` (A.34) -/

/-- **A.34** (l.259-264): "At `N = 2` the condition `a + b + c ≤ 4` in (eq:weights) leaves two
boxes", with the weights `ω_{111} = -5` and `ω_{112} = 3`. -/
theorem p2V_boxes_two :
    p2J_shellBoxes 2 = {(1, 1, 1), (1, 1, 2)} ∧
      p2J_omega 2 1 1 1 = -5 ∧ p2J_omega 2 1 1 2 = 3 := by
  decide +kernel

/-- **A.34** (l.262): `Q_{111} = 1 + t y³`. -/
theorem p2V_Q111 : p2J_Qbox 1 1 1 = 1 + X * C (X ^ 3) := by
  have h : p2V_profile (box ![1, 1, 1]) 1 = {(0, 0), (1, 3)} := by decide +kernel
  rw [p2J_Qbox, p2V_QV_eq _ 1 (by decide +kernel), h]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton]
  simp only [map_pow, pow_zero, pow_one, map_one]
  ring

/-- **A.34** (l.263): `Q_{112} = 1 + 2 t y³ + t² y⁵`. -/
theorem p2V_Q112 : p2J_Qbox 1 1 2 = 1 + 2 * X * C (X ^ 3) + X ^ 2 * C (X ^ 5) := by
  have h : p2V_profile (box ![1, 1, 2]) 2 = {(0, 0), (1, 3), (1, 3), (2, 5)} := by
    decide +kernel
  rw [p2J_Qbox, p2V_QV_eq _ 2 (by decide +kernel), h]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton]
  simp only [map_pow, pow_zero, pow_one, map_one]
  ring

/-- The coefficients of `Q_{111}`. -/
theorem p2V_coeff_111 : (p2J_Qbox 1 1 1).coeff 0 = 1 ∧ (p2J_Qbox 1 1 1).coeff 1 = X ^ 3 ∧
    (p2J_Qbox 1 1 1).coeff 2 = 0 ∧ (p2J_Qbox 1 1 1).coeff 3 = 0 := by
  have h : p2J_Qbox 1 1 1 = 1 + C (X ^ 3) * X + C 0 * X ^ 2 + C 0 * X ^ 3 := by
    rw [p2V_Q111]
    simp only [map_zero]
    ring
  rw [h]
  exact p2V_cubic_coeff _ _ _

/-- The coefficients of `Q_{112}`. -/
theorem p2V_coeff_112 : (p2J_Qbox 1 1 2).coeff 0 = 1 ∧ (p2J_Qbox 1 1 2).coeff 1 = 2 * X ^ 3 ∧
    (p2J_Qbox 1 1 2).coeff 2 = X ^ 5 ∧ (p2J_Qbox 1 1 2).coeff 3 = 0 := by
  have h : p2J_Qbox 1 1 2 = 1 + C (2 * X ^ 3) * X + C (X ^ 5) * X ^ 2 + C 0 * X ^ 3 := by
    rw [p2V_Q112]
    simp only [map_zero, map_mul, map_ofNat]
    ring
  rw [h]
  exact p2V_cubic_coeff _ _ _

/-- **A.34** (l.265-269): "Reversing both spins in the second box leaves the interaction energy of
the internal edge unchanged. The edge boundary of this pair has size ten, so the relative
Boltzmann weight is `t² y⁵`." The box `1 × 1 × 2` is a pair of adjacent sites; its numbers of
boundary bonds in the three directions add up to ten, the exponent `3|S| - e(S)` of `y` is half
of this number, and the term `S = V` of `Q_{112}` is `t² y⁵`. -/
theorem p2V_pair_weight :
    box ![1, 1, 2] = {0, unitVec 2} ∧
      (lowT_bdry 0 (box ![1, 1, 2])).card + (lowT_bdry 1 (box ![1, 1, 2])).card +
        (lowT_bdry 2 (box ![1, 1, 2])).card = 10 ∧
      3 * (box ![1, 1, 2]).card - (bonds (box ![1, 1, 2])).card = 5 ∧
      (p2J_Qbox 1 1 2).coeff 2 = X ^ 5 := by
  have h5 : 3 * (box ![1, 1, 2]).card - (bonds (box ![1, 1, 2])).card = 5 := by decide +kernel
  refine ⟨by decide +kernel, ?_, h5, p2V_coeff_112.2.2.1⟩
  have h1 := (p2M_half_eq (box ![1, 1, 2])).2
  rw [h5, isoFld_half] at h1
  obtain ⟨a, ha⟩ := lowT_bdry_card_even 0 (box ![1, 1, 2])
  obtain ⟨b, hb⟩ := lowT_bdry_card_even 1 (box ![1, 1, 2])
  obtain ⟨c, hc⟩ := lowT_bdry_card_even 2 (box ![1, 1, 2])
  omega

/-- `H_{111,1} = y³`, `H_{111,2} = -y⁶`, `H_{112,1} = 2y³`, `H_{112,2} = 2y⁵ - 4y⁶`. -/
theorem p2V_H_two :
    p2B_H (p2J_Qbox 1 1 1) 1 = X ^ 3 ∧ p2B_H (p2J_Qbox 1 1 1) 2 = -X ^ 6 ∧
      p2B_H (p2J_Qbox 1 1 2) 1 = 2 * X ^ 3 ∧
      p2B_H (p2J_Qbox 1 1 2) 2 = 2 * X ^ 5 - 4 * X ^ 6 := by
  obtain ⟨a1, a2, -⟩ := p2V_H_of_coeff _ _ _ _ p2V_coeff_111
  obtain ⟨b1, b2, -⟩ := p2V_H_of_coeff _ _ _ _ p2V_coeff_112
  refine ⟨a1, ?_, b1, ?_⟩
  · rw [a2]
    ring
  · rw [b2]
    ring

/-- **A.34** (l.270-273), from (eq:shell) at the cutoff `N = 2`:
`G_1 = 5y³ - 3(2y³) = -y³` and `G_2 = -5y⁶ - 3(2y⁵ - 4y⁶) = 7y⁶ - 6y⁵`. -/
theorem p2V_shell_two :
    (exAE_q 1 = 5 * X ^ 3 - 3 * (2 * X ^ 3) ∧ exAE_q 1 = -X ^ 3) ∧
      exAE_q 2 = -5 * X ^ 6 - 3 * (2 * X ^ 5 - 4 * X ^ 6) ∧
        exAE_q 2 = 7 * X ^ 6 - 6 * X ^ 5 := by
  obtain ⟨hB, w1, w2⟩ := p2V_boxes_two
  obtain ⟨a1, a2, b1, b2⟩ := p2V_H_two
  have h : ∀ m, 1 ≤ m → m ≤ 2 → exAE_q m =
      5 * p2B_H (p2J_Qbox 1 1 1) m - 3 * p2B_H (p2J_Qbox 1 1 2) m := by
    intro m hm hm2
    rw [p2J_shell 2 m hm hm2, hB, Finset.sum_pair (by decide)]
    simp only [w1, w2]
    push_cast
    ring
  have h1 := h 1 le_rfl (by norm_num)
  have h2 := h 2 (by norm_num) le_rfl
  rw [a1, b1] at h1
  rw [a2, b2] at h2
  refine ⟨⟨h1, h1.trans (by ring)⟩, h2.trans (by ring), h2.trans (by ring)⟩

/-! ### The cutoff `N = 3` (A.35) -/

/-- **A.35** (l.275-280): at `N = 3` the boxes are `(1,1,1)`, `(1,1,2)` and "the two additional
boxes" `(1,1,3)` and `(1,2,2)`; `r = 5 - a - b - c` takes the values `2, 1, 0, 0`; "the one-vertex
box has a single orientation and the other boxes each have three"; the weights are `binom(5,2)`,
`-3 binom(5,1)`, `3` and `3`. -/
theorem p2V_boxes_three :
    p2J_shellBoxes 3 = {(1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 2)} ∧
      (5 - (1 + 1 + 1) = 2 ∧ 5 - (1 + 1 + 2) = 1 ∧ 5 - (1 + 1 + 3) = 0 ∧ 5 - (1 + 2 + 2) = 0) ∧
      (p2J_nu 1 1 1 = 1 ∧ p2J_nu 1 1 2 = 3 ∧ p2J_nu 1 1 3 = 3 ∧ p2J_nu 1 2 2 = 3) ∧
      p2J_omega 3 1 1 1 = Nat.choose 5 2 ∧ p2J_omega 3 1 1 2 = -3 * Nat.choose 5 1 ∧
        p2J_omega 3 1 1 3 = 3 ∧ p2J_omega 3 1 2 2 = 3 := by
  decide +kernel

/-- **A.35** (l.275 and l.284-287): the box `1 × 1 × 3` is a path on three sites: two edges and one
pair of nonadjacent sites; the box `1 × 2 × 2` is a square: four edges and two pairs of
nonadjacent sites; "each triple in either box has two internal edges". -/
theorem p2V_box_graphs :
    box ![1, 1, 3] = {0, unitVec 2, unitVec 2 + unitVec 2} ∧
      box ![1, 2, 2] = {0, unitVec 1, unitVec 2, unitVec 1 + unitVec 2} ∧
      ((bonds (box ![1, 1, 3])).card = 2 ∧
        (((box ![1, 1, 3]).powersetCard 2).filter fun S ↦ (bonds S).card = 0).card = 1) ∧
      ((bonds (box ![1, 2, 2])).card = 4 ∧
        (((box ![1, 2, 2]).powersetCard 2).filter fun S ↦ (bonds S).card = 0).card = 2) ∧
      ∀ S ∈ (box ![1, 1, 3]).powersetCard 3 ∪ (box ![1, 2, 2]).powersetCard 3,
        (bonds S).card = 2 := by
  decide +kernel

/-- **A.35** (l.282-283 and l.286-287): in (eq:model-Q) "a pair of adjacent vertices carries weight
`y⁵` and a nonadjacent pair carries weight `y⁶` after removing the fugacity", and a triple with two
internal edges has weight `y⁷`. The weight of `S` is `y^{3|S| - e(S)}` and `e(S)` is the number of
bonds in `S`. -/
theorem p2V_set_weights (S : Finset Site) :
    p2J_wt (p2J_lat 3) S = X ^ (3 * S.card - (bonds S).card) ∧
      (S.card = 2 → (bonds S).card = 1 → p2J_wt (p2J_lat 3) S = X ^ 5) ∧
      (S.card = 2 → (bonds S).card = 0 → p2J_wt (p2J_lat 3) S = X ^ 6) ∧
      (S.card = 3 → (bonds S).card = 2 → p2J_wt (p2J_lat 3) S = X ^ 7) := by
  have h : p2J_wt (p2J_lat 3) S = X ^ (3 * S.card - (bonds S).card) := p2J_wt_lat3 S
  refine ⟨h, ?_, ?_, ?_⟩ <;> intro h1 h2 <;> rw [h, h1, h2]

/-- **A.35** (l.289): `Q_{113} = 1 + 3 t y³ + t² (2y⁵ + y⁶) + t³ y⁷`. -/
theorem p2V_Q113 : p2J_Qbox 1 1 3 =
    1 + 3 * X * C (X ^ 3) + X ^ 2 * C (2 * X ^ 5 + X ^ 6) + X ^ 3 * C (X ^ 7) := by
  have h : p2V_profile (box ![1, 1, 3]) 3 =
      {(0, 0), (1, 3), (1, 3), (1, 3), (2, 5), (2, 5), (2, 6), (3, 7)} := by
    decide +kernel
  rw [p2J_Qbox, p2V_QV_eq _ 3 (by decide +kernel), h]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton]
  simp only [map_pow, map_add, map_mul, map_ofNat, pow_zero, pow_one, map_one]
  ring

/-- **A.35** (l.290-291):
`Σ_{j=0}^{3} t^j [t^j] Q_{122} = 1 + 4 t y³ + t² (4y⁵ + 2y⁶) + 4 t³ y⁷`. -/
theorem p2V_Q122_trunc : ∑ j ∈ Finset.range 4, X ^ j * C ((p2J_Qbox 1 2 2).coeff j) =
    1 + 4 * X * C (X ^ 3) + X ^ 2 * C (4 * X ^ 5 + 2 * X ^ 6) + 4 * X ^ 3 * C (X ^ 7) := by
  have h : p2V_profile (box ![1, 2, 2]) 3 =
      {(0, 0), (1, 3), (1, 3), (1, 3), (1, 3), (2, 5), (2, 5), (2, 5), (2, 5), (2, 6), (2, 6),
        (3, 7), (3, 7), (3, 7), (3, 7)} := by
    decide +kernel
  rw [p2J_Qbox, p2V_trunc_eq _ 3, h]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton]
  simp only [map_pow, map_add, map_mul, map_ofNat, pow_zero, pow_one, map_one]
  ring

/-- The coefficients of `Q_{113}`. -/
theorem p2V_coeff_113 : (p2J_Qbox 1 1 3).coeff 0 = 1 ∧ (p2J_Qbox 1 1 3).coeff 1 = 3 * X ^ 3 ∧
    (p2J_Qbox 1 1 3).coeff 2 = 2 * X ^ 5 + X ^ 6 ∧ (p2J_Qbox 1 1 3).coeff 3 = X ^ 7 := by
  have h : p2J_Qbox 1 1 3 =
      1 + C (3 * X ^ 3) * X + C (2 * X ^ 5 + X ^ 6) * X ^ 2 + C (X ^ 7) * X ^ 3 := by
    rw [p2V_Q113]
    simp only [map_mul, map_ofNat]
    ring
  rw [h]
  exact p2V_cubic_coeff _ _ _

/-- The coefficients of `Q_{122}` through the order `t³`. -/
theorem p2V_coeff_122 : (p2J_Qbox 1 2 2).coeff 0 = 1 ∧ (p2J_Qbox 1 2 2).coeff 1 = 4 * X ^ 3 ∧
    (p2J_Qbox 1 2 2).coeff 2 = 4 * X ^ 5 + 2 * X ^ 6 ∧
      (p2J_Qbox 1 2 2).coeff 3 = 4 * X ^ 7 := by
  refine p2V_trunc_coeff _ _ _ _ (p2V_Q122_trunc.trans ?_)
  simp only [map_mul, map_ofNat]
  ring

/-- **A.35** (l.293-298): the coefficients of `t³` in `t ∂_t log Q_{abc}` are `H_{111,3} = y⁹`,
`H_{112,3} = -6y⁸ + 8y⁹`, `H_{113,3} = 3y⁷ - 18y⁸ + 18y⁹`, `H_{122,3} = 12y⁷ - 48y⁸ + 40y⁹`. -/
theorem p2V_H_three :
    p2B_H (p2J_Qbox 1 1 1) 3 = X ^ 9 ∧ p2B_H (p2J_Qbox 1 1 2) 3 = -6 * X ^ 8 + 8 * X ^ 9 ∧
      p2B_H (p2J_Qbox 1 1 3) 3 = 3 * X ^ 7 - 18 * X ^ 8 + 18 * X ^ 9 ∧
      p2B_H (p2J_Qbox 1 2 2) 3 = 12 * X ^ 7 - 48 * X ^ 8 + 40 * X ^ 9 := by
  obtain ⟨-, -, a3⟩ := p2V_H_of_coeff _ _ _ _ p2V_coeff_111
  obtain ⟨-, -, b3⟩ := p2V_H_of_coeff _ _ _ _ p2V_coeff_112
  obtain ⟨-, -, c3⟩ := p2V_H_of_coeff _ _ _ _ p2V_coeff_113
  obtain ⟨-, -, d3⟩ := p2V_H_of_coeff _ _ _ _ p2V_coeff_122
  rw [a3, b3, c3, d3]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- **A.35, (eq:cubic-newton)** (l.299-303), from (eq:shell) at the cutoff `N = 3`:
`G_3 = -10 H_{111,3} + 15 H_{112,3} - 3 H_{113,3} - 3 H_{122,3} = -45y⁷ + 108y⁸ - 64y⁹`. -/
theorem p2V_shell_three :
    exAE_q 3 = -10 * p2B_H (p2J_Qbox 1 1 1) 3 + 15 * p2B_H (p2J_Qbox 1 1 2) 3 -
        3 * p2B_H (p2J_Qbox 1 1 3) 3 - 3 * p2B_H (p2J_Qbox 1 2 2) 3 ∧
      exAE_q 3 = -45 * X ^ 7 + 108 * X ^ 8 - 64 * X ^ 9 := by
  obtain ⟨hB, -, -, -⟩ := p2V_boxes_three
  have hw : p2J_omega 3 1 1 1 = 10 ∧ p2J_omega 3 1 1 2 = -15 ∧ p2J_omega 3 1 1 3 = 3 ∧
      p2J_omega 3 1 2 2 = 3 := by decide +kernel
  have h : exAE_q 3 = -10 * p2B_H (p2J_Qbox 1 1 1) 3 + 15 * p2B_H (p2J_Qbox 1 1 2) 3 -
      3 * p2B_H (p2J_Qbox 1 1 3) 3 - 3 * p2B_H (p2J_Qbox 1 2 2) 3 := by
    rw [p2J_shell 3 3 (by norm_num) le_rfl, hB, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    simp only [hw.1, hw.2.1, hw.2.2.1, hw.2.2.2]
    push_cast
    ring
  refine ⟨h, ?_⟩
  obtain ⟨a3, b3, c3, d3⟩ := p2V_H_three
  rw [h, a3, b3, c3, d3]
  ring

end Ising3D
