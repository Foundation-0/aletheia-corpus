import Ising.PaperII.Arithmetic.LowOrders.Box

set_option autoImplicit false

/-!
# Paper II, stage P2V: support contributions of a vertex, an edge and a three-vertex path

Source: `appendices/A-finite-lattice.tex`, l.325-361 (the parts of A.37 and A.40 that hold on an
arbitrary graph) of the paper in `IsingNonDFinite_data/evidence/paper2_2026_12_16/source/`.

`G` is a simple graph, `ω(S) = y^{3|S| - e_G(S)} = p2J_wt G S`, `Q_D = exAH_gen (p2J_wt G) D`,
`U_m(A) = p2J_U (p2J_wt G) m A`, `L_A = p2J_L G A`, `log Q_A = p2J_logQ G A`.

* `p2V_edgesIn_insert`, `p2V_wt_single`, `p2V_wt_pair`, `p2V_wt_path`: the weights `y³`, `y⁵` or
  `y⁶`, and `y⁷`;
* `p2V_vertex`, `p2V_pair_apart`, `p2V_pair_edge` (A.37): the contributions `y³`, `-y⁶` of a vertex
  to `H_1`, `H_2`; a disconnected pair contributes zero; an adjacent pair contributes `2y⁵(1 - y)`;
* `p2V_third_order` (A.40): `U_3(A) = 3 [t³] L_A`;
* `p2V_coeff_log_three`: a coefficient of total degree three of `log(1 + p)`;
* `p2V_coeff_edge`, `p2V_U_edge_three` (A.40): the coefficients of `t_v² t_w` and `t_v t_w²` in
  `L_{v,w}` are `-y⁸(1 - y)`, and the edge contributes `-6y⁸(1 - y)`;
* `p2V_coeff_triple`, `p2V_coeff_path`, `p2V_U_path_three` (A.40): the coefficient of `t_i t_j t_k`
  in the logarithm is `y⁷ - (2y⁸ + y⁹) + 2y⁹ = y⁷(1 - y)²`, and `U_3 = 3y⁷(1 - y)²`.
-/

open Polynomial

namespace Ising3D

section graph

variable {W : Type*} [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]

/-! ### Weights of small sets -/

/-- Adding a vertex `v ∉ S` adds one internal edge for each neighbour of `v` in `S`. -/
theorem p2V_edgesIn_insert (v : W) (S : Finset W) (hv : v ∉ S) :
    p2B_edgesIn G (insert v S) = (S.filter fun w ↦ G.Adj v w).card + p2B_edgesIn G S := by
  have h1 : (insert v S).sym2.filter (fun e ↦ e ∈ G.edgeSet) =
      ((S.filter fun w ↦ G.Adj v w).image fun w ↦ s(v, w)) ∪
        S.sym2.filter fun e ↦ e ∈ G.edgeSet := by
    rw [Finset.sym2_insert, Finset.filter_union, Finset.filter_image]
    congr 2
    ext w
    simp only [Finset.mem_filter, Finset.mem_insert, SimpleGraph.mem_edgeSet]
    constructor
    · rintro ⟨rfl | hw, h⟩
      · exact absurd h (G.loopless.irrefl _)
      · exact ⟨hw, h⟩
    · rintro ⟨hw, h⟩
      exact ⟨Or.inr hw, h⟩
  rw [p2B_edgesIn, h1, Finset.card_union_of_disjoint, Finset.card_image_of_injective, p2B_edgesIn]
  · intro a b hab
    exact Sym2.congr_right.1 hab
  · rw [Finset.disjoint_left]
    intro e he he2
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 he
    exact hv (Finset.mk_mem_sym2_iff.1 (Finset.mem_filter.1 he2).1).1

/-- A single vertex has no internal edge. -/
theorem p2V_edgesIn_single (v : W) : p2B_edgesIn G {v} = 0 := by simp [p2B_edgesIn]

/-- The number of internal edges of a pair. -/
theorem p2V_edgesIn_pair (v w : W) (hvw : v ≠ w) :
    p2B_edgesIn G {v, w} = if G.Adj v w then 1 else 0 := by
  rw [p2V_edgesIn_insert G v {w} (by simpa using hvw), p2V_edgesIn_single, Finset.filter_singleton]
  split_ifs <;> rfl

/-- A path on three vertices has two internal edges. -/
theorem p2V_edgesIn_path (i j k : W) (hik : i ≠ k) (hij : G.Adj i j) (hjk : G.Adj j k)
    (hn : ¬G.Adj i k) : p2B_edgesIn G {i, j, k} = 2 := by
  have h1 : ({j, k} : Finset W).filter (fun w ↦ G.Adj i w) = {j} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, h⟩
      · rfl
      · exact absurd h hn
    · rintro rfl
      exact ⟨Or.inl rfl, hij⟩
  rw [p2V_edgesIn_insert G i {j, k} (by simp [hij.ne, hik]), p2V_edgesIn_pair G j k hjk.ne, h1]
  simp [hjk]

/-- The weight of a vertex is `y³`. -/
theorem p2V_wt_single (v : W) : p2J_wt G {v} = X ^ 3 := by
  rw [p2J_wt, p2J_gwt, p2V_edgesIn_single, Finset.card_singleton]

/-- The weight of an adjacent pair is `y⁵`, the weight of a nonadjacent pair is `y⁶`. -/
theorem p2V_wt_pair (v w : W) (hvw : v ≠ w) :
    p2J_wt G {v, w} = if G.Adj v w then X ^ 5 else X ^ 6 := by
  rw [p2J_wt, p2J_gwt, p2V_edgesIn_pair G v w hvw, Finset.card_pair hvw]
  split_ifs <;> rfl

/-- The weight of a path on three vertices is `y⁷`. -/
theorem p2V_wt_path (i j k : W) (hik : i ≠ k) (hij : G.Adj i j) (hjk : G.Adj j k)
    (hn : ¬G.Adj i k) : p2J_wt G {i, j, k} = X ^ 7 := by
  rw [p2J_wt, p2J_gwt, p2V_edgesIn_path G i j k hik hij hjk hn,
    Finset.card_eq_three.2 ⟨i, j, k, hij.ne, hik, hjk.ne, rfl⟩]

/-! ### Sums over the subsets of sets with at most three elements -/

/-- The subsets of a pair. -/
theorem p2V_sum_pair {M : Type*} [AddCommMonoid M] (v w : W) (hvw : v ≠ w) (f : Finset W → M) :
    ∑ D ∈ ({v, w} : Finset W).powerset, f D = f ∅ + f {w} + (f {v} + f {v, w}) := by
  have hps : ∀ (u : W) (f : Finset W → M), ∑ D ∈ ({u} : Finset W).powerset, f D = f ∅ + f {u} := by
    intro u f
    rw [← insert_empty_eq, Finset.sum_powerset_insert (Finset.notMem_empty u)]
    simp
  rw [Finset.sum_powerset_insert (by simpa using hvw), hps, hps, insert_empty_eq]

/-- The subsets of a set with three elements. -/
theorem p2V_sum_triple {M : Type*} [AddCommMonoid M] (i j k : W) (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (f : Finset W → M) :
    ∑ D ∈ ({i, j, k} : Finset W).powerset, f D =
      f ∅ + f {k} + (f {j} + f {j, k}) + (f {i} + f {i, k} + (f {i, j} + f {i, j, k})) := by
  rw [Finset.sum_powerset_insert (by simp [hij, hik]), p2V_sum_pair j k hjk, p2V_sum_pair j k hjk,
    insert_empty_eq]

section gen

variable {R : Type*} [CommRing R] (ω : Finset W → R) (hω : ω ∅ = 1)

include hω

/-- The coefficients of the polynomial of one vertex. -/
theorem p2V_gen_single (v : W) : (exAH_gen ω {v}).coeff 0 = 1 ∧ (exAH_gen ω {v}).coeff 1 = ω {v} ∧
    (exAH_gen ω {v}).coeff 2 = 0 ∧ (exAH_gen ω {v}).coeff 3 = 0 := by
  have h : exAH_gen ω {v} = 1 + C (ω {v}) * X + C 0 * X ^ 2 + C 0 * X ^ 3 := by
    rw [exAH_gen, ← insert_empty_eq, Finset.sum_powerset_insert (Finset.notMem_empty v)]
    simp [hω, ← C_mul_X_pow_eq_monomial]
  rw [h]
  exact p2V_cubic_coeff _ _ _

/-- The coefficients of the polynomial of two vertices. -/
theorem p2V_gen_pair (v w : W) (hvw : v ≠ w) : (exAH_gen ω {v, w}).coeff 0 = 1 ∧
    (exAH_gen ω {v, w}).coeff 1 = ω {v} + ω {w} ∧ (exAH_gen ω {v, w}).coeff 2 = ω {v, w} ∧
      (exAH_gen ω {v, w}).coeff 3 = 0 := by
  have h : exAH_gen ω {v, w} =
      1 + C (ω {v} + ω {w}) * X + C (ω {v, w}) * X ^ 2 + C 0 * X ^ 3 := by
    rw [exAH_gen, p2V_sum_pair v w hvw]
    simp only [hω, ← C_mul_X_pow_eq_monomial, Finset.card_empty, Finset.card_singleton,
      Finset.card_pair hvw, map_one, map_add, map_zero]
    ring
  rw [h]
  exact p2V_cubic_coeff _ _ _

/-- The coefficients of the polynomial of three vertices. -/
theorem p2V_gen_triple (i j k : W) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (exAH_gen ω {i, j, k}).coeff 0 = 1 ∧
    (exAH_gen ω {i, j, k}).coeff 1 = ω {i} + ω {j} + ω {k} ∧
      (exAH_gen ω {i, j, k}).coeff 2 = ω {i, j} + ω {j, k} + ω {i, k} ∧
      (exAH_gen ω {i, j, k}).coeff 3 = ω {i, j, k} := by
  have h : exAH_gen ω {i, j, k} = 1 + C (ω {i} + ω {j} + ω {k}) * X +
      C (ω {i, j} + ω {j, k} + ω {i, k}) * X ^ 2 + C (ω {i, j, k}) * X ^ 3 := by
    rw [exAH_gen, p2V_sum_triple i j k hij hik hjk]
    simp only [hω, ← C_mul_X_pow_eq_monomial, Finset.card_empty, Finset.card_singleton,
      Finset.card_pair hij, Finset.card_pair hik, Finset.card_pair hjk,
      Finset.card_eq_three.2 ⟨i, j, k, hij, hik, hjk, rfl⟩, map_one, map_add]
    ring
  rw [h]
  exact p2V_cubic_coeff _ _ _

/-- `U_1`, `U_2`, `U_3` of one vertex, for any set weight: `ω`, `-ω²`, `ω³`. -/
theorem p2V_U_single (v : W) : p2J_U ω 1 {v} = ω {v} ∧ p2J_U ω 2 {v} = -ω {v} ^ 2 ∧
    p2J_U ω 3 {v} = ω {v} ^ 3 := by
  obtain ⟨h1, h2, h3⟩ := p2V_H_of_coeff _ _ _ _ (p2V_gen_single ω hω v)
  have he : ∀ m, 1 ≤ m → p2J_U ω m {v} = p2B_H (exAH_gen ω {v}) m := by
    intro m hm
    have h := p2J_H_eq_sum_U ω m {v}
    rw [← insert_empty_eq, Finset.sum_powerset_insert (Finset.notMem_empty v),
      Finset.powerset_empty, Finset.sum_singleton, Finset.sum_singleton, p2J_U_empty ω hω,
      zero_add] at h
    exact h.symm
  rw [he 1 le_rfl, he 2 (by norm_num), he 3 (by norm_num), h1, h2, h3]
  exact ⟨rfl, by ring, by ring⟩

/-- `U_2` and `U_3` of two vertices, for any set weight: `U_2 = 2ω_{vw} - 2 ω_v ω_w` and
`U_3 = -3 (ω_v + ω_w)(ω_{vw} - ω_v ω_w)`. -/
theorem p2V_U_pair (v w : W) (hvw : v ≠ w) :
    p2J_U ω 2 {v, w} = 2 * ω {v, w} - (ω {v} * ω {w} + ω {w} * ω {v}) ∧
      p2J_U ω 3 {v, w} = -3 * (ω {v} + ω {w}) * (ω {v, w} - ω {v} * ω {w}) := by
  obtain ⟨-, h2, h3⟩ := p2V_H_of_coeff _ _ _ _ (p2V_gen_pair ω hω v w hvw)
  obtain ⟨-, a2, a3⟩ := p2V_U_single ω hω v
  obtain ⟨-, b2, b3⟩ := p2V_U_single ω hω w
  have he : ∀ m, p2J_U ω m {v, w} =
      p2B_H (exAH_gen ω {v, w}) m - p2J_U ω m {v} - p2J_U ω m {w} := by
    intro m
    have h := p2J_H_eq_sum_U ω m {v, w}
    rw [p2V_sum_pair v w hvw, p2J_U_empty ω hω] at h
    rw [h]
    ring
  rw [he, he, h2, h3, a2, a3, b2, b3]
  constructor <;> ring

/-- `U_3` of three vertices, for any set weight: three times
`ω_{ijk} - (ω_{ij} ω_k + ω_{jk} ω_i + ω_{ik} ω_j) + 2 ω_i ω_j ω_k`. -/
theorem p2V_U_triple (i j k : W) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    p2J_U ω 3 {i, j, k} = 3 * (ω {i, j, k} -
      (ω {i, j} * ω {k} + ω {j, k} * ω {i} + ω {i, k} * ω {j}) + 2 * (ω {i} * ω {j} * ω {k})) := by
  obtain ⟨-, -, h3⟩ := p2V_H_of_coeff _ _ _ _ (p2V_gen_triple ω hω i j k hij hik hjk)
  have h := p2J_H_eq_sum_U ω 3 {i, j, k}
  rw [p2V_sum_triple i j k hij hik hjk, p2J_U_empty ω hω, h3, (p2V_U_single ω hω i).2.2,
    (p2V_U_single ω hω j).2.2, (p2V_U_single ω hω k).2.2, (p2V_U_pair ω hω i j hij).2,
    (p2V_U_pair ω hω i k hik).2, (p2V_U_pair ω hω j k hjk).2] at h
  linear_combination -h

end gen

/-! ### The contributions to `H_1` and `H_2` (A.37) -/

/-- **A.37** (l.331-333) and **A.40** (l.341-342): "A single vertex contributes `y³` to `H_1` and
`-y⁶` to `H_2`"; at third order "a single vertex contributes `y⁹`". -/
theorem p2V_vertex (v : W) : p2J_U (p2J_wt G) 1 {v} = X ^ 3 ∧ p2J_U (p2J_wt G) 2 {v} = -X ^ 6 ∧
    p2J_U (p2J_wt G) 3 {v} = X ^ 9 := by
  obtain ⟨h1, h2, h3⟩ := p2V_U_single (p2J_wt G) (p2J_gwt_empty 3 G) v
  rw [h1, h2, h3, p2V_wt_single]
  refine ⟨rfl, ?_, ?_⟩ <;> ring

/-- **A.37** (l.326-330): "A disconnected pair contributes zero because its two-vertex polynomial
factors into the one-vertex polynomials. In `H_2` this cancellation occurs between `2y⁶` in `2Q_2`
and the two ordered products in `Q_1²`." -/
theorem p2V_pair_apart (v w : W) (hvw : v ≠ w) (h : ¬G.Adj v w) :
    exAH_gen (p2J_wt G) {v, w} = exAH_gen (p2J_wt G) {v} * exAH_gen (p2J_wt G) {w} ∧
      p2J_U (p2J_wt G) 2 {v, w} =
        2 * p2J_wt G {v, w} - (p2J_wt G {v} * p2J_wt G {w} + p2J_wt G {w} * p2J_wt G {v}) ∧
      2 * p2J_wt G {v, w} = 2 * X ^ 6 ∧
      p2J_wt G {v} * p2J_wt G {w} + p2J_wt G {w} * p2J_wt G {v} = 2 * X ^ 6 ∧
      p2J_U (p2J_wt G) 2 {v, w} = 0 := by
  have h2 := (p2V_U_pair (p2J_wt G) (p2J_gwt_empty 3 G) v w hvw).1
  have hw : p2J_wt G {v, w} = X ^ 6 := by rw [p2V_wt_pair G v w hvw, ite_eq_right h]
  have hp : p2J_wt G {v} * p2J_wt G {w} + p2J_wt G {w} * p2J_wt G {v} = 2 * X ^ 6 := by
    rw [p2V_wt_single, p2V_wt_single]
    ring
  refine ⟨?_, h2, by rw [hw], hp, by rw [h2, hp, hw, sub_self]⟩
  have hps : ∀ u, exAH_gen (p2J_wt G) {u} = 1 + C (X ^ 3) * X := by
    intro u
    rw [exAH_gen, ← insert_empty_eq, Finset.sum_powerset_insert (Finset.notMem_empty u)]
    simp only [Finset.powerset_empty, Finset.sum_singleton, insert_empty_eq, p2J_gwt_empty,
      p2V_wt_single, ← C_mul_X_pow_eq_monomial, Finset.card_empty, Finset.card_singleton, map_one]
    ring
  rw [hps, hps, exAH_gen, p2V_sum_pair v w hvw, hw, p2V_wt_single, p2V_wt_single,
    show p2J_wt G ∅ = 1 from p2J_gwt_empty 3 G]
  simp only [← C_mul_X_pow_eq_monomial, Finset.card_empty, Finset.card_singleton,
    Finset.card_pair hvw, map_one, map_pow]
  ring

/-- **A.37** (l.331): "For an adjacent pair the difference is `2y⁵(1 - y)`." -/
theorem p2V_pair_edge (v w : W) (h : G.Adj v w) :
    2 * p2J_wt G {v, w} - (p2J_wt G {v} * p2J_wt G {w} + p2J_wt G {w} * p2J_wt G {v}) =
        2 * X ^ 5 * (1 - X) ∧
      p2J_U (p2J_wt G) 2 {v, w} = 2 * X ^ 5 * (1 - X) := by
  have h2 := (p2V_U_pair (p2J_wt G) (p2J_gwt_empty 3 G) v w h.ne).1
  have h3 : 2 * p2J_wt G {v, w} - (p2J_wt G {v} * p2J_wt G {w} + p2J_wt G {w} * p2J_wt G {v}) =
      2 * X ^ 5 * (1 - X) := by
    rw [p2V_wt_pair G v w h.ne, ite_eq_left h, p2V_wt_single, p2V_wt_single]
    ring
  exact ⟨h3, h2.trans h3⟩

/-! ### Coefficients of the logarithm with independent fugacities (A.40) -/

/-- **A.40** (l.341): "At third order the support contribution is `U_3(A) = 3 [t³] L_A`"
(`L_A(t, y)` is `p2J_spec A L_A`, the coefficients are in `ℚ[y]`). -/
theorem p2V_third_order (A : Finset W) :
    (p2J_U (p2J_wt G) 3 A).map (Int.castRingHom ℚ) =
      3 * PowerSeries.coeff 3 (p2J_spec A (p2J_L G A)) := by
  rw [← p2J_coeff_spec_L G A A subset_rfl 3, ← C_mul', Nat.cast_ofNat, map_ofNat]

omit [DecidableEq W] in
/-- The coefficient of a monomial of total degree three in `log(1 + p)`, for a polynomial `p`
without constant term: `[e] p - [e] p²/2 + [e] p³/3`. -/
theorem p2V_coeff_log_three (p : MvPolynomial W ℚ[X]) (hp : MvPolynomial.constantCoeff p = 0)
    (e : W →₀ ℕ) (he : e.degree = 3) :
    MvPowerSeries.coeff e ((PowerSeries.log ℚ[X]).subst (p : MvPowerSeries W ℚ[X])) =
      p.coeff e - C (1 / 2) * (p ^ 2).coeff e + C (1 / 3) * (p ^ 3).coeff e := by
  have hp0 : MvPowerSeries.constantCoeff (p : MvPowerSeries W ℚ[X]) = 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe]
    exact hp
  rw [PowerSeries.coeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero hp0)]
  rw [finsum_eq_sum_of_support_subset (s := Finset.range 4)]
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, PowerSeries.coeff_log]
    simp only [← MvPolynomial.coe_pow, MvPolynomial.coeff_coe, smul_eq_mul, pow_one]
    norm_num
    ring
  · intro n hn
    rw [Function.mem_support] at hn
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra h
    refine hn ?_
    rw [MvPowerSeries.coeff_eq_zero_of_constantCoeff_nilpotent (m := 1) (by rw [hp0, pow_one])
      (by omega), smul_zero]

/-- `log Q_D(𝐭, y)` is `log(1 + p)` for the polynomial `p = Q_D - 1`, which has no constant
term. -/
theorem p2V_logQ_eq (D : Finset W) :
    p2J_logQ G D = (PowerSeries.log ℚ[X]).subst
        ((MvPolynomial.map (mapRingHom (Int.castRingHom ℚ)) (p2B_QD G D) - 1 :
          MvPolynomial W ℚ[X]) : MvPowerSeries W ℚ[X]) ∧
      MvPolynomial.constantCoeff
        (MvPolynomial.map (mapRingHom (Int.castRingHom ℚ)) (p2B_QD G D) - 1) = 0 := by
  constructor
  · rw [p2J_logQ, p2J_QDser]
    have h := map_sub (MvPolynomial.coeToMvPowerSeries.ringHom (σ := W) (R := ℚ[X]))
      (MvPolynomial.map (mapRingHom (Int.castRingHom ℚ)) (p2B_QD G D)) 1
    simp only [MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_one] at h
    rw [h]
  · have h := p2J_QDser_constantCoeff G D
    rw [p2J_QDser, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe] at h
    rw [map_sub, map_one, sub_eq_zero]
    exact h

/-- The logarithm `log Q_D` contains no monomial with a fugacity outside `D`. -/
theorem p2V_coeff_logQ_zero (D : Finset W) (e : W →₀ ℕ) (v : W) (hv : v ∉ D) (he : e v ≠ 0) :
    MvPowerSeries.coeff e (p2J_logQ G D) = 0 := by
  obtain ⟨h1, h2⟩ := p2V_logQ_eq G D
  have hp0 : MvPowerSeries.constantCoeff
      ((MvPolynomial.map (mapRingHom (Int.castRingHom ℚ)) (p2B_QD G D) - 1 :
        MvPolynomial W ℚ[X]) : MvPowerSeries W ℚ[X]) = 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe]
    exact h2
  have hmem : MvPolynomial.map (mapRingHom (Int.castRingHom ℚ)) (p2B_QD G D) - 1 ∈
      MvPolynomial.supported ℚ[X] (D : Set W) := by
    refine sub_mem ?_ (one_mem _)
    rw [p2J_QD_eq, map_sum]
    refine sum_mem fun S hS ↦ ?_
    rw [p2J_mvWt, map_mul, MvPolynomial.map_C, map_prod]
    refine mul_mem ((MvPolynomial.supported ℚ[X] (D : Set W)).algebraMap_mem _)
      (prod_mem fun w hw ↦ ?_)
    rw [MvPolynomial.map_X]
    exact MvPolynomial.X_mem_supported.2 (Finset.mem_coe.2 (Finset.mem_powerset.1 hS hw))
  rw [h1, PowerSeries.coeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero hp0)]
  refine finsum_eq_zero_of_forall_eq_zero fun n ↦ ?_
  rw [← MvPolynomial.coe_pow, MvPolynomial.coeff_coe]
  refine smul_eq_zero_of_right _ ?_
  by_contra hne
  have h3 := MvPolynomial.mem_supported.1 (pow_mem hmem n)
  have h4 : v ∈ ((MvPolynomial.map (mapRingHom (Int.castRingHom ℚ)) (p2B_QD G D) - 1) ^ n).vars :=
    (MvPolynomial.mem_vars_iff_mem_support v).2
      ⟨e, MvPolynomial.mem_support_iff.2 hne, Finsupp.mem_support_iff.2 he⟩
  exact hv (Finset.mem_coe.1 (h3 (Finset.mem_coe.2 h4)))

section coefficients

variable {R : Type*} [CommRing R]

omit [DecidableEq W] in
/-- The coefficient of `t_i t_j t_k` as a third partial derivative at the origin. -/
theorem p2V_coeff_pderiv_triple (q : MvPolynomial W R) (i j k : W) (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) :
    q.coeff (Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single k 1) =
      MvPolynomial.constantCoeff
        (MvPolynomial.pderiv i (MvPolynomial.pderiv j (MvPolynomial.pderiv k q))) := by
  classical
  rw [MvPolynomial.constantCoeff_eq, MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv,
    MvPolynomial.coeff_pderiv]
  simp [hij, hik, hjk]

omit [DecidableEq W] in
/-- Twice the coefficient of `t_v² t_w` as a third partial derivative at the origin. -/
theorem p2V_coeff_pderiv_double (q : MvPolynomial W R) (v w : W) (hvw : v ≠ w) :
    q.coeff (Finsupp.single v 2 + Finsupp.single w 1) * 2 =
      MvPolynomial.constantCoeff
        (MvPolynomial.pderiv v (MvPolynomial.pderiv v (MvPolynomial.pderiv w q))) := by
  classical
  rw [MvPolynomial.constantCoeff_eq, MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv,
    MvPolynomial.coeff_pderiv]
  have h : (0 + Finsupp.single v 1 + Finsupp.single v 1 + Finsupp.single w 1 : W →₀ ℕ) =
      Finsupp.single v 2 + Finsupp.single w 1 := by
    rw [zero_add, ← Finsupp.single_add]
  rw [h]
  simp [hvw]
  ring

omit [DecidableEq W] in
/-- The coefficients of `t_i t_j t_k` in `p`, `p²` and `p³` for
`p = a t_i + b t_j + c t_k + d t_i t_j + f t_j t_k + g t_i t_k + h t_i t_j t_k`. -/
theorem p2V_triple_powers (i j k : W) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (a b c d f g h : R) (p : MvPolynomial W R)
    (hp : p = MvPolynomial.C a * MvPolynomial.X i + MvPolynomial.C b * MvPolynomial.X j +
      MvPolynomial.C c * MvPolynomial.X k + MvPolynomial.C d * (MvPolynomial.X i *
        MvPolynomial.X j) + MvPolynomial.C f * (MvPolynomial.X j * MvPolynomial.X k) +
      MvPolynomial.C g * (MvPolynomial.X i * MvPolynomial.X k) +
      MvPolynomial.C h * (MvPolynomial.X i * MvPolynomial.X j * MvPolynomial.X k)) :
    p.coeff (Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single k 1) = h ∧
      (p ^ 2).coeff (Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single k 1) =
        2 * (d * c + f * a + g * b) ∧
      (p ^ 3).coeff (Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single k 1) =
        6 * (a * b * c) := by
  classical
  simp only [p2V_coeff_pderiv_triple _ i j k hij hik hjk, hp]
  refine ⟨?_, ?_, ?_⟩
  · simp [MvPolynomial.pderiv_X, hij, hik, hjk]
  · simp [MvPolynomial.pderiv_X, hij, hik, hjk, hij.symm, hik.symm, hjk.symm, pow_succ]
    ring
  · simp [MvPolynomial.pderiv_X, hij, hik, hjk, hij.symm, hik.symm, hjk.symm, pow_succ]
    ring

omit [DecidableEq W] in
/-- Twice the coefficients of `t_v² t_w` in `p`, `p²` and `p³` for
`p = a t_v + b t_w + d t_v t_w`. -/
theorem p2V_double_powers (v w : W) (hvw : v ≠ w) (a b d : R) (p : MvPolynomial W R)
    (hp : p = MvPolynomial.C a * MvPolynomial.X v + MvPolynomial.C b * MvPolynomial.X w +
      MvPolynomial.C d * (MvPolynomial.X v * MvPolynomial.X w)) :
    p.coeff (Finsupp.single v 2 + Finsupp.single w 1) * 2 = 0 ∧
      (p ^ 2).coeff (Finsupp.single v 2 + Finsupp.single w 1) * 2 = 2 * (a * d) * 2 ∧
      (p ^ 3).coeff (Finsupp.single v 2 + Finsupp.single w 1) * 2 = 3 * (a ^ 2 * b) * 2 := by
  classical
  simp only [p2V_coeff_pderiv_double _ v w hvw, hp]
  refine ⟨?_, ?_, ?_⟩
  · simp [MvPolynomial.pderiv_X, hvw]
  · simp [MvPolynomial.pderiv_X, hvw, hvw.symm, pow_succ]
    ring
  · simp [MvPolynomial.pderiv_X, hvw, hvw.symm, pow_succ]
    ring

end coefficients

/-- The coefficient of `t_i t_j t_k` in the logarithm `log Q_{ijk}(𝐭, y)` for three distinct
vertices of any graph: "the contribution of the configuration in which all three spins are minus
spins", minus the "three decompositions into a pair and a singleton", plus the three singletons
"with multiplicity `3!/3`". It is also the coefficient in `L_{ijk}`. -/
theorem p2V_coeff_triple (i j k : W) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    MvPowerSeries.coeff (Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single k 1)
        (p2J_logQ G {i, j, k}) =
      (p2J_wt G {i, j, k} - (p2J_wt G {i, j} * p2J_wt G {k} + p2J_wt G {j, k} * p2J_wt G {i} +
        p2J_wt G {i, k} * p2J_wt G {j}) +
          (Nat.factorial 3 / 3 : ℕ) * (p2J_wt G {i} * p2J_wt G {j} * p2J_wt G {k})).map
            (Int.castRingHom ℚ) ∧
      MvPowerSeries.coeff (Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single k 1)
        (p2J_L G {i, j, k}) =
      MvPowerSeries.coeff (Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single k 1)
        (p2J_logQ G {i, j, k}) := by
  set e : W →₀ ℕ := Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single k 1 with he
  have hdeg : e.degree = 3 := by simp [he, map_add]
  have hei : e i ≠ 0 := by simp [he]
  have hej : e j ≠ 0 := by simp [he]
  have hek : e k ≠ 0 := by simp [he]
  constructor
  · obtain ⟨h1, h2⟩ := p2V_logQ_eq G {i, j, k}
    obtain ⟨q1, q2, q3⟩ := p2V_triple_powers i j k hij hik hjk
      ((p2J_wt G {i}).map (Int.castRingHom ℚ)) ((p2J_wt G {j}).map (Int.castRingHom ℚ))
      ((p2J_wt G {k}).map (Int.castRingHom ℚ)) ((p2J_wt G {i, j}).map (Int.castRingHom ℚ))
      ((p2J_wt G {j, k}).map (Int.castRingHom ℚ)) ((p2J_wt G {i, k}).map (Int.castRingHom ℚ))
      ((p2J_wt G {i, j, k}).map (Int.castRingHom ℚ)) _ (show
        MvPolynomial.map (mapRingHom (Int.castRingHom ℚ)) (p2B_QD G {i, j, k}) - 1 = _ by
          rw [p2J_QD_eq, p2V_sum_triple i j k hij hik hjk]
          simp only [p2J_mvWt, map_add, map_mul, MvPolynomial.map_C, MvPolynomial.map_X,
            Finset.prod_singleton, Finset.prod_pair hij, Finset.prod_pair hik,
            Finset.prod_pair hjk, Finset.prod_empty, map_one, coe_mapRingHom,
            Finset.prod_insert (show i ∉ ({j, k} : Finset W) by simp [hij, hik])]
          rw [show p2J_wt G ∅ = 1 from p2J_gwt_empty 3 G, Polynomial.map_one, map_one]
          ring)
    rw [h1, p2V_coeff_log_three _ h2 e hdeg, q1, q2, q3]
    have c1 : (C (1 / 2 : ℚ) * 2 : ℚ[X]) = 1 := by
      rw [← map_ofNat C 2, ← C_mul, ← C_1]
      norm_num
    have c2 : (C (1 / 3 : ℚ) * 6 : ℚ[X]) = 2 := by
      rw [← map_ofNat C 6, ← C_mul, ← map_ofNat C 2]
      norm_num
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_natCast,
      show (Nat.factorial 3 / 3 : ℕ) = 2 from rfl]
    push_cast
    rw [← mul_assoc, ← mul_assoc, c1, c2]
    ring
  · have hz : ∀ D : Finset W, (i ∉ D ∨ j ∉ D ∨ k ∉ D) → ∀ z : ℤ,
        MvPowerSeries.coeff e (z • p2J_logQ G D) = 0 := by
      intro D hD z
      rw [map_zsmul]
      rcases hD with h | h | h
      · rw [p2V_coeff_logQ_zero G D e i h hei, smul_zero]
      · rw [p2V_coeff_logQ_zero G D e j h hej, smul_zero]
      · rw [p2V_coeff_logQ_zero G D e k h hek, smul_zero]
    rw [p2J_L, p2V_sum_triple i j k hij hik hjk]
    simp only [map_add]
    rw [hz ∅ (by simp), hz {k} (by simp [hik]), hz {j} (by simp [hij]), hz {j, k}
      (by simp [hij, hik]), hz {i} (by simp [hij.symm]), hz {i, k} (by simp [hij.symm, hjk]),
      hz {i, j} (by simp [hik.symm, hjk.symm]), Finset.sdiff_self, Finset.card_empty, pow_zero,
      one_smul]
    simp only [add_zero, zero_add]

/-- **A.40** (l.346-347): in `L_{v,w}` "the coefficients of `t_v² t_w` and `t_v t_w²` are both
`-y⁸(1 - y)`". -/
theorem p2V_coeff_edge (v w : W) (h : G.Adj v w) :
    MvPowerSeries.coeff (Finsupp.single v 2 + Finsupp.single w 1) (p2J_L G {v, w}) =
        -X ^ 8 * (1 - X) ∧
      MvPowerSeries.coeff (Finsupp.single v 1 + Finsupp.single w 2) (p2J_L G {v, w}) =
        -X ^ 8 * (1 - X) := by
  have key : ∀ v w : W, G.Adj v w →
      MvPowerSeries.coeff (Finsupp.single v 2 + Finsupp.single w 1) (p2J_L G {v, w}) =
        -X ^ 8 * (1 - X) := by
    intro v w h
    have hvw := h.ne
    set e : W →₀ ℕ := Finsupp.single v 2 + Finsupp.single w 1 with he
    have hdeg : e.degree = 3 := by simp [he, map_add]
    have hev : e v ≠ 0 := by simp [he]
    have hew : e w ≠ 0 := by simp [he]
    have hz : ∀ D : Finset W, (v ∉ D ∨ w ∉ D) → ∀ z : ℤ,
        MvPowerSeries.coeff e (z • p2J_logQ G D) = 0 := by
      intro D hD z
      rw [map_zsmul]
      rcases hD with h | h
      · rw [p2V_coeff_logQ_zero G D e v h hev, smul_zero]
      · rw [p2V_coeff_logQ_zero G D e w h hew, smul_zero]
    rw [p2J_L, p2V_sum_pair v w hvw]
    simp only [map_add]
    rw [hz ∅ (by simp), hz {w} (by simp [hvw]), hz {v} (by simp [hvw.symm]), Finset.sdiff_self,
      Finset.card_empty, pow_zero, one_smul]
    simp only [zero_add]
    obtain ⟨h1, h2⟩ := p2V_logQ_eq G {v, w}
    obtain ⟨q1, q2, q3⟩ := p2V_double_powers v w hvw (X ^ 3 : ℚ[X]) (X ^ 3) (X ^ 5) _ (show
        MvPolynomial.map (mapRingHom (Int.castRingHom ℚ)) (p2B_QD G {v, w}) - 1 = _ by
          rw [p2J_QD_eq, p2V_sum_pair v w hvw]
          simp only [p2J_mvWt, map_add, map_mul, MvPolynomial.map_C, MvPolynomial.map_X,
            Finset.prod_singleton, Finset.prod_pair hvw, Finset.prod_empty, map_one,
            coe_mapRingHom, p2V_wt_single, p2V_wt_pair G v w hvw, ite_eq_left h]
          rw [show p2J_wt G ∅ = 1 from p2J_gwt_empty 3 G, Polynomial.map_one, map_one]
          simp only [Polynomial.map_pow, Polynomial.map_X]
          ring)
    have h20 : (2 : ℚ[X]) ≠ 0 := two_ne_zero
    rw [h1, p2V_coeff_log_three _ h2 e hdeg, mul_right_cancel₀ h20 q2, mul_right_cancel₀ h20 q3,
      (mul_eq_zero.1 q1).resolve_right h20]
    have c1 : (C (1 / 2 : ℚ) * 2 : ℚ[X]) = 1 := by
      rw [← map_ofNat C 2, ← C_mul, ← C_1]
      norm_num
    have c2 : (C (1 / 3 : ℚ) * 3 : ℚ[X]) = 1 := by
      rw [← map_ofNat C 3, ← C_mul, ← C_1]
      norm_num
    linear_combination -(X ^ 3 * X ^ 5) * c1 + (X ^ 3) ^ 2 * X ^ 3 * c2
  refine ⟨key v w h, ?_⟩
  rw [add_comm, Finset.pair_comm]
  exact key w v h.symm

/-- **A.40** (l.347-348): "so the edge contributes `-6y⁸(1 - y)` to `H_3`". -/
theorem p2V_U_edge_three (v w : W) (h : G.Adj v w) :
    p2J_U (p2J_wt G) 3 {v, w} = -6 * X ^ 8 * (1 - X) := by
  rw [(p2V_U_pair (p2J_wt G) (p2J_gwt_empty 3 G) v w h.ne).2, p2V_wt_pair G v w h.ne,
    ite_eq_left h, p2V_wt_single, p2V_wt_single]
  ring

/-- **A.40** (l.351-361): for a path `i, j, k` with `j` in the middle, the coefficient of
`t_i t_j t_k` in the logarithm is `y⁷ - (2y⁸ + y⁹) + 2y⁹ = y⁷(1 - y)²`. The first term is the weight
of the configuration with three minus spins; "of the three decompositions into a pair and a
singleton, two have an adjacent pair" (weight `y⁵ · y³ = y⁸`, the third has weight `y⁶ · y³ = y⁹`);
"the three singletons enter with multiplicity `3!/3`" (`= 2`, weight `y⁹`). -/
theorem p2V_coeff_path (i j k : W) (hik : i ≠ k) (hij : G.Adj i j) (hjk : G.Adj j k)
    (hn : ¬G.Adj i k) :
    (p2J_wt G {i, j, k} = X ^ 7 ∧ p2J_wt G {i, j} * p2J_wt G {k} = X ^ 8 ∧
        p2J_wt G {j, k} * p2J_wt G {i} = X ^ 8 ∧ p2J_wt G {i, k} * p2J_wt G {j} = X ^ 9 ∧
        p2J_wt G {i} * p2J_wt G {j} * p2J_wt G {k} = X ^ 9 ∧ Nat.factorial 3 / 3 = 2) ∧
      MvPowerSeries.coeff (Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single k 1)
        (p2J_logQ G {i, j, k}) = X ^ 7 - (2 * X ^ 8 + X ^ 9) + 2 * X ^ 9 ∧
      MvPowerSeries.coeff (Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single k 1)
        (p2J_L G {i, j, k}) = X ^ 7 * (1 - X) ^ 2 ∧
      (X ^ 7 - (2 * X ^ 8 + X ^ 9) + 2 * X ^ 9 : ℚ[X]) = X ^ 7 * (1 - X) ^ 2 := by
  have w3 := p2V_wt_path G i j k hik hij hjk hn
  have wij : p2J_wt G {i, j} = X ^ 5 := by rw [p2V_wt_pair G i j hij.ne, ite_eq_left hij]
  have wjk : p2J_wt G {j, k} = X ^ 5 := by rw [p2V_wt_pair G j k hjk.ne, ite_eq_left hjk]
  have wik : p2J_wt G {i, k} = X ^ 6 := by rw [p2V_wt_pair G i k hik, ite_eq_right hn]
  have w1 := p2V_wt_single G
  obtain ⟨h1, h2⟩ := p2V_coeff_triple G i j k hij.ne hik hjk.ne
  have h3 : MvPowerSeries.coeff (Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single k 1)
      (p2J_logQ G {i, j, k}) = X ^ 7 - (2 * X ^ 8 + X ^ 9) + 2 * X ^ 9 := by
    rw [h1, w3, wij, wjk, wik, w1, w1, w1, show (Nat.factorial 3 / 3 : ℕ) = 2 from rfl]
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_natCast]
    push_cast
    ring
  have h4 : (X ^ 7 - (2 * X ^ 8 + X ^ 9) + 2 * X ^ 9 : ℚ[X]) = X ^ 7 * (1 - X) ^ 2 := by ring
  refine ⟨⟨w3, ?_, ?_, ?_, ?_, rfl⟩, h3, h2.trans (h3.trans h4), h4⟩
  · rw [wij, w1, ← pow_add]
  · rw [wjk, w1, ← pow_add]
  · rw [wik, w1, ← pow_add]
  · rw [w1, w1, w1, ← pow_add, ← pow_add]

/-- **A.40** (l.361): "Thus both kinds of path have `U_3(A) = 3y⁷(1 - y)²`": the value for every
path on three vertices of any graph. -/
theorem p2V_U_path_three (i j k : W) (hik : i ≠ k) (hij : G.Adj i j) (hjk : G.Adj j k)
    (hn : ¬G.Adj i k) : p2J_U (p2J_wt G) 3 {i, j, k} = 3 * X ^ 7 * (1 - X) ^ 2 := by
  rw [p2V_U_triple (p2J_wt G) (p2J_gwt_empty 3 G) i j k hij.ne hik hjk.ne,
    p2V_wt_path G i j k hik hij hjk hn, p2V_wt_pair G i j hij.ne, p2V_wt_pair G j k hjk.ne,
    p2V_wt_pair G i k hik, ite_eq_left hij, ite_eq_left hjk, ite_eq_right hn, p2V_wt_single,
    p2V_wt_single, p2V_wt_single]
  ring

end graph

end Ising3D
