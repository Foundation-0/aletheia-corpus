import Ising.PaperII.Arithmetic.Locality.Definitions

set_option autoImplicit false

/-!
# Paper II, stage P2G: the vertex deletion identity on a general finite graph

Source: `sections/03-galois-construction.tex`, l.473-521 and l.545-548 of the paper in
`IsingNonDFinite_data/evidence/paper2_2026_12_16/source/`. Everything in this file is an identity
in an arbitrary commutative ring, for an arbitrary graph, a finite set `W` of vertices, an
arbitrary weight on each edge and arbitrary activities.

* `p2G_lattice_gas`, `p2G_lattice_gas_QD`: the lattice-gas form `P_G(λ) = Q_G(𝐭, y)` for
  `λ_i = t_i y³`, `q = y⁻¹`.
* `p2G_vertex_split`: the first line of (eq:vertex-split), for any ordering of the neighbours.
* `p2G_P_update`, `p2G_shift_succ`: the effect of one shift.
* `p2G_theta`: `θ_v Q_G` "selects the terms in which `v` is occupied"; `p2G_sum_theta`: "on setting
  `t_i = t` the operator `Σ_i θ_i` induces `D`".
* `p2G_P_transport`, `p2G_occ_transport`: invariance under isomorphisms of weighted graphs with
  activities; `p2G_P_induced`, `p2G_P_subtype`: `G - v` as an induced graph.
-/

open Polynomial

namespace Ising3D

variable {Λ : Type*} [DecidableEq Λ] {R : Type*} [CommRing R]

/-! ### Edges and weights -/

omit [DecidableEq Λ] in
/-- Membership in `p2G_edges G S`, for an unordered pair written `s(x, y)`. -/
theorem p2G_mem_edges (G : SimpleGraph Λ) [DecidableRel G.Adj] {S : Finset Λ} {x y : Λ} :
    s(x, y) ∈ p2G_edges G S ↔ G.Adj x y ∧ x ∈ S ∧ y ∈ S := by
  rw [p2G_edges, Finset.mem_filter, Finset.mk_mem_sym2_iff, SimpleGraph.mem_edgeSet, and_comm]

/-- The number of edges with both ends in `S` is `e_G(S)`. -/
theorem p2G_edges_card (G : SimpleGraph Λ) [DecidableRel G.Adj] (S : Finset Λ) :
    (p2G_edges G S).card = p2B_edgesIn G S := rfl

/-- The edges of `S ∪ {v}`, `v ∉ S`, are those of `S` and one edge `{v, x}` for every neighbour
`x ∈ S` of `v`. -/
theorem p2G_edges_prod_insert (G : SimpleGraph Λ) [DecidableRel G.Adj] (w : Sym2 Λ → R)
    (S : Finset Λ) (v : Λ) (hv : v ∉ S) :
    ∏ e ∈ p2G_edges G (insert v S), w e =
      (∏ x ∈ S, if G.Adj v x then w s(v, x) else 1) * ∏ e ∈ p2G_edges G S, w e := by
  have h : p2G_edges G (insert v S) =
      (S.filter (G.Adj v)).image (fun x ↦ s(v, x)) ∪ p2G_edges G S := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      rw [Finset.mem_union, p2G_mem_edges, p2G_mem_edges, Finset.mem_image]
      simp only [Finset.mem_filter, Finset.mem_insert, Sym2.eq_iff]
      constructor
      · rintro ⟨hxy, rfl | hx, rfl | hy⟩
        · exact absurd hxy (G.loopless.irrefl _)
        · exact Or.inl ⟨y, ⟨hy, hxy⟩, Or.inl ⟨rfl, rfl⟩⟩
        · exact Or.inl ⟨x, ⟨hx, hxy.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
        · exact Or.inr ⟨hxy, hx, hy⟩
      · rintro (⟨z, ⟨hz, hvz⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨hxy, hx, hy⟩)
        · exact ⟨hvz, Or.inl rfl, Or.inr hz⟩
        · exact ⟨hvz.symm, Or.inr hz, Or.inl rfl⟩
        · exact ⟨hxy, Or.inr hx, Or.inr hy⟩
  have hd : Disjoint ((S.filter (G.Adj v)).image (fun x ↦ s(v, x))) (p2G_edges G S) := by
    rw [Finset.disjoint_left]
    intro e he he'
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 he
    exact hv ((p2G_mem_edges G).1 he').2.1
  rw [h, Finset.prod_union hd, Finset.prod_image fun x _ y _ hxy ↦ Sym2.congr_right.1 hxy,
    Finset.prod_filter]

/-- Adding a vertex `v ∉ S` to the occupied set multiplies the weight by `λ_v` and shifts the
activities of the neighbours of `v`. -/
theorem p2G_wt_insert (G : SimpleGraph Λ) [DecidableRel G.Adj] (w : Sym2 Λ → R) (a : Λ → R)
    (S : Finset Λ) (v : Λ) (hv : v ∉ S) :
    p2G_wt G w a (insert v S) = a v * p2G_wt G w (p2G_full G w v a) S := by
  have h : ∏ x ∈ S, p2G_full G w v a x =
      (∏ x ∈ S, if G.Adj v x then w s(v, x) else 1) * ∏ x ∈ S, a x := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    rw [p2G_full]
    split_ifs
    · rfl
    · rw [one_mul]
  rw [p2G_wt, p2G_wt, Finset.prod_insert hv, p2G_edges_prod_insert G w S v hv, h]
  ring

omit [DecidableEq Λ] in
/-- The empty configuration has weight one. -/
theorem p2G_wt_empty (G : SimpleGraph Λ) [DecidableRel G.Adj] (w : Sym2 Λ → R) (a : Λ → R) :
    p2G_wt G w a ∅ = 1 := by
  simp [p2G_wt, p2G_edges]

omit [DecidableEq Λ] in
/-- `P_G(λ)` only reads the activities of the vertices of `W`. -/
theorem p2G_P_congr (G : SimpleGraph Λ) [DecidableRel G.Adj] (w : Sym2 Λ → R) {W : Finset Λ}
    {a b : Λ → R} (h : ∀ x ∈ W, a x = b x) : p2G_P G w W a = p2G_P G w W b := by
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [p2G_wt, p2G_wt,
    Finset.prod_congr rfl fun i hi ↦ h i (Finset.mem_powerset.1 hS hi)]

omit [DecidableEq Λ] in
/-- The partition function of the empty graph is one. -/
theorem p2G_P_empty (G : SimpleGraph Λ) [DecidableRel G.Adj] (w : Sym2 Λ → R) (a : Λ → R) :
    p2G_P G w ∅ a = 1 := by
  rw [p2G_P, Finset.powerset_empty, Finset.sum_singleton, p2G_wt_empty]

omit [DecidableEq Λ] in
/-- The partition function commutes with ring homomorphisms. -/
theorem p2G_P_map {R' : Type*} [CommRing R'] (f : R →+* R') (G : SimpleGraph Λ)
    [DecidableRel G.Adj] (w : Sym2 Λ → R) (W : Finset Λ) (a : Λ → R) :
    f (p2G_P G w W a) = p2G_P G (fun e ↦ f (w e)) W (fun i ↦ f (a i)) := by
  simp only [p2G_P, p2G_wt, map_sum, map_mul, map_prod]

/-- The occupied contribution commutes with ring homomorphisms. -/
theorem p2G_occ_map {R' : Type*} [CommRing R'] (f : R →+* R') (G : SimpleGraph Λ)
    [DecidableRel G.Adj] (w : Sym2 Λ → R) (W : Finset Λ) (a : Λ → R) (v : Λ) :
    f (p2G_occ G w W a v) = p2G_occ G (fun e ↦ f (w e)) W (fun i ↦ f (a i)) v := by
  simp only [p2G_occ, p2G_wt, map_sum, map_mul, map_prod]

/-! ### Comparison with the polynomials of the other stages -/

/-- On a finite vertex type the edges inside `S` are the edges whose ends lie in `S`. -/
theorem p2G_edges_eq_filter [Fintype Λ] (G : SimpleGraph Λ) [DecidableRel G.Adj]
    (S : Finset Λ) : p2G_edges G S = G.edgeFinset.filter fun e ↦ e.toFinset ⊆ S := by
  ext e
  rw [p2G_edges, Finset.mem_filter, Finset.mem_filter, Finset.mem_sym2_iff,
    SimpleGraph.mem_edgeFinset, and_comm]
  refine and_congr_right fun _ ↦ ?_
  simp only [Finset.subset_iff, Sym2.mem_toFinset]

/-- The term of the set `S` in `Q_G(𝐭, y)` is the lattice-gas weight of `S`, when
`e_G(S) ≤ 3|S|`. -/
theorem p2G_eval_term (G : SimpleGraph Λ) [DecidableRel G.Adj] (S : Finset Λ)
    (hS : p2B_edgesIn G S ≤ 3 * S.card) (f : ℤ[X] →+* R) (z : R) (hz : f X * z = 1)
    (t : Λ → R) :
    MvPolynomial.eval₂ f t
        (MvPolynomial.C ((X : ℤ[X]) ^ (3 * S.card - p2B_edgesIn G S)) *
          ∏ v ∈ S, MvPolynomial.X v) =
      p2G_wt G (fun _ ↦ z) (fun i ↦ t i * f X ^ 3) S := by
  have h1 : MvPolynomial.eval₂ f t (∏ v ∈ S, MvPolynomial.X v) = ∏ v ∈ S, t v := by
    rw [← MvPolynomial.coe_eval₂Hom, map_prod]
    exact Finset.prod_congr rfl fun v _ ↦ MvPolynomial.eval₂_X f t v
  have h2 : f X ^ (3 * S.card) * z ^ p2B_edgesIn G S =
      f X ^ (3 * S.card - p2B_edgesIn G S) := by
    conv_lhs => rw [← Nat.sub_add_cancel hS, pow_add, mul_assoc, ← mul_pow, hz, one_pow, mul_one]
  rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, h1, p2G_wt, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.prod_const, p2G_edges_card, map_pow, ← h2, ← pow_mul]
  ring

/-- On the full vertex set `P_G(λ)` is the partition function `p2A_QGraph G λ w` of stage P2A
(eq:Qdef, second form). -/
theorem p2G_P_univ [Fintype Λ] (G : SimpleGraph Λ) [DecidableRel G.Adj] (w : Sym2 Λ → R)
    (a : Λ → R) : p2G_P G w Finset.univ a = p2A_QGraph G a w := by
  rw [p2G_P, p2A_QGraph, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [p2G_wt, p2G_edges_eq_filter]

/-- **The lattice-gas representation** (§3 l.482-491): `P_G(λ) = Q_G(𝐭, y)` for the activities
`λ_i = t_i y³` and the pair weight `q = y⁻¹`, for every finite graph. Here `y` lies in a field
`k`, the fugacities `t_i` in a commutative `k`-algebra `R`, and
`Q_G(𝐭, y) = Σ_{S ⊆ W} y^{3|S| - e_G(S)} ∏_{i ∈ S} t_i` (eq:vertex-fugacity) with the integer
exponent `3|S| - e_G(S)` (which can be negative when a vertex has degree above six). -/
theorem p2G_lattice_gas {k : Type*} [Field k] [Algebra k R] (G : SimpleGraph Λ)
    [DecidableRel G.Adj] (W : Finset Λ) (y : k) (hy : y ≠ 0) (t : Λ → R) :
    p2G_P G (fun _ ↦ algebraMap k R y⁻¹) W (fun i ↦ t i * algebraMap k R (y ^ 3)) =
      ∑ S ∈ W.powerset, algebraMap k R (y ^ (3 * (S.card : ℤ) - (p2B_edgesIn G S : ℤ))) *
        ∏ i ∈ S, t i := by
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have h : y ^ (3 * (S.card : ℤ) - (p2B_edgesIn G S : ℤ)) =
      (y ^ 3) ^ S.card * y⁻¹ ^ p2B_edgesIn G S := by
    rw [zpow_sub₀ hy, inv_pow, div_eq_mul_inv, ← pow_mul]
    norm_cast
  rw [p2G_wt, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, p2G_edges_card, h]
  simp only [map_mul, map_pow]
  ring

/-- **The lattice-gas representation, polynomial form** (§3 l.482-491): when
`e_G(S) ≤ 3|S|` for every `S ⊆ W` (every vertex has degree at most six,
`p2G_edgesIn_le`), the polynomial `Q_G(𝐭, y) ∈ ℤ[y][t_i]` of (eq:vertex-fugacity), evaluated at
any `t_i` and any invertible `y` of a commutative ring, is `P_G(λ)` with `λ_i = t_i y³`,
`q = z = y⁻¹`. The map `f : ℤ[y] → R` is the evaluation at `y`. -/
theorem p2G_lattice_gas_QD (G : SimpleGraph Λ) [DecidableRel G.Adj] (W : Finset Λ)
    (hW : ∀ S ⊆ W, p2B_edgesIn G S ≤ 3 * S.card) (f : ℤ[X] →+* R) (z : R) (hz : f X * z = 1)
    (t : Λ → R) :
    MvPolynomial.eval₂ f t (p2B_QD G W) = p2G_P G (fun _ ↦ z) W (fun i ↦ t i * f X ^ 3) := by
  rw [p2B_QD, MvPolynomial.eval₂_sum, p2G_P]
  exact Finset.sum_congr rfl fun S hS ↦
    p2G_eval_term G S (hW S (Finset.mem_powerset.1 hS)) f z hz t

/-- On a finite graph of maximal degree at most six, `e_G(S) ≤ 3|S|` for every `S`. -/
theorem p2G_edgesIn_le [Fintype Λ] (G : SimpleGraph Λ) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ 6) (S : Finset Λ) : p2B_edgesIn G S ≤ 3 * S.card := by
  have h := p2A_inner_card_le (p2A_graphSrc G) (p2A_graphDst G)
    (fun v ↦ by rw [p2A_graph_deg]; exact hdeg v) S
  rwa [p2A_graph_inner_card, ← p2G_edges_eq_filter, p2G_edges_card] at h

/-- **The lattice-gas representation as an identity of polynomials** in the vertex fugacities
over `E = ℚ(y)`: `P_G(λ) = Q_G(𝐭, y)` with `λ_i = t_i y³` and `q = y⁻¹`, for every finite graph
of maximal degree at most six (the cubic tori and all their subgraphs). -/
theorem p2G_lattice_gas_poly [Fintype Λ] (G : SimpleGraph Λ) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ 6) :
    MvPolynomial.map p2B_iota (p2B_QD G Finset.univ) =
      p2G_P G (fun _ ↦ (MvPolynomial.C (RatFunc.X : RatFunc ℚ)⁻¹ : MvPolynomial Λ (RatFunc ℚ)))
        Finset.univ
        (fun i ↦ MvPolynomial.X i * MvPolynomial.C ((RatFunc.X : RatFunc ℚ) ^ 3)) := by
  have hX : p2B_iota X = RatFunc.X := by simp [p2B_iota]
  have h := p2G_lattice_gas_QD G Finset.univ (fun S _ ↦ p2G_edgesIn_le G hdeg S)
    ((MvPolynomial.C : RatFunc ℚ →+* MvPolynomial Λ (RatFunc ℚ)).comp p2B_iota)
    (MvPolynomial.C (RatFunc.X : RatFunc ℚ)⁻¹)
    (by rw [RingHom.comp_apply, hX, ← map_mul, mul_inv_cancel₀ RatFunc.X_ne_zero, map_one])
    MvPolynomial.X
  rw [RingHom.comp_apply, hX, ← map_pow] at h
  rw [← h, MvPolynomial.map_eq_eval₂Hom_C_comp, MvPolynomial.coe_eval₂Hom]

/-! ### The split at a vertex -/

/-- `P_G(λ)` is the sum of the contribution with `v` unoccupied, which is `P_{G-v}(λ)`, and the
contribution with `v` occupied. -/
theorem p2G_P_split (G : SimpleGraph Λ) [DecidableRel G.Adj] (w : Sym2 Λ → R) (W : Finset Λ)
    (a : Λ → R) (v : Λ) :
    p2G_P G w W a = p2G_P G w (W.erase v) a + p2G_occ G w W a v := by
  have h := Finset.sum_filter_add_sum_filter_not W.powerset (fun S ↦ v ∈ S) (p2G_wt G w a)
  have h2 : W.powerset.filter (fun S ↦ v ∉ S) = (W.erase v).powerset := by
    ext S
    rw [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powerset, Finset.subset_erase]
  rw [h2] at h
  rw [p2G_P, p2G_P, p2G_occ, ← h, add_comm]

/-- The contribution with `v` occupied is `λ_v P_{G-v}(λ')`, where `λ'` has the activity of
every neighbour of `v` multiplied by the weight of its edge to `v`. -/
theorem p2G_occ_eq (G : SimpleGraph Λ) [DecidableRel G.Adj] (w : Sym2 Λ → R) (W : Finset Λ)
    (a : Λ → R) (v : Λ) (hv : v ∈ W) :
    p2G_occ G w W a v = a v * p2G_P G w (W.erase v) (p2G_full G w v a) := by
  rw [p2G_occ, p2G_P, Finset.mul_sum]
  refine Finset.sum_nbij' (fun S ↦ S.erase v) (fun S ↦ insert v S) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_filter, Finset.mem_powerset] at hS
    exact Finset.mem_powerset.2 (Finset.erase_subset_erase v hS.1)
  · intro S hS
    rw [Finset.mem_powerset] at hS
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.insert_subset hv (hS.trans (Finset.erase_subset v W)),
      Finset.mem_insert_self v S⟩
  · intro S hS
    exact Finset.insert_erase (Finset.mem_filter.1 hS).2
  · intro S hS
    exact Finset.erase_insert fun h ↦ Finset.notMem_erase v W (Finset.mem_powerset.1 hS h)
  · intro S hS
    rw [← p2G_wt_insert G w a (S.erase v) v (Finset.notMem_erase v S),
      Finset.insert_erase (Finset.mem_filter.1 hS).2]

/-! ### The successive shifts -/

/-- Before the first shift the activities are unchanged: the paper's `λ^{(1)}` is `λ`. -/
theorem p2G_shift_zero (w : Sym2 Λ → R) (v : Λ) {d : ℕ} (nb : Fin d → Λ) (a : Λ → R) :
    p2G_shift w v nb 0 a = a := by
  funext x
  simp [p2G_shift]

/-- **One shift** (§3 l.523-526): in passing from `λ^{(i)}` to `λ^{(i+1)}` only the activity of
`w_i` changes, and it is multiplied by the weight of the edge `{v, w_i}`. -/
theorem p2G_shift_succ (w : Sym2 Λ → R) (v : Λ) {d : ℕ} (nb : Fin d → Λ)
    (hnb : Function.Injective nb) (a : Λ → R) (i : Fin d) :
    p2G_shift w v nb (i + 1) a =
      Function.update (p2G_shift w v nb i a) (nb i)
        (w s(v, nb i) * p2G_shift w v nb i a (nb i)) := by
  funext x
  by_cases hx : x = nb i
  · subst hx
    have h1 : ∃ j : Fin d, (j : ℕ) < i + 1 ∧ nb j = nb i := ⟨i, Nat.lt_succ_self _, rfl⟩
    have h2 : ¬∃ j : Fin d, (j : ℕ) < i ∧ nb j = nb i := by
      rintro ⟨j, hj, h⟩
      exact absurd (congrArg Fin.val (hnb h)) hj.ne
    rw [Function.update_self, p2G_shift, p2G_shift]
    simp only [h1, h2, ↓reduceIte]
  · rw [Function.update_of_ne hx, p2G_shift, p2G_shift]
    have h : (∃ j : Fin d, (j : ℕ) < i + 1 ∧ nb j = x) ↔ ∃ j : Fin d, (j : ℕ) < i ∧ nb j = x := by
      refine exists_congr fun j ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by omega, h2⟩⟩
      refine lt_of_le_of_ne (Nat.lt_succ_iff.1 h1) fun h3 ↦ hx ?_
      rw [← h2, Fin.ext h3]
    simp only [h]

/-- After all the shifts, the activities on `G - v` are those with every neighbour of `v`
shifted: the paper's `λ^{(d_v+1)}` does not depend on the ordering. -/
theorem p2G_shift_full (G : SimpleGraph Λ) [DecidableRel G.Adj] (w : Sym2 Λ → R)
    {W : Finset Λ} {v : Λ} {d : ℕ} {nb : Fin d → Λ} (hnb : p2G_Enum G W v nb) (a : Λ → R) :
    ∀ x ∈ W.erase v, p2G_shift w v nb d a x = p2G_full G w v a x := by
  intro x hx
  have h : (∃ j : Fin d, (j : ℕ) < d ∧ nb j = x) ↔ G.Adj v x := by
    constructor
    · rintro ⟨j, -, hj⟩
      exact ((hnb.2 x).1 ⟨j, hj⟩).2
    · intro h
      obtain ⟨j, hj⟩ := (hnb.2 x).2 ⟨Finset.mem_of_mem_erase hx, h⟩
      exact ⟨j, j.2, hj⟩
  simp only [p2G_shift, p2G_full, h]

/-- (eq:shifted-activities): for the constant weight `q` the shifts of activities of the form
`λ q^{p_x}` have the same form, the exponent `p_x` counting one more deleted neighbour when `x`
is among the neighbours already shifted. -/
theorem p2G_shift_pow (q l : R) (v : Λ) {d : ℕ} (nb : Fin d → Λ) (i : ℕ) (p : Λ → ℕ) (x : Λ) :
    p2G_shift (fun _ ↦ q) v nb i (fun x ↦ l * q ^ p x) x =
      l * q ^ (p x + if ∃ j : Fin d, (j : ℕ) < i ∧ nb j = x then 1 else 0) := by
  rw [p2G_shift]
  split_ifs
  · rw [pow_succ]
    ring
  · rw [add_zero]

/-- **(eq:vertex-split), first line.** For a vertex `v` of a finite graph and any ordering
`w_1, …, w_d` of its neighbours,
`P_G(λ) = P_{G-v}(λ^{(1)}) + λ_v P_{G-v}(λ^{(d+1)})`,
where `λ^{(i)}` has the activity of `w_j` multiplied by the weight of the edge `{v, w_j}` for
`j < i` and all other activities unchanged. The edge weights are arbitrary. -/
theorem p2G_vertex_split (G : SimpleGraph Λ) [DecidableRel G.Adj] (w : Sym2 Λ → R)
    (W : Finset Λ) (a : Λ → R) (v : Λ) (hv : v ∈ W) {d : ℕ} (nb : Fin d → Λ)
    (hnb : p2G_Enum G W v nb) :
    p2G_P G w W a = p2G_P G w (W.erase v) (p2G_shift w v nb 0 a) +
      a v * p2G_P G w (W.erase v) (p2G_shift w v nb d a) := by
  rw [p2G_P_split G w W a v, p2G_occ_eq G w W a v hv, p2G_shift_zero,
    p2G_P_congr G w (p2G_shift_full G w hnb a)]

/-- **One activity changed** (§3 l.523-526): multiplying the activity of one vertex `x` by `q`
multiplies by `q` the contribution in which `x` is occupied, and only it. -/
theorem p2G_P_update (G : SimpleGraph Λ) [DecidableRel G.Adj] (w : Sym2 Λ → R) (W : Finset Λ)
    (a : Λ → R) (x : Λ) (hx : x ∈ W) (q : R) :
    p2G_P G w W (Function.update a x (q * a x)) =
      p2G_P G w (W.erase x) a + q * p2G_occ G w W a x := by
  have h1 : p2G_P G w (W.erase x) (Function.update a x (q * a x)) = p2G_P G w (W.erase x) a :=
    p2G_P_congr G w fun y hy ↦ Function.update_of_ne (Finset.ne_of_mem_erase hy) _ _
  have h2 : p2G_P G w (W.erase x) (p2G_full G w x (Function.update a x (q * a x))) =
      p2G_P G w (W.erase x) (p2G_full G w x a) := by
    refine p2G_P_congr G w fun y hy ↦ ?_
    rw [p2G_full, p2G_full, Function.update_of_ne (Finset.ne_of_mem_erase hy)]
  rw [p2G_P_split G w W _ x, p2G_occ_eq G w W _ x hx, h1, h2, Function.update_self,
    p2G_occ_eq G w W a x hx, mul_assoc]

/-! ### The operators `θ_v` -/

/-- `θ_v` of a monomial without repeated factors: `t_v ∂/∂t_v (r ∏_{i ∈ S} t_i)` is the monomial
itself when `v ∈ S`, and zero otherwise. -/
theorem p2G_theta_term (v : Λ) (r : R) (S : Finset Λ) :
    MvPolynomial.X v * MvPolynomial.pderiv v
        (MvPolynomial.C r * ∏ i ∈ S, MvPolynomial.X i : MvPolynomial Λ R) =
      if v ∈ S then MvPolynomial.C r * ∏ i ∈ S, MvPolynomial.X i else 0 := by
  have h0 : ∀ T : Finset Λ, v ∉ T →
      MvPolynomial.pderiv v (∏ i ∈ T, MvPolynomial.X i : MvPolynomial Λ R) = 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simp
    | insert x T hx ih =>
      intro hv
      rw [Finset.mem_insert, not_or] at hv
      rw [Finset.prod_insert hx, Derivation.leibniz, ih hv.2, MvPolynomial.pderiv_X,
        Pi.single_eq_of_ne (Ne.symm hv.1), smul_zero, smul_zero, add_zero]
  rw [MvPolynomial.pderiv_C_mul]
  by_cases hv : v ∈ S
  · simp only [hv, ↓reduceIte]
    rw [← Finset.mul_prod_erase S _ hv, Derivation.leibniz, h0 _ (Finset.notMem_erase v S),
      MvPolynomial.pderiv_X_self, smul_zero, zero_add, smul_eq_mul, mul_one]
    ring
  · simp only [hv, ↓reduceIte]
    rw [h0 S hv, mul_zero, mul_zero]

/-- **`θ_v Q_G` "selects the terms in which `v` is occupied"** (§3 l.545): for the polynomial
`P_G(λ)`, `λ_i = c_i t_i`, in the indeterminates `t_i`, the operator `θ_v = t_v ∂/∂t_v` gives the
contribution with `v` occupied. -/
theorem p2G_theta (G : SimpleGraph Λ) [DecidableRel G.Adj] (w : Sym2 Λ → R) (c : Λ → R)
    (W : Finset Λ) (v : Λ) :
    MvPolynomial.X v * MvPolynomial.pderiv v
        (p2G_P G (fun e ↦ MvPolynomial.C (w e)) W
          (fun i ↦ MvPolynomial.X i * MvPolynomial.C (c i)) : MvPolynomial Λ R) =
      p2G_occ G (fun e ↦ MvPolynomial.C (w e)) W
        (fun i ↦ MvPolynomial.X i * MvPolynomial.C (c i)) v := by
  rw [p2G_P, p2G_occ, map_sum, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have h : p2G_wt G (fun e ↦ (MvPolynomial.C (w e) : MvPolynomial Λ R))
      (fun i ↦ MvPolynomial.X i * MvPolynomial.C (c i)) S =
      MvPolynomial.C ((∏ i ∈ S, c i) * ∏ e ∈ p2G_edges G S, w e) *
        ∏ i ∈ S, MvPolynomial.X i := by
    rw [p2G_wt, Finset.prod_mul_distrib, map_mul, map_prod, map_prod]
    ring
  rw [h, p2G_theta_term]

/-- `θ_v Q_G(𝐭, y)` for the polynomial `p2B_QD` of (eq:vertex-fugacity): the sum over the sets
containing `v`. -/
theorem p2G_theta_QD (G : SimpleGraph Λ) [DecidableRel G.Adj] (W : Finset Λ) (v : Λ) :
    MvPolynomial.X v * MvPolynomial.pderiv v (p2B_QD G W) =
      ∑ S ∈ W.powerset.filter (fun S ↦ v ∈ S),
        MvPolynomial.C ((X : ℤ[X]) ^ (3 * S.card - p2B_edgesIn G S)) *
          ∏ i ∈ S, MvPolynomial.X i := by
  rw [p2B_QD, map_sum, Finset.mul_sum, Finset.sum_filter]
  exact Finset.sum_congr rfl fun S _ ↦ p2G_theta_term v _ S

/-- The evaluation of `θ_v Q_G(𝐭, y)` at fugacities `t_i` and an invertible `y` of a commutative
ring is the contribution with `v` occupied, for `λ_i = t_i y³` and `q = z = y⁻¹`. -/
theorem p2G_theta_QD_eval (G : SimpleGraph Λ) [DecidableRel G.Adj] (W : Finset Λ)
    (hW : ∀ S ⊆ W, p2B_edgesIn G S ≤ 3 * S.card) (f : ℤ[X] →+* R) (z : R) (hz : f X * z = 1)
    (t : Λ → R) (v : Λ) :
    MvPolynomial.eval₂ f t (MvPolynomial.X v * MvPolynomial.pderiv v (p2B_QD G W)) =
      p2G_occ G (fun _ ↦ z) W (fun i ↦ t i * f X ^ 3) v := by
  rw [p2G_theta_QD, MvPolynomial.eval₂_sum, p2G_occ]
  exact Finset.sum_congr rfl fun S hS ↦
    p2G_eval_term G S (hW S (Finset.mem_powerset.1 (Finset.mem_filter.1 hS).1)) f z hz t

omit [DecidableEq Λ] in
/-- **"On setting `t_i = t` the operator `Σ_i θ_i` induces `D`"** (§3 l.546-547): for every
polynomial `F` in the fugacities `t_i`, `(Σ_i θ_i F)|_{t_i = t} = t d/dt (F|_{t_i = t})`. -/
theorem p2G_sum_theta [Fintype Λ] (F : MvPolynomial Λ R) :
    MvPolynomial.eval₂ C (fun _ ↦ (X : R[X]))
        (∑ i, MvPolynomial.X i * MvPolynomial.pderiv i F) =
      X * derivative (MvPolynomial.eval₂ C (fun _ ↦ (X : R[X])) F) := by
  induction F using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq =>
    have h : ∑ i, MvPolynomial.X i * MvPolynomial.pderiv i (p + q) =
        ∑ i, MvPolynomial.X i * MvPolynomial.pderiv i p +
          ∑ i, MvPolynomial.X i * MvPolynomial.pderiv i q := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_add, mul_add]
    rw [h, MvPolynomial.eval₂_add, MvPolynomial.eval₂_add, hp, hq, map_add, mul_add]
  | mul_X p n hp =>
    classical
    have h : ∑ i, MvPolynomial.X i * MvPolynomial.pderiv i (p * MvPolynomial.X n) =
        (∑ i, MvPolynomial.X i * MvPolynomial.pderiv i p) * MvPolynomial.X n +
          p * MvPolynomial.X n := by
      have h1 : ∀ i, MvPolynomial.X i * MvPolynomial.pderiv i (p * MvPolynomial.X n) =
          MvPolynomial.X i * MvPolynomial.pderiv i p * MvPolynomial.X n +
            if i = n then p * MvPolynomial.X n else 0 := by
        intro i
        rw [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, smul_eq_mul]
        by_cases hin : i = n
        · subst hin
          simp only [Pi.single_eq_same, ↓reduceIte]
          ring
        · simp only [hin, ↓reduceIte, Pi.single_eq_of_ne (Ne.symm hin)]
          ring
      rw [Finset.sum_congr rfl fun i _ ↦ h1 i, Finset.sum_add_distrib, ← Finset.sum_mul,
        Finset.sum_ite_eq' Finset.univ n fun _ ↦ p * MvPolynomial.X n]
      simp only [Finset.mem_univ, ↓reduceIte]
    rw [h, MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul, hp,
      MvPolynomial.eval₂_X, derivative_mul, derivative_X]
    ring

/-! ### Isomorphisms and induced graphs -/

section Transport

variable {Λ' : Type*} [DecidableEq Λ']

omit [DecidableEq Λ] in
/-- Invariance of the weight of a configuration under a map that is injective on it and
preserves adjacency, edge weights and activities. -/
theorem p2G_wt_transport (G : SimpleGraph Λ) [DecidableRel G.Adj] (w : Sym2 Λ → R) (a : Λ → R)
    (G' : SimpleGraph Λ') [DecidableRel G'.Adj] (w' : Sym2 Λ' → R) (a' : Λ' → R) (φ : Λ → Λ')
    (S : Finset Λ) (hinj : Set.InjOn φ S)
    (hadj : ∀ x ∈ S, ∀ y ∈ S, G'.Adj (φ x) (φ y) ↔ G.Adj x y)
    (hw : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → w' s(φ x, φ y) = w s(x, y))
    (ha : ∀ x ∈ S, a' (φ x) = a x) :
    p2G_wt G' w' a' (S.image φ) = p2G_wt G w a S := by
  have h : p2G_edges G' (S.image φ) = (p2G_edges G S).image (Sym2.map φ) := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      constructor
      · intro h
        obtain ⟨hxy, hx, hy⟩ := (p2G_mem_edges G').1 h
        obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨y, hyS, rfl⟩ := Finset.mem_image.1 hy
        exact Finset.mem_image.2
          ⟨s(x, y), (p2G_mem_edges G).2 ⟨(hadj x hxS y hyS).1 hxy, hxS, hyS⟩, rfl⟩
      · intro h
        obtain ⟨e, he, h⟩ := Finset.mem_image.1 h
        rw [p2G_mem_edges]
        induction e using Sym2.ind with
        | _ x' y' =>
          obtain ⟨hxy, hx, hy⟩ := (p2G_mem_edges G).1 he
          have h1 : G'.Adj (φ x') (φ y') ∧ φ x' ∈ S.image φ ∧ φ y' ∈ S.image φ :=
            ⟨(hadj x' hx y' hy).2 hxy, Finset.mem_image_of_mem φ hx, Finset.mem_image_of_mem φ hy⟩
          rw [Sym2.map_mk, Sym2.eq_iff] at h
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact h1
          · exact ⟨h1.1.symm, h1.2.2, h1.2.1⟩
  have hinj2 : Set.InjOn (Sym2.map φ) (p2G_edges G S : Set (Sym2 Λ)) := by
    intro e he e' he' h1
    induction e using Sym2.ind with
    | _ x y =>
      induction e' using Sym2.ind with
      | _ x' y' =>
        obtain ⟨-, hx, hy⟩ := (p2G_mem_edges G).1 (Finset.mem_coe.1 he)
        obtain ⟨-, hx', hy'⟩ := (p2G_mem_edges G).1 (Finset.mem_coe.1 he')
        rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at h1
        rw [Sym2.eq_iff]
        exact h1.imp (fun h2 ↦ ⟨hinj hx hx' h2.1, hinj hy hy' h2.2⟩)
          fun h2 ↦ ⟨hinj hx hy' h2.1, hinj hy hx' h2.2⟩
  rw [p2G_wt, p2G_wt, h, Finset.prod_image hinj, Finset.prod_image hinj2]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl ha) (Finset.prod_congr rfl fun e he ↦ ?_)
  induction e using Sym2.ind with
  | _ x y =>
    obtain ⟨hxy, hx, hy⟩ := (p2G_mem_edges G).1 he
    exact hw x hx y hy hxy

omit [DecidableEq Λ] in
/-- **Invariance under isomorphisms**: a map `φ`, injective on `W`, that preserves and reflects
adjacency on `W` and preserves the edge weights and the activities carries the partition
function of the graph on `W` to that of the graph on `φ(W)`. -/
theorem p2G_P_transport (G : SimpleGraph Λ) [DecidableRel G.Adj] (w : Sym2 Λ → R) (a : Λ → R)
    (G' : SimpleGraph Λ') [DecidableRel G'.Adj] (w' : Sym2 Λ' → R) (a' : Λ' → R) (φ : Λ → Λ')
    (W : Finset Λ) (hinj : Set.InjOn φ W)
    (hadj : ∀ x ∈ W, ∀ y ∈ W, G'.Adj (φ x) (φ y) ↔ G.Adj x y)
    (hw : ∀ x ∈ W, ∀ y ∈ W, G.Adj x y → w' s(φ x, φ y) = w s(x, y))
    (ha : ∀ x ∈ W, a' (φ x) = a x) :
    p2G_P G' w' (W.image φ) a' = p2G_P G w W a := by
  rw [p2G_P, p2G_P, Finset.powerset_image,
    Finset.sum_image (exAH_image_injOn_powerset φ W hinj)]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hSW := Finset.mem_powerset.1 hS
  exact p2G_wt_transport G w a G' w' a' φ S (hinj.mono (Finset.coe_subset.2 hSW))
    (fun x hx y hy ↦ hadj x (hSW hx) y (hSW hy)) (fun x hx y hy ↦ hw x (hSW hx) y (hSW hy))
    fun x hx ↦ ha x (hSW hx)

/-- Invariance of the occupied contribution under isomorphisms. -/
theorem p2G_occ_transport (G : SimpleGraph Λ) [DecidableRel G.Adj] (w : Sym2 Λ → R) (a : Λ → R)
    (G' : SimpleGraph Λ') [DecidableRel G'.Adj] (w' : Sym2 Λ' → R) (a' : Λ' → R) (φ : Λ → Λ')
    (W : Finset Λ) (hinj : Set.InjOn φ W)
    (hadj : ∀ x ∈ W, ∀ y ∈ W, G'.Adj (φ x) (φ y) ↔ G.Adj x y)
    (hw : ∀ x ∈ W, ∀ y ∈ W, G.Adj x y → w' s(φ x, φ y) = w s(x, y))
    (ha : ∀ x ∈ W, a' (φ x) = a x) (v : Λ) (hv : v ∈ W) :
    p2G_occ G' w' (W.image φ) a' (φ v) = p2G_occ G w W a v := by
  rw [p2G_occ, p2G_occ, Finset.sum_filter, Finset.sum_filter, Finset.powerset_image,
    Finset.sum_image (exAH_image_injOn_powerset φ W hinj)]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hSW := Finset.mem_powerset.1 hS
  have hmem : φ v ∈ S.image φ ↔ v ∈ S := by
    constructor
    · intro h
      obtain ⟨x, hx, hxv⟩ := Finset.mem_image.1 h
      rwa [← hinj (hSW hx) hv hxv]
    · exact Finset.mem_image_of_mem φ
  rw [p2G_wt_transport G w a G' w' a' φ S (hinj.mono (Finset.coe_subset.2 hSW))
    (fun x hx y hy ↦ hadj x (hSW hx) y (hSW hy)) (fun x hx y hy ↦ hw x (hSW hx) y (hSW hy))
    fun x hx ↦ ha x (hSW hx)]
  simp only [hmem]

end Transport

/-- The partition function of the region `W` is that of the graph induced by `G` on `W`. -/
theorem p2G_P_induced (G : SimpleGraph Λ) [DecidableRel G.Adj] (w : Sym2 Λ → R) (W : Finset Λ)
    (a : Λ → R) : p2G_P (p2B_induced G W) w W a = p2G_P G w W a := by
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hSW := Finset.mem_powerset.1 hS
  have h : p2G_edges (p2B_induced G W) S = p2G_edges G S := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      rw [p2G_mem_edges, p2G_mem_edges]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, hSW h.2.1, hSW h.2.2⟩, h.2⟩⟩
  rw [p2G_wt, p2G_wt, h]

/-- The same with the induced graph on its own vertex type: `p2G_P G w W a` is the partition
function of the finite graph `G.induce W` on the vertices `{x // x ∈ W}`, all of them allowed to
be occupied. For `W = Λ ∖ {v}` this graph is the paper's `G - v`. -/
theorem p2G_P_subtype (G : SimpleGraph Λ) [DecidableRel G.Adj] (w : Sym2 Λ → R) (W : Finset Λ)
    (a : Λ → R) :
    p2G_P (G.induce (W : Set Λ)) (fun e ↦ w (e.map Subtype.val))
      (Finset.univ : Finset (W : Set Λ)) (fun x ↦ a x) = p2G_P G w W a := by
  have h : (Finset.univ : Finset (W : Set Λ)).image Subtype.val = W := by
    ext x
    simp
  have h1 := p2G_P_transport (G.induce (W : Set Λ)) (fun e ↦ w (e.map Subtype.val))
    (fun x ↦ a x) G w a Subtype.val Finset.univ Subtype.val_injective.injOn
    (fun _ _ _ _ ↦ Iff.rfl) (fun _ _ _ _ _ ↦ rfl) fun _ _ ↦ rfl
  rw [h] at h1
  exact h1.symm

end Ising3D
