import Ising.PaperII.Arithmetic.Locality.Local

set_option autoImplicit false

/-!
# Paper II, stage P2G: tori and lattices as instances of the general graph statements

Source: `sections/03-galois-construction.tex`, l.473-600, and Appendix G, l.55-90, of the paper in
`IsingNonDFinite_data/evidence/paper2_2026_12_16/source/`. The graphs of the paper are the step
graphs `p2G_stepGraph u` of an additive group: `u_i = e_i` on the torus `(ℤ/L)³`, on `ℤ³`, and in
general dimension `d` with side lengths `N_1, …, N_d`.

* `p2G_stepBonds_prod`, `p2G_step_P`: sums over the bonds `(x, i) = {x, x + u_i}` are sums over the
  edges of the step graph; `p2G_stepW_step`: the edge `{x, x + u_i}` has weight `c_i`.
* `p2G_torus_P`, `p2G_torus_occ`, `p2G_site_P`, `p2G_site_occ`: the polynomials `Q_V`, `Q_{V,o}` of
  the library (torus and plus boundary) are `P_G(λ)` and its occupied part for `λ = t y³`,
  `q = y⁻¹`.
* `p2G_sawT_Xi`, `p2G_sawT_XiRoot`, `p2G_sawT_ratio`, `p2G_siteR_sawT`: agreement with the objects
  of stage `SawT` (regions of `ℤ³`, variables `z = t y³`, `Y = 1/y`).
* `p2G_dir_torus_P`, `p2G_dir_box_P`: the directional polynomials `Q_G^{(d)}` of Appendices G, H.
* `p2G_step_rec`: the recursion on any finite region of a step graph, the factor of the `j`-th
  neighbour having the weight `q_{i(j)}` of its axis (Appendix G, l.67-73).
* `p2G_torus_ballIso`: the ball of radius `m - 1` of a torus with all sides at least `2m` is the
  lattice ball, with the direction of every edge.
-/

open Polynomial
open scoped PowerSeries

namespace Ising3D

/-! ### Bonds and edges of a step graph -/

section Steps

variable {H : Type*} [AddCommGroup H] [DecidableEq H] {ι : Type*} [Fintype ι]
  {R : Type*} [CommRing R]

/-- Membership in the bonds `(x, i)` inside `S`. -/
theorem p2G_mem_stepBonds {u : ι → H} {S : Finset H} {b : H × ι} :
    b ∈ p2G_stepBonds u S ↔ b.1 ∈ S ∧ b.1 + u b.2 ∈ S := by
  rw [p2G_stepBonds, Finset.mem_filter, Finset.mem_product]
  exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, Finset.mem_univ _⟩, h.2⟩⟩

/-- When no step is zero, the product of the bond weights `c_i` over the bonds `(x, i)` inside `S`
is the product of the edge weights `p2G_stepW u c` over the edges of the step graph inside `S`. -/
theorem p2G_stepBonds_prod (u : ι → H) (hu : ∀ i, u i ≠ 0) (c : ι → R) (S : Finset H) :
    ∏ b ∈ p2G_stepBonds u S, c b.2 =
      ∏ e ∈ p2G_edges (p2G_stepGraph u) S, p2G_stepW u c e := by
  classical
  have hmaps : ∀ b ∈ p2G_stepBonds u S, s(b.1, b.1 + u b.2) ∈ p2G_edges (p2G_stepGraph u) S := by
    intro b hb
    obtain ⟨h1, h2⟩ := p2G_mem_stepBonds.1 hb
    exact (p2G_mem_edges _).2 ⟨⟨fun h ↦ hu b.2 (by simpa using h.symm), b.2, Or.inl rfl⟩, h1, h2⟩
  rw [← Finset.prod_fiberwise_of_maps_to hmaps]
  refine Finset.prod_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ x y =>
    obtain ⟨⟨hxy, -⟩, hx, hy⟩ := (p2G_mem_edges _).1 he
    have h1 : (p2G_stepBonds u S).filter (fun b ↦ s(b.1, b.1 + u b.2) = s(x, y)) =
        ((Finset.univ : Finset ι).filter (fun i ↦ y = x + u i)).map ⟨fun i ↦ (x, i),
          fun i j h ↦ congrArg Prod.snd h⟩ ∪
        ((Finset.univ : Finset ι).filter (fun i ↦ x = y + u i)).map ⟨fun i ↦ (y, i),
          fun i j h ↦ congrArg Prod.snd h⟩ := by
      ext ⟨z, i⟩
      simp only [Finset.mem_filter, p2G_mem_stepBonds, Finset.mem_union, Finset.mem_map,
        Finset.mem_univ, true_and, Sym2.eq_iff]
      constructor
      · rintro ⟨-, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩
        · exact Or.inl ⟨i, h.symm, rfl⟩
        · exact Or.inr ⟨i, h.symm, rfl⟩
      · rintro (⟨j, h, h'⟩ | ⟨j, h, h'⟩) <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
        · exact ⟨⟨hx, h ▸ hy⟩, Or.inl ⟨rfl, h.symm⟩⟩
        · exact ⟨⟨hy, h ▸ hx⟩, Or.inr ⟨rfl, h.symm⟩⟩
    have h2 : Disjoint
        (((Finset.univ : Finset ι).filter (fun i ↦ y = x + u i)).map ⟨fun i ↦ (x, i),
          fun i j h ↦ congrArg Prod.snd h⟩)
        (((Finset.univ : Finset ι).filter (fun i ↦ x = y + u i)).map ⟨fun i ↦ (y, i),
          fun i j h ↦ congrArg Prod.snd h⟩) := by
      rw [Finset.disjoint_left]
      intro b hb hb'
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hb
      obtain ⟨j, -, h⟩ := Finset.mem_map.1 hb'
      exact hxy (congrArg Prod.fst h).symm
    rw [h1, Finset.prod_union h2, Finset.prod_map, Finset.prod_map, Finset.prod_filter,
      Finset.prod_filter, ← Finset.prod_mul_distrib]
    rfl

/-- When no two steps are equal or opposite, the edge `{x, x + u_i}` has weight `c_i`. -/
theorem p2G_stepW_step (u : ι → H) (hinj : Function.Injective u) (hopp : ∀ i j, u i + u j ≠ 0)
    (c : ι → R) (x : H) (i : ι) : p2G_stepW u c s(x, x + u i) = c i := by
  have hne : ∀ j, ¬x = x + u i + u j := fun j h ↦ hopp i j (by
    rw [add_assoc] at h
    simpa using h.symm)
  change (∏ j, ((if x + u i = x + u j then c j else 1) *
    if x = x + u i + u j then c j else 1)) = c i
  rw [Finset.prod_eq_single i]
  · simp only [hne i, ↓reduceIte, mul_one]
  · intro j _ hj
    have h1 : ¬x + u i = x + u j := fun h ↦ hj (hinj (add_left_cancel h)).symm
    simp only [h1, hne j, ↓reduceIte, mul_one]
  · exact fun h ↦ absurd (Finset.mem_univ i) h

/-- When no two steps are equal or opposite and all `c_i = q`, every edge has weight `q`. -/
theorem p2G_stepW_const (u : ι → H) (hinj : Function.Injective u) (hopp : ∀ i j, u i + u j ≠ 0)
    (q : R) (e : Sym2 H) (he : e ∈ (p2G_stepGraph u).edgeSet) :
    p2G_stepW u (fun _ ↦ q) e = q := by
  induction e using Sym2.ind with
  | _ x y =>
    obtain ⟨-, i, rfl | rfl⟩ := (SimpleGraph.mem_edgeSet _).1 he
    · exact p2G_stepW_step u hinj hopp _ x i
    · rw [Sym2.eq_swap]
      exact p2G_stepW_step u hinj hopp _ y i

/-- When no two steps are equal or opposite, `e_G(S)` is the number of bonds `(x, i)` inside
`S`. -/
theorem p2G_step_edgesIn (u : ι → H) (hinj : Function.Injective u) (hopp : ∀ i j, u i + u j ≠ 0)
    (S : Finset H) : p2B_edgesIn (p2G_stepGraph u) S = (p2G_stepBonds u S).card := by
  symm
  rw [← p2G_edges_card]
  refine Finset.card_bij (fun b _ ↦ s(b.1, b.1 + u b.2)) ?_ ?_ ?_
  · intro b hb
    obtain ⟨h1, h2⟩ := p2G_mem_stepBonds.1 hb
    refine (p2G_mem_edges _).2 ⟨⟨fun h ↦ hopp b.2 b.2 ?_, b.2, Or.inl rfl⟩, h1, h2⟩
    have h3 : u b.2 = 0 := by simpa using h.symm
    rw [h3, add_zero]
  · rintro ⟨x, i⟩ _ ⟨y, j⟩ _ h
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only at h1 h2
      subst h1
      rw [hinj (add_left_cancel h2)]
    · simp only at h1 h2
      rw [h1, add_assoc] at h2
      exact absurd (by simpa using h2) (hopp j i)
  · intro e he
    induction e using Sym2.ind with
    | _ x y =>
      obtain ⟨⟨-, i, rfl | rfl⟩, hx, hy⟩ := (p2G_mem_edges _).1 he
      · exact ⟨(x, i), p2G_mem_stepBonds.2 ⟨hx, hy⟩, rfl⟩
      · exact ⟨(y, i), p2G_mem_stepBonds.2 ⟨hy, hx⟩, Sym2.eq_swap⟩

/-- The partition function of a finite region of a step graph as a sum over bonds. -/
theorem p2G_step_P (u : ι → H) (hu : ∀ i, u i ≠ 0) (c : ι → R) (W : Finset H) (a : H → R) :
    p2G_P (p2G_stepGraph u) (p2G_stepW u c) W a =
      ∑ S ∈ W.powerset, (∏ x ∈ S, a x) * ∏ b ∈ p2G_stepBonds u S, c b.2 := by
  simp only [p2G_P, p2G_wt, p2G_stepBonds_prod u hu]

/-- In a finite group whose steps are pairwise neither equal nor opposite, every vertex of the step
graph has degree twice the number of steps. -/
theorem p2G_step_degree [Fintype H] (u : ι → H) (hinj : Function.Injective u)
    (hopp : ∀ i j, u i + u j ≠ 0) (o : H) :
    (p2G_stepGraph u).degree o = 2 * Fintype.card ι := by
  have hne : ∀ i, u i ≠ 0 := fun i h ↦ hopp i i (by rw [h, add_zero])
  have h : (p2G_stepGraph u).neighborFinset o =
      Finset.univ.image (fun i ↦ o + u i) ∪ Finset.univ.image (fun i ↦ o - u i) := by
    ext x
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_image, Finset.mem_image]
    constructor
    · rintro ⟨-, i, h | h⟩
      · exact Or.inl ⟨i, Finset.mem_univ i, h.symm⟩
      · exact Or.inr ⟨i, Finset.mem_univ i, by rw [h, add_sub_cancel_right]⟩
    · rintro (⟨i, -, rfl⟩ | ⟨i, -, rfl⟩)
      · exact ⟨fun h ↦ hne i (by simpa using h.symm), i, Or.inl rfl⟩
      · exact ⟨fun h ↦ hne i (by simpa using h.symm), i, Or.inr (by rw [sub_add_cancel])⟩
  have hd : Disjoint (Finset.univ.image (fun i ↦ o + u i))
      (Finset.univ.image (fun i ↦ o - u i)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hx'
    refine hopp i j ?_
    have h1 : o + (u i + u j) = o + 0 := by
      rw [← add_assoc, ← hj, sub_add_cancel, add_zero]
    exact add_left_cancel h1
  rw [← SimpleGraph.card_neighborFinset_eq_degree, h, Finset.card_union_of_disjoint hd,
    Finset.card_image_of_injective _ fun i j hij ↦ hinj (add_left_cancel hij),
    Finset.card_image_of_injective _ fun i j hij ↦ hinj (sub_right_injective hij),
    Finset.card_univ]
  ring

/-- **The recursion on a finite region of a torus or of a lattice, with a weight for each axis**
(Appendix G, l.61-74; the cubic case has all `q_i` equal): `w_1, …, w_k` is any ordering of the
neighbours of `v` in `W`, `i(j)` is the axis of the edge `{v, w_j}`, and
`𝓡_v = λ_v ∏_{j=1}^{k} (1 + q_{i(j)} 𝓡_{w_j}^{(j)})/(1 + 𝓡_{w_j}^{(j)})`. -/
theorem p2G_step_rec {A : Type*} [CommRing A] (u : ι → H) (hinj : Function.Injective u)
    (hopp : ∀ i j, u i + u j ≠ 0) (q : ι → A⟦X⟧) (W : Finset H) (a : H → A⟦X⟧)
    (ha : ∀ x ∈ W, PowerSeries.constantCoeff (a x) = 0) (v : H) (hv : v ∈ W) {k : ℕ}
    (nb : Fin k → H) (hnb : p2G_Enum (p2G_stepGraph u) W v nb) (ax : Fin k → ι)
    (hax : ∀ j, nb j = v + u (ax j) ∨ v = nb j + u (ax j)) :
    p2G_ratio (p2G_stepGraph u) (p2G_stepW u q) W a v =
      a v * ∏ j : Fin k, p2G_factor (q (ax j))
        (p2G_ratio (p2G_stepGraph u) (p2G_stepW u q) (W.erase v)
          (p2G_shift (p2G_stepW u q) v nb j a) (nb j)) := by
  have hw : ∀ j, p2G_stepW u q s(v, nb j) = q (ax j) := by
    intro j
    rcases hax j with h | h
    · rw [h]
      exact p2G_stepW_step u hinj hopp q v (ax j)
    · rw [Sym2.eq_swap]
      nth_rewrite 1 [h]
      exact p2G_stepW_step u hinj hopp q (nb j) (ax j)
  rw [p2G_ratio_rec _ _ W a ha v hv nb hnb]
  refine congrArg (a v * ·) (Finset.prod_congr rfl fun j _ ↦ ?_)
  rw [p2G_factor, hw j]

end Steps

/-! ### The steps of tori and lattices -/

/-- On a torus with all sides at least three no two unit steps are equal or opposite. -/
theorem p2G_torus_steps {d : ℕ} (N : Fin d → ℕ) (hN : ∀ i, 3 ≤ N i) :
    Function.Injective (fun i : Fin d ↦ (Pi.single i 1 : p2A_TorusSite N)) ∧
      ∀ i j : Fin d, (Pi.single i 1 : p2A_TorusSite N) + Pi.single j 1 ≠ 0 := by
  have h1 : ∀ i, (1 : ZMod (N i)) ≠ 0 := fun i h ↦ by
    have h2 := (ZMod.natCast_eq_zero_iff 1 (N i)).1 (by rw [Nat.cast_one]; exact h)
    have h3 := Nat.le_of_dvd Nat.one_pos h2
    have h4 := hN i
    omega
  have h2 : ∀ i, (1 : ZMod (N i)) + 1 ≠ 0 := fun i h ↦ by
    have h2 := (ZMod.natCast_eq_zero_iff 2 (N i)).1 (by
      rw [Nat.cast_ofNat, ← one_add_one_eq_two]
      exact h)
    have h3 := Nat.le_of_dvd Nat.two_pos h2
    have h4 := hN i
    omega
  constructor
  · intro i j h
    by_contra hij
    have h3 := congrFun h i
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne hij] at h3
    exact h1 i h3
  · intro i j h
    have h3 := congrFun h i
    rw [Pi.add_apply, Pi.single_eq_same, Pi.zero_apply] at h3
    by_cases hij : i = j
    · subst hij
      rw [Pi.single_eq_same] at h3
      exact h2 i h3
    · rw [Pi.single_eq_of_ne hij, add_zero] at h3
      exact h1 i h3

/-- In `ℤ^d` no two unit steps are equal or opposite. -/
theorem p2G_lat_steps (d : ℕ) :
    Function.Injective (fun i : Fin d ↦ (Pi.single i 1 : Fin d → ℤ)) ∧
      ∀ i j : Fin d, (Pi.single i 1 : Fin d → ℤ) + Pi.single j 1 ≠ 0 := by
  constructor
  · intro i j h
    by_contra hij
    have h3 := congrFun h i
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne hij] at h3
    exact one_ne_zero h3
  · intro i j h
    have h3 := congrFun h i
    rw [Pi.add_apply, Pi.single_eq_same, Pi.zero_apply] at h3
    by_cases hij : i = j
    · subst hij
      rw [Pi.single_eq_same] at h3
      omega
    · rw [Pi.single_eq_of_ne hij] at h3
      omega

/-! ### The cubic torus and regions of `ℤ³` -/

/-- The activity `t y³` has positive order. -/
theorem p2G_lam_constantCoeff : PowerSeries.constantCoeff p2G_lam = 0 := by
  rw [p2G_lam, map_mul, PowerSeries.constantCoeff_X, zero_mul]

/-- A term of `Q_G(𝐭, y)` at `t_i = t`. -/
theorem p2G_eval_diag {Λ : Type*} (S : Finset Λ) (r : ℤ[X]) :
    MvPolynomial.eval₂ (C : ℤ[X] →+* (ℤ[X])[X]) (fun _ : Λ ↦ X)
      (MvPolynomial.C r * ∏ v ∈ S, MvPolynomial.X v) = monomial S.card r := by
  rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, ← MvPolynomial.coe_eval₂Hom, map_prod]
  simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, Finset.prod_const,
    C_mul_X_pow_eq_monomial]

/-- The image in `E⟦t⟧` of a finite sum of polynomials of `ℤ[y][t]`. -/
theorem p2G_coe_map_sum {κ : Type*} (T : Finset κ) (f : κ → (ℤ[X])[X]) :
    (((∑ S ∈ T, f S).map p2B_iota : (RatFunc ℚ)[X]) : (RatFunc ℚ)⟦X⟧) =
      ∑ S ∈ T, (((f S).map p2B_iota : (RatFunc ℚ)[X]) : (RatFunc ℚ)⟦X⟧) := by
  rw [Polynomial.map_sum, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
  rfl

/-- The lattice-gas weight of `S` for `λ = t y³`, `q = y⁻¹` is the term
`t^{|S|} y^{3|S| - e_G(S)}` of the paper's polynomial. -/
theorem p2G_wt_series {Λ : Type*} [DecidableEq Λ] (G : SimpleGraph Λ) [DecidableRel G.Adj]
    (S : Finset Λ) (hS : p2B_edgesIn G S ≤ 3 * S.card) :
    p2G_wt G (fun _ ↦ p2G_q) (fun _ ↦ p2G_lam) S =
      (((monomial S.card ((X : ℤ[X]) ^ (3 * S.card - p2B_edgesIn G S))).map p2B_iota :
        (RatFunc ℚ)[X]) : (RatFunc ℚ)⟦X⟧) := by
  have hX : p2B_iota X = RatFunc.X := by simp [p2B_iota]
  have hz : (PowerSeries.C.comp p2B_iota) X * p2G_q = 1 := by
    rw [RingHom.comp_apply, hX, p2G_q, ← map_mul, mul_inv_cancel₀ RatFunc.X_ne_zero, map_one]
  have h := p2G_eval_term G S hS (PowerSeries.C.comp p2B_iota) p2G_q hz fun _ ↦ PowerSeries.X
  rw [RingHom.comp_apply, hX, ← map_pow] at h
  rw [← C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
    Polynomial.map_X, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_C, Polynomial.coe_X]
  simp only [p2G_lam]
  rw [← h, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, ← MvPolynomial.coe_eval₂Hom, map_prod]
  simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, Finset.prod_const,
    RingHom.comp_apply]

/-- For `L ≥ 3` the number `e_G(S)` of edges of the torus inside `S` is the number of bonds
`exAH_torusBonds L S` of the library. -/
theorem p2G_torus_edgesIn (L : ℕ) (hL : 3 ≤ L) (S : Finset (InfraSite L)) :
    p2B_edgesIn (p2G_torusGraph L) S = (exAH_torusBonds L S).card := by
  have h := p2G_torus_steps (fun _ : Fin 3 ↦ L) fun _ ↦ hL
  exact p2G_step_edgesIn (infraUnit L) h.1 h.2 S

/-- The number of edges of `ℤ³` inside `S` is the number of `bonds S` of the library. -/
theorem p2G_site_edgesIn (S : Finset Site) :
    p2B_edgesIn p2G_siteGraph S = (bonds S).card := by
  exact p2G_step_edgesIn unitVec (p2G_lat_steps 3).1 (p2G_lat_steps 3).2 S

/-- On the torus `e_G(S) ≤ 3|S|`. -/
theorem p2G_torus_edgesIn_le (L : ℕ) (hL : 3 ≤ L) (S : Finset (InfraSite L)) :
    p2B_edgesIn (p2G_torusGraph L) S ≤ 3 * S.card := by
  rw [p2G_torus_edgesIn L hL]
  exact exAH_cBonds_card_le (infraUnit L) S

/-- In `ℤ³`, `e(S) ≤ 3|S|`. -/
theorem p2G_site_edgesIn_le (S : Finset Site) :
    p2B_edgesIn p2G_siteGraph S ≤ 3 * S.card := by
  rw [p2G_site_edgesIn]
  exact exAH_cBonds_card_le unitVec S

/-- Every vertex of the torus `Λ_L`, `L ≥ 3`, has degree six (§2 l.45). -/
theorem p2G_torus_degree (L : ℕ) [NeZero L] (hL : 3 ≤ L) (o : InfraSite L) :
    (p2G_torusGraph L).degree o = 6 := by
  obtain ⟨h1, h2⟩ := p2G_torus_steps (fun _ : Fin 3 ↦ L) fun _ ↦ hL
  have h := p2G_step_degree (infraUnit L) h1 h2 o
  rw [h]
  rfl

/-- The multivariate polynomial `Q_V(𝐭, y)` of the torus at `t_i = t` is the library's
`Q_V(t, y) = exAH_Q L`. -/
theorem p2G_torus_QD (L : ℕ) [NeZero L] (hL : 3 ≤ L) :
    MvPolynomial.eval₂ (C : ℤ[X] →+* (ℤ[X])[X]) (fun _ ↦ X)
      (p2B_QD (p2G_torusGraph L) Finset.univ) = exAH_Q L := by
  rw [p2B_QD, MvPolynomial.eval₂_sum, exAH_Q, Finset.powerset_univ]
  exact Finset.sum_congr rfl fun S _ ↦ by rw [p2G_eval_diag, p2G_torus_edgesIn L hL]

/-- `θ_o Q_V(𝐭, y)|_{t_i = t} = Q_{V,o}(t, y) = Σ_{S ∋ o} t^{|S|} y^{3|S| - e_G(S)}` on the torus
(§3 l.641-646). -/
theorem p2G_torus_theta (L : ℕ) [NeZero L] (hL : 3 ≤ L) (o : InfraSite L) :
    MvPolynomial.eval₂ (C : ℤ[X] →+* (ℤ[X])[X]) (fun _ ↦ X)
      (MvPolynomial.X o * MvPolynomial.pderiv o (p2B_QD (p2G_torusGraph L) Finset.univ)) =
        p2G_QVo L o := by
  rw [p2G_theta_QD, MvPolynomial.eval₂_sum, p2G_QVo, Finset.powerset_univ]
  exact Finset.sum_congr rfl fun S _ ↦ by rw [p2G_eval_diag, p2G_torus_edgesIn L hL]

/-- **The lattice-gas representation on the torus** `Λ_L`, `L ≥ 3`: `Q_V(t, y) = P_G(λ)` in
`E⟦t⟧`, with `λ = t y³` at every vertex and `q = y⁻¹`. -/
theorem p2G_torus_P (L : ℕ) [NeZero L] (hL : 3 ≤ L) :
    p2G_P (p2G_torusGraph L) (fun _ ↦ p2G_q) Finset.univ (fun _ ↦ p2G_lam) =
      ((p2B_QV L : (RatFunc ℚ)[X]) : (RatFunc ℚ)⟦X⟧) := by
  rw [p2G_P, p2B_QV, exAH_Q, Finset.powerset_univ, p2G_coe_map_sum]
  exact Finset.sum_congr rfl fun S _ ↦ by
    rw [p2G_wt_series _ _ (p2G_torus_edgesIn_le L hL S), p2G_torus_edgesIn L hL]

/-- The contribution to `Q_V` on the torus with `o` occupied is `Q_{V,o}`. -/
theorem p2G_torus_occ (L : ℕ) [NeZero L] (hL : 3 ≤ L) (o : InfraSite L) :
    p2G_occ (p2G_torusGraph L) (fun _ ↦ p2G_q) Finset.univ (fun _ ↦ p2G_lam) o =
      (((p2G_QVo L o).map p2B_iota : (RatFunc ℚ)[X]) : (RatFunc ℚ)⟦X⟧) := by
  rw [p2G_occ, p2G_QVo, Finset.powerset_univ, p2G_coe_map_sum]
  exact Finset.sum_congr rfl fun S _ ↦ by
    rw [p2G_wt_series _ _ (p2G_torus_edgesIn_le L hL S), p2G_torus_edgesIn L hL]

/-- **The lattice-gas representation for plus boundary conditions**: for a finite `V ⊆ ℤ³`,
`Q_V(t, y) = exAH_QV V` is `P_G(λ)` in `E⟦t⟧`, with `λ = t y³` at every vertex (the full lattice
degree) and `q = y⁻¹`. -/
theorem p2G_site_P (V : Finset Site) :
    p2G_P p2G_siteGraph (fun _ ↦ p2G_q) V (fun _ ↦ p2G_lam) =
      (((exAH_QV V).map p2B_iota : (RatFunc ℚ)[X]) : (RatFunc ℚ)⟦X⟧) := by
  rw [p2G_P, exAH_QV, p2G_coe_map_sum]
  exact Finset.sum_congr rfl fun S _ ↦ by
    rw [p2G_wt_series _ _ (p2G_site_edgesIn_le S), p2G_site_edgesIn]

/-- The contribution to `Q_V` with `o` occupied, for plus boundary conditions, is `exAH_QVo`. -/
theorem p2G_site_occ (V : Finset Site) (o : Site) :
    p2G_occ p2G_siteGraph (fun _ ↦ p2G_q) V (fun _ ↦ p2G_lam) o =
      (((exAH_QVo V o).map p2B_iota : (RatFunc ℚ)[X]) : (RatFunc ℚ)⟦X⟧) := by
  rw [p2G_occ, exAH_QVo, p2G_coe_map_sum]
  exact Finset.sum_congr rfl fun S _ ↦ by
    rw [p2G_wt_series _ _ (p2G_site_edgesIn_le S), p2G_site_edgesIn]

/-- `Q_{V,o}/Q_V = 𝓡_o/(1 + 𝓡_o)` for a finite `V ⊆ ℤ³` with plus boundary conditions. -/
theorem p2G_site_quot (V : Finset Site) (o : Site) (ho : o ∈ V) :
    (((exAH_QVo V o).map p2B_iota : (RatFunc ℚ)[X]) : (RatFunc ℚ)⟦X⟧) *
        PowerSeries.invOfUnit
          (((exAH_QV V).map p2B_iota : (RatFunc ℚ)[X]) : (RatFunc ℚ)⟦X⟧) 1 =
      p2G_siteR V o * PowerSeries.invOfUnit (1 + p2G_siteR V o) 1 := by
  rw [← p2G_site_occ, ← p2G_site_P]
  exact p2G_occ_quot _ _ V _ (fun _ _ ↦ p2G_lam_constantCoeff) o ho

/-! ### Agreement with stage `SawT` -/

/-- The weight of stage `SawT` is the lattice-gas weight for the activities `z Y^{d x}` and the
pair weight `Y`. -/
theorem p2G_sawT_wt (d : Site → ℕ) (S : Finset Site) :
    sawT_wt d S = p2G_wt p2G_siteGraph (fun _ ↦ sawT_Y) (fun x ↦ sawT_act (d x)) S := by
  have h : ∏ x ∈ S, sawT_act (d x) =
      PowerSeries.X ^ S.card * PowerSeries.C ((X : ℤ[X]) ^ ∑ x ∈ S, d x) := by
    simp only [sawT_act]
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← map_prod, Finset.prod_pow_eq_pow_sum]
  rw [p2G_wt, h, Finset.prod_const, p2G_edges_card, p2G_site_edgesIn, sawT_wt, sawT_Y, pow_add,
    map_mul, map_pow, map_pow, mul_assoc]

/-- The polynomial `Ξ_W(d)` of stage `SawT` is `P_G(λ)` for the graph `ℤ³` on `W`, the activities
`z Y^{d x}` and the pair weight `Y`. -/
theorem p2G_sawT_Xi (W : Finset Site) (d : Site → ℕ) :
    sawT_Xi W d = p2G_P p2G_siteGraph (fun _ ↦ sawT_Y) W (fun x ↦ sawT_act (d x)) := by
  exact Finset.sum_congr rfl fun S _ ↦ p2G_sawT_wt d S

/-- The rooted polynomial `Ξ_{W,x}(d)` of stage `SawT` is the contribution with `x` occupied. -/
theorem p2G_sawT_XiRoot (W : Finset Site) (d : Site → ℕ) (x : Site) :
    sawT_XiRoot W d x =
      p2G_occ p2G_siteGraph (fun _ ↦ sawT_Y) W (fun x ↦ sawT_act (d x)) x := by
  exact Finset.sum_congr rfl fun S _ ↦ p2G_sawT_wt d S

/-- The occupation ratio of stage `SawT` is the one of this stage. (`sawT_ratio` is defined by the
second line of (eq:vertex-split), `p2G_ratio` by the first description of the paper; they agree
for `x ∈ W`.) -/
theorem p2G_sawT_ratio (W : Finset Site) (d : Site → ℕ) (x : Site) (hx : x ∈ W) :
    sawT_ratio W d x =
      p2G_ratio p2G_siteGraph (fun _ ↦ sawT_Y) W (fun x ↦ sawT_act (d x)) x := by
  rw [p2G_ratio, ← p2G_sawT_XiRoot, ← p2G_sawT_Xi, sawT_XiRoot_eq W d x hx, sawT_ratio]

/-- The rescaling `t ↦ r t` fixes the constants. -/
theorem p2G_rescale_C {A : Type*} [CommRing A] (r c : A) :
    PowerSeries.rescale r (PowerSeries.C c) = PowerSeries.C c := by
  ext n
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
  split_ifs with h
  · rw [h, pow_zero, one_mul]
  · rw [mul_zero]

/-- The occupation ratio commutes with ring homomorphisms `F : A⟦X⟧ → B⟦X⟧` that keep the positive
order of the activities. -/
theorem p2G_ratio_map {Λ A B : Type*} [DecidableEq Λ] [CommRing A] [CommRing B]
    (F : A⟦X⟧ →+* B⟦X⟧) (G : SimpleGraph Λ) [DecidableRel G.Adj] (w : Sym2 Λ → A⟦X⟧)
    (W : Finset Λ) (a : Λ → A⟦X⟧) (ha : ∀ x ∈ W, PowerSeries.constantCoeff (a x) = 0) (v : Λ)
    (hF : ∀ x ∈ W, PowerSeries.constantCoeff (F (a x)) = 0) :
    F (p2G_ratio G w W a v) = p2G_ratio G (fun e ↦ F (w e)) W (fun x ↦ F (a x)) v := by
  have h1 := p2G_P_mul_inv G w (W.erase v) a fun x hx ↦ ha x (Finset.mem_of_mem_erase hx)
  have h2 := congrArg F h1
  rw [map_mul, map_one, p2G_P_map] at h2
  rw [p2G_ratio, p2G_ratio, map_mul, p2G_occ_map,
    sawT_inv_unique _ _ (p2G_P_constantCoeff G _ (W.erase v) _
      fun x hx ↦ hF x (Finset.mem_of_mem_erase hx)) h2]

/-- The change of variables `z = t y³`, `Y = 1/y`: the ratio `𝓡_o ∈ E⟦t⟧` of a finite `V ⊆ ℤ³` is
the image of the ratio of stage `SawT` without boosts. -/
theorem p2G_siteR_sawT (V : Finset Site) (o : Site) (ho : o ∈ V) :
    p2G_siteR V o = PowerSeries.rescale ((RatFunc.X : RatFunc ℚ) ^ 3)
      (PowerSeries.map (eval₂RingHom (Int.castRingHom (RatFunc ℚ)) (RatFunc.X)⁻¹)
        (sawT_ratio V (fun _ ↦ 0) o)) := by
  have hact : ∀ x ∈ V, PowerSeries.constantCoeff (sawT_act 0) = 0 := fun _ _ ↦ by
    rw [sawT_act, map_mul, PowerSeries.constantCoeff_X, zero_mul]
  have h1 : ((PowerSeries.rescale ((RatFunc.X : RatFunc ℚ) ^ 3)).comp (PowerSeries.map
      (eval₂RingHom (Int.castRingHom (RatFunc ℚ)) (RatFunc.X)⁻¹))) (sawT_act 0) = p2G_lam := by
    rw [RingHom.comp_apply, sawT_act, pow_zero, map_one, mul_one, PowerSeries.map_X,
      PowerSeries.rescale_X, p2G_lam, mul_comm]
  have h2 : ((PowerSeries.rescale ((RatFunc.X : RatFunc ℚ) ^ 3)).comp (PowerSeries.map
      (eval₂RingHom (Int.castRingHom (RatFunc ℚ)) (RatFunc.X)⁻¹))) sawT_Y = p2G_q := by
    rw [RingHom.comp_apply, sawT_Y, PowerSeries.map_C, p2G_rescale_C, p2G_q,
      coe_eval₂RingHom, eval₂_X]
  rw [p2G_sawT_ratio V _ o ho, ← RingHom.comp_apply, p2G_ratio_map _ _ _ V _ hact o ?_]
  · simp only [h1, h2]
    rfl
  · intro x _
    rw [h1]
    exact p2G_lam_constantCoeff

/-! ### The directional polynomials of Appendices G and H -/

section Directional

variable {d : ℕ} {R : Type*} [CommRing R]

/-- The term of `S` in the directional polynomial: `t^{|S|} ∏_i y_i^{|S| - e_i(S)}` is
`(t y_1 ⋯ y_d)^{|S|} ∏_{bonds} y_i⁻¹`, since `e_i(S) ≤ |S|`. -/
theorem p2G_dir_term {H : Type*} [AddCommGroup H] [DecidableEq H] (u : Fin d → H)
    (S : Finset H) (t : R) (y z : Fin d → R) (hyz : ∀ i, y i * z i = 1) :
    t ^ S.card * ∏ i, y i ^ (S.card - ((p2G_stepBonds u S).filter fun b ↦ b.2 = i).card) =
      (∏ _x ∈ S, t * ∏ i, y i) * ∏ b ∈ p2G_stepBonds u S, z b.2 := by
  have he : ∀ i, ((p2G_stepBonds u S).filter fun b ↦ b.2 = i).card ≤ S.card := by
    intro i
    refine Finset.card_le_card_of_injOn Prod.fst (fun b hb ↦ ?_) fun b hb b' hb' h ↦ ?_
    · exact (p2G_mem_stepBonds.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hb)).1).1
    · exact Prod.ext h ((Finset.mem_filter.1 (Finset.mem_coe.1 hb)).2.trans
        (Finset.mem_filter.1 (Finset.mem_coe.1 hb')).2.symm)
  have h1 : ∏ b ∈ p2G_stepBonds u S, z b.2 =
      ∏ i, z i ^ ((p2G_stepBonds u S).filter fun b ↦ b.2 = i).card := by
    rw [← Finset.prod_fiberwise (p2G_stepBonds u S) Prod.snd fun b ↦ z b.2]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Finset.prod_congr rfl fun b hb ↦ congrArg z (Finset.mem_filter.1 hb).2,
      Finset.prod_const]
  rw [h1, Finset.prod_const, mul_pow, ← Finset.prod_pow, mul_assoc, ← Finset.prod_mul_distrib]
  refine congrArg (t ^ S.card * ·) (Finset.prod_congr rfl fun i _ ↦ ?_)
  conv_rhs => rw [← Nat.sub_add_cancel (he i), pow_add, mul_assoc, ← mul_pow, hyz i, one_pow,
    mul_one]

/-- The directional partition function `Q_G^{(d)}(t, 𝐲)` (eq:directional-Q) of the `d`-dimensional
torus with side lengths `N_i ≥ 2` is `P_G(λ)` with `λ = t y_1 ⋯ y_d` and the weight
`q_i = z_i = y_i⁻¹` on the edges in direction `i`, over any commutative ring. -/
theorem p2G_dir_torus_P (N : Fin d → ℕ) [∀ i, NeZero (N i)] (hN : ∀ i, 2 ≤ N i) (t : R)
    (y z : Fin d → R) (hyz : ∀ i, y i * z i = 1) :
    p2A_QDir (p2A_torusdSrc N) (p2A_torusdDst N) (p2A_torusdDir N) t y =
      p2G_P (p2G_stepGraph fun i : Fin d ↦ (Pi.single i 1 : p2A_TorusSite N))
        (p2G_stepW (fun i : Fin d ↦ (Pi.single i 1 : p2A_TorusSite N)) z) Finset.univ
        (fun _ ↦ t * ∏ i, y i) := by
  have hu : ∀ i : Fin d, (Pi.single i 1 : p2A_TorusSite N) ≠ 0 := fun i h ↦ by
    have h1 := congrFun h i
    rw [Pi.single_eq_same, Pi.zero_apply] at h1
    have h2 := (ZMod.natCast_eq_zero_iff 1 (N i)).1 (by rw [Nat.cast_one]; exact h1)
    have h3 := Nat.le_of_dvd Nat.one_pos h2
    have h4 := hN i
    omega
  rw [p2G_step_P _ hu, p2A_QDir, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have h1 : p2A_inner (p2A_torusdSrc N) (p2A_torusdDst N) S =
      p2G_stepBonds (fun i : Fin d ↦ (Pi.single i 1 : p2A_TorusSite N)) S := by
    ext b
    rw [p2G_mem_stepBonds, p2A_inner, Finset.mem_filter]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩
  rw [h1]
  exact p2G_dir_term _ S t y z hyz

/-- The directional partition function of a finite `V ⊆ ℤ^d` with plus boundary conditions is
`P_G(λ)` with `λ = t y_1 ⋯ y_d` and the weight `q_i = z_i = y_i⁻¹` in direction `i`. -/
theorem p2G_dir_box_P (V : Finset (Fin d → ℤ)) (t : R) (y z : Fin d → R)
    (hyz : ∀ i, y i * z i = 1) :
    p2A_QDir (p2A_latSrc V) (p2A_latDst V) (p2A_latDir V) t y =
      p2G_P (p2G_stepGraph fun i : Fin d ↦ (Pi.single i 1 : Fin d → ℤ))
        (p2G_stepW (fun i : Fin d ↦ (Pi.single i 1 : Fin d → ℤ)) z) V
        (fun _ ↦ t * ∏ i, y i) := by
  have hu : ∀ i : Fin d, (Pi.single i 1 : Fin d → ℤ) ≠ 0 := fun i h ↦ by
    have h1 := congrFun h i
    rw [Pi.single_eq_same, Pi.zero_apply] at h1
    exact one_ne_zero h1
  rw [p2G_step_P _ hu, p2A_QDir]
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
    rw [← p2G_dir_term _ _ t y z hyz, Finset.card_map]
    refine congrArg (t ^ S.card * ·) (Finset.prod_congr rfl fun i _ ↦ ?_)
    refine congrArg (fun n ↦ y i ^ (S.card - n)) ?_
    refine Finset.card_bij (fun b _ ↦ (b : (Fin d → ℤ) × Fin d)) ?_ ?_ ?_
    · intro b hb
      rw [Finset.mem_filter, p2A_inner, Finset.mem_filter] at hb
      rw [Finset.mem_filter, p2G_mem_stepBonds]
      exact ⟨⟨Finset.mem_map.2 ⟨_, hb.1.2.1, rfl⟩, Finset.mem_map.2 ⟨_, hb.1.2.2, rfl⟩⟩, hb.2⟩
    · intro b _ b' _ h
      exact Subtype.ext h
    · rintro ⟨x, j⟩ hb
      rw [Finset.mem_filter, p2G_mem_stepBonds] at hb
      obtain ⟨⟨h1, h2⟩, h3⟩ := hb
      obtain ⟨x1, hx1, hx1'⟩ := Finset.mem_map.1 h1
      obtain ⟨x2, hx2, hx2'⟩ := Finset.mem_map.1 h2
      have hV1 : x ∈ V := by
        have h := x1.2
        rwa [show (x1 : Fin d → ℤ) = x from hx1'] at h
      have hV2 : x + Pi.single j 1 ∈ V := by
        have h := x2.2
        rwa [show (x2 : Fin d → ℤ) = x + Pi.single j 1 from hx2'] at h
      refine ⟨⟨(x, j), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hV1, Finset.mem_univ _⟩, hV2⟩⟩,
        ?_, rfl⟩
      rw [Finset.mem_filter, p2A_inner, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, ?_, ?_⟩, h3⟩
      · have h4 : p2A_latSrc V ⟨(x, j), Finset.mem_filter.2
            ⟨Finset.mem_product.2 ⟨hV1, Finset.mem_univ _⟩, hV2⟩⟩ = x1 := Subtype.ext hx1'.symm
        rw [h4]
        exact hx1
      · have h4 : p2A_latDst V ⟨(x, j), Finset.mem_filter.2
            ⟨Finset.mem_product.2 ⟨hV1, Finset.mem_univ _⟩, hV2⟩⟩ = x2 := Subtype.ext hx2'.symm
        rw [h4]
        exact hx2

end Directional

/-! ### The balls of the torus are lattice balls -/

section TorusBall

variable {d : ℕ} {R : Type*} [CommRing R]

/-- The origin is the only point with `Σ_i |x_i| ≤ 0`. -/
theorem p2G_l1_eq_zero (x : Fin d → ℤ) (hx : ∑ i, |x i| ≤ ((0 : ℕ) : ℤ)) : x = 0 := by
  funext i
  have h1 : |x i| ≤ ∑ j, |x j| :=
    Finset.single_le_sum (f := fun j ↦ |x j|) (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
  have h2 := abs_nonneg (x i)
  have h3 : |x i| = 0 := by
    push_cast at hx
    omega
  exact abs_eq_zero.1 h3

/-- A lattice step changes `Σ_i |x_i|` by at most one. -/
theorem p2G_l1_step (z x : Fin d → ℤ) (i : Fin d)
    (h : x = z + Pi.single i 1 ∨ z = x + Pi.single i 1) : ∑ j, |x j| ≤ ∑ j, |z j| + 1 := by
  have h1 : ∀ j, |x j| ≤ |z j| + if j = i then 1 else 0 := by
    intro j
    have h2 : x j = z j + (Pi.single i 1 : Fin d → ℤ) j ∨
        z j = x j + (Pi.single i 1 : Fin d → ℤ) j := by
      rcases h with h | h
      · exact Or.inl (congrFun h j)
      · exact Or.inr (congrFun h j)
    by_cases hj : j = i
    · subst hj
      rw [Pi.single_eq_same] at h2
      simp only [↓reduceIte]
      rw [abs_le]
      have h3 := abs_le.1 (le_refl |z j|)
      constructor <;> omega
    · rw [Pi.single_eq_of_ne hj, add_zero, add_zero] at h2
      simp only [hj, ↓reduceIte, add_zero]
      rcases h2 with h2 | h2 <;> rw [h2]
  refine (Finset.sum_le_sum fun j _ ↦ h1 j).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i fun _ ↦ (1 : ℤ)]
  simp

/-- Every point other than the origin has a lattice neighbour closer to the origin. -/
theorem p2G_l1_pred (x : Fin d → ℤ) (hx : x ≠ 0) : ∃ (i : Fin d) (z : Fin d → ℤ),
    ∑ j, |z j| + 1 = ∑ j, |x j| ∧ (x = z + Pi.single i 1 ∨ z = x + Pi.single i 1) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  rw [Pi.zero_apply] at hi
  have key : ∀ z : Fin d → ℤ, (∀ j, j ≠ i → z j = x j) → |z i| + 1 = |x i| →
      ∑ j, |z j| + 1 = ∑ j, |x j| := by
    intro z h1 h2
    have h3 : ∑ j ∈ Finset.univ.erase i, |z j| = ∑ j ∈ Finset.univ.erase i, |x j| :=
      Finset.sum_congr rfl fun j hj ↦ by rw [h1 j (Finset.ne_of_mem_erase hj)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ (fun j ↦ |x j|) (Finset.mem_univ i), h3, ← h2]
    ring
  rcases lt_or_gt_of_ne hi with h | h
  · refine ⟨i, x + Pi.single i 1, key _ (fun j hj ↦ ?_) ?_, Or.inr rfl⟩
    · rw [Pi.add_apply, Pi.single_eq_of_ne hj, add_zero]
    · rw [Pi.add_apply, Pi.single_eq_same, abs_of_nonpos (by omega), abs_of_neg h]
      ring
  · refine ⟨i, x - Pi.single i 1, key _ (fun j hj ↦ ?_) ?_, Or.inl (sub_add_cancel _ _).symm⟩
    · rw [Pi.sub_apply, Pi.single_eq_of_ne hj, sub_zero]
    · rw [Pi.sub_apply, Pi.single_eq_same, abs_of_nonneg (by omega), abs_of_pos h]
      ring

/-- In a finite `V ⊆ ℤ^d` that contains the lattice ball of radius `ℓ` about the origin, the ball
of radius `ℓ` for the graph distance is the lattice ball `{x : Σ_i |x_i| ≤ ℓ}`. -/
theorem p2G_lat_ball (V : Finset (Fin d → ℤ)) (ℓ : ℕ)
    (hV : ∀ x : Fin d → ℤ, ∑ i, |x i| ≤ (ℓ : ℤ) → x ∈ V) :
    p2G_ball (p2G_stepGraph fun i : Fin d ↦ (Pi.single i 1 : Fin d → ℤ)) V 0 ℓ =
      {x | ∑ i, |x i| ≤ (ℓ : ℤ)} := by
  induction ℓ with
  | zero =>
    have h0 : (0 : Fin d → ℤ) ∈ V := hV 0 (by simp)
    rw [p2G_ball_zero _ h0]
    ext x
    rw [Set.mem_singleton_iff]
    constructor
    · rintro rfl
      simp
    · intro hx
      exact p2G_l1_eq_zero x hx
  | succ ℓ ih =>
    have ih' := ih fun x hx ↦ hV x (hx.trans (by push_cast; omega))
    ext x
    rw [p2G_mem_ball_succ, ih']
    constructor
    · rintro (hx | ⟨z, hz, ⟨-, i, hzx⟩, -⟩)
      · have hx1 : ∑ i, |x i| ≤ (ℓ : ℤ) := hx
        exact hx1.trans (by push_cast; omega)
      · refine (p2G_l1_step z x i hzx).trans ?_
        push_cast
        exact add_le_add hz le_rfl
    · intro hx
      by_cases hx' : ∑ i, |x i| ≤ (ℓ : ℤ)
      · exact Or.inl hx'
      · have hx0 : x ≠ 0 := by
          rintro rfl
          exact hx' (by simp)
        obtain ⟨i, z, hz, hzx⟩ := p2G_l1_pred x hx0
        have hx1 : ∑ i, |x i| ≤ ((ℓ + 1 : ℕ) : ℤ) := hx
        refine Or.inr ⟨z, ?_, ⟨?_, i, hzx⟩, hV x hx1⟩
        · rw [Set.mem_ofPred_eq]
          push_cast at hx1
          omega
        · rintro rfl
          omega

/-- The chart `x ↦ o + (x mod N)` of the torus about `o`. -/
def p2G_chart (N : Fin d → ℕ) (o : p2A_TorusSite N) (x : Fin d → ℤ) : p2A_TorusSite N :=
  fun i ↦ ((x i : ℤ) : ZMod (N i)) + o i

/-- The chart respects the unit steps. -/
theorem p2G_chart_step (N : Fin d → ℕ) (o : p2A_TorusSite N) (x : Fin d → ℤ) (i : Fin d) :
    p2G_chart N o (x + Pi.single i 1) = p2G_chart N o x + Pi.single i 1 := by
  funext j
  simp only [p2G_chart, Pi.add_apply]
  by_cases hj : j = i
  · subst hj
    rw [Pi.single_eq_same, Pi.single_eq_same]
    push_cast
    ring
  · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj]
    push_cast
    ring

/-- Two points whose coordinates differ by less than the side lengths and with the same image
under the chart are equal. -/
theorem p2G_chart_eq (N : Fin d → ℕ) (o : p2A_TorusSite N) (x y : Fin d → ℤ)
    (h : ∀ i, |y i - x i| < (N i : ℤ)) (he : p2G_chart N o x = p2G_chart N o y) : x = y := by
  funext i
  have h1 : ((x i : ℤ) : ZMod (N i)) = ((y i : ℤ) : ZMod (N i)) :=
    add_right_cancel (congrFun he i)
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h1
  have h3 := Int.eq_zero_of_abs_lt_dvd h1 (h i)
  omega

/-- A coordinate is at most `Σ_i |x_i|` in absolute value. -/
theorem p2G_l1_coord (x : Fin d → ℤ) (i : Fin d) : |x i| ≤ ∑ j, |x j| :=
  Finset.single_le_sum (f := fun j ↦ |x j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)

/-- For side lengths at least `2m` and two points of the lattice ball of radius `m - 1`, the
points are adjacent in direction `i` if their images are. -/
theorem p2G_chart_refl (N : Fin d → ℕ) (m : ℕ) (hm : 1 ≤ m) (hN : ∀ i, 2 * m ≤ N i)
    (o : p2A_TorusSite N) (x y : Fin d → ℤ) (hx : ∑ i, |x i| ≤ ((m - 1 : ℕ) : ℤ))
    (hy : ∑ i, |y i| ≤ ((m - 1 : ℕ) : ℤ)) (i : Fin d)
    (h : p2G_chart N o y = p2G_chart N o x + Pi.single i 1) : y = x + Pi.single i 1 := by
  rw [← p2G_chart_step] at h
  refine p2G_chart_eq N o y (x + Pi.single i 1) (fun j ↦ ?_) h
  have h1 := abs_le.1 ((p2G_l1_coord x j).trans hx)
  have h2 := abs_le.1 ((p2G_l1_coord y j).trans hy)
  have h3 : (Pi.single i 1 : Fin d → ℤ) j = 0 ∨ (Pi.single i 1 : Fin d → ℤ) j = 1 := by
    by_cases hj : j = i
    · subst hj
      exact Or.inr (Pi.single_eq_same _ _)
    · exact Or.inl (Pi.single_eq_of_ne hj _)
  have h4 := hN j
  rw [Pi.add_apply, abs_lt]
  constructor <;> omega

/-- The chart maps the lattice ball of radius `k` onto the ball of radius `k` about `o` in the
torus, for every `k`, when all side lengths are at least two. -/
theorem p2G_chart_ball (N : Fin d → ℕ) [∀ i, NeZero (N i)] (hN : ∀ i, 2 ≤ N i)
    (o : p2A_TorusSite N) (k : ℕ) (x' : p2A_TorusSite N) :
    x' ∈ p2G_ball (p2G_stepGraph fun i : Fin d ↦ (Pi.single i 1 : p2A_TorusSite N))
        Finset.univ o k ↔ ∃ x : Fin d → ℤ, ∑ i, |x i| ≤ (k : ℤ) ∧ p2G_chart N o x = x' := by
  have hu : ∀ i : Fin d, (Pi.single i 1 : p2A_TorusSite N) ≠ 0 := fun i h ↦ by
    have h1 := congrFun h i
    rw [Pi.single_eq_same, Pi.zero_apply] at h1
    have h2 := (ZMod.natCast_eq_zero_iff 1 (N i)).1 (by rw [Nat.cast_one]; exact h1)
    have h3 := Nat.le_of_dvd Nat.one_pos h2
    have h4 := hN i
    omega
  have h0 : p2G_chart N o 0 = o := by
    funext i
    simp [p2G_chart]
  induction k generalizing x' with
  | zero =>
    rw [p2G_ball_zero _ (Finset.mem_univ o), Set.mem_singleton_iff]
    constructor
    · rintro rfl
      exact ⟨0, by simp, h0⟩
    · rintro ⟨x, hx, rfl⟩
      rw [p2G_l1_eq_zero x hx, h0]
  | succ k ih =>
    rw [p2G_mem_ball_succ]
    constructor
    · rintro (h | ⟨z', hz', ⟨-, i, h⟩, -⟩)
      · obtain ⟨x, hx, h⟩ := (ih x').1 h
        exact ⟨x, hx.trans (by push_cast; omega), h⟩
      · obtain ⟨z, hz, rfl⟩ := (ih z').1 hz'
        rcases h with h | h
        · refine ⟨z + Pi.single i 1, (p2G_l1_step z _ i (Or.inl rfl)).trans ?_, ?_⟩
          · push_cast
            omega
          · rw [p2G_chart_step, h]
        · refine ⟨z - Pi.single i 1,
            (p2G_l1_step z _ i (Or.inr (sub_add_cancel _ _).symm)).trans ?_, ?_⟩
          · push_cast
            omega
          · have h1 := p2G_chart_step N o (z - Pi.single i 1) i
            rw [sub_add_cancel, h] at h1
            exact (add_right_cancel h1).symm
    · rintro ⟨x, hx, rfl⟩
      by_cases hx' : ∑ i, |x i| ≤ (k : ℤ)
      · exact Or.inl ((ih _).2 ⟨x, hx', rfl⟩)
      · have hx0 : x ≠ 0 := by
          rintro rfl
          exact hx' (by simp)
        obtain ⟨i, z, hz, hzx⟩ := p2G_l1_pred x hx0
        push_cast at hx
        refine Or.inr ⟨p2G_chart N o z, (ih _).2 ⟨z, by omega, rfl⟩, ?_, Finset.mem_univ _⟩
        rcases hzx with rfl | rfl
        · rw [p2G_chart_step]
          exact ⟨fun h ↦ hu i (by simpa using h.symm), i, Or.inl rfl⟩
        · rw [p2G_chart_step]
          exact ⟨fun h ↦ hu i (by simpa using h), i, Or.inr rfl⟩

/-- The chart is an isomorphism of the rooted balls of radius `m - 1` (the statement
`p2G_torus_ballIso` with the chart named). -/
theorem p2G_chart_ballIso (N : Fin d → ℕ) [∀ i, NeZero (N i)] (m : ℕ) (hm : 1 ≤ m)
    (hN : ∀ i, 2 * m ≤ N i) (c : Fin d → R) (l : R) (V : Finset (Fin d → ℤ))
    (hV : ∀ x : Fin d → ℤ, ∑ i, |x i| ≤ ((m - 1 : ℕ) : ℤ) → x ∈ V) (o : p2A_TorusSite N) :
    p2G_BallIso (p2G_stepGraph fun i : Fin d ↦ (Pi.single i 1 : Fin d → ℤ)) V
      (p2G_stepW (fun i : Fin d ↦ (Pi.single i 1 : Fin d → ℤ)) c) (fun _ ↦ l) 0
      (p2G_stepGraph fun i : Fin d ↦ (Pi.single i 1 : p2A_TorusSite N)) Finset.univ
      (p2G_stepW (fun i : Fin d ↦ (Pi.single i 1 : p2A_TorusSite N)) c) (fun _ ↦ l) o (m - 1)
      (p2G_chart N o) := by
  have hN2 : ∀ i, 2 ≤ N i := fun i ↦ le_trans (by omega) (hN i)
  have hball := p2G_lat_ball V (m - 1) hV
  have hinj : ∀ x y : Fin d → ℤ, ∑ i, |x i| ≤ ((m - 1 : ℕ) : ℤ) →
      ∑ i, |y i| ≤ ((m - 1 : ℕ) : ℤ) → p2G_chart N o x = p2G_chart N o y → x = y := by
    intro x y hx hy h
    refine p2G_chart_eq N o x y (fun i ↦ ?_) h
    have h1 := abs_le.1 ((p2G_l1_coord x i).trans hx)
    have h2 := abs_le.1 ((p2G_l1_coord y i).trans hy)
    have h4 := hN i
    rw [abs_lt]
    constructor <;> omega
  constructor
  · rw [hball]
    refine ⟨fun x hx ↦ (p2G_chart_ball N hN2 o (m - 1) _).2 ⟨x, hx, rfl⟩,
      fun x hx y hy h ↦ hinj x y hx hy h, fun x' hx' ↦ ?_⟩
    obtain ⟨x, hx, h⟩ := (p2G_chart_ball N hN2 o (m - 1) _).1 hx'
    exact ⟨x, hx, h⟩
  · funext i
    simp [p2G_chart]
  · rw [hball]
    intro x hx y hy
    constructor
    · rintro ⟨hne, i, h | h⟩
      · exact ⟨fun h1 ↦ hne (by rw [h1]), i, Or.inl (p2G_chart_refl N m hm hN o x y hx hy i h)⟩
      · exact ⟨fun h1 ↦ hne (by rw [h1]), i, Or.inr (p2G_chart_refl N m hm hN o y x hy hx i h)⟩
    · rintro ⟨hne, i, h | h⟩
      · exact ⟨fun h1 ↦ hne (hinj x y hx hy h1), i, Or.inl (by rw [h, p2G_chart_step])⟩
      · exact ⟨fun h1 ↦ hne (hinj x y hx hy h1), i, Or.inr (by rw [h, p2G_chart_step])⟩
  · rw [hball]
    intro x hx y hy hxy
    have hm2 : 2 ≤ m := by
      by_contra hm2
      have h0 : m - 1 = 0 := by omega
      rw [h0] at hx hy
      exact hxy.1 ((p2G_l1_eq_zero x hx).trans (p2G_l1_eq_zero y hy).symm)
    have hT := p2G_torus_steps N fun i ↦ le_trans (by omega) (hN i)
    have hZ := p2G_lat_steps d
    obtain ⟨-, i, rfl | rfl⟩ := hxy
    · rw [p2G_chart_step]
      exact (p2G_stepW_step _ hT.1 hT.2 c _ i).trans (p2G_stepW_step _ hZ.1 hZ.2 c x i).symm
    · rw [p2G_chart_step, Sym2.eq_swap, Sym2.eq_swap (a := y + Pi.single i 1)]
      exact (p2G_stepW_step _ hT.1 hT.2 c _ i).trans (p2G_stepW_step _ hZ.1 hZ.2 c y i).symm
  · exact fun _ _ ↦ rfl

/-- **"Paths from `o` lift to paths from the origin in `ℤ³`. … Reduction modulo `L` neither
identifies vertices nor adds edges. Thus the rooted balls on all such tori are isomorphic with
their activities"** (§3 l.586-591), in dimension `d`, with side lengths `N_i ≥ 2m`, and with a
weight `c_i` for each axis ("reduction modulo `L` of a lattice ball of radius `m - 1` preserves
each edge direction", Appendix G l.75-77): the map `x ↦ o + (x mod N)` is an isomorphism from the
ball of radius `m - 1` about the origin of any finite `V ⊆ ℤ^d` that contains the lattice ball, to
the ball of radius `m - 1` about `o` in the torus; every vertex has the activity `l`. -/
theorem p2G_torus_ballIso (N : Fin d → ℕ) [∀ i, NeZero (N i)] (m : ℕ) (hm : 1 ≤ m)
    (hN : ∀ i, 2 * m ≤ N i) (c : Fin d → R) (l : R) (V : Finset (Fin d → ℤ))
    (hV : ∀ x : Fin d → ℤ, ∑ i, |x i| ≤ ((m - 1 : ℕ) : ℤ) → x ∈ V) (o : p2A_TorusSite N) :
    p2G_BallIso (p2G_stepGraph fun i : Fin d ↦ (Pi.single i 1 : Fin d → ℤ)) V
      (p2G_stepW (fun i : Fin d ↦ (Pi.single i 1 : Fin d → ℤ)) c) (fun _ ↦ l) 0
      (p2G_stepGraph fun i : Fin d ↦ (Pi.single i 1 : p2A_TorusSite N)) Finset.univ
      (p2G_stepW (fun i : Fin d ↦ (Pi.single i 1 : p2A_TorusSite N)) c) (fun _ ↦ l) o (m - 1)
      (fun x i ↦ ((x i : ℤ) : ZMod (N i)) + o i) := by
  exact p2G_chart_ballIso N m hm hN c l V hV o

end TorusBall

end Ising3D
