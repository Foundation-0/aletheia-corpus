import Ising.Shared.LowTemperature.PolymerExpansion.Contour
import Ising.Shared.LowTemperature.PolymerExpansion.KP
import Ising.Shared.Analyticity.Polymers.PolymerAnimal

/-!
# Counting plaquettes and the Kotecký-Preiss sum for contours (audit entries CT4, CT5)

Lines 1269-1281 of `manuscript/ising_obstructions_combined.tex`.

**CT4.**
* `combQL_card_plaqsAt`: a dual vertex meets twelve plaquettes.
* `combQL_card_nbrs_le`: at most `48` plaquettes, including itself, share a dual vertex with a
  fixed plaquette (`combQL_plaqGraph_degree_le`: at most `48` neighbours for vertex adjacency).
* `combQL_card_animals_le`: the number of vertex-connected sets of `n` plaquettes containing a
  given one is at most `48^{2(n-1)} = 2304^{n-1}`.

**CT5.** With `a(γ) = n(γ)`, the majorant `s(γ) = ρ^{n/2} e^n` of the activities and
`t = e² √ρ` (so `s(γ) e^{a(γ)} = t^{n(γ)}`):
* `combQL_exp_two_gt`, `combQL_exp_ten_gt`: `e² > 7` and `e^{10} > 7⁵ > 2352`;
* `combQL_t_le`: `t ≤ e^{-10} < 1/2352` when `0 ≤ ρ ≤ e^{-24}`;
* `combQL_hasSum_geom`, `combQL_ratio_le_one`: `Σ_{j ≥ 1} 2304^{j-1} t^j = t/(1 - 2304 t)` and
  `48 t/(1 - 2304 t) ≤ 1` for `0 ≤ t ≤ 1/2352`;
* `combQL_kp_sum_le`, `combQL_kp_majorant`: for every finite set `γ` of plaquettes and every
  box, `Σ_{γ' ≁ γ} s(γ') e^{a(γ')} ≤ 48 n(γ) t/(1 - 2304 t) ≤ n(γ)`, the sum over the contours
  `γ'` of `Λ_L` sharing a dual vertex with `γ`;
* `combQL_kp_contour`: the criterion `lt:eq:kp` for the actual complex activities
  `q^{n_x/2} u^{(n_y + n_z)/2}`, `|q|, |u| ≤ ρ ≤ e^{-24}`, uniformly in the box;
* `combQL_contour_logbound`: consequently (`combQL_kp_logbound`) `Ξ_L(q, u) ≠ 0` and
  `Ξ_L(q, u) = exp g` with `|g| ≤ Σ_γ |w(γ)| e^{n(γ)}` (the bound `lt:eq:logbound`).

Also `combQL_evenEdges_iff_dualEdge`: the even-edge condition of `CombQLDefs.lean`, stated with
elementary squares, says literally that the number of plaquettes of `γ` incident to each dual
edge `{c, c + e_k}` is even (`combQL_dualEdge_iff`: the plaquettes containing both ends of that
dual edge are the four bonds of the square `(c + e_k; d, d')`).
-/

set_option autoImplicit false

namespace Ising3D

/-! ### CT4: twelve plaquettes at a dual vertex -/

/-- The plaquettes meeting the dual vertex `c`: the bonds `(v, i)` with `v_i = c_i` and
`v_j ∈ {c_j, c_j + 1}` for `j ≠ i`. -/
def combQL_plaqsAt (c : Site) : Finset (Site × Fin 3) :=
  Finset.univ.biUnion fun i : Fin 3 ↦
    (Fintype.piFinset fun j : Fin 3 ↦ if j = i then {c j} else {c j, c j + 1}).image
      fun v ↦ (v, i)

/-- A plaquette meets the dual vertex `c` iff `c` is one of its four dual vertices. -/
theorem combQL_mem_plaqsAt {c : Site} {b : Site × Fin 3} :
    b ∈ combQL_plaqsAt c ↔ c ∈ combQL_corners b := by
  obtain ⟨v, i⟩ := b
  simp only [combQL_plaqsAt, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Prod.mk.injEq, Fintype.mem_piFinset, combQL_mem_corners]
  constructor
  · rintro ⟨i', w, hw, rfl, rfl⟩ j
    have := hw j
    constructor
    · intro hj
      simp only [hj, ↓reduceIte, Finset.mem_singleton] at this
      rw [hj]
      exact this.symm
    · intro hj
      simp only [hj, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at this
      omega
  · intro h
    refine ⟨i, v, fun j ↦ ?_, rfl, rfl⟩
    by_cases hj : j = i
    · simp only [hj, ↓reduceIte, Finset.mem_singleton]
      exact ((h i).1 rfl).symm
    · simp only [hj, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
      have := (h j).2 hj
      omega

/-- **A dual vertex meets twelve plaquettes** (l.1269). -/
theorem combQL_card_plaqsAt (c : Site) : (combQL_plaqsAt c).card = 12 := by
  have hcard : ∀ i : Fin 3,
      ((Fintype.piFinset fun j : Fin 3 ↦ if j = i then {c j} else {c j, c j + 1}).image
        fun v ↦ ((v, i) : Site × Fin 3)).card = 4 := by
    intro i
    rw [Finset.card_image_of_injective _ fun a b hab ↦ (Prod.mk.inj hab).1,
      Fintype.card_piFinset, Fin.prod_univ_three]
    have h2 : ∀ x : ℤ, ({x, x + 1} : Finset ℤ).card = 2 := fun x ↦
      Finset.card_pair (by omega)
    fin_cases i <;> simp [h2]
  rw [combQL_plaqsAt, Finset.card_biUnion]
  · simp only [hcard, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro b hb hb'
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨w, -, hw⟩ := Finset.mem_image.1 hb'
    exact hij (Prod.mk.inj hw).2.symm

/-- A plaquette has four dual vertices. -/
theorem combQL_card_corners (b : Site × Fin 3) : (combQL_corners b).card = 4 := by
  obtain ⟨v, i⟩ := b
  rw [combQL_corners, Fintype.card_piFinset, Fin.prod_univ_three]
  have h2 : ∀ x : ℤ, ({x - 1, x} : Finset ℤ).card = 2 := fun x ↦ Finset.card_pair (by omega)
  fin_cases i <;> simp [h2]

/-- The plaquettes sharing a dual vertex with the plaquette `b`, including `b` itself. -/
def combQL_nbrs (b : Site × Fin 3) : Finset (Site × Fin 3) :=
  (combQL_corners b).biUnion combQL_plaqsAt

/-- Membership in the set of plaquettes sharing a dual vertex with `b`. -/
theorem combQL_mem_nbrs {b b' : Site × Fin 3} :
    b' ∈ combQL_nbrs b ↔ ∃ c, c ∈ combQL_corners b ∧ c ∈ combQL_corners b' := by
  simp only [combQL_nbrs, Finset.mem_biUnion, combQL_mem_plaqsAt]

/-- **At most `48` plaquettes, including itself, share a dual vertex with a fixed plaquette**
(l.1269). -/
theorem combQL_card_nbrs_le (b : Site × Fin 3) : (combQL_nbrs b).card ≤ 48 := by
  calc (combQL_nbrs b).card ≤ ∑ c ∈ combQL_corners b, (combQL_plaqsAt c).card :=
        Finset.card_biUnion_le
    _ = 48 := by
        simp only [combQL_card_plaqsAt, Finset.sum_const, combQL_card_corners, smul_eq_mul]

/-- A plaquette shares a dual vertex with itself. -/
theorem combQL_self_mem_nbrs (b : Site × Fin 3) : b ∈ combQL_nbrs b :=
  combQL_mem_nbrs.2 ⟨b.1, combQL_mem_corners.2 fun _ ↦ ⟨fun _ ↦ rfl, fun _ ↦ Or.inr rfl⟩,
    combQL_mem_corners.2 fun _ ↦ ⟨fun _ ↦ rfl, fun _ ↦ Or.inr rfl⟩⟩

/-- A plaquette has at most `48` neighbours for vertex adjacency. -/
theorem combQL_plaqGraph_degree_le (b : Site × Fin 3) (B : Finset (Site × Fin 3))
    (hB : ∀ u ∈ B, combQL_plaqGraph.Adj b u) : B.card ≤ 48 := by
  refine (Finset.card_le_card fun u hu ↦ ?_).trans (combQL_card_nbrs_le b)
  exact combQL_mem_nbrs.2 (combQL_plaqGraph_adj.1 (hB u hu)).2

open Classical in
/-- **Counting connected sets of plaquettes** (l.1271-1273): the number of vertex-connected
sets of `n` plaquettes containing a given plaquette is at most `48^{2(n-1)} = 2304^{n-1}`. -/
theorem combQL_card_animals_le (b : Site × Fin 3) (n : ℕ)
    (A : Finset (Finset (Site × Fin 3)))
    (hA : ∀ γ ∈ A, b ∈ γ ∧ γ.card = n ∧
      (combQL_plaqGraph.induce (γ : Set (Site × Fin 3))).Connected) :
    A.card ≤ 48 ^ (2 * (n - 1)) ∧ 48 ^ (2 * (n - 1)) = 2304 ^ (n - 1) := by
  refine ⟨ottPolymer_card_animals_le_of_degree combQL_plaqGraph combQL_plaqGraph_degree_le b n
    A hA, ?_⟩
  rw [pow_mul]
  norm_num

/-! ### CT5: the numerical constants -/

/-- `e² > 7`. -/
theorem combQL_exp_two_gt : (7 : ℝ) < Real.exp 2 := by
  have h := Real.exp_one_gt_d9
  have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by
    rw [← Real.exp_natCast_mul]
    norm_num
  rw [h2]
  nlinarith

/-- `e^{10} > 7⁵ > 2352`. -/
theorem combQL_exp_ten_gt : (7 : ℝ) ^ 5 < Real.exp 10 ∧ (2352 : ℝ) < 7 ^ 5 := by
  have h10 : Real.exp 10 = Real.exp 2 ^ 5 := by
    rw [← Real.exp_natCast_mul]
    norm_num
  refine ⟨?_, by norm_num⟩
  rw [h10]
  exact pow_lt_pow_left₀ combQL_exp_two_gt (by norm_num) (by norm_num)

/-- `e^{-10} < 1/2352`. -/
theorem combQL_exp_neg_ten_lt : Real.exp (-10) < 1 / 2352 := by
  have h := combQL_exp_ten_gt
  rw [Real.exp_neg, ← one_div]
  exact one_div_lt_one_div_of_lt (by norm_num) (h.2.trans h.1)

/-- **`t = e² √ρ ≤ e^{-10} < 1/2352`** when `0 ≤ ρ ≤ e^{-24}` (l.1279). -/
theorem combQL_t_le {ρ : ℝ} (hρ : ρ ≤ Real.exp (-24)) :
    Real.exp 2 * Real.sqrt ρ ≤ Real.exp (-10) ∧ Real.exp (-10) < 1 / 2352 := by
  refine ⟨?_, combQL_exp_neg_ten_lt⟩
  have h24 : Real.exp (-24) = Real.exp (-12) ^ 2 := by
    rw [← Real.exp_natCast_mul]
    norm_num
  have hsq : Real.sqrt ρ ≤ Real.exp (-12) := by
    calc Real.sqrt ρ ≤ Real.sqrt (Real.exp (-12) ^ 2) := Real.sqrt_le_sqrt (h24 ▸ hρ)
      _ = Real.exp (-12) := Real.sqrt_sq (Real.exp_pos _).le
  calc Real.exp 2 * Real.sqrt ρ ≤ Real.exp 2 * Real.exp (-12) :=
        mul_le_mul_of_nonneg_left hsq (Real.exp_pos _).le
    _ = Real.exp (-10) := by
        rw [← Real.exp_add]
        norm_num

/-- `Σ_{j ≥ 1} 2304^{j-1} t^j = t/(1 - 2304 t)` for `0 ≤ t`, `2304 t < 1` (l.1277-1278). -/
theorem combQL_hasSum_geom {t : ℝ} (ht0 : 0 ≤ t) (ht : 2304 * t < 1) :
    HasSum (fun j : ℕ ↦ (2304 : ℝ) ^ j * t ^ (j + 1)) (t / (1 - 2304 * t)) := by
  have h := (hasSum_geometric_of_lt_one (mul_nonneg (by norm_num) ht0) ht).mul_left t
  rw [← div_eq_mul_inv] at h
  refine h.congr_fun ?_
  intro j
  rw [mul_pow]
  ring

/-- `48 t/(1 - 2304 t) ≤ 1` for `0 ≤ t ≤ 1/2352` (l.1278-1279). -/
theorem combQL_ratio_le_one {t : ℝ} (ht : t ≤ 1 / 2352) : 48 * (t / (1 - 2304 * t)) ≤ 1 := by
  have h1 : 0 < 1 - 2304 * t := by linarith
  rw [← mul_div_assoc, div_le_one h1]
  linarith

/-! ### CT5: the Kotecký-Preiss sum -/

open Classical in
/-- The rooted sum: for a finite family of vertex-connected sets of plaquettes containing a
given plaquette, `Σ_γ t^{n(γ)} ≤ Σ_{j ≥ 1} 2304^{j-1} t^j = t/(1 - 2304 t)`. -/
theorem combQL_sum_animals_le (b : Site × Fin 3) (fam : Finset (Finset (Site × Fin 3)))
    (hfam : ∀ γ ∈ fam, b ∈ γ ∧ (combQL_plaqGraph.induce (γ : Set (Site × Fin 3))).Connected)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : 2304 * t < 1) :
    ∑ γ ∈ fam, t ^ γ.card ≤ t / (1 - 2304 * t) := by
  have hfiber : ∀ m : ℕ, ∑ γ ∈ fam.filter (fun γ ↦ γ.card = m + 1), t ^ γ.card ≤
      (2304 : ℝ) ^ m * t ^ (m + 1) := by
    intro m
    have hcard := (combQL_card_animals_le b (m + 1) (fam.filter fun γ ↦ γ.card = m + 1)
      fun γ hγ ↦ ⟨(hfam γ (Finset.mem_filter.1 hγ).1).1, (Finset.mem_filter.1 hγ).2,
        (hfam γ (Finset.mem_filter.1 hγ).1).2⟩)
    rw [Nat.add_sub_cancel] at hcard
    have hcard' : ((fam.filter fun γ ↦ γ.card = m + 1).card : ℝ) ≤ (2304 : ℝ) ^ m := by
      have := hcard.1.trans hcard.2.le
      exact_mod_cast this
    calc ∑ γ ∈ fam.filter (fun γ ↦ γ.card = m + 1), t ^ γ.card
        = ∑ γ ∈ fam.filter (fun γ ↦ γ.card = m + 1), t ^ (m + 1) :=
          Finset.sum_congr rfl fun γ hγ ↦ by rw [(Finset.mem_filter.1 hγ).2]
      _ = (fam.filter fun γ ↦ γ.card = m + 1).card * t ^ (m + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2304 : ℝ) ^ m * t ^ (m + 1) :=
          mul_le_mul_of_nonneg_right hcard' (pow_nonneg ht0 _)
  have hzero : ∑ γ ∈ fam.filter (fun γ ↦ γ.card = 0), t ^ γ.card = 0 := by
    refine Finset.sum_eq_zero fun γ hγ ↦ ?_
    obtain ⟨hγP, hc⟩ := Finset.mem_filter.1 hγ
    have hx := (hfam γ hγP).1
    rw [Finset.card_eq_zero.1 hc] at hx
    exact absurd hx (Finset.notMem_empty b)
  have hgroup : ∑ γ ∈ fam, t ^ γ.card = ∑ n ∈ Finset.range (fam.sup Finset.card + 1),
      ∑ γ ∈ fam.filter (fun γ ↦ γ.card = n), t ^ γ.card :=
    (Finset.sum_fiberwise_of_maps_to (fun γ hγ ↦ Finset.mem_range.2
      (Nat.lt_succ_of_le (Finset.le_sup (f := Finset.card) hγ))) _).symm
  calc ∑ γ ∈ fam, t ^ γ.card
      = ∑ m ∈ Finset.range (fam.sup Finset.card),
          ∑ γ ∈ fam.filter (fun γ ↦ γ.card = m + 1), t ^ γ.card := by
        rw [hgroup, Finset.sum_range_succ', hzero, add_zero]
    _ ≤ ∑ m ∈ Finset.range (fam.sup Finset.card), (2304 : ℝ) ^ m * t ^ (m + 1) :=
        Finset.sum_le_sum fun m _ ↦ hfiber m
    _ ≤ t / (1 - 2304 * t) :=
        sum_le_hasSum _ (fun m _ ↦ mul_nonneg (by positivity) (pow_nonneg ht0 _))
          (combQL_hasSum_geom ht0 ht)

open Classical in
/-- **The Kotecký-Preiss sum** (l.1276-1278). For every finite set `γ` of plaquettes and every
box, `Σ_{γ' ≁ γ} t^{n(γ')} ≤ 48 n(γ) t/(1 - 2304 t)`, the sum over the contours `γ'` of `Λ_L`
sharing a dual vertex with `γ`: such a `γ'` contains one of the at most `48 n(γ)` plaquettes
sharing a dual vertex with a plaquette of `γ`. -/
theorem combQL_kp_sum_le (L : ℕ) (γ : Finset (Site × Fin 3)) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : 2304 * t < 1) :
    ∑ γ' ∈ (combQL_contours L).filter (fun γ' ↦ combQL_touch γ γ'), t ^ γ'.card ≤
      48 * γ.card * (t / (1 - 2304 * t)) := by
  set N : Finset (Site × Fin 3) := γ.biUnion combQL_nbrs with hN
  have hNcard : (N.card : ℝ) ≤ 48 * γ.card := by
    have h : N.card ≤ ∑ _b ∈ γ, 48 :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun b _ ↦ combQL_card_nbrs_le b)
    rw [Finset.sum_const, smul_eq_mul, mul_comm] at h
    exact_mod_cast h
  have hq : 0 ≤ t / (1 - 2304 * t) := div_nonneg ht0 (by linarith)
  have hterm : ∀ γ' ∈ (combQL_contours L).filter (fun γ' ↦ combQL_touch γ γ'),
      t ^ γ'.card ≤ ∑ b' ∈ N, if b' ∈ γ' then t ^ γ'.card else 0 := by
    intro γ' hγ'
    obtain ⟨b, hb, b', hb', c, hc, hc'⟩ := combQL_touch_iff.1 (Finset.mem_filter.1 hγ').2
    have hb'N : b' ∈ N := Finset.mem_biUnion.2 ⟨b, hb, combQL_mem_nbrs.2 ⟨c, hc, hc'⟩⟩
    have h := Finset.single_le_sum (f := fun b' ↦ if b' ∈ γ' then t ^ γ'.card else 0)
      (fun b' _ ↦ by split_ifs <;> positivity) hb'N
    simpa only [hb', ↓reduceIte] using h
  calc ∑ γ' ∈ (combQL_contours L).filter (fun γ' ↦ combQL_touch γ γ'), t ^ γ'.card
      ≤ ∑ γ' ∈ (combQL_contours L).filter (fun γ' ↦ combQL_touch γ γ'),
          ∑ b' ∈ N, if b' ∈ γ' then t ^ γ'.card else 0 := Finset.sum_le_sum hterm
    _ = ∑ b' ∈ N, ∑ γ' ∈ ((combQL_contours L).filter (fun γ' ↦ combQL_touch γ γ')).filter
          (fun γ' ↦ b' ∈ γ'), t ^ γ'.card := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b' _ ↦ (Finset.sum_filter _ _).symm
    _ ≤ ∑ _b' ∈ N, t / (1 - 2304 * t) := by
        refine Finset.sum_le_sum fun b' _ ↦ combQL_sum_animals_le b' _ (fun γ' hγ' ↦ ?_) ht0 ht
        obtain ⟨hγ'1, hb'⟩ := Finset.mem_filter.1 hγ'
        exact ⟨hb', (combQL_mem_contours.1 (Finset.mem_filter.1 hγ'1).1).1.1⟩
    _ = N.card * (t / (1 - 2304 * t)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 48 * γ.card * (t / (1 - 2304 * t)) := mul_le_mul_of_nonneg_right hNcard hq

open Classical in
/-- **CT5** (l.1275-1279). With `a(γ) = n(γ)`, the majorant `s(γ) = ρ^{n/2} e^n` and
`t = e² √ρ`: for `ρ ≤ e^{-24}`, every finite set `γ` of plaquettes and every box,
`Σ_{γ' ≁ γ} s(γ') e^{a(γ')} ≤ 48 n(γ) t/(1 - 2304 t) ≤ n(γ)`. -/
theorem combQL_kp_majorant (L : ℕ) (γ : Finset (Site × Fin 3)) {ρ : ℝ}
    (hρ : ρ ≤ Real.exp (-24)) :
    ∑ γ' ∈ (combQL_contours L).filter (fun γ' ↦ combQL_touch γ γ'),
        Real.sqrt ρ ^ γ'.card * Real.exp γ'.card * Real.exp γ'.card ≤
      48 * γ.card * (Real.exp 2 * Real.sqrt ρ / (1 - 2304 * (Real.exp 2 * Real.sqrt ρ))) ∧
    48 * γ.card * (Real.exp 2 * Real.sqrt ρ / (1 - 2304 * (Real.exp 2 * Real.sqrt ρ))) ≤
      γ.card := by
  obtain ⟨ht1, ht2⟩ := combQL_t_le hρ
  have ht0 : 0 ≤ Real.exp 2 * Real.sqrt ρ := mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg ρ)
  have ht : 2304 * (Real.exp 2 * Real.sqrt ρ) < 1 := by linarith
  have hpow : ∀ n : ℕ, Real.sqrt ρ ^ n * Real.exp n * Real.exp n =
      (Real.exp 2 * Real.sqrt ρ) ^ n := by
    intro n
    rw [mul_pow, ← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add]
    ring_nf
  constructor
  · simp only [hpow]
    exact combQL_kp_sum_le L γ ht0 ht
  · have h := combQL_ratio_le_one (ht1.trans ht2.le)
    calc 48 * (γ.card : ℝ) * (Real.exp 2 * Real.sqrt ρ / (1 - 2304 * (Real.exp 2 * Real.sqrt ρ)))
        = γ.card * (48 * (Real.exp 2 * Real.sqrt ρ /
            (1 - 2304 * (Real.exp 2 * Real.sqrt ρ)))) := by ring
      _ ≤ γ.card * 1 := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
      _ = γ.card := mul_one _

open Classical in
/-- **CT5, the criterion `lt:eq:kp` for the actual activities** (l.1281). For
`|q|, |u| ≤ ρ ≤ e^{-24}`, with the sizes `a(γ) = n(γ)`, uniformly in the box:
`Σ_{γ' ≁ γ} |w(γ')| e^{n(γ')} ≤ n(γ)` for every finite set `γ` of plaquettes, the sum over the
contours `γ'` of `Λ_L` sharing a dual vertex with `γ`,
`w(γ') = q^{n_x(γ')/2} u^{(n_y(γ') + n_z(γ'))/2}`. -/
theorem combQL_kp_contour (L : ℕ) (γ : Finset (Site × Fin 3)) {q u : ℂ} {ρ : ℝ}
    (hq : ‖q‖ ≤ ρ) (hu : ‖u‖ ≤ ρ) (hρ : ρ ≤ Real.exp (-24)) :
    ∑ γ' ∈ (combQL_contours L).filter (fun γ' ↦ combQL_touch γ γ'),
      ‖combQL_contourAct q u γ'‖ * Real.exp γ'.card ≤ γ.card := by
  have hρ0 : 0 ≤ ρ := (norm_nonneg q).trans hq
  obtain ⟨h1, h2⟩ := combQL_kp_majorant L γ hρ
  refine (Finset.sum_le_sum fun γ' hγ' ↦ ?_).trans (h1.trans h2)
  have hmem := (Finset.mem_filter.1 hγ').1
  have heven : Even γ'.card := by
    rw [combQL_card_eq_dirCount]
    exact ((combQL_dirCount_even hmem 0).add (combQL_dirCount_even hmem 1)).add
      (combQL_dirCount_even hmem 2)
  have hpow : ρ ^ (γ'.card / 2) = Real.sqrt ρ ^ γ'.card := by
    obtain ⟨r, hr⟩ := heven
    rw [hr, ← two_mul, Nat.mul_div_cancel_left _ (by norm_num), pow_mul, Real.sq_sqrt hρ0]
  have hw := combQL_norm_contourAct_le_of_mem hq hu hmem
  rw [hpow] at hw
  have he : (1 : ℝ) ≤ Real.exp γ'.card := Real.one_le_exp (Nat.cast_nonneg _)
  calc ‖combQL_contourAct q u γ'‖ * Real.exp γ'.card
      ≤ Real.sqrt ρ ^ γ'.card * Real.exp γ'.card :=
        mul_le_mul_of_nonneg_right hw (Real.exp_pos _).le
    _ = Real.sqrt ρ ^ γ'.card * Real.exp γ'.card * 1 := (mul_one _).symm
    _ ≤ Real.sqrt ρ ^ γ'.card * Real.exp γ'.card * Real.exp γ'.card :=
        mul_le_mul_of_nonneg_left he
          (mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (Real.exp_pos _).le)

/-- **Zero-freeness and the logarithm bound for the contour gas** (`lt:eq:kp` and
`lt:eq:logbound` for `Ξ_L`). For `|q|, |u| ≤ e^{-24}` and every `L`, `Ξ_L(q, u) ≠ 0` and
`Ξ_L(q, u) = exp g` with `|g| ≤ Σ_γ |w(γ)| e^{n(γ)}`, the sum over the contours of `Λ_L`. -/
theorem combQL_contour_logbound (L : ℕ) {q u : ℂ} (hq : ‖q‖ ≤ Real.exp (-24))
    (hu : ‖u‖ ≤ Real.exp (-24)) :
    MvPolynomial.aeval ![q, u] (lowT_Xi L) ≠ 0 ∧
      ∃ g : ℂ, Complex.exp g = MvPolynomial.aeval ![q, u] (lowT_Xi L) ∧
        ‖g‖ ≤ ∑ γ ∈ combQL_contours L, ‖combQL_contourAct q u γ‖ * Real.exp γ.card := by
  classical
  rw [combQL_aeval_Xi_eq_contourGas]
  refine combQL_kp_logbound (combQL_contourAct q u) (fun γ ↦ (γ.card : ℝ)) (combQL_contours L)
    (fun γ _ γ' _ h ↦ combQL_touch_symm h) (fun γ hγ ↦ combQL_touch_self ?_)
    fun γ _ ↦ combQL_kp_contour L γ hq hu le_rfl
  exact magGerm_nonempty_of_connected (combQL_mem_contours.1 hγ).1.1

/-! ### Dual edges -/

/-- The coordinates of a unit vector. -/
theorem combQL_unitVec_apply (d j : Fin 3) : unitVec d j = if j = d then 1 else 0 := by
  simp [unitVec, Pi.single_apply]

/-- A site is different from its neighbour in direction `d`. -/
theorem combQL_add_unitVec_ne (v : Site) (d : Fin 3) : v + unitVec d ≠ v := by
  intro h
  have h1 := congrFun h d
  simp [combQL_unitVec_apply] at h1

/-- **Dual edges and elementary squares.** For the three distinct directions `k, d, d'`, the
plaquettes having both ends `c`, `c + e_k` of a dual edge among their dual vertices are exactly
the four bonds of the elementary square `(c + e_k; d, d')`. -/
theorem combQL_dualEdge_iff (c : Site) {k d d' : Fin 3} (hkd : k ≠ d) (hkd' : k ≠ d')
    (hdd' : d ≠ d') (b : Site × Fin 3) :
    (c ∈ combQL_corners b ∧ c + unitVec k ∈ combQL_corners b) ↔
      b ∈ ({(c + unitVec k, d), (c + unitVec k, d'), (c + unitVec k + unitVec d', d),
        (c + unitVec k + unitVec d, d')} : Finset (Site × Fin 3)) := by
  obtain ⟨v, i⟩ := b
  simp only [combQL_mem_corners, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
    funext_iff, Pi.add_apply, combQL_unitVec_apply, Fin.forall_fin_succ]
  fin_cases k <;> fin_cases d <;> fin_cases d' <;> simp at hkd hkd' hdd' <;>
    fin_cases i <;> simp <;> omega

/-- A sum over the four bonds of an elementary square. -/
theorem combQL_sum_square {M : Type*} [AddCommMonoid M] (f : Site × Fin 3 → M) (y : Site)
    {d d' : Fin 3} (hdd' : d ≠ d') :
    ∑ b ∈ ({(y, d), (y, d'), (y + unitVec d', d), (y + unitVec d, d')} :
        Finset (Site × Fin 3)), f b =
      f (y, d) + f (y, d') + f (y + unitVec d', d) + f (y + unitVec d, d') := by
  have h1 : y ≠ y + unitVec d' := (combQL_add_unitVec_ne y d').symm
  have h2 : y ≠ y + unitVec d := (combQL_add_unitVec_ne y d).symm
  rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton, add_assoc,
    add_assoc]
  · simp [hdd']
  · simp [h2, Ne.symm hdd']
  · simp [h1, hdd']

/-- The number of bonds of `γ` in an elementary square is even iff the indicators of its four
bonds add up to `0` modulo `2`. -/
theorem combQL_even_card_square (γ : Finset (Site × Fin 3)) (y : Site) {d d' : Fin 3}
    (hdd' : d ≠ d') :
    Even (γ.filter fun b ↦ b ∈ ({(y, d), (y, d'), (y + unitVec d', d),
        (y + unitVec d, d')} : Finset (Site × Fin 3))).card ↔
      peierlsInd γ (y, d) + peierlsInd γ (y, d') + peierlsInd γ (y + unitVec d', d) +
        peierlsInd γ (y + unitVec d, d') = 0 := by
  rw [← ZMod.natCast_eq_zero_iff_even, Finset.filter_mem_eq_inter, Finset.inter_comm,
    ← Finset.filter_mem_eq_inter, Finset.card_filter, Nat.cast_sum,
    ← combQL_sum_square (peierlsInd γ) y hdd']
  exact Eq.congr_left (Finset.sum_congr rfl fun b _ ↦ by simp [peierlsInd])

/-- **The even-edge condition, literally** (l.1257): a set `γ` of plaquettes satisfies
`combQL_evenEdges` iff for every dual edge `{c, c + e_k}` the number of plaquettes of `γ`
incident to it (having both ends among their dual vertices) is even. -/
theorem combQL_evenEdges_iff_dualEdge (γ : Finset (Site × Fin 3)) :
    combQL_evenEdges γ ↔ ∀ (c : Site) (k : Fin 3), Even (γ.filter fun b ↦
      c ∈ combQL_corners b ∧ c + unitVec k ∈ combQL_corners b).card := by
  have hthird : ∀ k : Fin 3, ∃ d d' : Fin 3, k ≠ d ∧ k ≠ d' ∧ d ≠ d' := by decide
  have hk : ∀ d d' : Fin 3, d ≠ d' → ∃ k : Fin 3, k ≠ d ∧ k ≠ d' := by decide
  have hfilter : ∀ (c : Site) {k d d' : Fin 3}, k ≠ d → k ≠ d' → d ≠ d' →
      (γ.filter fun b ↦ c ∈ combQL_corners b ∧ c + unitVec k ∈ combQL_corners b) =
        γ.filter fun b ↦ b ∈ ({(c + unitVec k, d), (c + unitVec k, d'),
          (c + unitVec k + unitVec d', d), (c + unitVec k + unitVec d, d')} :
            Finset (Site × Fin 3)) := fun c k d d' h1 h2 h3 ↦
    Finset.filter_congr fun b _ ↦ combQL_dualEdge_iff c h1 h2 h3 b
  constructor
  · intro h c k
    obtain ⟨d, d', h1, h2, h3⟩ := hthird k
    rw [hfilter c h1 h2 h3, combQL_even_card_square γ _ h3]
    exact h _ d d' h3
  · intro h y d d' hdd'
    obtain ⟨k, h1, h2⟩ := hk d d' hdd'
    have := h (y - unitVec k) k
    rw [hfilter _ h1 h2 hdd', sub_add_cancel, combQL_even_card_square γ _ hdd'] at this
    exact this

end Ising3D
