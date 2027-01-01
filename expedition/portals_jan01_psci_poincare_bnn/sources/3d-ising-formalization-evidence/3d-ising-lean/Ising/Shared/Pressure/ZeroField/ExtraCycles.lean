import Ising.Shared.Pressure.ZeroField.Cycles

/-!
# Zero-field reductions, complements to stage Z4: tori of side `L ≥ 3` and all tori

The statements of `ZeroFieldCycleDims.lean`, `ZeroFieldCycles.lean` and `ZeroFieldTorus.lean`
were locked for `L ≥ 4` (respectively along the even tori `L = 2m + 4`). Their proofs only need
`L ≥ 3` (the bonds `s(x, x + e_i)` are pairwise distinct and every site has six distinct
neighbours), and the comparison `zeroField_torus_log_sub_le` with the free cube holds for every
`L ≥ 3`. This file restates them in this generality (ZF-CYCLE-v1, sharpened ranges).

* Coordinates: `zeroFieldExtra_mem_cycles_iff`, `zeroFieldExtra_mem_triv_iff` (membership in `C`
  and `C_triv` through the coordinate isomorphism `zeroField_dim_coord`).
* `zeroFieldExtra_cycle_dims`: `dim C = 2N + 1`, `dim C_triv = 2N - 2`, `C_triv ≤ C` for `L ≥ 3`;
  `zeroFieldExtra_card_cycles`, `zeroFieldExtra_card_fiber`.
* `zeroFieldExtra_sector_bounds` (ZF4), `zeroFieldExtra_sector_pressure` (ZF5) for `L ≥ 3`;
  `zeroFieldExtra_sector_bounds_sharp`: both bounds of (ZF4) are attained (`t = 0`, `t = 1`).
* `zeroFieldExtra_gauge_eq_W0` (G2, `h = 0`), `zeroFieldExtra_gauge_log` and
  `zeroFieldExtra_gauge_bounds` (G4) for `L ≥ 3`.
* `zeroFieldExtra_torus_pressure_tendsto`: the torus pressure converges to `ψ(K)` along ALL
  tori (`L → ∞`, every real `K`); `zeroFieldExtra_gauge_duality` (G5) along all tori.
-/

open Filter Topology MeasureTheory
open scoped Polynomial

namespace Ising3D

noncomputable section

open Classical

/-! ### Coordinates -/

/-- An edge vector is a cycle iff its coordinate chain is a cycle of the coordinate boundary map,
`L ≥ 3`. -/
theorem zeroFieldExtra_mem_cycles_iff (L : ℕ) [NeZero L] (hL : 3 ≤ L) (c : zeroField_EdgeVec L) :
    c ∈ zeroField_cycles L ↔ zeroField_dim_bd L (zeroField_dim_coord L hL c) = 0 := by
  rw [zeroField_cycles, LinearMap.mem_ker, zeroField_dim_bdry_eq L hL]

/-- The coordinate isomorphism maps the null-homologous cycles onto the span of the plaquette
boundaries in coordinates, `L ≥ 3`. -/
theorem zeroFieldExtra_map_triv (L : ℕ) [NeZero L] (hL : 3 ≤ L) :
    Submodule.map (zeroField_dim_coord L hL : zeroField_EdgeVec L →ₗ[ZMod 2] _)
      (zeroField_trivCycles L) = zeroField_dim_triv L := by
  rw [zeroField_trivCycles, Submodule.map_span, ← Set.range_comp]
  congr 2
  funext p
  exact zeroField_dim_coord_plaqVec L hL p

/-- An edge vector is null-homologous iff its coordinate chain is a sum of plaquette
boundaries, `L ≥ 3`. -/
theorem zeroFieldExtra_mem_triv_iff (L : ℕ) [NeZero L] (hL : 3 ≤ L) (c : zeroField_EdgeVec L) :
    c ∈ zeroField_trivCycles L ↔ zeroField_dim_coord L hL c ∈ zeroField_dim_triv L := by
  rw [← zeroFieldExtra_map_triv L hL]
  constructor
  · exact fun h ↦ Submodule.mem_map_of_mem h
  · rintro ⟨d, hd, hdc⟩
    rwa [← (zeroField_dim_coord L hL).injective hdc]

/-! ### Dimensions -/

/-- **(dimensions, `L ≥ 3`)** `dim C = 2N + 1`, `dim C_triv = 2N - 2`, `C_triv ≤ C` for the
torus `(ℤ/L)³` of side `L ≥ 3`, `N = L³`. -/
theorem zeroFieldExtra_cycle_dims (L : ℕ) [NeZero L] (hL : 3 ≤ L) :
    zeroField_trivCycles L ≤ zeroField_cycles L ∧
      Module.finrank (ZMod 2) (zeroField_cycles L) = 2 * L ^ 3 + 1 ∧
      Module.finrank (ZMod 2) (zeroField_trivCycles L) = 2 * L ^ 3 - 2 := by
  have hC : Submodule.map (zeroField_dim_coord L hL : zeroField_EdgeVec L →ₗ[ZMod 2] _)
      (zeroField_cycles L) = LinearMap.ker (zeroField_dim_bd L) := by
    ext c
    rw [Submodule.mem_map_equiv, zeroFieldExtra_mem_cycles_iff L hL, LinearMap.mem_ker,
      LinearEquiv.apply_symm_apply]
  have hT := zeroFieldExtra_map_triv L hL
  have h1 := LinearEquiv.finrank_map_eq (zeroField_dim_coord L hL) (zeroField_cycles L)
  have h2 := LinearEquiv.finrank_map_eq (zeroField_dim_coord L hL) (zeroField_trivCycles L)
  rw [hC, zeroField_dim_finrank_ker] at h1
  rw [hT] at h2
  have h3 := zeroField_dim_finrank_triv L (by omega)
  rw [zeroField_dim_finrank_ker] at h3
  refine ⟨?_, h1.symm, ?_⟩
  · intro c hc
    rw [zeroFieldExtra_mem_cycles_iff L hL]
    exact LinearMap.mem_ker.1
      (zeroField_dim_triv_le_ker L ((zeroFieldExtra_mem_triv_iff L hL c).1 hc))
  · rw [← h2]
    omega

/-- `|C| = 2^{2N+1}` and `|C_triv| = 2^{2N-2}` for the torus of side `L ≥ 3`. -/
theorem zeroFieldExtra_card_cycles (L : ℕ) [NeZero L] (hL : 3 ≤ L) :
    (Finset.univ.filter (· ∈ zeroField_cycles L)).card = 2 ^ (2 * L ^ 3 + 1) ∧
      (Finset.univ.filter (· ∈ zeroField_trivCycles L)).card = 2 ^ (2 * L ^ 3 - 2) := by
  obtain ⟨-, hC, hT⟩ := zeroFieldExtra_cycle_dims L hL
  rw [zeroField_cyc_card_submodule, zeroField_cyc_card_submodule, hC, hT]
  exact ⟨rfl, rfl⟩

/-! ### Winding sectors -/

/-- **(ZF4, `L ≥ 3`)** `W₀ ≤ W ≤ 8 W₀` on `[0, 1]`. -/
theorem zeroFieldExtra_sector_bounds (L : ℕ) [NeZero L] (hL : 3 ≤ L) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) :
    zeroField_W0 L t ≤ zeroField_W L t ∧ zeroField_W L t ≤ 8 * zeroField_W0 L t := by
  obtain ⟨hle, -, -⟩ := zeroFieldExtra_cycle_dims L hL
  obtain ⟨hAc, hBc⟩ := zeroFieldExtra_card_cycles L hL
  constructor
  · unfold zeroField_W0 zeroField_W
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun c hc ↦ ?_) fun c _ _ ↦ pow_nonneg ht0 _
    rw [Finset.mem_filter] at hc ⊢
    exact ⟨hc.1, hle hc.2⟩
  · have h1 : ∑ j ∈ Finset.univ.filter (· ∈ zeroField_cycles L),
        ∑ d ∈ Finset.univ.filter (· ∈ zeroField_trivCycles L), t ^ zeroField_wt (d + j) ≤
        (2 : ℝ) ^ (2 * L ^ 3 + 1) * zeroField_W0 L t := by
      have h := Finset.sum_le_sum fun (j : zeroField_EdgeVec L)
        (_ : j ∈ Finset.univ.filter (· ∈ zeroField_cycles L)) ↦
        zeroField_cyc_shift_le (zeroField_trivCycles L)
          (Finset.univ.filter (· ∈ zeroField_trivCycles L)) (fun d ↦ by simp) j ht0 ht1
      rw [Finset.sum_const, hAc, nsmul_eq_mul] at h
      exact_mod_cast h
    have h2 : ∑ j ∈ Finset.univ.filter (· ∈ zeroField_cycles L),
        ∑ d ∈ Finset.univ.filter (· ∈ zeroField_trivCycles L), t ^ zeroField_wt (d + j) =
        (2 : ℝ) ^ (2 * L ^ 3 - 2) * zeroField_W L t := by
      have h : ∀ d ∈ Finset.univ.filter (· ∈ zeroField_trivCycles L),
          ∑ j ∈ Finset.univ.filter (· ∈ zeroField_cycles L), t ^ zeroField_wt (d + j) =
            zeroField_W L t := by
        intro d hd
        rw [Finset.mem_filter] at hd
        refine Finset.sum_equiv (Equiv.addLeft d) (fun j ↦ ?_) fun _ _ ↦ rfl
        rw [Finset.mem_filter, Finset.mem_filter, Equiv.coe_addLeft]
        simp only [Finset.mem_univ, true_and]
        exact ((zeroField_cycles L).add_mem_iff_right (hle hd.2)).symm
      rw [Finset.sum_comm, Finset.sum_congr rfl h, Finset.sum_const, hBc, nsmul_eq_mul]
      norm_cast
    have h3 : 2 * L ^ 3 + 1 = 2 * L ^ 3 - 2 + 3 := by
      have : 1 ≤ L ^ 3 := Nat.one_le_pow _ _ (by omega)
      omega
    rw [h2, h3, pow_add] at h1
    have hpos : (0 : ℝ) < 2 ^ (2 * L ^ 3 - 2) := by positivity
    refine le_of_mul_le_mul_left ?_ hpos
    linarith

/-- A binary vector has weight zero iff it vanishes. -/
theorem zeroFieldExtra_wt_eq_zero {ι : Type*} [Fintype ι] (c : ι → ZMod 2) :
    zeroField_wt c = 0 ↔ c = 0 := by
  rw [zeroField_wt, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h
    funext i
    exact not_not.1 (h (Finset.mem_univ i))
  · rintro rfl i _
    simp

/-- The weight enumerator at `t = 0` of a set of binary vectors containing the zero vector is
`1` (only the zero vector contributes). -/
theorem zeroFieldExtra_enum_zero {ι : Type*} [Fintype ι] (s : Finset (ι → ZMod 2))
    (h0 : (0 : ι → ZMod 2) ∈ s) : ∑ c ∈ s, (0 : ℝ) ^ zeroField_wt c = 1 := by
  have h : ∀ c ∈ s, (0 : ℝ) ^ zeroField_wt c = if c = 0 then 1 else 0 := by
    intro c _
    by_cases hc : c = 0
    · simp only [hc, ↓reduceIte, (zeroFieldExtra_wt_eq_zero (0 : ι → ZMod 2)).2 rfl, pow_zero]
    · simp only [hc, ↓reduceIte]
      exact zero_pow fun h1 ↦ hc ((zeroFieldExtra_wt_eq_zero c).1 h1)
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq' s (0 : ι → ZMod 2)]
  simp only [h0, ↓reduceIte]

/-- **(ZF4), sharpness.** The two bounds `W₀ ≤ W ≤ 8 W₀` are attained at the ends of `[0, 1]`:
`W(0) = W₀(0) = 1` and `W(1) = 8 W₀(1)` (every coset of `C_triv` in `C` has `|C_triv|`
elements), `L ≥ 3`. -/
theorem zeroFieldExtra_sector_bounds_sharp (L : ℕ) [NeZero L] (hL : 3 ≤ L) :
    zeroField_W L 0 = 1 ∧ zeroField_W0 L 0 = 1 ∧ zeroField_W L 1 = 8 * zeroField_W0 L 1 := by
  obtain ⟨hAc, hBc⟩ := zeroFieldExtra_card_cycles L hL
  refine ⟨zeroFieldExtra_enum_zero _ (by simp), zeroFieldExtra_enum_zero _ (by simp), ?_⟩
  have h3 : 2 * L ^ 3 + 1 = 2 * L ^ 3 - 2 + 3 := by
    have : 1 ≤ L ^ 3 := Nat.one_le_pow _ _ (by omega)
    omega
  simp only [zeroField_W, zeroField_W0, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hAc,
    hBc]
  rw [h3, pow_add]
  push_cast
  ring

/-- **(ZF5, `L ≥ 3`)** winding sectors are irrelevant for the bulk pressure:
`0 ≤ p_L - p_{0,L} ≤ 3 log 2 / N`. -/
theorem zeroFieldExtra_sector_pressure (L : ℕ) [NeZero L] (hL : 3 ≤ L) {K : ℝ} (hK : 0 ≤ K) :
    0 ≤ Real.log (zeroField_W L (Real.tanh K)) / (L : ℝ) ^ 3 -
        Real.log (zeroField_W0 L (Real.tanh K)) / (L : ℝ) ^ 3 ∧
      Real.log (zeroField_W L (Real.tanh K)) / (L : ℝ) ^ 3 -
        Real.log (zeroField_W0 L (Real.tanh K)) / (L : ℝ) ^ 3 ≤ 3 * Real.log 2 / (L : ℝ) ^ 3 := by
  have ht0 := zeroField_cyc_tanh_nonneg hK
  obtain ⟨h1, h2⟩ := zeroFieldExtra_sector_bounds L hL ht0 (Real.tanh_lt_one K).le
  have hW0 := zeroField_cyc_W0_pos L ht0
  have hN : (0 : ℝ) < (L : ℝ) ^ 3 := by
    have : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
    positivity
  have h3 : Real.log (zeroField_W0 L (Real.tanh K)) ≤ Real.log (zeroField_W L (Real.tanh K)) :=
    Real.log_le_log hW0 h1
  have h4 : Real.log (zeroField_W L (Real.tanh K)) ≤
      3 * Real.log 2 + Real.log (zeroField_W0 L (Real.tanh K)) := by
    have h8 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      norm_num
    rw [← h8, ← Real.log_mul (by norm_num) hW0.ne']
    exact Real.log_le_log (lt_of_lt_of_le hW0 h1) h2
  rw [← sub_div]
  exact ⟨div_nonneg (by linarith) hN.le, div_le_div_of_nonneg_right (by linarith) hN.le⟩

/-! ### The plaquette gauge model -/

/-- Every fibre of `∂₂` over a null-homologous cycle has `2^{N+2}` elements, `L ≥ 3`. -/
theorem zeroFieldExtra_card_fiber (L : ℕ) [NeZero L] (hL : 3 ≤ L) (c : zeroField_EdgeVec L)
    (hc : c ∈ zeroField_trivCycles L) :
    (Finset.univ.filter fun a : zeroField_Plaq L → ZMod 2 ↦
      zeroField_cyc_bdry2 L a = c).card = 2 ^ (L ^ 3 + 2) := by
  have hr := zeroField_cyc_bdry2_range L
  have hfib : ∀ c' ∈ Finset.univ.filter (· ∈ zeroField_trivCycles L),
      (Finset.univ.filter fun a : zeroField_Plaq L → ZMod 2 ↦
        zeroField_cyc_bdry2 L a = c').card =
      (Finset.univ.filter fun a : zeroField_Plaq L → ZMod 2 ↦
        zeroField_cyc_bdry2 L a = c).card := by
    intro c' hc'
    rw [Finset.mem_filter, ← hr] at hc'
    rw [← hr] at hc
    exact AddMonoidHom.card_fiber_eq_of_mem_range (zeroField_cyc_bdry2 L) hc'.2 hc
  have hmaps : ((Finset.univ : Finset (zeroField_Plaq L → ZMod 2)) : Set _).MapsTo
      (zeroField_cyc_bdry2 L) (Finset.univ.filter (· ∈ zeroField_trivCycles L)) := by
    intro a _
    exact Finset.mem_coe.2 (zeroField_cyc_bdry2_mem L a)
  have hcard := Finset.card_eq_sum_card_fiberwise hmaps
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, (zeroFieldExtra_card_cycles L hL).2,
    smul_eq_mul, Finset.card_univ, Fintype.card_fun, zeroField_cyc_card_plaq, ZMod.card] at hcard
  have h3 : 3 * L ^ 3 = 2 * L ^ 3 - 2 + (L ^ 3 + 2) := by
    have : 1 ≤ L ^ 3 := Nat.one_le_pow _ _ (by omega)
    omega
  rw [h3, pow_add] at hcard
  exact (Nat.eq_of_mul_eq_mul_left (by positivity) hcard).symm

/-- **(G2, `h = 0`, `L ≥ 3`)** `Z_g⁰(K*) = 2^{N+2} e^{3NK*} W₀(t)` for `K* = -(log t)/2` and
every `t > 0`. -/
theorem zeroFieldExtra_gauge_eq_W0 (L : ℕ) [NeZero L] (hL : 3 ≤ L) {t : ℝ} (ht0 : 0 < t) :
    zeroField_gaugeZ L (-(Real.log t) / 2) =
      2 ^ (L ^ 3 + 2) * Real.exp (3 * (L : ℝ) ^ 3 * (-(Real.log t) / 2)) * zeroField_W0 L t := by
  have hE : (Fintype.card ↥(infraEdges L) : ℝ) = 3 * (L : ℝ) ^ 3 := by
    rw [Fintype.card_coe, zeroField_cyc_card_edges L hL]
    push_cast
    ring
  have h1 : zeroField_gaugeZ L (-(Real.log t) / 2) =
      ∑ a : zeroField_Plaq L → ZMod 2, Real.exp (3 * (L : ℝ) ^ 3 * (-(Real.log t) / 2)) *
        t ^ zeroField_wt (zeroField_cyc_bdry2 L a) := by
    unfold zeroField_gaugeZ
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← hE]
    exact zeroField_cyc_gauge_weight (zeroField_cyc_bdry2 L a) ht0
  have hmaps : ∀ a ∈ (Finset.univ : Finset (zeroField_Plaq L → ZMod 2)),
      zeroField_cyc_bdry2 L a ∈ Finset.univ.filter (· ∈ zeroField_trivCycles L) :=
    fun a _ ↦ zeroField_cyc_bdry2_mem L a
  have h3 := Finset.sum_fiberwise_of_maps_to' hmaps fun c ↦ t ^ zeroField_wt c
  rw [h1, ← Finset.mul_sum, ← h3, zeroField_W0]
  have h2 : ∀ c ∈ Finset.univ.filter (· ∈ zeroField_trivCycles L),
      ∑ a ∈ Finset.univ.filter (fun a : zeroField_Plaq L → ZMod 2 ↦
        zeroField_cyc_bdry2 L a = c), t ^ zeroField_wt c =
      2 ^ (L ^ 3 + 2) * t ^ zeroField_wt c := by
    intro c hc
    rw [Finset.sum_const, zeroFieldExtra_card_fiber L hL c (Finset.mem_filter.1 hc).2,
      nsmul_eq_mul]
    norm_cast
  rw [Finset.sum_congr rfl h2, ← Finset.mul_sum]
  ring

/-- Finite-volume form of the Ising–gauge duality for `L ≥ 3` and `K > 0`:
`log Z_g(K*)/N = log Z_L(K)/N + 2 log 2/N - (log W/N - log W₀/N) - (3/2) log(sinh(2K)/2)`. -/
theorem zeroFieldExtra_gauge_log (L : ℕ) [NeZero L] (hL : 3 ≤ L) {K : ℝ} (hK : 0 < K) :
    Real.log (zeroField_gaugeZ L (-(Real.log (Real.tanh K)) / 2)) / (L : ℝ) ^ 3 =
      Real.log (zeroField_torusZ L K) / (L : ℝ) ^ 3 + 2 * Real.log 2 / (L : ℝ) ^ 3 -
        (Real.log (zeroField_W L (Real.tanh K)) / (L : ℝ) ^ 3 -
          Real.log (zeroField_W0 L (Real.tanh K)) / (L : ℝ) ^ 3) -
        3 / 2 * Real.log (Real.sinh (2 * K) / 2) := by
  have hs : 0 < Real.sinh K := Real.sinh_pos_iff.2 hK
  have hc : 0 < Real.cosh K := Real.cosh_pos K
  have ht0 : 0 < Real.tanh K := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos hs hc
  have ht1 : Real.tanh K ≤ 1 := (Real.tanh_lt_one K).le
  have hW0 := zeroField_cyc_W0_pos L ht0.le
  have hW : 0 < zeroField_W L (Real.tanh K) :=
    lt_of_lt_of_le hW0 (zeroFieldExtra_sector_bounds L hL ht0.le ht1).1
  have hN : (0 : ℝ) < (L : ℝ) ^ 3 := by
    have : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
    positivity
  have hlt : Real.log (Real.tanh K) = Real.log (Real.sinh K) - Real.log (Real.cosh K) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.log_div hs.ne' hc.ne']
  have hl2 : Real.log (Real.sinh (2 * K) / 2) =
      Real.log (Real.sinh K) + Real.log (Real.cosh K) := by
    rw [Real.sinh_two_mul, ← Real.log_mul hs.ne' hc.ne']
    congr 1
    ring
  have hg : Real.log (zeroField_gaugeZ L (-(Real.log (Real.tanh K)) / 2)) =
      (L ^ 3 + 2 : ℕ) * Real.log 2 + 3 * (L : ℝ) ^ 3 * (-(Real.log (Real.tanh K)) / 2) +
        Real.log (zeroField_W0 L (Real.tanh K)) := by
    rw [zeroFieldExtra_gauge_eq_W0 L hL ht0, Real.log_mul (by positivity) hW0.ne',
      Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp]
  have hz : Real.log (zeroField_torusZ L K) =
      (L ^ 3 : ℕ) * Real.log 2 + (3 * L ^ 3 : ℕ) * Real.log (Real.cosh K) +
        Real.log (zeroField_W L (Real.tanh K)) := by
    rw [zeroField_torusZ_eq_W L hL K, Real.log_mul (by positivity) hW.ne',
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  rw [hg, hz, hl2, hlt]
  push_cast
  field_simp
  ring

/-- **(G4, `L ≥ 3`)** the finite-volume duality bounds: for `K > 0`, `K* = -½ log tanh K`,
`-2 log 2 / N ≤ p_L(K) - [(3/2) log(sinh(2K)/2) + p_{g,L}⁰(K*)] ≤ log 2 / N`. -/
theorem zeroFieldExtra_gauge_bounds (L : ℕ) [NeZero L] (hL : 3 ≤ L) {K : ℝ} (hK : 0 < K) :
    -(2 * Real.log 2) / (L : ℝ) ^ 3 ≤ Real.log (zeroField_torusZ L K) / (L : ℝ) ^ 3 -
        (3 / 2 * Real.log (Real.sinh (2 * K) / 2) +
          Real.log (zeroField_gaugeZ L (-(Real.log (Real.tanh K)) / 2)) / (L : ℝ) ^ 3) ∧
      Real.log (zeroField_torusZ L K) / (L : ℝ) ^ 3 -
        (3 / 2 * Real.log (Real.sinh (2 * K) / 2) +
          Real.log (zeroField_gaugeZ L (-(Real.log (Real.tanh K)) / 2)) / (L : ℝ) ^ 3) ≤
        Real.log 2 / (L : ℝ) ^ 3 := by
  obtain ⟨h1, h2⟩ := zeroFieldExtra_sector_pressure L hL hK.le
  rw [zeroFieldExtra_gauge_log L hL hK]
  constructor
  · have e : -(2 * Real.log 2) / (L : ℝ) ^ 3 = -(2 * Real.log 2 / (L : ℝ) ^ 3) := by ring
    linarith
  · have e : 3 * Real.log 2 / (L : ℝ) ^ 3 =
        Real.log 2 / (L : ℝ) ^ 3 + 2 * Real.log 2 / (L : ℝ) ^ 3 := by ring
    linarith

/-! ### The torus pressure along all tori -/

/-- The volumes `(L + 1)³` tend to infinity. -/
theorem zeroFieldExtra_volume_tendsto :
    Tendsto (fun L : ℕ ↦ ((L + 1 : ℕ) : ℝ) ^ 3) atTop atTop :=
  (tendsto_pow_atTop (by norm_num : (3 : ℕ) ≠ 0)).comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))

/-- **(torus pressure, all tori)** the pressure of the torus `(ℤ/(L+1))³` converges to `ψ(K)`
as `L → ∞`, for every real coupling `K` (no parity restriction on the side). -/
theorem zeroFieldExtra_torus_pressure_tendsto (K : ℝ) :
    Tendsto (fun L : ℕ ↦ Real.log (zeroField_torusZ (L + 1) K) / ((L + 1 : ℕ) : ℝ) ^ 3)
      atTop (𝓝 (isoPressure K)) := by
  have hseq : Tendsto (fun L : ℕ ↦ L + 1) atTop atTop := tendsto_add_atTop_nat 1
  have hdiag : Tendsto (fun L : ℕ ↦ (fun _ : Fin 3 ↦ L)) atTop atTop :=
    tendsto_atTop_atTop.2 fun M ↦ ⟨Finset.univ.sup M, fun L hL i ↦
      (Finset.le_sup (Finset.mem_univ i)).trans hL⟩
  have hp : Tendsto (fun L : ℕ ↦
      Real.log (partitionFn (box fun _ ↦ L) (fun _ ↦ K) 0) / (L : ℝ) ^ 3) atTop
      (𝓝 (isoPressure K)) := by
    refine ((tendsto_pressure (fun _ ↦ K) 0).comp hdiag).congr fun L ↦ ?_
    simp only [Function.comp_apply]
    push_cast
    ring_nf
  have hp' := hp.comp hseq
  have herr : Tendsto (fun L : ℕ ↦ 3 * |K| / ((L + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (3 * |K|)).comp hseq
  have hlow : Tendsto (fun L : ℕ ↦
      Real.log (partitionFn (box fun _ ↦ L + 1) (fun _ ↦ K) 0) /
        ((L + 1 : ℕ) : ℝ) ^ 3 - 3 * |K| / ((L + 1 : ℕ) : ℝ)) atTop
      (𝓝 (isoPressure K)) := by
    simpa using hp'.sub herr
  have hupp : Tendsto (fun L : ℕ ↦
      Real.log (partitionFn (box fun _ ↦ L + 1) (fun _ ↦ K) 0) /
        ((L + 1 : ℕ) : ℝ) ^ 3 + 3 * |K| / ((L + 1 : ℕ) : ℝ)) atTop
      (𝓝 (isoPressure K)) := by
    simpa using hp'.add herr
  have hbound : ∀ L : ℕ, 2 ≤ L →
      |Real.log (zeroField_torusZ (L + 1) K) / ((L + 1 : ℕ) : ℝ) ^ 3 -
        Real.log (partitionFn (box fun _ ↦ L + 1) (fun _ ↦ K) 0) /
          ((L + 1 : ℕ) : ℝ) ^ 3| ≤ 3 * |K| / ((L + 1 : ℕ) : ℝ) := by
    intro L hL2
    have h := zeroField_torus_log_sub_le (L + 1) (by omega) K
    have hL : (0 : ℝ) < ((L + 1 : ℕ) : ℝ) := by positivity
    rw [← sub_div, abs_div, abs_of_pos (pow_pos hL 3), div_le_div_iff₀ (pow_pos hL 3) hL]
    calc _ ≤ |K| * (3 * ((L + 1 : ℕ) : ℝ) ^ 2) * ((L + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right h hL.le
      _ = _ := by ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupp ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with L hL
    linarith [(abs_le.1 (hbound L hL)).1]
  · filter_upwards [eventually_ge_atTop 2] with L hL
    linarith [(abs_le.1 (hbound L hL)).2]

/-- **(torus pressure, arbitrary sequences of sides)** along every sequence of sides
`u m → ∞` the torus pressure converges to `ψ(K)`, for every real `K`. -/
theorem zeroFieldExtra_torus_pressure_tendsto_of (K : ℝ) (u : ℕ → ℕ) [∀ m, NeZero (u m)]
    (hu : Tendsto u atTop atTop) :
    Tendsto (fun m : ℕ ↦ Real.log (zeroField_torusZ (u m) K) / ((u m : ℕ) : ℝ) ^ 3) atTop
      (𝓝 (isoPressure K)) := by
  have aux : ∀ (L L' : ℕ) (i : NeZero L) (i' : NeZero L'), L = L' →
      Real.log (@zeroField_torusZ L i K) / (L : ℝ) ^ 3 =
        Real.log (@zeroField_torusZ L' i' K) / (L' : ℝ) ^ 3 := by
    rintro L _ i i' rfl
    rw [Subsingleton.elim i i']
  have key : ∀ (L : ℕ) [NeZero L], Real.log (zeroField_torusZ L K) / (L : ℝ) ^ 3 =
      (fun n : ℕ ↦ Real.log (zeroField_torusZ (n + 1) K) / ((n + 1 : ℕ) : ℝ) ^ 3) (L - 1) := by
    intro L inst
    have hL : L = L - 1 + 1 := by
      have := NeZero.ne L
      omega
    exact aux L (L - 1 + 1) _ _ hL
  have hu' : Tendsto (fun m ↦ u m - 1) atTop atTop := (tendsto_sub_atTop_nat 1).comp hu
  exact ((zeroFieldExtra_torus_pressure_tendsto K).comp hu').congr fun m ↦ (key (u m)).symm

/-- **(G5, all tori)** Ising–gauge duality of the bulk pressure: for `K > 0`,
`K* = -½ log tanh K`, `ψ(K) = (3/2) log(sinh(2K)/2) + ψ_g(K*)`, the gauge pressure existing
along all tori `(ℤ/(L+1))³`, `L → ∞`. -/
theorem zeroFieldExtra_gauge_duality {K : ℝ} (hK : 0 < K) :
    Tendsto (fun L : ℕ ↦
        Real.log (zeroField_gaugeZ (L + 1) (-(Real.log (Real.tanh K)) / 2)) /
          ((L + 1 : ℕ) : ℝ) ^ 3) atTop
      (𝓝 (isoPressure K - 3 / 2 * Real.log (Real.sinh (2 * K) / 2))) := by
  have hN := zeroFieldExtra_volume_tendsto
  have ha := zeroFieldExtra_torus_pressure_tendsto K
  have hb : Tendsto (fun L : ℕ ↦ 2 * Real.log 2 / ((L + 1 : ℕ) : ℝ) ^ 3) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hN
  have hb3 : Tendsto (fun L : ℕ ↦ 3 * Real.log 2 / ((L + 1 : ℕ) : ℝ) ^ 3) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hN
  have hd : Tendsto (fun L : ℕ ↦
      Real.log (zeroField_W (L + 1) (Real.tanh K)) / ((L + 1 : ℕ) : ℝ) ^ 3 -
        Real.log (zeroField_W0 (L + 1) (Real.tanh K)) / ((L + 1 : ℕ) : ℝ) ^ 3)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb3 ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with L hL
      exact (zeroFieldExtra_sector_pressure (L + 1) (by omega) hK.le).1
    · filter_upwards [eventually_ge_atTop 2] with L hL
      exact (zeroFieldExtra_sector_pressure (L + 1) (by omega) hK.le).2
  have h := (((ha.add hb).sub hd).sub
    (tendsto_const_nhds (x := 3 / 2 * Real.log (Real.sinh (2 * K) / 2))))
  rw [add_zero, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with L hL
  exact (zeroFieldExtra_gauge_log (L + 1) (by omega) hK).symm

end

end Ising3D
