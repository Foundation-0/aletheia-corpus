import Ising.Shared.Pressure.ZeroField.ExtraCycles
import Ising.Shared.Pressure.ZeroField.Decimation
import Ising.Shared.Pressure.ZeroField.Loop

/-!
# Zero-field reductions, complements to stage Z4: winding sectors and reciprocity (ZF-CYCLE-v1)

The parts of the upstream claim ZF-CYCLE-v1 on the even-subgraph polynomial of the torus
`(ℤ/L)³`, `N = L³`, that are not in `ZeroFieldCycles.lean`.

## Winding sectors

* `zeroFieldExtra_line L i`: the winding line through the origin in direction `i` (the `L` bonds
  `s(x, x + e_i)` with `x` on the `i`-axis); `zeroFieldExtra_rep L h = Σ_i h_i • line_i`, the
  representative `j_h` of the winding class `h ∈ F₂³` (a union of at most three coordinate loops,
  `j_0 = 0`); `zeroFieldExtra_wind L c`, the three intersection parities of an edge vector with
  the cut planes `x_i = 0`.
* `zeroFieldExtra_Wsec L j t = Σ_{c ∈ C_triv} t^{|c + j|}`: the sector enumerator `W_h` for the
  representative `j`.
* `zeroFieldExtra_Wsec_congr`: `W_h` does not depend on the representative within its coset.
* `zeroFieldExtra_Wsec_le_W0`: **`0 ≤ W_h(t) ≤ W₀(t)` on `[0, 1]`** (one application of the
  Fourier-positivity lemma `zeroField_cyc_shift_le` per coset; valid for every shift `j`).
* `zeroFieldExtra_mem_triv_iff_wind`: a cycle is null-homologous iff its three winding parities
  vanish; `zeroFieldExtra_Wsec_rep`: `W_h` is the enumerator of the cycles of winding class `h`;
  `zeroFieldExtra_rep_add_mem_iff`: the eight classes are distinct.
* `zeroFieldExtra_sector_decomposition`: **`W = Σ_{h ∈ F₂³} W_h`** (eight sectors), `L ≥ 3`.

## Frustrated gauge sectors

* `zeroFieldExtra_gaugeZ L j K*` (G1), the plaquette gauge partition function with winding
  background `j`; `zeroFieldExtra_gauge_eq_Wsec` (G2 for every sector):
  `Z_g^h(K*) = 2^{N+2} e^{3NK*} W_h(t)`; `zeroFieldExtra_gauge_sum` (G3):
  `Z_L(K) = ¼ [cosh K e^{-K*}]^{3N} Σ_h Z_g^h(K*)`; `zeroFieldExtra_gauge_factor`:
  `cosh K e^{-K*} = √(sinh(2K)/2)`; `zeroFieldExtra_dual_coupling`: `K* > 0`,
  `e^{-2K*} = tanh K`, `sinh(2K) sinh(2K*) = 1`.

## The energy relation (G6)

* `zeroFieldExtra_gaugePressure`, the bulk gauge pressure `ψ_g` (limit along all tori);
  `zeroFieldExtra_gaugePressure_eq` (G5 through `ψ_g`), `zeroFieldExtra_dual_hasDerivAt`
  (`dK*/dK = -1/sinh(2K)`), `zeroFieldExtra_gauge_energy` (G6):
  `sinh(2K) c_I(K) + c_g(K*) = cosh(2K)` at differentiability points.

## Bipartite parity (ZF2)

* `zeroFieldExtra_wt_even`: on an even torus every cycle has even weight;
  `zeroFieldExtra_Qpoly`, `zeroFieldExtra_W_eq_Q` (`W(t) = Q_L(t²)`),
  `zeroFieldExtra_pressure_eq_Q` (`p_L = log 2 + 3 log cosh K + N⁻¹ log Q_L(tanh² K)`),
  `zeroFieldExtra_torusZ_neg` (`Z_L(-K) = Z_L(K)`), `zeroFieldExtra_Q_reciprocal`
  (`Q_L(y) = y^{3N/2} Q_L(1/y)`).

## Reciprocity (ZF3)

* `zeroFieldExtra_ones_mem_cycles`: the all-ones vector is a cycle (every vertex has even degree
  six), so complementation preserves cycles.
* `zeroFieldExtra_W_reciprocal`: **`W(t) = t^{3N} W(1/t)`** for `t ≠ 0`, `L ≥ 3`;
  `zeroFieldExtra_Wpoly_reflect`, `zeroFieldExtra_Wpoly_coeff_symm`: the polynomial form (the
  coefficients of `W` are palindromic of degree `3N`).
-/

open Filter Topology MeasureTheory
open scoped Polynomial

namespace Ising3D

noncomputable section

open Classical

/-! ### Winding lines, representatives and winding parities -/

/-- The winding line through the origin in direction `i`: the edge vector of the `L` bonds
`s(x, x + e_i)` with `x` on the `i`-axis. -/
def zeroFieldExtra_line (L : ℕ) [NeZero L] (i : Fin 3) : zeroField_EdgeVec L :=
  fun e ↦ if ∃ x : InfraSite L, (∀ k, k ≠ i → x k = 0) ∧
    (e : Sym2 (InfraSite L)) = s(x, x + infraUnit L i) then 1 else 0

/-- The representative `j_h = Σ_i h_i • line_i` of the winding class `h ∈ F₂³`: a union of at
most three coordinate loops through the origin, `j_0 = 0`. -/
def zeroFieldExtra_rep (L : ℕ) [NeZero L] (h : Fin 3 → ZMod 2) : zeroField_EdgeVec L :=
  ∑ i, h i • zeroFieldExtra_line L i

/-- The winding parities of an edge vector: `wind(c)_i = Σ_{x : x_i = 0} c(s(x, x + e_i))`, the
parity of the number of bonds of `c` crossing the cut plane between `x_i = 0` and `x_i = 1`. -/
def zeroFieldExtra_wind (L : ℕ) [NeZero L] (c : zeroField_EdgeVec L) : Fin 3 → ZMod 2 :=
  fun i ↦ ∑ x : InfraSite L,
    if x i = 0 then c ⟨s(x, x + infraUnit L i), infraEdges_mk_add_mem L x i⟩ else 0

/-- The sector enumerator `W_j(t) = Σ_{c ∈ C_triv} t^{|c + j|}` of the coset `j + C_triv`. -/
def zeroFieldExtra_Wsec (L : ℕ) [NeZero L] (j : zeroField_EdgeVec L) (t : ℝ) : ℝ :=
  ∑ c ∈ Finset.univ.filter (· ∈ zeroField_trivCycles L), t ^ zeroField_wt (c + j)

/-- The winding line in coordinates is the coordinate winding line through the origin. -/
theorem zeroFieldExtra_coord_line (L : ℕ) [NeZero L] (hL : 3 ≤ L) (i : Fin 3) :
    zeroField_dim_coord L hL (zeroFieldExtra_line L i) = zeroField_dim_line L i 0 := by
  funext ⟨y, d⟩
  have h1 : zeroField_dim_coord L hL (zeroFieldExtra_line L i) (y, d) =
      if ∃ x : InfraSite L, (∀ k, k ≠ i → x k = 0) ∧
        s(y, y + infraUnit L d) = s(x, x + infraUnit L i) then 1 else 0 := rfl
  have h2 : zeroField_dim_line L i 0 (y, d) =
      if d = i ∧ ∀ k, k ≠ i → y k = (0 : InfraSite L) k then 1 else 0 := rfl
  rw [h1, h2]
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨x, hx, he⟩
    have h := infra_bond_injective L hL (a₁ := (y, d)) (a₂ := (x, i)) he
    have hy : y = x := congrArg Prod.fst h
    have hd : d = i := congrArg Prod.snd h
    subst hy
    exact ⟨hd, hx⟩
  · rintro ⟨rfl, hy⟩
    exact ⟨y, hy, rfl⟩

/-- The representative `j_h` in coordinates. -/
theorem zeroFieldExtra_coord_rep (L : ℕ) [NeZero L] (hL : 3 ≤ L) (h : Fin 3 → ZMod 2) :
    zeroField_dim_coord L hL (zeroFieldExtra_rep L h) = ∑ i, h i • zeroField_dim_line L i 0 := by
  simp only [zeroFieldExtra_rep, map_sum, map_smul, zeroFieldExtra_coord_line]

/-- The winding parities are the cut-plane functionals of the coordinate chain. -/
theorem zeroFieldExtra_wind_eq (L : ℕ) [NeZero L] (hL : 3 ≤ L) (c : zeroField_EdgeVec L) :
    zeroFieldExtra_wind L c = zeroField_dim_cut L (zeroField_dim_coord L hL c) :=
  rfl

/-- The winding parities are additive. -/
theorem zeroFieldExtra_wind_add (L : ℕ) [NeZero L] (hL : 3 ≤ L) (a b : zeroField_EdgeVec L) :
    zeroFieldExtra_wind L (a + b) = zeroFieldExtra_wind L a + zeroFieldExtra_wind L b := by
  simp only [zeroFieldExtra_wind_eq L hL, map_add]

/-- The cut-plane functionals of a combination of the winding lines through the origin are its
coefficients. -/
theorem zeroFieldExtra_cut_comb (L : ℕ) [NeZero L] (g : Fin 3 → ZMod 2) :
    zeroField_dim_cut L (∑ j, g j • zeroField_dim_line L j 0) = g := by
  simp only [map_sum, map_smul, zeroField_dim_cut_line]
  funext d
  simp [Finset.sum_apply, Pi.single_apply]

/-- The representative `j_h` has winding parities `h`. -/
theorem zeroFieldExtra_wind_rep (L : ℕ) [NeZero L] (hL : 3 ≤ L) (h : Fin 3 → ZMod 2) :
    zeroFieldExtra_wind L (zeroFieldExtra_rep L h) = h := by
  rw [zeroFieldExtra_wind_eq L hL, zeroFieldExtra_coord_rep, zeroFieldExtra_cut_comb]

/-- The representative `j_h` is a cycle, `L ≥ 3`. -/
theorem zeroFieldExtra_rep_mem_cycles (L : ℕ) [NeZero L] (hL : 3 ≤ L) (h : Fin 3 → ZMod 2) :
    zeroFieldExtra_rep L h ∈ zeroField_cycles L := by
  rw [zeroFieldExtra_mem_cycles_iff L hL, zeroFieldExtra_coord_rep, map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [map_smul, zeroField_dim_bd_line, smul_zero]

/-- `j_0 = 0`: the representative of the trivial class is the empty edge set. -/
theorem zeroFieldExtra_rep_zero (L : ℕ) [NeZero L] : zeroFieldExtra_rep L 0 = 0 := by
  simp [zeroFieldExtra_rep]

/-- **Null-homologous cycles are the cycles without winding**: `c ∈ C_triv` iff `c ∈ C` and the
three winding parities of `c` vanish, `L ≥ 3`. -/
theorem zeroFieldExtra_mem_triv_iff_wind (L : ℕ) [NeZero L] (hL : 3 ≤ L)
    (c : zeroField_EdgeVec L) :
    c ∈ zeroField_trivCycles L ↔ c ∈ zeroField_cycles L ∧ zeroFieldExtra_wind L c = 0 := by
  constructor
  · intro hc
    refine ⟨(zeroFieldExtra_cycle_dims L hL).1 hc, ?_⟩
    rw [zeroFieldExtra_wind_eq L hL]
    exact LinearMap.mem_ker.1
      (zeroField_dim_triv_le_cut L ((zeroFieldExtra_mem_triv_iff L hL c).1 hc))
  · rintro ⟨hc, hw⟩
    rw [zeroFieldExtra_mem_cycles_iff L hL] at hc
    rw [zeroFieldExtra_wind_eq L hL] at hw
    rw [zeroFieldExtra_mem_triv_iff L hL]
    obtain ⟨t, ht, w, hw', hsum⟩ := Submodule.mem_sup.1
      (zeroField_dim_ker_le L (by omega) (LinearMap.mem_ker.2 hc))
    obtain ⟨g, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).1 hw'
    rw [← hsum, map_add, LinearMap.mem_ker.1 (zeroField_dim_triv_le_cut L ht), zero_add,
      zeroFieldExtra_cut_comb] at hw
    subst hw
    simpa [← hsum] using ht

/-! ### The sector enumerators -/

/-- `W_0 = W₀`: the sector of the trivial class is the enumerator of the null-homologous
cycles. -/
theorem zeroFieldExtra_Wsec_zero (L : ℕ) [NeZero L] (t : ℝ) :
    zeroFieldExtra_Wsec L 0 t = zeroField_W0 L t := by
  simp [zeroFieldExtra_Wsec, zeroField_W0]

/-- **Independence of the representative**: if `j` and `j'` differ by a null-homologous cycle
(`j + j' ∈ C_triv` over `F₂`), then `W_j = W_{j'}`. -/
theorem zeroFieldExtra_Wsec_congr (L : ℕ) [NeZero L] {j j' : zeroField_EdgeVec L}
    (h : j + j' ∈ zeroField_trivCycles L) (t : ℝ) :
    zeroFieldExtra_Wsec L j t = zeroFieldExtra_Wsec L j' t := by
  unfold zeroFieldExtra_Wsec
  refine Finset.sum_equiv (Equiv.addRight (j + j')) (fun d ↦ ?_) fun d _ ↦ ?_
  · rw [Finset.mem_filter, Finset.mem_filter, Equiv.coe_addRight]
    simp only [Finset.mem_univ, true_and]
    exact ((zeroField_trivCycles L).add_mem_iff_left h).symm
  · rw [Equiv.coe_addRight, add_assoc, add_assoc, zeroField_dim_add_self, add_zero]

/-- **(per-sector bound)** `0 ≤ W_h(t) ≤ W₀(t)` for `0 ≤ t ≤ 1`: one application of the
Fourier-positivity lemma (FP) to the code `C_triv` and the shift `j`. It holds for every edge
vector `j` and every torus. -/
theorem zeroFieldExtra_Wsec_le_W0 (L : ℕ) [NeZero L] (j : zeroField_EdgeVec L) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ zeroFieldExtra_Wsec L j t ∧ zeroFieldExtra_Wsec L j t ≤ zeroField_W0 L t :=
  ⟨Finset.sum_nonneg fun _ _ ↦ pow_nonneg ht0 _,
    zeroField_cyc_shift_le (zeroField_trivCycles L)
      (Finset.univ.filter (· ∈ zeroField_trivCycles L)) (fun d ↦ by simp) j ht0 ht1⟩

/-- `W_h` is the enumerator of the cycles of winding class `h`:
`Σ_{c ∈ C_triv} t^{|c + j_h|} = Σ_{c ∈ C, wind c = h} t^{|c|}`, `L ≥ 3`. -/
theorem zeroFieldExtra_Wsec_rep (L : ℕ) [NeZero L] (hL : 3 ≤ L) (h : Fin 3 → ZMod 2) (t : ℝ) :
    zeroFieldExtra_Wsec L (zeroFieldExtra_rep L h) t =
      ∑ c ∈ (Finset.univ.filter (· ∈ zeroField_cycles L)).filter
        (fun c ↦ zeroFieldExtra_wind L c = h), t ^ zeroField_wt c := by
  have hrep := zeroFieldExtra_rep_mem_cycles L hL h
  have hwr := zeroFieldExtra_wind_rep L hL h
  have hhh : h + h = 0 := zeroField_dim_add_self h
  unfold zeroFieldExtra_Wsec
  refine Finset.sum_nbij' (fun d ↦ d + zeroFieldExtra_rep L h)
    (fun c ↦ c + zeroFieldExtra_rep L h) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    rw [Finset.mem_filter] at hd
    obtain ⟨hdc, hdw⟩ := (zeroFieldExtra_mem_triv_iff_wind L hL d).1 hd.2
    rw [Finset.mem_filter, Finset.mem_filter]
    refine ⟨⟨Finset.mem_univ _, Submodule.add_mem _ hdc hrep⟩, ?_⟩
    rw [zeroFieldExtra_wind_add L hL, hdw, hwr, zero_add]
  · intro c hc
    rw [Finset.mem_filter, Finset.mem_filter] at hc
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, (zeroFieldExtra_mem_triv_iff_wind L hL _).2
      ⟨Submodule.add_mem _ hc.1.2 hrep, ?_⟩⟩
    rw [zeroFieldExtra_wind_add L hL, hc.2, hwr, hhh]
  · intro d _
    rw [add_assoc, zeroField_dim_add_self, add_zero]
  · intro c _
    rw [add_assoc, zeroField_dim_add_self, add_zero]
  · intro d _
    rfl

/-- **(sector decomposition)** `W(t) = Σ_{h ∈ F₂³} W_h(t)`: the even-subgraph polynomial of the
torus of side `L ≥ 3` is the sum of its eight winding sectors. -/
theorem zeroFieldExtra_sector_decomposition (L : ℕ) [NeZero L] (hL : 3 ≤ L) (t : ℝ) :
    zeroField_W L t =
      ∑ h : Fin 3 → ZMod 2, zeroFieldExtra_Wsec L (zeroFieldExtra_rep L h) t := by
  unfold zeroField_W
  rw [← Finset.sum_fiberwise (Finset.univ.filter (· ∈ zeroField_cycles L))
    (zeroFieldExtra_wind L) fun c ↦ t ^ zeroField_wt c]
  exact Finset.sum_congr rfl fun h _ ↦ (zeroFieldExtra_Wsec_rep L hL h t).symm

/-- There are eight winding classes. -/
theorem zeroFieldExtra_card_classes : Fintype.card (Fin 3 → ZMod 2) = 8 := by
  simp [ZMod.card]

/-- The eight winding classes are distinct: `j_h` and `j_{h'}` are homologous iff `h = h'`,
`L ≥ 3`. -/
theorem zeroFieldExtra_rep_add_mem_iff (L : ℕ) [NeZero L] (hL : 3 ≤ L) (h h' : Fin 3 → ZMod 2) :
    zeroFieldExtra_rep L h + zeroFieldExtra_rep L h' ∈ zeroField_trivCycles L ↔ h = h' := by
  constructor
  · intro hm
    have hw := ((zeroFieldExtra_mem_triv_iff_wind L hL _).1 hm).2
    rw [zeroFieldExtra_wind_add L hL, zeroFieldExtra_wind_rep L hL,
      zeroFieldExtra_wind_rep L hL] at hw
    calc h = h + (h' + h') := by rw [zeroField_dim_add_self, add_zero]
      _ = (h + h') + h' := (add_assoc _ _ _).symm
      _ = h' := by rw [hw, zero_add]
  · rintro rfl
    rw [zeroField_dim_add_self]
    exact Submodule.zero_mem _

/-- **(per-sector bound, winding classes)** for every winding class `h` and `0 ≤ t ≤ 1`:
`0 ≤ W_h(t) ≤ W₀(t)`. -/
theorem zeroFieldExtra_sector_le (L : ℕ) [NeZero L] (h : Fin 3 → ZMod 2) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ zeroFieldExtra_Wsec L (zeroFieldExtra_rep L h) t ∧
      zeroFieldExtra_Wsec L (zeroFieldExtra_rep L h) t ≤ zeroField_W0 L t :=
  zeroFieldExtra_Wsec_le_W0 L _ ht0 ht1

/-! ### The frustrated gauge sectors (G1)–(G3) -/

/-- **(G1)** the frustrated plaquette gauge partition function with background `j`:
`Z_g^j(K*) = Σ_{a : plaquettes → F₂} exp(K* Σ_e (-1)^{j(e) + (∂₂ a)_e})`. For `j = 0` it is the
unfrustrated `zeroField_gaugeZ`. -/
def zeroFieldExtra_gaugeZ (L : ℕ) [NeZero L] (j : zeroField_EdgeVec L) (Kd : ℝ) : ℝ :=
  ∑ a : zeroField_Plaq L → ZMod 2, Real.exp (Kd * ∑ e : ↥(infraEdges L),
    (if (j + ∑ p, a p • zeroField_plaqVec L p) e = 0 then (1 : ℝ) else -1))

/-- Without background the frustrated gauge partition function is the unfrustrated one. -/
theorem zeroFieldExtra_gaugeZ_zero (L : ℕ) [NeZero L] (Kd : ℝ) :
    zeroFieldExtra_gaugeZ L 0 Kd = zeroField_gaugeZ L Kd := by
  simp only [zeroFieldExtra_gaugeZ, zeroField_gaugeZ, zero_add]

/-- **(G2), every sector, `L ≥ 3`.** `Z_g^h(K*) = 2^{N+2} e^{3NK*} W_h(t)` for
`K* = -(log t)/2` and every `t > 0` (every background `j`). -/
theorem zeroFieldExtra_gauge_eq_Wsec (L : ℕ) [NeZero L] (hL : 3 ≤ L) (j : zeroField_EdgeVec L)
    {t : ℝ} (ht0 : 0 < t) :
    zeroFieldExtra_gaugeZ L j (-(Real.log t) / 2) =
      2 ^ (L ^ 3 + 2) * Real.exp (3 * (L : ℝ) ^ 3 * (-(Real.log t) / 2)) *
        zeroFieldExtra_Wsec L j t := by
  have hE : (Fintype.card ↥(infraEdges L) : ℝ) = 3 * (L : ℝ) ^ 3 := by
    rw [Fintype.card_coe, zeroField_cyc_card_edges L hL]
    push_cast
    ring
  have h1 : zeroFieldExtra_gaugeZ L j (-(Real.log t) / 2) =
      ∑ a : zeroField_Plaq L → ZMod 2, Real.exp (3 * (L : ℝ) ^ 3 * (-(Real.log t) / 2)) *
        t ^ zeroField_wt (j + zeroField_cyc_bdry2 L a) := by
    unfold zeroFieldExtra_gaugeZ
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← hE]
    exact zeroField_cyc_gauge_weight (j + zeroField_cyc_bdry2 L a) ht0
  have hmaps : ∀ a ∈ (Finset.univ : Finset (zeroField_Plaq L → ZMod 2)),
      zeroField_cyc_bdry2 L a ∈ Finset.univ.filter (· ∈ zeroField_trivCycles L) :=
    fun a _ ↦ zeroField_cyc_bdry2_mem L a
  have h3 := Finset.sum_fiberwise_of_maps_to' hmaps fun c ↦ t ^ zeroField_wt (j + c)
  rw [h1, ← Finset.mul_sum, ← h3, zeroFieldExtra_Wsec]
  have h2 : ∀ c ∈ Finset.univ.filter (· ∈ zeroField_trivCycles L),
      ∑ a ∈ Finset.univ.filter (fun a : zeroField_Plaq L → ZMod 2 ↦
        zeroField_cyc_bdry2 L a = c), t ^ zeroField_wt (j + c) =
      2 ^ (L ^ 3 + 2) * t ^ zeroField_wt (c + j) := by
    intro c hc
    rw [Finset.sum_const, zeroFieldExtra_card_fiber L hL c (Finset.mem_filter.1 hc).2,
      nsmul_eq_mul, add_comm j c]
    norm_cast
  rw [Finset.sum_congr rfl h2, ← Finset.mul_sum]
  ring

/-- **(G3)** the Ising partition function as a sum over the eight frustrated gauge sectors: for
`K > 0`, `K* = -½ log tanh K` and `L ≥ 3`,
`Z_L(K) = ¼ [cosh K e^{-K*}]^{3N} Σ_{h ∈ F₂³} Z_g^h(K*)`. -/
theorem zeroFieldExtra_gauge_sum (L : ℕ) [NeZero L] (hL : 3 ≤ L) {K : ℝ} (hK : 0 < K) :
    zeroField_torusZ L K =
      1 / 4 * (Real.cosh K * Real.exp (-(-(Real.log (Real.tanh K)) / 2))) ^ (3 * L ^ 3) *
        ∑ h : Fin 3 → ZMod 2,
          zeroFieldExtra_gaugeZ L (zeroFieldExtra_rep L h) (-(Real.log (Real.tanh K)) / 2) := by
  have ht0 : 0 < Real.tanh K := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.2 hK) (Real.cosh_pos K)
  have hsum : ∑ h : Fin 3 → ZMod 2,
      zeroFieldExtra_gaugeZ L (zeroFieldExtra_rep L h) (-(Real.log (Real.tanh K)) / 2) =
      2 ^ (L ^ 3 + 2) * Real.exp (3 * (L : ℝ) ^ 3 * (-(Real.log (Real.tanh K)) / 2)) *
        zeroField_W L (Real.tanh K) := by
    rw [zeroFieldExtra_sector_decomposition L hL, Finset.mul_sum]
    exact Finset.sum_congr rfl fun h _ ↦ zeroFieldExtra_gauge_eq_Wsec L hL _ ht0
  have hexp : Real.exp (-(-(Real.log (Real.tanh K)) / 2)) ^ (3 * L ^ 3) *
      Real.exp (3 * (L : ℝ) ^ 3 * (-(Real.log (Real.tanh K)) / 2)) = 1 := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    convert Real.exp_zero using 2
    push_cast
    ring
  rw [hsum, zeroField_torusZ_eq_W L hL K, mul_pow]
  linear_combination (-(2 ^ (L ^ 3) * Real.cosh K ^ (3 * L ^ 3) *
    zeroField_W L (Real.tanh K))) * hexp

/-- The scalar factor of (G3): `cosh K e^{-K*} = √(sinh(2K)/2)` for `K > 0`,
`K* = -½ log tanh K`. -/
theorem zeroFieldExtra_gauge_factor {K : ℝ} (hK : 0 < K) :
    Real.cosh K * Real.exp (-(-(Real.log (Real.tanh K)) / 2)) =
      Real.sqrt (Real.sinh (2 * K) / 2) := by
  have hs : 0 < Real.sinh K := Real.sinh_pos_iff.2 hK
  have hc : 0 < Real.cosh K := Real.cosh_pos K
  have ht0 : 0 < Real.tanh K := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos hs hc
  have he : Real.exp (-(-(Real.log (Real.tanh K)) / 2)) ^ 2 = Real.tanh K := by
    rw [← Real.exp_natCast_mul]
    have : ((2 : ℕ) : ℝ) * -(-(Real.log (Real.tanh K)) / 2) = Real.log (Real.tanh K) := by
      push_cast
      ring
    rw [this, Real.exp_log ht0]
  have hsq : (Real.cosh K * Real.exp (-(-(Real.log (Real.tanh K)) / 2))) ^ 2 =
      Real.sinh (2 * K) / 2 := by
    rw [mul_pow, he, Real.sinh_two_mul, Real.tanh_eq_sinh_div_cosh]
    field_simp
  rw [← hsq]
  exact (Real.sqrt_sq (mul_pos hc (Real.exp_pos _)).le).symm

/-- The dual coupling `K* = -½ log tanh K` of `K > 0`: `K* > 0`, `e^{-2K*} = tanh K` and
`sinh(2K) sinh(2K*) = 1`. -/
theorem zeroFieldExtra_dual_coupling {K : ℝ} (hK : 0 < K) :
    0 < -(Real.log (Real.tanh K)) / 2 ∧
      Real.exp (-2 * (-(Real.log (Real.tanh K)) / 2)) = Real.tanh K ∧
      Real.sinh (2 * K) * Real.sinh (2 * (-(Real.log (Real.tanh K)) / 2)) = 1 := by
  have hs : 0 < Real.sinh K := Real.sinh_pos_iff.2 hK
  have hc : 0 < Real.cosh K := Real.cosh_pos K
  have ht0 : 0 < Real.tanh K := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos hs hc
  have hlog : Real.log (Real.tanh K) < 0 := Real.log_neg ht0 (Real.tanh_lt_one K)
  have hcs : Real.cosh K ^ 2 = Real.sinh K ^ 2 + 1 := Real.cosh_sq K
  refine ⟨by linarith, ?_, ?_⟩
  · rw [show -2 * (-(Real.log (Real.tanh K)) / 2) = Real.log (Real.tanh K) by ring,
      Real.exp_log ht0]
  · rw [Real.sinh_eq (2 * (-(Real.log (Real.tanh K)) / 2)),
      show 2 * (-(Real.log (Real.tanh K)) / 2) = -Real.log (Real.tanh K) by ring, neg_neg,
      Real.exp_neg, Real.exp_log ht0, Real.sinh_two_mul, Real.tanh_eq_sinh_div_cosh]
    field_simp
    linear_combination hcs

/-! ### The energy relation (G6) -/

/-- The bulk pressure `ψ_g(K*)` of the unfrustrated plaquette gauge model: the limit of
`N⁻¹ log Z_g⁰(K*)` along all tori `(ℤ/(L+1))³` (it exists for every `K* > 0`,
`zeroFieldExtra_gauge_duality`). -/
def zeroFieldExtra_gaugePressure (Kd : ℝ) : ℝ :=
  limUnder atTop fun L : ℕ ↦
    Real.log (zeroField_gaugeZ (L + 1) Kd) / ((L + 1 : ℕ) : ℝ) ^ 3

/-- **(G5)** in terms of the gauge pressure: `ψ(K) = (3/2) log(sinh(2K)/2) + ψ_g(K*)`,
`K* = -½ log tanh K`, `K > 0`. -/
theorem zeroFieldExtra_gaugePressure_eq {K : ℝ} (hK : 0 < K) :
    isoPressure K = 3 / 2 * Real.log (Real.sinh (2 * K) / 2) +
      zeroFieldExtra_gaugePressure (-(Real.log (Real.tanh K)) / 2) := by
  rw [zeroFieldExtra_gaugePressure, (zeroFieldExtra_gauge_duality hK).limUnder_eq]
  ring

/-- The dual coupling `K* = -½ log tanh K` has derivative `dK*/dK = -1/sinh(2K)`, `K > 0`. -/
theorem zeroFieldExtra_dual_hasDerivAt {K : ℝ} (hK : 0 < K) :
    HasDerivAt (fun K : ℝ ↦ -(Real.log (Real.tanh K)) / 2) (-(1 / Real.sinh (2 * K))) K := by
  have hs : 0 < Real.sinh K := Real.sinh_pos_iff.2 hK
  have hc : 0 < Real.cosh K := Real.cosh_pos K
  have ht0 : 0 < Real.tanh K := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos hs hc
  have h1 := (((zeroField_loop_hasDerivAt_tanh K).log ht0.ne').neg).div_const 2
  convert h1 using 1
  have hcs : Real.cosh K ^ 2 = Real.sinh K ^ 2 + 1 := Real.cosh_sq K
  rw [Real.sinh_two_mul, Real.tanh_eq_sinh_div_cosh]
  field_simp
  linear_combination hcs

/-- **(G6)** the energy relation at differentiability points: if `ψ` is differentiable at
`K > 0` and the gauge pressure `ψ_g` at `K* = -½ log tanh K`, then with `c_I = ψ'(K)/3` and
`c_g = ψ_g'(K*)/3`: `sinh(2K) c_I(K) + c_g(K*) = cosh(2K)`. -/
theorem zeroFieldExtra_gauge_energy {K : ℝ} (hK : 0 < K)
    (hd : DifferentiableAt ℝ isoPressure K)
    (hg : DifferentiableAt ℝ zeroFieldExtra_gaugePressure (-(Real.log (Real.tanh K)) / 2)) :
    Real.sinh (2 * K) * (deriv isoPressure K / 3) +
      deriv zeroFieldExtra_gaugePressure (-(Real.log (Real.tanh K)) / 2) / 3 =
        Real.cosh (2 * K) := by
  have hs2 : 0 < Real.sinh (2 * K) := Real.sinh_pos_iff.2 (by linarith)
  have hcomp := hg.hasDerivAt.comp K (zeroFieldExtra_dual_hasDerivAt hK)
  have hsinh : HasDerivAt (fun K : ℝ ↦ Real.sinh (2 * K)) (Real.cosh (2 * K) * (2 * 1)) K :=
    (Real.hasDerivAt_sinh (2 * K)).comp K ((hasDerivAt_id K).const_mul 2)
  have hlog := (((hsinh.div_const 2).log (div_pos hs2 two_pos).ne').const_mul (3 / 2 : ℝ))
  have hsum := hlog.add hcomp
  have heq : isoPressure =ᶠ[𝓝 K] ((fun K : ℝ ↦ 3 / 2 * Real.log (Real.sinh (2 * K) / 2)) +
      (zeroFieldExtra_gaugePressure ∘ fun K : ℝ ↦ -(Real.log (Real.tanh K)) / 2)) := by
    filter_upwards [Ioi_mem_nhds hK] with K' hK'
    exact zeroFieldExtra_gaugePressure_eq hK'
  have hu := hd.hasDerivAt.unique (hsum.congr_of_eventuallyEq heq)
  rw [hu]
  field_simp
  ring

/-! ### Reciprocity (ZF3) -/

/-- The all-ones edge vector is a cycle: every vertex of the torus has even degree six,
`L ≥ 3`. -/
theorem zeroFieldExtra_ones_mem_cycles (L : ℕ) [NeZero L] (hL : 3 ≤ L) :
    (fun _ ↦ 1 : zeroField_EdgeVec L) ∈ zeroField_cycles L := by
  rw [zeroFieldExtra_mem_cycles_iff L hL]
  funext v
  rw [zeroField_dim_bd_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  exact (by decide : (1 : ZMod 2) + 1 = 0)

/-- Complementation: `|c + 1| + |c| = |ι|` for a binary vector `c` on a finite index type. -/
theorem zeroFieldExtra_wt_add_ones {ι : Type*} [Fintype ι] (c : ι → ZMod 2) :
    zeroField_wt (c + fun _ ↦ 1) + zeroField_wt c = Fintype.card ι := by
  have hz : ∀ z : ZMod 2, z + 1 ≠ 0 ↔ ¬ z ≠ 0 := by decide
  have h1 : zeroField_wt (c + fun _ ↦ 1) = (Finset.univ.filter fun i ↦ ¬ c i ≠ 0).card := by
    unfold zeroField_wt
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply]
    exact hz (c i)
  rw [h1, zeroField_wt, add_comm, Finset.card_filter_add_card_filter_not, Finset.card_univ]

/-- **(ZF3)** reciprocity of the even-subgraph polynomial of the torus of side `L ≥ 3`:
`W(t) = t^{3N} W(1/t)` for `t ≠ 0`, `N = L³` (complementing an even edge set in the full edge
set preserves even degrees). -/
theorem zeroFieldExtra_W_reciprocal (L : ℕ) [NeZero L] (hL : 3 ≤ L) {t : ℝ} (ht : t ≠ 0) :
    zeroField_W L t = t ^ (3 * L ^ 3) * zeroField_W L t⁻¹ := by
  have hcard : Fintype.card ↥(infraEdges L) = 3 * L ^ 3 := by
    rw [Fintype.card_coe, zeroField_cyc_card_edges L hL]
  have hone := zeroFieldExtra_ones_mem_cycles L hL
  unfold zeroField_W
  rw [Finset.mul_sum]
  refine Finset.sum_equiv (Equiv.addRight (fun _ ↦ 1)) (fun c ↦ ?_) fun c _ ↦ ?_
  · rw [Finset.mem_filter, Finset.mem_filter, Equiv.coe_addRight]
    simp only [Finset.mem_univ, true_and]
    exact ((zeroField_cycles L).add_mem_iff_left hone).symm
  · rw [Equiv.coe_addRight, ← hcard, ← zeroFieldExtra_wt_add_ones c, pow_add, mul_right_comm,
      ← mul_pow, mul_inv_cancel₀ ht, one_pow, one_mul]

/-- The coefficient of `X^k` in the cycle polynomial is the number of cycles of weight `k`. -/
theorem zeroFieldExtra_Wpoly_coeff (L : ℕ) [NeZero L] (k : ℕ) :
    (zeroField_Wpoly L).coeff k =
      (((Finset.univ.filter (· ∈ zeroField_cycles L)).filter
        fun c ↦ zeroField_wt c = k).card : ℝ) := by
  rw [zeroField_Wpoly, Polynomial.finsetSum_coeff, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Polynomial.coeff_X_pow]
  by_cases h : zeroField_wt c = k
  · simp [h]
  · simp [h, Ne.symm h]

/-- **(ZF3, coefficients)** the coefficients of the cycle polynomial are palindromic:
`[X^{3N - k}] W = [X^k] W` for `k ≤ 3N`, `L ≥ 3`. -/
theorem zeroFieldExtra_Wpoly_coeff_symm (L : ℕ) [NeZero L] (hL : 3 ≤ L) {k : ℕ}
    (hk : k ≤ 3 * L ^ 3) :
    (zeroField_Wpoly L).coeff (3 * L ^ 3 - k) = (zeroField_Wpoly L).coeff k := by
  have hcard : Fintype.card ↥(infraEdges L) = 3 * L ^ 3 := by
    rw [Fintype.card_coe, zeroField_cyc_card_edges L hL]
  have hone := zeroFieldExtra_ones_mem_cycles L hL
  rw [zeroFieldExtra_Wpoly_coeff, zeroFieldExtra_Wpoly_coeff]
  congr 1
  refine Finset.card_bij' (fun c _ ↦ c + fun _ ↦ 1) (fun c _ ↦ c + fun _ ↦ 1) ?_ ?_ ?_ ?_
  · intro c hc
    rw [Finset.mem_filter, Finset.mem_filter] at hc ⊢
    have h := zeroFieldExtra_wt_add_ones c
    refine ⟨⟨Finset.mem_univ _, Submodule.add_mem _ hc.1.2 hone⟩, ?_⟩
    omega
  · intro c hc
    rw [Finset.mem_filter, Finset.mem_filter] at hc ⊢
    have h := zeroFieldExtra_wt_add_ones c
    refine ⟨⟨Finset.mem_univ _, Submodule.add_mem _ hc.1.2 hone⟩, ?_⟩
    omega
  · intro c _
    rw [add_assoc, zeroField_dim_add_self, add_zero]
  · intro c _
    rw [add_assoc, zeroField_dim_add_self, add_zero]

/-- A cycle has at most `3N` bonds. -/
theorem zeroFieldExtra_wt_le (L : ℕ) [NeZero L] (hL : 3 ≤ L) (c : zeroField_EdgeVec L) :
    zeroField_wt c ≤ 3 * L ^ 3 := by
  have hcard : Fintype.card ↥(infraEdges L) = 3 * L ^ 3 := by
    rw [Fintype.card_coe, zeroField_cyc_card_edges L hL]
  have h := zeroFieldExtra_wt_add_ones c
  omega

/-- **(ZF3, polynomial form)** the cycle polynomial of the torus of side `L ≥ 3` is its own
reflection in degree `3N`: `X^{3N} W(1/X) = W(X)`. -/
theorem zeroFieldExtra_Wpoly_reflect (L : ℕ) [NeZero L] (hL : 3 ≤ L) :
    (zeroField_Wpoly L).reflect (3 * L ^ 3) = zeroField_Wpoly L := by
  ext k
  rw [Polynomial.coeff_reflect]
  by_cases hk : k ≤ 3 * L ^ 3
  · rw [Polynomial.revAt_le hk, zeroFieldExtra_Wpoly_coeff_symm L hL hk]
  · have h : Polynomial.revAt (3 * L ^ 3) k = k := by
      rw [← Polynomial.revAtFun_eq, Polynomial.revAtFun]
      simp only [hk, ↓reduceIte]
    rw [h]

/-! ### Bipartite parity (ZF2) -/

/-- On an even torus every bond has exactly one even end. -/
theorem zeroFieldExtra_even_end (L : ℕ) [NeZero L] (hev : Even L) (e : ↥(infraEdges L)) :
    ((zeroField_evenSites L).filter fun v ↦ v ∈ (e : Sym2 (InfraSite L))).card = 1 := by
  obtain ⟨e, he⟩ := e
  obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 he
  have hiff := zeroField_dec_add_mem L hev p.1 p.2
  rw [Finset.card_eq_one]
  by_cases hx : p.1 ∈ zeroField_evenSites L
  · refine ⟨p.1, ?_⟩
    ext v
    simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨hv, rfl | rfl⟩
      · rfl
      · exact absurd hx (hiff.1 hv)
    · rintro rfl
      exact ⟨hx, Or.inl rfl⟩
  · refine ⟨p.1 + infraUnit L p.2, ?_⟩
    ext v
    simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨hv, rfl | rfl⟩
      · exact absurd hv hx
      · rfl
    · rintro rfl
      exact ⟨hiff.2 hx, Or.inr rfl⟩

/-- **(ZF2, parity)** on an even torus every cycle has an even number of bonds (sum the even
degrees over the even sublattice, which counts every bond exactly once). -/
theorem zeroFieldExtra_wt_even (L : ℕ) [NeZero L] (hev : Even L) {c : zeroField_EdgeVec L}
    (hc : c ∈ zeroField_cycles L) : Even (zeroField_wt c) := by
  have hdeg := (zeroField_cyc_mem_cycles_iff L c).1 hc
  have h2 : ∀ e : ↥(infraEdges L), ∑ v ∈ zeroField_evenSites L,
      (if v ∈ (e : Sym2 (InfraSite L)) then 1 else 0) = 1 := fun e ↦ by
    rw [← Finset.card_filter]
    exact zeroFieldExtra_even_end L hev e
  have hsum : zeroField_wt c = ∑ v ∈ zeroField_evenSites L,
      ((Finset.univ.filter fun e : ↥(infraEdges L) ↦ c e ≠ 0).filter
        fun e : ↥(infraEdges L) ↦ v ∈ (e : Sym2 (InfraSite L))).card := by
    calc zeroField_wt c
        = ∑ _e ∈ Finset.univ.filter (fun e : ↥(infraEdges L) ↦ c e ≠ 0), 1 := by
          rw [zeroField_wt, Finset.sum_const, smul_eq_mul, mul_one]
      _ = ∑ e ∈ Finset.univ.filter (fun e : ↥(infraEdges L) ↦ c e ≠ 0),
            ∑ v ∈ zeroField_evenSites L, (if v ∈ (e : Sym2 (InfraSite L)) then 1 else 0) :=
          Finset.sum_congr rfl fun e _ ↦ (h2 e).symm
      _ = ∑ v ∈ zeroField_evenSites L,
            ∑ e ∈ Finset.univ.filter (fun e : ↥(infraEdges L) ↦ c e ≠ 0),
              (if v ∈ (e : Sym2 (InfraSite L)) then 1 else 0) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun v _ ↦ (Finset.card_filter _ _).symm
  rw [hsum]
  exact Finset.even_sum _ fun v _ ↦ hdeg v

/-- The polynomial `Q_L = Σ_{c ∈ C} X^{|c|/2}` of (ZF2): `W(t) = Q_L(t²)` on even tori. -/
def zeroFieldExtra_Qpoly (L : ℕ) [NeZero L] : ℝ[X] :=
  ∑ c ∈ Finset.univ.filter (· ∈ zeroField_cycles L), Polynomial.X ^ (zeroField_wt c / 2)

/-- **(ZF2)** `W(t) = Q_L(t²)` on an even torus. -/
theorem zeroFieldExtra_W_eq_Q (L : ℕ) [NeZero L] (hev : Even L) (t : ℝ) :
    zeroField_W L t = (zeroFieldExtra_Qpoly L).eval (t ^ 2) := by
  rw [zeroFieldExtra_Qpoly, Polynomial.eval_finsetSum, zeroField_W]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  obtain ⟨m, hm⟩ := zeroFieldExtra_wt_even L hev (Finset.mem_filter.1 hc).2
  rw [Polynomial.eval_pow, Polynomial.eval_X, ← pow_mul, hm]
  congr 1
  omega

/-- **(ZF2, pressure)** `p_L(K) = log 2 + 3 log cosh K + N⁻¹ log Q_L(y)`, `y = tanh² K`, on an
even torus of side `L ≥ 3`. -/
theorem zeroFieldExtra_pressure_eq_Q (L : ℕ) [NeZero L] (hL : 3 ≤ L) (hev : Even L) (K : ℝ) :
    Real.log (zeroField_torusZ L K) / (L : ℝ) ^ 3 =
      Real.log 2 + 3 * Real.log (Real.cosh K) +
        Real.log ((zeroFieldExtra_Qpoly L).eval (Real.tanh K ^ 2)) / (L : ℝ) ^ 3 := by
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [zeroField_loop_log_eq L hL K, zeroField_loop_eval, zeroFieldExtra_W_eq_Q L hev]
  field_simp

/-- On an even torus the cycle enumerator is an even function. -/
theorem zeroFieldExtra_W_neg (L : ℕ) [NeZero L] (hev : Even L) (t : ℝ) :
    zeroField_W L (-t) = zeroField_W L t := by
  rw [zeroFieldExtra_W_eq_Q L hev, zeroFieldExtra_W_eq_Q L hev, neg_sq]

/-- On an even torus of side `L ≥ 3` the partition function is even in the coupling:
`Z_L(-K) = Z_L(K)` (sublattice spin flip). -/
theorem zeroFieldExtra_torusZ_neg (L : ℕ) [NeZero L] (hL : 3 ≤ L) (hev : Even L) (K : ℝ) :
    zeroField_torusZ L (-K) = zeroField_torusZ L K := by
  rw [zeroField_torusZ_eq_W L hL, zeroField_torusZ_eq_W L hL, Real.cosh_neg, Real.tanh_neg,
    zeroFieldExtra_W_neg L hev]

/-- **(ZF3 for `Q_L`)** `Q_L(y) = y^{3N/2} Q_L(1/y)` for `y ≠ 0` on an even torus of side
`L ≥ 3`. -/
theorem zeroFieldExtra_Q_reciprocal (L : ℕ) [NeZero L] (hL : 3 ≤ L) (hev : Even L) {y : ℝ}
    (hy : y ≠ 0) :
    (zeroFieldExtra_Qpoly L).eval y =
      y ^ (3 * L ^ 3 / 2) * (zeroFieldExtra_Qpoly L).eval y⁻¹ := by
  have hcard : Fintype.card ↥(infraEdges L) = 3 * L ^ 3 := by
    rw [Fintype.card_coe, zeroField_cyc_card_edges L hL]
  have hone := zeroFieldExtra_ones_mem_cycles L hL
  simp only [zeroFieldExtra_Qpoly, Polynomial.eval_finsetSum, Polynomial.eval_pow,
    Polynomial.eval_X]
  rw [Finset.mul_sum]
  refine Finset.sum_equiv (Equiv.addRight (fun _ ↦ 1)) (fun c ↦ ?_) fun c hc ↦ ?_
  · rw [Finset.mem_filter, Finset.mem_filter, Equiv.coe_addRight]
    simp only [Finset.mem_univ, true_and]
    exact ((zeroField_cycles L).add_mem_iff_left hone).symm
  · have hc' := (Finset.mem_filter.1 hc).2
    obtain ⟨m, hm⟩ := zeroFieldExtra_wt_even L hev hc'
    obtain ⟨m', hm'⟩ := zeroFieldExtra_wt_even L hev (Submodule.add_mem _ hc' hone)
    have hsum := zeroFieldExtra_wt_add_ones c
    have hexp : 3 * L ^ 3 / 2 =
        zeroField_wt (c + fun _ ↦ 1) / 2 + zeroField_wt c / 2 := by omega
    rw [Equiv.coe_addRight, hexp, pow_add, mul_right_comm, ← mul_pow, mul_inv_cancel₀ hy,
      one_pow, one_mul]

end

end Ising3D
