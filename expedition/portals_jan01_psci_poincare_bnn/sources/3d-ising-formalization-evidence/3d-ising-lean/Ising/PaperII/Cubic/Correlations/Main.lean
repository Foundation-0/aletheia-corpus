import Ising.PaperII.Cubic.Correlations.Euler
import Ising.PaperII.Cubic.Correlations.Planar

/-!
# Stage AC: torus stabilisation and locality of formal correlations (entry points)

`manuscript/cubic_ising_ams.tex`, tex 320-417, 2777-2783 and 3823-3843. One entry point per
inventory entry of the stage, and the bridges to the library:

* `cubAC_I13_torus_stabilisation` (I13): Lemma 2.6, the torus identity
  `L^{-d} log P_{T_L}(t) ≡ Φ_d(t) mod 𝔪^{N+1}` for `L ≥ 3`, `L > 2N`, and its Euler form
  `E_n = L^{-3} [zⁿ] z P_{T_L}'(z)/P_{T_L}(z)` for `L ≥ 3`, `L > 2n`;
* `cubAC_I14_correlation_locality` (I14): Lemma 2.7, stabilisation of the coefficients of
  `C_G(S)` and the order bound `ord_t C_d({u, v}; t) ≥ ‖u - v‖₁`;
* `cubAC_I15_planar_two_point` (I15): `C_2(r; b, c)` and the coefficientwise finiteness of sums
  over `r ∈ ℤ²`;
* `cubAC_I75_bulk_torus` (I75): eq. `(mod:eq-bulk-torus)`, `E_n ∈ ℤ` and the Euler form;
* `cubAC_I97_infinite_plane` (I97): stabilisation of rectangle correlations to the infinite-plane
  correlations `C_2(S; b, c)` and the bound `|S_ℓ(F_j)| ≤ |F_j| ≤ 2m` on planar source sets;
* `cubAC_bridges`: `P_{T_L}(z) = torusHtPoly L`, the sharp torus coefficient identity
  (`|α| < L`), translation invariance of `C_d(S; t)`, the quotient form
  `C_G(S; t) P_G(t) = N_G(S; t)`, and `C_2({u, v}) = C_2(v - u)`.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open PowerSeries

/-- **I13 — Lemma 2.6 (`lem:locality-torus`, tex 320-371).** For every dimension `d ≥ 1` (the
paper takes `d ∈ {2, 3}`), `N ∈ ℕ` and `L ≥ 3` with `L > 2N`,
`L^{-d} log P_{T_L}(t) ≡ Φ_d(t) mod 𝔪^{N+1}`, i.e. the difference has total order at least `N + 1`
(`cubAB_IsOTot`, the paper's congruence modulo total degree). In dimension three, for every
`n ∈ ℕ` and `L ≥ 3` with `L > 2n`, `E_n = L^{-3} [zⁿ] z P_{T_L}'(z) / P_{T_L}(z)`, where
`P_{T_L}(z) = cubAC_torusSeries 3 L` is the isotropic specialisation. The proof only needs
`N < L` (`cubAC_torus_stab`, `cubAC_coeff_logTorus_eq`). -/
theorem cubAC_I13_torus_stabilisation :
    (∀ (d : ℕ) [NeZero d] (N L : ℕ) [NeZero L], 3 ≤ L → 2 * N < L →
      cubAB_IsOTot (((L : ℚ) ^ d)⁻¹ • cubAC_logTorus d L - cubAB_Phi d) (N + 1)) ∧
    (∀ (n L : ℕ) [NeZero L], 3 ≤ L → 2 * n < L →
      cubAB_E n = ((L : ℚ) ^ 3)⁻¹ * coeff n
        (X * derivative (cubAC_torusSeries 3 L) * (cubAC_torusSeries 3 L)⁻¹)) := by
  refine ⟨fun d _ N L _ hL hN ↦ ?_, fun n L _ hL hn ↦ cubAC_euler hL n hn⟩
  rw [cubAB_isOTot_iff]
  intro α hα
  rw [map_sub, cubAC_torus_stab hL (N := N) (by omega) α (by omega), sub_self]

/-- **I14 — Lemma 2.7 (`lem:correlation-locality`, tex 373-408).** Fix `d ≥ 1` and a finite
source set `S ⊂ ℤ^d`.
1. The coefficients of total edge degree at most `N` of `C_G(S; x)` are unchanged when the finite
   induced subgraph `G ⊆ 𝕃_d` (vertex set `W`) is enlarged to `G'` (vertex set `W' ⊇ W`), once `W`
   contains the lattice distance-`N` neighbourhood of `S`.
2. They define the integer formal series `C_d(S; t) ∈ ℤ[[t]]` (`cubAC_corr`): for every such `G`,
   the coefficients of total degree at most `N` of `C_G(S; t)` are those of `C_d(S; t)`.
3. For distinct `u, v`, `ord_t C_d({u, v}; t) ≥ ‖u - v‖₁`. -/
theorem cubAC_I14_correlation_locality (d : ℕ) [NeZero d] (S : Finset (Fin d → ℤ)) :
    (∀ (N : ℕ) (W W' : Finset (Fin d → ℤ)), cubAC_ball d N S ⊆ W → W ⊆ W' →
      ∀ m : Sym2 (Fin d → ℤ) →₀ ℕ, m.degree ≤ N →
        MvPowerSeries.coeff m (cubAA_C (cubAC_indEdges d W) S) =
          MvPowerSeries.coeff m (cubAA_C (cubAC_indEdges d W') S)) ∧
    (∀ (N : ℕ) (W : Finset (Fin d → ℤ)), cubAC_ball d N S ⊆ W →
      ∀ α : Fin d →₀ ℕ, α.degree ≤ N →
        MvPowerSeries.coeff α (cubAC_corrE d (cubAC_indEdges d W) S) =
          MvPowerSeries.coeff α (cubAC_corr d S)) ∧
    (∀ u v : Fin d → ℤ, u ≠ v →
      ((cubAC_l1 (u - v) : ℕ) : ℕ∞) ≤ (cubAC_corr d {u, v}).order) :=
  ⟨fun _ _ _ hW hWW _ hm ↦ cubAC_coeff_C_stable hW hWW hm,
    fun _ _ hW _ hα ↦ cubAC_coeff_corrE_eq_corr hW hα,
    fun u v _ ↦ cubAC_order_corr_pair u v⟩

/-- **I15 — definition after Lemma 2.7 (tex 410-417).** `C_2(r; b, c) = C_2({0, r}; b, c)` for
`r ≠ 0` and `C_2(0; b, c) = 1`; sums over `r ∈ ℤ²` of these correlations (and of their powers
`C_2(r)^k`, `k ≥ 1`) are coefficientwise finite. -/
theorem cubAC_I15_planar_two_point :
    (∀ r : Fin 2 → ℤ, r ≠ 0 → cubAC_C2 r = cubAC_corr 2 {0, r}) ∧ cubAC_C2 0 = 1 ∧
    (∀ (α : Fin 2 →₀ ℕ) (k : ℕ), 1 ≤ k →
      {r : Fin 2 → ℤ | MvPowerSeries.coeff α (cubAC_C2 r ^ k) ≠ 0}.Finite) :=
  ⟨fun _ hr ↦ cubAC_C2_of_ne_zero hr, cubAC_C2_zero, fun α _ hk ↦ cubAC_C2_pow_finite α hk⟩

/-- **I75 — Section 14, eq. `(mod:eq-bulk-torus)` (tex 2777-2783).** `E_n ∈ ℤ` for every `n`, and
`E_n = L^{-3} [zⁿ] z P_L^{per}'(z) / P_L^{per}(z)` for `L > 2n`, `L ≥ 3`. -/
theorem cubAC_I75_bulk_torus (n : ℕ) :
    (∃ k : ℤ, cubAB_E n = k) ∧
    ∀ (L : ℕ) [NeZero L], 3 ≤ L → 2 * n < L →
      cubAB_E n = ((L : ℚ) ^ 3)⁻¹ * coeff n
        (X * derivative (cubAC_torusSeries 3 L) * (cubAC_torusSeries 3 L)⁻¹) :=
  ⟨cubAB_E_int n, fun _ _ hL hn ↦ cubAC_euler hL n hn⟩

/-- **I97 — remark closing Section 18 (tex 3823-3843).** (1) Infinite-plane correlations: if a
planar rectangle `C_ℓ` contains the lattice distance-`N` neighbourhood of a finite source set `S`,
the coefficients of total degree at most `N` of `C_{C_ℓ}(S; b, c)` are those of `C_2(S; b, c)`.
(2) For the coefficient of `a^{2m}` of the ordered-subset logarithm, every planar source set has
`|S_ℓ(F_j)| ≤ |F_j| ≤ 2m`, where an interplane edge set `F` is encoded by the pairs `(ℓ, u)` of its
edges `{(ℓ, u), (ℓ + 1, u)}` and `S_ℓ(F) = F_{ℓ-1} △ F_ℓ` (`cubAC_srcSet`). -/
theorem cubAC_I97_infinite_plane :
    (∀ (S : Finset (Fin 2 → ℤ)) (N : ℕ) (ℓ : Fin 2 → ℕ), cubAC_ball 2 N S ⊆ cubAB_box 2 ℓ →
      ∀ α : Fin 2 →₀ ℕ, α.degree ≤ N →
        MvPowerSeries.coeff α (cubAC_corrE 2 (cubAB_boxEdges 2 ℓ) S) =
          MvPowerSeries.coeff α (cubAC_corr 2 S)) ∧
    (∀ {V : Type*} [DecidableEq V] {k m : ℕ} (F : Fin k → Finset (ℕ × V)),
      ∑ j, (F j).card = 2 * m → ∀ (j : Fin k) (ℓ : ℕ),
        (cubAC_srcSet (F j) ℓ).card ≤ (F j).card ∧ (F j).card ≤ 2 * m) :=
  ⟨fun _ _ _ h _ hα ↦ cubAC_coeff_rect_eq_corr h hα,
    fun F hF j ℓ ↦ cubAC_card_srcSet_le_two_mul F hF j ℓ⟩

/-- **Bridges and supplements.** (1) For `d = 3` the isotropic torus polynomial `P_{T_L}(z)` is
the library's `torusHtPoly L`, and as a rational series `torusHtGraphSeries (infraEdges L)`.
(2) Sharp torus identity: `[t^α] log P_{T_L}(t) = L^d [t^α] Φ_d(t)` for `L ≥ 3`, `|α| < L`.
(3) Translation invariance `C_d(S + w; t) = C_d(S; t)`. (4) Quotient form
`C_G(S; t) · P_G(t) = N_G(S; t)` for every finite lattice graph. (5) `C_2({u, v}) = C_2(v - u)`
for `u ≠ v`. -/
theorem cubAC_bridges :
    (∀ (L : ℕ) [NeZero L], cubAC_torusIso 3 L = torusHtPoly L) ∧
    (∀ (L : ℕ) [NeZero L], cubAC_torusSeries 3 L = torusHtGraphSeries (infraEdges L)) ∧
    (∀ (d : ℕ) [NeZero d] (L : ℕ) [NeZero L], 3 ≤ L → ∀ α : Fin d →₀ ℕ, α.degree < L →
      MvPowerSeries.coeff α (cubAC_logTorus d L) =
        (L : ℚ) ^ d * MvPowerSeries.coeff α (cubAB_Phi d)) ∧
    (∀ (d : ℕ) [NeZero d] (S : Finset (Fin d → ℤ)) (w : Fin d → ℤ),
      cubAC_corr d (S.image (· + w)) = cubAC_corr d S) ∧
    (∀ (d : ℕ) [NeZero d] (E : Finset (Sym2 (Fin d → ℤ))) (S : Finset (Fin d → ℤ)),
      cubAC_corrE d E S *
          ((MvPolynomial.rename cubAB_dir (cubAA_P E) : MvPolynomial (Fin d) ℤ) :
            MvPowerSeries (Fin d) ℤ) =
        ((MvPolynomial.rename cubAB_dir (cubAA_N E S) : MvPolynomial (Fin d) ℤ) :
          MvPowerSeries (Fin d) ℤ)) ∧
    (∀ u v : Fin 2 → ℤ, u ≠ v → cubAC_corr 2 {u, v} = cubAC_C2 (v - u)) :=
  ⟨cubAC_torusIso_three, cubAC_torusSeries_three,
    fun _ _ _ _ hL α hα ↦ cubAC_coeff_logTorus_eq hL α hα, fun _ _ S w ↦ cubAC_corr_translate S w,
    fun _ _ E S ↦ cubAC_corrE_mul_P E S, fun _ _ huv ↦ cubAC_corr_pair_eq_C2 huv⟩

end

end Ising3D
