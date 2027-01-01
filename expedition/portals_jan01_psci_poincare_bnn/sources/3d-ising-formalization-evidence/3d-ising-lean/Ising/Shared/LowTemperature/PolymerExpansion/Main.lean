import Ising.Shared.LowTemperature.PolymerExpansion.Polymer
import Ising.Shared.LowTemperature.PolymerExpansion.MayerLT
import Ising.Shared.LowTemperature.PolymerExpansion.Group
import Ising.Shared.LowTemperature.PolymerExpansion.KP
import Ising.Shared.LowTemperature.PolymerExpansion.KPCluster
import Ising.Shared.LowTemperature.PolymerExpansion.Contour
import Ising.Shared.LowTemperature.PolymerExpansion.Filling
import Ising.Shared.LowTemperature.PolymerExpansion.Count
import Ising.Shared.LowTemperature.PolymerExpansion.Branch

/-!
# The low-temperature section, audit part QL: final statements

One final statement per entry of the third audit of `manuscript/ising_obstructions_combined.tex`
assigned to part QL (the low-temperature section, l.1107-1303), plus the full pressure on local
logarithm branches. Hand-off: `IsingNonDFinite_data/evidence/audit3_2026_12_01/HANDOFF_QL.md`.

| entry | tex lines | statement | status |
|---|---|---|---|
| PM1 | 1107-1111 | `combQL_main_PM1` | proved |
| MAY | 1113-1127 | `combQL_main_MAY` | depends on `combQL_mayer` (via `combQL_mayer_exp`) |
| COp3 | 1140-1151 | `combQL_main_COp3` | placements proved; grouping `combQL_grouped` open |
| KP | 1246-1255 | `combQL_main_KP`, `combQL_main_KP_cluster` | bound proved; expansion open |
| CT2 | 1261 | `combQL_main_CT2` | proved |
| CT3 | 1263-1267 | `combQL_main_CT3` | proved |
| CT4 | 1269-1273 | `combQL_main_CT4` | proved |
| CT5 | 1275-1281 | `combQL_main_CT5` | proved |
| full pressure | 1297-1303 | `combQL_main_fullPressure` | proved |

The entry SM (the displayed coefficients `A_2, A_3, A_4`, `lt:eq:small`) is outside the data
boundary of the project and is not stated.
-/

set_option autoImplicit false

open Filter Topology

namespace Ising3D

/-- **Audit entry PM1** (tex l.1107-1111). Every minus set `S ⊆ Λ_L` decomposes uniquely into
pairwise compatible connected components (the map to the family of components is a bijection
onto the families of pairwise compatible polymers of `Λ_L`), the boundary counts add, and `Ξ_L`
is exactly the hard-core polymer partition polynomial. -/
theorem combQL_main_PM1 (L : ℕ) :
    Set.BijOn (magGermComps blockRed_cubicGraph) ((lowT_cube L).powerset : Set (Finset Site))
        (combQL_gasFam combQL_inc (combQL_polymers L) : Set (Finset (Finset Site))) ∧
      (∀ S : Finset Site,
        lowT_A S = ∑ γ ∈ magGermComps blockRed_cubicGraph S, lowT_A γ ∧
        lowT_B S = ∑ γ ∈ magGermComps blockRed_cubicGraph S, lowT_B γ) ∧
      lowT_Xi L = combQL_gasXi combQL_inc combQL_polyWeight (combQL_polymers L) :=
  ⟨combQL_polymer_bijOn L, fun S ↦ ⟨(combQL_decomposition S).2.2.2.1,
    (combQL_decomposition S).2.2.2.2.1⟩, combQL_Xi_eq_polymerGas L⟩

/-- **Audit entry MAY** (tex l.1113-1127, `lt:eq:mayer`). The formal connected-graph identity:
the coefficient of `Q^a V^m` in `log Ξ_L` is `Σ_{1 ≤ n ≤ m/2} (1/n!) Σ φ(γ_1, …, γ_n)` over the
ordered `n`-tuples of polymers of `Λ_L` with `Σ A(γ_i) = a`, `Σ B(γ_i) = m`; `φ(γ_1) = 1`; and
since `B(γ) ≥ 2` the `n`-th term has no coefficient at `V^m` for `m < 2n`, so every fixed `V`
coefficient involves finitely many tuple lengths. (The first clause is `combQL_mayer`.) -/
theorem combQL_main_MAY (L : ℕ) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (lowT_logXi L) =
        ∑ n ∈ Finset.Icc 1 (e 1 / 2), combQL_mayerTerm L n e ∧
      (∀ γ : Fin 1 → Finset Site, combQL_ursell combQL_inc γ = 1) ∧
      ∀ n : ℕ, e 1 < 2 * n → combQL_mayerTerm L n e = 0 :=
  ⟨combQL_mayer L e, combQL_ursell_one combQL_inc, fun _ h ↦ combQL_mayerTerm_eq_zero h⟩

/-- **Audit entry COp3** (tex l.1140-1151). The exact placement count of a translation class
is `N_L = (L - s_x)₊ (L - s_y)₊ (L - s_z)₊`; the coefficient of `Q^a V^m` in `log Ξ_L` is
`Σ_C N_L(C) φ(C)/n(C)!` over the translation classes of tuples of polymers with exponent
`(a, m)`; and `N_L(C)/L³ → 1`. (The second clause is `combQL_grouped`.) -/
theorem combQL_main_COp3 (L : ℕ) (e : Fin 2 →₀ ℕ) :
    (∀ U : Finset Site, U.Nonempty →
        {a : Site | U.image (· + a) ⊆ lowT_cube L}.ncard = combQL_placeCount U L) ∧
      MvPowerSeries.coeff e (lowT_logXi L) =
        ∑ n ∈ Finset.Icc 1 (e 1 / 2), ∑ γ ∈ combQL_classes n e,
          (combQL_placeCount (Finset.univ.biUnion γ) L : ℚ) *
            ((combQL_ursell combQL_inc γ : ℚ) / n.factorial) ∧
      ∀ U : Finset Site,
        Tendsto (fun L : ℕ ↦ (combQL_placeCount U L : ℝ) / (L : ℝ) ^ 3) atTop (𝓝 1) :=
  ⟨fun U hU ↦ combQL_place_exact U hU L, combQL_grouped L e, combQL_tendsto_placeCount⟩

open Classical in
/-- **Audit entry KP** (tex l.1246-1255, `lt:eq:kp`, `lt:eq:logbound`), the part used by the
paper. For a finite set of polymers with a symmetric incompatibility relation including each
polymer with itself, the criterion `Σ_{γ' ≁ γ} |w(γ')| e^{a(γ')} ≤ a(γ)` implies that the
partition function does not vanish and has a logarithm `g` with
`|g| ≤ Σ_γ |w(γ)| e^{a(γ)}`. -/
theorem combQL_main_KP {P : Type*} {inc : P → P → Prop} (w : P → ℂ) (a : P → ℝ)
    (Λ : Finset P) (hs : ∀ γ ∈ Λ, ∀ γ' ∈ Λ, inc γ γ' → inc γ' γ) (hr : ∀ γ ∈ Λ, inc γ γ)
    (hkp : ∀ γ ∈ Λ, ∑ γ' ∈ Λ.filter (fun γ' ↦ inc γ γ'), ‖w γ'‖ * Real.exp (a γ') ≤ a γ) :
    combQL_gasXi inc w Λ ≠ 0 ∧ ∃ g : ℂ, Complex.exp g = combQL_gasXi inc w Λ ∧
      ‖g‖ ≤ ∑ γ ∈ Λ, ‖w γ‖ * Real.exp (a γ) :=
  combQL_kp_logbound w a Λ hs hr hkp

open Classical in
/-- **Audit entry KP, the cited theorem** (tex l.1246-1255; Ueltschi, Theorem 1, hard-core
case, finite polymer set): under `lt:eq:kp` the connected expansion of the logarithm converges
absolutely and exponentiates to the partition function, the pinned-cluster bound holds, and the
sum of the expansion satisfies `lt:eq:logbound`. (This is `combQL_kp_cluster`.) -/
theorem combQL_main_KP_cluster {P : Type*} {inc : P → P → Prop} (w : P → ℂ) (a : P → ℝ)
    (Λ : Finset P) (hs : ∀ γ ∈ Λ, ∀ γ' ∈ Λ, inc γ γ' → inc γ' γ) (hr : ∀ γ ∈ Λ, inc γ γ)
    (hkp : ∀ γ ∈ Λ, ∑ γ' ∈ Λ.filter (fun γ' ↦ inc γ γ'), ‖w γ'‖ * Real.exp (a γ') ≤ a γ) :
    Summable (combQL_clusterAbs inc (fun γ ↦ ‖w γ‖) Λ) ∧
      Complex.exp (∑' n : ℕ, combQL_clusterTerm inc w Λ n) = combQL_gasXi inc w Λ ∧
      (∀ γ₁ ∈ Λ, Summable (combQL_pinnedAbs inc (fun γ ↦ ‖w γ‖) Λ γ₁) ∧
        ∑' n : ℕ, combQL_pinnedAbs inc (fun γ ↦ ‖w γ‖) Λ γ₁ n ≤ Real.exp (a γ₁)) ∧
      ‖∑' n : ℕ, combQL_clusterTerm inc w Λ n‖ ≤ ∑ γ ∈ Λ, ‖w γ‖ * Real.exp (a γ) :=
  combQL_kp_cluster w a Λ hs hr hkp

/-- **Audit entry CT2** (tex l.1261). The map sending `S ⊆ Λ_L` to the vertex-connected
components of its complete dual boundary is a bijection onto the families of pairwise
vertex-disjoint contours with fillings in `Λ_L`, where a contour of `Λ_L` is a set of
plaquettes which is connected for vertex adjacency, satisfies the even-edge condition and is
the complete boundary of a subset of `Λ_L`. -/
theorem combQL_main_CT2 (L : ℕ) :
    Set.BijOn (fun S ↦ magGermComps combQL_plaqGraph (combQL_bdry S))
        ((lowT_cube L).powerset : Set (Finset Site))
        (combQL_gasFam combQL_touch (combQL_contours L) :
          Set (Finset (Finset (Site × Fin 3)))) ∧
      ∀ γ : Finset (Site × Fin 3), γ ∈ combQL_contours L ↔
        combQL_isContour γ ∧ ∃ T ⊆ lowT_cube L, combQL_bdry T = γ :=
  ⟨combQL_contour_bijOn L, fun _ ↦ combQL_mem_contours⟩

/-- **Audit entry CT3** (tex l.1263-1267). `Ξ_L` is exactly the hard-core gas of the contours
of `Λ_L`, incompatible when they share a dual vertex, with activity
`w(γ) = Q^{n_x/2} V^{(n_y + n_z)/2}`; every contour is the complete boundary of a unique finite
set of sites and each `n_i(γ)` is even; and on `|Q|, |V| ≤ ρ` the modulus of the activity of a
contour is at most `ρ^{n/2}`. -/
theorem combQL_main_CT3 (L : ℕ) :
    lowT_Xi L = combQL_gasXi combQL_touch combQL_contourWeight (combQL_contours L) ∧
      (∀ γ : Finset (Site × Fin 3), combQL_isContour γ →
        (∃! T : Finset Site, combQL_bdry T = γ) ∧ ∀ i : Fin 3, Even (combQL_dirCount i γ)) ∧
      ∀ (q u : ℂ) (ρ : ℝ), ‖q‖ ≤ ρ → ‖u‖ ≤ ρ → ∀ γ : Finset (Site × Fin 3),
        combQL_isContour γ → ‖combQL_contourAct q u γ‖ ≤ ρ ^ (γ.card / 2) :=
  ⟨combQL_Xi_eq_contourGas L,
    fun _ hγ ↦ ⟨combQL_contour_filling hγ, combQL_isContour_dirCount_even hγ⟩,
    fun _ _ _ hq hu _ hγ ↦ combQL_norm_contourAct_le_of_isContour hq hu hγ⟩

open Classical in
/-- **Audit entry CT4** (tex l.1269-1273). A dual vertex meets twelve plaquettes; at most `48`
plaquettes, including itself, share a dual vertex with a fixed plaquette; the number of
vertex-connected sets of `n` plaquettes containing a given one is at most
`48^{2(n-1)} = 2304^{n-1}`. -/
theorem combQL_main_CT4 :
    (∀ c : Site, (combQL_plaqsAt c).card = 12) ∧
      (∀ b : Site × Fin 3, b ∈ combQL_nbrs b ∧ (combQL_nbrs b).card ≤ 48) ∧
      ∀ (b : Site × Fin 3) (n : ℕ) (A : Finset (Finset (Site × Fin 3))),
        (∀ γ ∈ A, b ∈ γ ∧ γ.card = n ∧
          (combQL_plaqGraph.induce (γ : Set (Site × Fin 3))).Connected) →
        A.card ≤ 48 ^ (2 * (n - 1)) ∧ 48 ^ (2 * (n - 1)) = 2304 ^ (n - 1) :=
  ⟨combQL_card_plaqsAt, fun b ↦ ⟨combQL_self_mem_nbrs b, combQL_card_nbrs_le b⟩,
    combQL_card_animals_le⟩

open Classical in
/-- **Audit entry CT5** (tex l.1275-1281). With `a(γ) = n(γ)`, `s(γ) = ρ^{n/2} e^n` and
`t = e² √ρ`: `e² > 7`, `e^{10} > 7⁵ > 2352`; for `ρ ≤ e^{-24}`, `t ≤ e^{-10} < 1/2352` and, for
every finite set `γ` of plaquettes and every box,
`Σ_{γ' ≁ γ} s(γ') e^{a(γ')} ≤ 48 n(γ) t/(1 - 2304 t) ≤ n(γ)`; hence `lt:eq:kp` holds for the
actual complex activities, and `Ξ_L(q, u) ≠ 0` with a logarithm bounded by
`Σ_γ |w(γ)| e^{n(γ)}` on `|q|, |u| ≤ e^{-24}`. -/
theorem combQL_main_CT5 (L : ℕ) :
    ((7 : ℝ) < Real.exp 2 ∧ (7 : ℝ) ^ 5 < Real.exp 10 ∧ (2352 : ℝ) < 7 ^ 5) ∧
      (∀ ρ : ℝ, ρ ≤ Real.exp (-24) →
        Real.exp 2 * Real.sqrt ρ ≤ Real.exp (-10) ∧ Real.exp (-10) < 1 / 2352) ∧
      (∀ (γ : Finset (Site × Fin 3)) (ρ : ℝ), ρ ≤ Real.exp (-24) →
        ∑ γ' ∈ (combQL_contours L).filter (fun γ' ↦ combQL_touch γ γ'),
            Real.sqrt ρ ^ γ'.card * Real.exp γ'.card * Real.exp γ'.card ≤
          48 * γ.card *
            (Real.exp 2 * Real.sqrt ρ / (1 - 2304 * (Real.exp 2 * Real.sqrt ρ))) ∧
        48 * γ.card * (Real.exp 2 * Real.sqrt ρ / (1 - 2304 * (Real.exp 2 * Real.sqrt ρ))) ≤
          γ.card) ∧
      (∀ (γ : Finset (Site × Fin 3)) (q u : ℂ) (ρ : ℝ), ‖q‖ ≤ ρ → ‖u‖ ≤ ρ →
        ρ ≤ Real.exp (-24) →
        ∑ γ' ∈ (combQL_contours L).filter (fun γ' ↦ combQL_touch γ γ'),
          ‖combQL_contourAct q u γ'‖ * Real.exp γ'.card ≤ γ.card) ∧
      ∀ q u : ℂ, ‖q‖ ≤ Real.exp (-24) → ‖u‖ ≤ Real.exp (-24) →
        MvPolynomial.aeval ![q, u] (lowT_Xi L) ≠ 0 ∧
          ∃ g : ℂ, Complex.exp g = MvPolynomial.aeval ![q, u] (lowT_Xi L) ∧
            ‖g‖ ≤ ∑ γ ∈ combQL_contours L, ‖combQL_contourAct q u γ‖ * Real.exp γ.card :=
  ⟨⟨combQL_exp_two_gt, combQL_exp_ten_gt⟩, fun _ hρ ↦ combQL_t_le hρ,
    fun γ _ hρ ↦ combQL_kp_majorant L γ hρ,
    fun γ _ _ _ hq hu hρ ↦ combQL_kp_contour L γ hq hu hρ,
    fun _ _ hq hu ↦ combQL_contour_logbound L hq hu⟩

/-- **The full pressure and partition function, tex formulation** (tex l.1297-1303 with
`lt:cor:thermo`): on every nonempty open subset `U` of the punctured polydisc
`0 < |Q|, |V| < e^{-24}`, for all local logarithm branches `ℓ_Q`, `ℓ_V` on `U`, neither
`𝒫_LT = -¼ ℓ_Q - ½ ℓ_V + 𝓕_LT` nor `𝒵_LT = Q^{-1/4} V^{-1/2} 𝒢_LT` (compatible branch)
satisfies an algebraic differential equation in `V` over `ℂ(Q, V)` on `U`, for `δ = V ∂_V` or
`∂_V`, and neither is D-finite in `V`. -/
theorem combQL_main_fullPressure {U : Set (ℂ × ℂ)} (hU : IsOpen U) (hne : U.Nonempty)
    {lQ lV : ℂ × ℂ → ℂ} (hsub : U ⊆ combQL_punctured lowTA_rho)
    (hb : combQL_IsLogBranch U lQ lV) :
    (¬ lowTX_ADEuOnSet (combQL_pressure lQ lV) U ∧
      ¬ lowTX_ADEuOnSet (combQL_partitionZ lQ lV) U ∧
      ¬ combR_ADEuOrdOnSet (combQL_pressure lQ lV) U ∧
      ¬ combR_ADEuOrdOnSet (combQL_partitionZ lQ lV) U) ∧
    (¬ combR_DFiniteuOnSet (combQL_pressure lQ lV) U ∧
      ¬ combR_DFiniteuOrdOnSet (combQL_pressure lQ lV) U ∧
      ¬ combR_DFiniteuOnSet (combQL_partitionZ lQ lV) U ∧
      ¬ combR_DFiniteuOrdOnSet (combQL_partitionZ lQ lV) U) :=
  ⟨combQL_branch_main hU hne hsub hb, combQL_branch_not_DFinite hU hne hsub hb⟩

end Ising3D
