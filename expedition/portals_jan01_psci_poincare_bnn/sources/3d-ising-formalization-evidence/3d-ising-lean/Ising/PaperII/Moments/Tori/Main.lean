import Ising.PaperII.Moments.Tori.FieldPressure

/-!
# Stage ExAH: the tori in a field in the low-temperature variables (entry points)

One entry point per inventory entry of the stage, for
`manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex` ("On the exact
solution of the three-dimensional Ising model").

| Entry | tex | Paper label | Entry point |
|---|---|---|---|
| J31 | 527-532 | (ons:field-partition) | `exAH_main_J31` |
| J32 | 533 | monic, reciprocal, Yang–Lee circle | `exAH_main_J32` |
| J33 | 534-538 | (ons:power-sums), torus stabilisation | `exAH_main_J33` |
| J34 | 540-549 | (ons:root-polynomial), (ons:local-moment) | `exAH_main_J34` |
| J35 | 551-557 | (ons:fold), (ons:moment-power), torus part | `exAH_main_J35` |
| J43 | 639-644 | weak limits of `ν_{L,K}` | `exAH_main_J43` |
| J45 | 646-651 | weak convergence suffices; periodic = open pressure in a field | `exAH_main_J45` |
| J68 | 801-805 | down-spin density `ρ_L` | `exAH_main_J68` |
| J100 | 3910-3916 | (ons:fold-product) | `exAH_main_J100` |

Conventions: `y = e^{-4K} = exAE_y K`, `t = e^{-2h}`; the torus `T_L` is `InfraSite L` with the
`3 L³` bonds `(x, i)`; `q_m = exAE_q m` and `C_n = exAE_C n` are the frozen definitions of
stage ExAE; `ν_K = exAH_nu K` is the image of the Lee–Yang measure of the library under the fold
map (the plan's `exAG_nu`).
-/

open Polynomial MeasureTheory Filter Topology
open scoped PowerSeries

set_option autoImplicit false

namespace Ising3D

noncomputable section

/-- **J31, (ons:field-partition), tex 527-532.** On the torus `T_L`, `L ≥ 1`:
(i) the number of disagreeing bonds of the configuration with down-spin set `S` is
`6|S| - 2e(S)`;
(ii) `Z_{T_L}(K, h) = e^{(3K + h) N_L} Q_L^mag(y, t)` with `y = e^{-4K}`, `t = e^{-2h}`,
`N_L = L³`, for all real `K`, `h`;
(iii) for `L ≥ 3` the partition function is the library's `quickSb_Z` of the torus graph
`infraEdges L`. -/
theorem exAH_main_J31 (L : ℕ) [NeZero L] :
    (∀ S : Finset (InfraSite L),
      ((Finset.univ : Finset (InfraSite L × Fin 3)).filter
          fun b ↦ ¬(b.1 ∈ S ↔ b.1 + infraUnit L b.2 ∈ S)).card +
        2 * (exAH_torusBonds L S).card = 6 * S.card) ∧
    (∀ K h : ℝ, exAH_Z L K h =
      Real.exp ((3 * K + h) * (L : ℝ) ^ 3) * (exAH_QR L K).eval (Real.exp (-2 * h))) ∧
    (3 ≤ L → ∀ K h : ℝ, exAH_Z L K h =
      quickSb_Z (Finset.univ : Finset (InfraSite L)) (infraEdges L) id
        (fun _ ↦ K) (fun _ ↦ h)) :=
  ⟨exAH_cut_card L, exAH_field_partition L, fun hL ↦ exAH_Z_eq_quickSb L hL⟩

/-- **J32, tex 533.** "The polynomial `Q_L^mag` is monic and reciprocal in `t`, with constant
term one, by spin reversal. The Yang–Lee circle theorem puts its zeros on the unit circle for
`0 < y ≤ 1`": (i) monic of degree `N_L`; (ii) reciprocal; (iii) constant term one; (iv) for
`K ≥ 0` all `N_L` zeros of `Q_L^mag(e^{-4K}, ·)` have modulus one; (v) for `L ≥ 3` this
polynomial is the library's lattice-gas polynomial of the torus graph. -/
theorem exAH_main_J32 (L : ℕ) [NeZero L] :
    ((exAH_Q L).Monic ∧ (exAH_Q L).natDegree = L ^ 3) ∧
    (exAH_Q L).reflect (L ^ 3) = exAH_Q L ∧
    (exAH_Q L).coeff 0 = 1 ∧
    (∀ K : ℝ, 0 ≤ K → Multiset.card (exAH_zeros L K) = L ^ 3 ∧
      ∀ z ∈ exAH_zeros L K, ‖z‖ = 1) ∧
    (3 ≤ L → ∀ K : ℝ, exAH_QR L K = anisoBS_graphPoly (infraEdges L) (fun _ ↦ K)) :=
  ⟨⟨exAH_Q_monic L, exAH_Q_natDegree L⟩, exAH_Q_reflect L, exAH_Q_coeff_zero L,
    fun K hK ↦ ⟨exAH_zeros_card L K, exAH_zeros_norm L K hK⟩,
    fun hL K ↦ exAH_QR_eq_graphPoly L hL K⟩

/-- **J33, (ons:power-sums), tex 534-538.** (i) For `K ≥ 0` and `m ≥ 1` the inverse power sums
of the zeros are the values of the polynomials `q_{L,m}`:
`Σ_j ζ_{L,j}^{-m} = N_L q_{L,m}(e^{-4K})`, with
`q_{L,m} = -[t^m] t ∂_t Q_L^mag / (N_L Q_L^mag)`;
(ii) **stabilisation**: for `m ≥ 1` and `L ≥ 2m`, `q_{L,m}` is the integer polynomial `q_m`;
(iii) `deg q_m ≤ 3m`. -/
theorem exAH_main_J33 :
    (∀ (L : ℕ) [NeZero L] (K : ℝ), 0 ≤ K → ∀ m : ℕ, 1 ≤ m →
      ((exAH_zeros L K).map fun ζ ↦ (ζ⁻¹) ^ m).sum =
        (((L : ℝ) ^ 3 * aeval (exAE_y K) (exAH_qL L m) : ℝ) : ℂ)) ∧
    (∀ (m L : ℕ) [NeZero L], 1 ≤ m → 2 * m ≤ L →
      exAH_qL L m = (exAE_q m).map (Int.castRingHom ℚ)) ∧
    (∀ m : ℕ, (exAE_q m).natDegree ≤ 3 * m) :=
  ⟨fun L _ K hK m hm ↦ exAH_power_sums L K hK m hm,
    fun m L _ hm hL ↦ exAH_torus_stab m L hm hL, exAH_q_natDegree_le⟩

/-- **J34, (ons:root-polynomial), (ons:local-moment), tex 540-549.** (i) Locality: if `V' ⊆ V`
contains the part of `V` in the graph-distance ball of radius `m - 1` about `o`, the rooted
ratios `Q_{V,o}^mag / Q_V^mag` and `Q_{V',o}^mag / Q_{V'}^mag` agree through order `t^m`;
(ii) **the rooted ball formula**: for `1 ≤ m ≤ n` and every finite `V ⊆ ℤ³` containing the ball
of radius `n - 1` about `o`, `q_m = -[t^m] Q_{V,o}^mag / Q_V^mag` in `ℤ[y]`, the quotient being
computed in `(ℤ[y])⟦t⟧` (one ball of radius `n - 1` serves all `m ≤ n`; no division by the
volume);
(iii) `deg q_m ≤ 3m`. -/
theorem exAH_main_J34 :
    (∀ (V V' : Finset Site) (o : Site) (m : ℕ), V' ⊆ V → V ∩ exAH_ball o (m - 1) ⊆ V' →
      ∀ k ≤ m, PowerSeries.coeff k (exAH_rootedRatio V o) =
        PowerSeries.coeff k (exAH_rootedRatio V' o)) ∧
    (∀ (n m : ℕ), 1 ≤ m → m ≤ n → ∀ (V : Finset Site) (o : Site), exAH_ball o (n - 1) ⊆ V →
      -PowerSeries.coeff m ((exAH_QVo V o : (ℤ[X])⟦X⟧) *
        PowerSeries.invOfUnit (exAH_QV V : (ℤ[X])⟦X⟧) 1) = exAE_q m) ∧
    (∀ m : ℕ, (exAE_q m).natDegree ≤ 3 * m) :=
  ⟨fun V V' o m hVV hball k hk ↦ exAH_rootedRatio_local V V' o m hVV hball k hk,
    fun n m hm hmn V o hV ↦ exAH_rooted_of_le n m hm hmn V o hV, exAH_q_natDegree_le⟩

/-- **J35 (torus part), (ons:fold), (ons:moment-power), (ons:moment-poly), tex 551-557.**
(i) The fold `λ = cos²(θ/2)` of the zero `e^{iθ}` is `(1 + Re e^{iθ})/2`;
(ii) for `K ≥ 0`, `ν_{L,K}` is a probability measure carried by `[0, 1]`;
(iii) for `K ≥ 0` and `L ≥ 2n`:
`4^n ∫ λ^n dν_{L,K} = binom(2n, n) + 2 Σ_{m=1}^n binom(2n, n+m) q_m(y)`;
(iv) for `n ≥ 1` this is `2 C_n(y)`. -/
theorem exAH_main_J35 :
    (∀ θ : ℝ, exAH_fold (Complex.exp (θ * Complex.I)) = Real.cos (θ / 2) ^ 2) ∧
    (∀ (L : ℕ) [NeZero L] (K : ℝ), 0 ≤ K →
      IsProbabilityMeasure (exAH_nuL L K) ∧ exAH_nuL L K (Set.Icc 0 1)ᶜ = 0) ∧
    (∀ (L : ℕ) [NeZero L] (K : ℝ), 0 ≤ K → ∀ n : ℕ, 2 * n ≤ L →
      (4 : ℝ) ^ n * ∫ t, t ^ n ∂(exAH_nuL L K) =
        (Nat.centralBinom n : ℝ) + 2 * ∑ m ∈ Finset.Icc 1 n,
          (Nat.choose (2 * n) (n + m) : ℝ) * aeval (exAE_y K) (exAE_q m)) ∧
    (∀ (L : ℕ) [NeZero L] (K : ℝ), 0 ≤ K → ∀ n : ℕ, 1 ≤ n → 2 * n ≤ L →
      (4 : ℝ) ^ n * ∫ t, t ^ n ∂(exAH_nuL L K) = 2 * aeval (exAE_y K) (exAE_C n)) :=
  ⟨exAH_fold_exp,
    fun L _ K hK ↦ ⟨exAH_nuL_isProbabilityMeasure L K, exAH_nuL_support L K hK⟩,
    fun L _ K hK n hL ↦ exAH_moment_power L K hK n hL,
    fun L _ K hK n hn hL ↦ exAH_moment_poly L K hK n hn hL⟩

/-- **J43 (torus weak convergence), tex 639-644.** For every `K ≥ 0`:
(i) `ν_K` is a probability measure carried by `[0, 1]`;
(ii) the folded torus measures converge weakly to `ν_K` along every sequence of sides tending to
infinity (in particular along all tori and along the even tori);
(iii) every subsequential weak limit of the torus measures is `ν_K`;
(iv) `∫ λ^n dν_K = 2 C_n(y) / 4^n` for `n ≥ 1`;
(v) `ν_K` is the only probability measure on `[0, 1]` with these moments. -/
theorem exAH_main_J43 (K : ℝ) (hK : 0 ≤ K) :
    (IsProbabilityMeasure (exAH_nu K) ∧ exAH_nu K (Set.Icc 0 1)ᶜ = 0) ∧
    (∀ (ℓ : ℕ → ℕ) [∀ j, NeZero (ℓ j)], Tendsto ℓ atTop atTop →
      Tendsto (fun j ↦ exAH_nuLP (ℓ j) K) atTop (𝓝 (exAH_nuP K hK))) ∧
    (∀ (ℓ : ℕ → ℕ) [∀ j, NeZero (ℓ j)], Tendsto ℓ atTop atTop →
      ∀ ν : ProbabilityMeasure ℝ,
        Tendsto (fun j ↦ exAH_nuLP (ℓ j) K) atTop (𝓝 ν) → ν = exAH_nuP K hK) ∧
    (∀ n : ℕ, 1 ≤ n → ∫ t, t ^ n ∂(exAH_nu K) = 2 * aeval (exAE_y K) (exAE_C n) / 4 ^ n) ∧
    (∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], ν (Set.Icc 0 1)ᶜ = 0 →
      (∀ n : ℕ, 1 ≤ n → ∫ t, t ^ n ∂ν = 2 * aeval (exAE_y K) (exAE_C n) / 4 ^ n) →
      ν = exAH_nu K) := by
  refine ⟨⟨exAH_nu_isProbabilityMeasure K hK, exAH_nu_support K⟩,
    fun ℓ _ hℓ ↦ exAH_nu_tendsto_seq K hK ℓ hℓ,
    fun ℓ _ hℓ ν h ↦ exAH_nu_limit_unique K hK ℓ hℓ ν h,
    fun n hn ↦ exAH_nu_moment_C K hK n hn, fun ν _ hν hmom ↦ ?_⟩
  refine exAH_nu_eq_of_moments K hK ν hν fun n hn ↦ ?_
  rw [hmom n hn, ← exAH_two_mul_C K n hn]
  field_simp

/-- **J45, tex 646-651.** "For `h > 0` the integrand is continuous and bounded on `[0,1]`, so
weak convergence suffices. The same surface-to-volume argument identifies the periodic and
open-boundary bulk pressures in a uniform field." For all real `K`, `h`:
(i) `|log Z_{T_L}(K, h) - log Z_{[0,L)³}(K, h)| ≤ 3 |K| L²` for `L ≥ 3`;
(ii) `L^{-3} log Z_{T_L}(K, h) → ψ₃(K, h)` along all tori, and (iii) along the even tori;
and for `K ≥ 0`, `h ≠ 0`:
(iv) on even tori the finite-volume pressure is
`3K + log(2 cosh h) + ½ ∫ log(1 - λ sech² h) dν_{L,K}`;
(v) `∫ log(1 - λ sech² h) dν_{L,K} → ∫ log(1 - λ sech² h) dν_K` along every sequence of sides
tending to infinity;
(vi) hence (ons:field-pressure):
`ψ₃(K, h) = 3K + log(2 cosh h) + ½ ∫ log(1 - λ sech² h) dν_K`. -/
theorem exAH_main_J45 (K h : ℝ) :
    (∀ (L : ℕ) [NeZero L], 3 ≤ L →
      |Real.log (exAH_Z L K h) - Real.log (partitionFn (box fun _ ↦ L) (fun _ ↦ K) h)| ≤
        |K| * (3 * (L : ℝ) ^ 2)) ∧
    Tendsto (fun L : ℕ ↦ Real.log (exAH_Z (L + 1) K h) / ((L + 1 : ℕ) : ℝ) ^ 3) atTop
      (𝓝 (pressure (fun _ ↦ K) h)) ∧
    Tendsto (fun m : ℕ ↦ Real.log (exAH_Z (2 * m + 4) K h) / ((2 * m + 4 : ℕ) : ℝ) ^ 3) atTop
      (𝓝 (pressure (fun _ ↦ K) h)) ∧
    (0 ≤ K → h ≠ 0 →
      (∀ (L : ℕ) [NeZero L], Even L →
        Real.log (exAH_Z L K h) / (L : ℝ) ^ 3 = 3 * K + Real.log (2 * Real.cosh h) +
          (1 / 2) * ∫ t, Real.log (1 - t / Real.cosh h ^ 2) ∂(exAH_nuL L K)) ∧
      (∀ (ℓ : ℕ → ℕ) [∀ j, NeZero (ℓ j)], Tendsto ℓ atTop atTop →
        Tendsto (fun j ↦ ∫ t, Real.log (1 - t / Real.cosh h ^ 2) ∂(exAH_nuL (ℓ j) K)) atTop
          (𝓝 (∫ t, Real.log (1 - t / Real.cosh h ^ 2) ∂(exAH_nu K)))) ∧
      pressure (fun _ ↦ K) h = 3 * K + Real.log (2 * Real.cosh h) +
        (1 / 2) * ∫ t, Real.log (1 - t / Real.cosh h ^ 2) ∂(exAH_nu K)) :=
  ⟨fun L _ hL ↦ exAH_torus_log_sub_le L hL K h, exAH_torus_field_pressure K h,
    exAH_torus_field_pressure_even K h,
    fun hK hh ↦ ⟨fun L _ hL ↦ exAH_torus_pressure_fold L hL K hK h hh,
      fun ℓ _ hℓ ↦ exAH_log_integral_tendsto K hK h hh ℓ hℓ, exAH_field_pressure K hK h hh⟩⟩

/-- **J68, tex 801-805.** The down-spin density `ρ_L = (ζ/N) ∂_ζ log Q_L^mag`:
(i) `N ρ_L Q_L = ζ ∂_ζ Q_L`;
(ii) `[ζ^m] ρ_L = -q_{L,m}` for every `m`;
(iii) for `m ≥ 1` and `L ≥ 2m`, odd `L` included, the stabilised coefficient is `-q_m`, of
`y`-degree at most `3m`. -/
theorem exAH_main_J68 (L : ℕ) [NeZero L] :
    ((L ^ 3 : ℕ) : (ℚ[X])⟦X⟧) * (exAH_rhoL L * exAH_Qser L) =
      PowerSeries.X * d⁄dX (exAH_Qser L) ∧
    (∀ m : ℕ, PowerSeries.coeff m (exAH_rhoL L) = -exAH_qL L m) ∧
    (∀ m : ℕ, 1 ≤ m → 2 * m ≤ L →
      PowerSeries.coeff m (exAH_rhoL L) = -(exAE_q m).map (Int.castRingHom ℚ) ∧
        (PowerSeries.coeff m (exAH_rhoL L)).natDegree ≤ 3 * m) :=
  ⟨exAH_rhoL_mul L, exAH_rhoL_coeff L, fun m hm hL ↦ exAH_rho_stab m L hm hL⟩

/-- **J100, (ons:fold-product), tex 3910-3916.** (i) For every `L`, `W_L ∈ (ℤ[y])[s]` has degree
at most `N_L/2`, constant term one and `Q_L^mag = Σ_j [s^j] W_L t^j (1 + t)^{N_L - 2j}`;
(ii) for even `L` and `K ≥ 0` there are `N_L/2` numbers `λ_{L,j} ∈ [0, 1]` with
`W_L(y, s) = Π_j (1 - 4 λ_{L,j} s)`, `Q_L^mag(y, t) = Π_j ((1 + t)² - 4 λ_{L,j} t)`, the folded
zeros being the `λ_{L,j}`, each twice, and `Σ_j (4 λ_{L,j})^n = N_L C_n(y)` for `1 ≤ n`,
`2n ≤ L`. -/
theorem exAH_main_J100 (L : ℕ) [NeZero L] :
    ((exAH_W L).natDegree ≤ L ^ 3 / 2 ∧ (exAH_W L).coeff 0 = 1 ∧
      exAH_Q L = ∑ j ∈ Finset.range (L ^ 3 / 2 + 1),
        C ((exAH_W L).coeff j) * X ^ j * (1 + X) ^ (L ^ 3 - 2 * j)) ∧
    (Even L → ∀ K : ℝ, 0 ≤ K →
      ∃ Λ : Multiset ℝ, Multiset.card Λ = L ^ 3 / 2 ∧ (∀ l ∈ Λ, 0 ≤ l ∧ l ≤ 1) ∧
        (exAH_W L).map (eval₂RingHom (Int.castRingHom ℝ) (exAE_y K)) =
          (Λ.map fun l ↦ (1 - C (4 * l) * X : ℝ[X])).prod ∧
        exAH_QR L K = (Λ.map fun l ↦ ((1 + X) ^ 2 - C (4 * l) * X : ℝ[X])).prod ∧
        (exAH_zeros L K).map exAH_fold = Λ + Λ ∧
        ∀ n : ℕ, 1 ≤ n → 2 * n ≤ L →
          (Λ.map fun l ↦ (4 * l) ^ n).sum = (L : ℝ) ^ 3 * aeval (exAE_y K) (exAE_C n)) := by
  refine ⟨exAH_W_spec L, fun hL K hK ↦ ?_⟩
  obtain ⟨Λ, h1, h2, h3, h4, h5⟩ := exAH_fold_product L hL K hK
  exact ⟨Λ, h1, h2, h3, h4, h5, fun n hn hLn ↦ exAH_fold_power_sum L K hK Λ h5 n hn hLn⟩

end

end Ising3D
