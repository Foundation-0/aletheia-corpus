import Ising.PaperII.Moments.Tori.Main
import Ising.PaperII.MagneticField.Transforms.Main
import Ising.PaperII.MagneticField.Correlations.Main

/-!
# Stage ExAQ (capstone): the objects of the statements are those of the paper

`manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex` ("On the exact solution
of the three-dimensional Ising model"). The capstone statements are written with the frozen
definitions of the earlier stages: the moment polynomials `q_m = exAE_q m`, `C_n = exAE_C n`,
`B_n = exAE_B n`, the thermodynamic measure `ν_K = exAG_nu K`, the pressures `isoPressure K`,
`pressure (fun _ ↦ K) h`, the magnetization `exAG_mag` and `spontaneousMagnetization`. Some of
these are defined through objects of the library (convention E4, E6 of the stage plan) and not by
the constructions of the paper. `exAQ_objects` collects, in one statement, the theorems of the
stages ExAE, ExAG, ExAH, ExAI which say that they ARE the objects constructed in the paper
(tex 519-560, 639-655, 814-827). It introduces no definition.
-/

open Filter Topology MeasureTheory Polynomial

open scoped ENNReal PowerSeries

set_option autoImplicit false

namespace Ising3D

/-- **The objects of the capstone statements are those of the paper.**

* **`q_m`** (ons:power-sums), (ons:local-moment), tex 534-549. (1) For `m ≥ 1` and every torus
  of side `L ≥ 2m`, the normalised inverse power sum in polynomial form,
  `q_{L,m} = -[t^m] t ∂_t Q_L^mag/(N_L Q_L^mag)` (`exAH_qL L m`), is the integer polynomial
  `exAE_q m`: "for `m` fixed, it stabilizes to an integer polynomial `q_m(y)`". (2) For
  `1 ≤ m ≤ n`, every finite `V ⊆ ℤ³` containing the graph-distance ball of radius `n - 1`
  about `o` gives `q_m = -[t^m] Q_{V,o}^mag/Q_V^mag` in `ℤ[y]`.
* **`C_n`, `B_n`** (ons:moment-poly), (ons:Bn-def), tex 555-568. (3) `exAE_C n` is
  `½ binom(2n, n) + Σ_{m=1}^{n} binom(2n, n+m) q_m`, the half central binomial coefficient being
  an integer for `n ≥ 1`; (4) for `n ≥ 1`, `exAE_B n` is the only polynomial `P` with
  `C_n = (1 - y)^n P`.
* **The second route** (tex 524, 814-827: "the two routes recover the same polynomials").
  (5) For `n ≥ 1` the stable coefficient `D_n = [ξ^n] D` of the transformed density
  (field:D-transform) (`exAI_D n`, the image of `[ξ^n] D_L` for every torus of side `L ≥ 2n`)
  is `C_n`.
* **`ν_K`**, tex 554, 639-644. (6) The folded empirical measure of the torus zeros is
  `ν_{L,K} = N_L⁻¹ Σ_j δ_{λ(ζ_{L,j})}`, and for `K ≥ 0` these measures converge weakly to
  `exAG_nu K` along every sequence of sides tending to infinity.
* **The pressures** (tex 519-524, 646-651). (7) `ψ₃(K) = ψ₃(K, 0)`; for all real `K`, `h` the
  torus pressures `L⁻³ log Z_{T_L}(K, h)` converge to `ψ₃(K, h) = pressure (fun _ ↦ K) h`
  (which is defined as the limit over free-boundary boxes).
* **The magnetizations** (tex 652-655). (8) `m(K, h) = exAG_mag K h` is the derivative of
  `h ↦ ψ₃(K, h)`, a genuine derivative for `K ≥ 0`, `h > 0`; `m_+(K)` is the right derivative at
  `h = 0`, and it is the magnetization of the plus state (the infimum over `M` of the
  plus-boundary magnetizations `⟨σ_0⟩⁺` at the origin of the boxes `cube M`).

Sources: `exAH_main_J33`, `exAH_main_J34`, `exAE_main_J35`, `exAE_B_unique`, `exAI_Dtransform`,
`exAH_main_J43`, `exAH_main_J45`, `exAG_main_J46`. -/
theorem exAQ_objects :
    ((∀ (m L : ℕ) [NeZero L], 1 ≤ m → 2 * m ≤ L →
        exAH_qL L m = (exAE_q m).map (Int.castRingHom ℚ)) ∧
      ∀ n m : ℕ, 1 ≤ m → m ≤ n → ∀ (V : Finset Site) (o : Site), exAH_ball o (n - 1) ⊆ V →
        -PowerSeries.coeff m ((exAH_QVo V o : (ℤ[X])⟦X⟧) *
          PowerSeries.invOfUnit (exAH_QV V : (ℤ[X])⟦X⟧) 1) = exAE_q m) ∧
    ((∀ n : ℕ, exAE_C n = C ((Nat.centralBinom n / 2 : ℕ) : ℤ) +
        ∑ m ∈ Finset.Icc 1 n, C ((Nat.choose (2 * n) (n + m) : ℕ) : ℤ) * exAE_q m) ∧
      (∀ n : ℕ, 1 ≤ n → 2 ∣ Nat.centralBinom n) ∧
      ∀ n : ℕ, 1 ≤ n → ∀ P : ℤ[X], exAE_C n = (1 - X) ^ n * P → P = exAE_B n) ∧
    (∀ n : ℕ, 1 ≤ n →
      (∀ (L : ℕ) [NeZero L], 2 * n ≤ L →
        (exAI_D n).map (Int.castRingHom ℚ) = PowerSeries.coeff n (exAI_DL L)) ∧
      exAI_D n = exAE_C n) ∧
    ((∀ (L : ℕ) [NeZero L] (K : ℝ), ((exAH_nuLP L K : ProbabilityMeasure ℝ) : Measure ℝ) =
        ((L : ℝ≥0∞) ^ 3)⁻¹ • ((exAH_zeros L K).map fun ζ ↦ Measure.dirac (exAH_fold ζ)).sum) ∧
      ∀ (K : ℝ) (hK : 0 ≤ K),
        ((exAH_nuP K hK : ProbabilityMeasure ℝ) : Measure ℝ) = exAG_nu K ∧
        ∀ (ℓ : ℕ → ℕ) [∀ j, NeZero (ℓ j)], Tendsto ℓ atTop atTop →
          Tendsto (fun j ↦ exAH_nuLP (ℓ j) K) atTop (𝓝 (exAH_nuP K hK))) ∧
    ((∀ K : ℝ, isoPressure K = pressure (fun _ ↦ K) 0) ∧
      ∀ K h : ℝ, Tendsto (fun L : ℕ ↦
          Real.log (exAH_Z (L + 1) K h) / ((L + 1 : ℕ) : ℝ) ^ 3) atTop
        (𝓝 (pressure (fun _ ↦ K) h))) ∧
    ((∀ K h : ℝ, exAG_mag K h = deriv (fun h : ℝ ↦ pressure (fun _ ↦ K) h) h) ∧
      ∀ K : ℝ, 0 ≤ K →
        (∀ h : ℝ, 0 < h →
          HasDerivAt (fun h : ℝ ↦ pressure (fun _ ↦ K) h) (exAG_mag K h) h) ∧
        HasDerivWithinAt (fun h : ℝ ↦ pressure (fun _ ↦ K) h) (spontaneousMagnetization K)
          (Set.Ici 0) 0 ∧
        spontaneousMagnetization K = ⨅ M, adcsPlusMag K M) := by
  refine ⟨⟨fun m L _ hm hL ↦ exAH_main_J33.2.1 m L hm hL,
      fun n m hm hmn V o hV ↦ exAH_main_J34.2.1 n m hm hmn V o hV⟩,
    ⟨fun _ ↦ rfl, exAE_centralBinom_even, exAE_B_unique⟩,
    fun n hn ↦ ⟨fun L _ hL ↦ (exAI_Dtransform.2.1 n hn).1 L hL, exAI_Dtransform.2.2.1 n hn⟩,
    ⟨fun _ _ _ ↦ rfl, fun K hK ↦ ⟨rfl, fun ℓ _ hℓ ↦ (exAH_main_J43 K hK).2.1 ℓ hℓ⟩⟩,
    ⟨fun _ ↦ rfl, fun K h ↦ exAH_torus_field_pressure K h⟩,
    fun _ _ ↦ rfl, fun K hK ↦ ?_⟩
  obtain ⟨h1, -, -, -, -, h6, h7⟩ := exAG_main_J46 K hK
  exact ⟨fun h hh ↦ (h1 h hh).2.1, h6, h7⟩

end Ising3D
