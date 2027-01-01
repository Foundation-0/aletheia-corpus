import Ising.PaperII.Cubic.Derivatives.Derivatives

/-!
# Stage AH: derivative enclosures for the real pressure (entry points)

`manuscript/cubic_ising_ams.tex`, Section 9 (`bulk:derivatives`, tex 1763-1923). One entry point
per inventory entry:

* `cubAH_I48_parity_pressure` (I48, tex 1766-1782): directional parity of `P^□_L`, the cube
  partition function is unchanged by reversing couplings, and
  `p₃(K) = log 2 + Σ_i log cosh K_i + φ₃(|tanh K|)` is the thermodynamic limit for every real `K`;
* `cubAH_I49_enclosure` (I49, tex 1783-1815): `p_L^- ≤ p₃ ≤ p_L^+` and `0 ≤ ε_L ≤ C_*/L`;
* `cubAH_I50_derivative_enclosure` (I50, Theorem 9.1, tex 1817-1923): finite-volume and
  infinite-volume convexity, the coordinate Lipschitz bound, existence of the one-sided partial
  derivatives, the enclosure `d^-_{L,h} ≤ ∂_i^- p₃ ≤ ∂_i^+ p₃ ≤ d^+_{L,h}`, the secant error
  `≤ 4 C_*/(L h)` and the convergence of the outer bounds when `h_L → 0`, `L h_L → ∞`.

The definitions are in `CubAHDefs.lean`.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open Finset Filter Topology

/-- **I48** (tex 1766-1782). (1) The open-cube polynomial `P^□_L` is even in each directional
activity: `P^□_L(…, -t_i, …) = P^□_L(t)` in `ℤ[t₁, t₂, t₃]`; (2) equivalently every monomial
`t^d` of `P^□_L` has all exponents `d_i` even; (3) the spin change `σ_v ↦ (-1)^{v_i} σ_v` turns
negative couplings into their absolute values on every open cube:
`Z_{C_N}(K) = Z_{C_N}(|K|)`, and reversing one coupling does not change `Z_{C_N}`; (4) for every
real `K`, `N⁻³ log Z_{C_N}(K) → p₃(K) = log 2 + Σ_i log cosh K_i + φ₃(|tanh K|)`, and this value
is stage AD's `cubAD_p3 K` and the library's `pressure K 0`. -/
theorem cubAH_I48_parity_pressure :
    (∀ (L : ℕ) (i : Fin 3), MvPolynomial.aeval
      (Function.update (MvPolynomial.X : Fin 3 → MvPolynomial (Fin 3) ℤ) i (-MvPolynomial.X i))
        (cubAD_P L) = cubAD_P L) ∧
    (∀ (L : ℕ) (d : Fin 3 →₀ ℕ), d ∈ (cubAD_P L).support → ∀ i : Fin 3, Even (d i)) ∧
    (∀ (N : ℕ) (K : Fin 3 → ℝ), cubAD_Zcube N K = cubAD_Zcube N fun i ↦ |K i|) ∧
    (∀ (N : ℕ) (K : Fin 3 → ℝ) (i : Fin 3),
      cubAD_Zcube N (Function.update K i (-K i)) = cubAD_Zcube N K) ∧
    ∀ K : Fin 3 → ℝ,
      Tendsto (fun N : ℕ ↦ Real.log (cubAD_Zcube N K) / (N : ℝ) ^ 3) atTop
          (𝓝 (cubAH_p3 K)) ∧
        cubAD_p3 K = cubAH_p3 K ∧ pressure K 0 = cubAH_p3 K :=
  ⟨cubAH_P_even, fun L _ hd i ↦ cubAH_even_of_mem_support L hd i, cubAH_Zcube_abs,
    cubAH_Zcube_flip, fun K ↦ ⟨cubAH_tendsto_p3 K, cubAH_p3_eq K⟩⟩

/-- **I49** (eq. `bulk:physical-enclosure`, tex 1783-1803): with
`p̂_L(K) = log 2 + Σ_i log cosh K_i + f̂_L(|tanh K|)`,
`ε_L(K) = (47/(168 L)) Σ_i log(1 + |tanh K_i|)`, `p_L^± = p̂_L ± ε_L` and `C_* = 47 log 2/56`,
for every `L ≥ 1` and every real `K`: `p_L^-(K) ≤ p₃(K) ≤ p_L^+(K)` and
`0 ≤ ε_L(K) ≤ C_*/L`. -/
theorem cubAH_I49_enclosure :
    ∀ (L : ℕ), 1 ≤ L → ∀ K : Fin 3 → ℝ,
      cubAH_pminus L K ≤ cubAH_p3 K ∧ cubAH_p3 K ≤ cubAH_pplus L K ∧
        0 ≤ cubAH_eps L K ∧ cubAH_eps L K ≤ cubAH_Cstar / L :=
  cubAH_physical_enclosure

/-- **I50, Theorem 9.1** (`bulk:derivative-enclosure`, tex 1817-1923). (1) Every finite-volume
pressure `N⁻³ log Z_{C_N}` is convex on `ℝ³`, and so is `p₃`; (2) `|p₃(K + s e_i) - p₃(K)| ≤ |s|`;
(3) the one-sided partial derivatives `∂_i^∓ p₃(K)` exist (the secants converge as `h ↓ 0`);
(4) for `L ≥ 1` and `h > 0`, `d^-_{L,h}(K) ≤ ∂_i^- p₃(K) ≤ ∂_i^+ p₃(K) ≤ d^+_{L,h}(K)`;
(5) the computed secants differ from the exact secants by at most
`(2ε_L(K) + 2ε_L(K ∓ h e_i))/h ≤ 4 C_*/(L h)`; (6) if `h_L > 0`, `h_L → 0` and `L h_L → ∞`,
then `d^-_{L,h_L}(K) → ∂_i^- p₃(K)` and `d^+_{L,h_L}(K) → ∂_i^+ p₃(K)`. -/
theorem cubAH_I50_derivative_enclosure :
    (∀ N : ℕ, ConvexOn ℝ Set.univ fun K : Fin 3 → ℝ ↦
      Real.log (cubAD_Zcube N K) / (N : ℝ) ^ 3) ∧
    ConvexOn ℝ Set.univ cubAH_p3 ∧
    (∀ (K : Fin 3 → ℝ) (i : Fin 3) (s : ℝ),
      |cubAH_p3 (K + s • Pi.single i 1) - cubAH_p3 K| ≤ |s|) ∧
    (∀ (i : Fin 3) (K : Fin 3 → ℝ),
      Tendsto (fun h : ℝ ↦ (cubAH_p3 K - cubAH_p3 (K - h • Pi.single i 1)) / h) (𝓝[>] 0)
          (𝓝 (cubAH_leftPartial cubAH_p3 i K)) ∧
        Tendsto (fun h : ℝ ↦ (cubAH_p3 (K + h • Pi.single i 1) - cubAH_p3 K) / h) (𝓝[>] 0)
          (𝓝 (cubAH_rightPartial cubAH_p3 i K))) ∧
    (∀ (i : Fin 3) (K : Fin 3 → ℝ) (L : ℕ), 1 ≤ L → ∀ h : ℝ, 0 < h →
      cubAH_dminus L i h K ≤ cubAH_leftPartial cubAH_p3 i K ∧
        cubAH_leftPartial cubAH_p3 i K ≤ cubAH_rightPartial cubAH_p3 i K ∧
        cubAH_rightPartial cubAH_p3 i K ≤ cubAH_dplus L i h K) ∧
    (∀ (i : Fin 3) (K : Fin 3 → ℝ) (L : ℕ), 1 ≤ L → ∀ h : ℝ, 0 < h →
      (0 ≤ (cubAH_p3 K - cubAH_p3 (K - h • Pi.single i 1)) / h - cubAH_dminus L i h K ∧
        (cubAH_p3 K - cubAH_p3 (K - h • Pi.single i 1)) / h - cubAH_dminus L i h K ≤
          (2 * cubAH_eps L K + 2 * cubAH_eps L (K - h • Pi.single i 1)) / h ∧
        (2 * cubAH_eps L K + 2 * cubAH_eps L (K - h • Pi.single i 1)) / h ≤
          4 * cubAH_Cstar / (L * h)) ∧
      (0 ≤ cubAH_dplus L i h K - (cubAH_p3 (K + h • Pi.single i 1) - cubAH_p3 K) / h ∧
        cubAH_dplus L i h K - (cubAH_p3 (K + h • Pi.single i 1) - cubAH_p3 K) / h ≤
          (2 * cubAH_eps L (K + h • Pi.single i 1) + 2 * cubAH_eps L K) / h ∧
        (2 * cubAH_eps L (K + h • Pi.single i 1) + 2 * cubAH_eps L K) / h ≤
          4 * cubAH_Cstar / (L * h))) ∧
    ∀ (i : Fin 3) (K : Fin 3 → ℝ) (hL : ℕ → ℝ), (∀ L, 0 < hL L) → Tendsto hL atTop (𝓝 0) →
      Tendsto (fun L : ℕ ↦ (L : ℝ) * hL L) atTop atTop →
      Tendsto (fun L : ℕ ↦ cubAH_dminus L i (hL L) K) atTop
          (𝓝 (cubAH_leftPartial cubAH_p3 i K)) ∧
        Tendsto (fun L : ℕ ↦ cubAH_dplus L i (hL L) K) atTop
          (𝓝 (cubAH_rightPartial cubAH_p3 i K)) :=
  ⟨cubAH_convexOn_logZ, cubAH_convexOn_p3, cubAH_abs_p3_shift_le,
    fun i K ↦ cubAH_partials_exist K i,
    fun i K L hL _ hh ↦ cubAH_derivative_enclosure L hL K i hh,
    fun i K L hL _ hh ↦ ⟨cubAH_leftSecant_sub_dminus L hL K i hh,
      cubAH_dplus_sub_rightSecant L hL K i hh⟩,
    fun i K hL hpos h0 hinf ↦ ⟨cubAH_tendsto_dminus K i hL hpos h0 hinf,
      cubAH_tendsto_dplus K i hL hpos h0 hinf⟩⟩

end

end Ising3D
