import Ising.PaperII.Cubic.ProductFormula.Definitions

/-!
# Derivative enclosures for the real pressure: definitions (stage AH)

Definitions of Section 9 of `manuscript/cubic_ising_ams.tex` (tex 1763-1923). Throughout,
`K = (K₁, K₂, K₃) ∈ ℝ³` is a vector of directional couplings, `e_i = Pi.single i 1` is the `i`-th
unit vector of `ℝ³`, `φ₃` is stage AD's reduced pressure `cubAD_phi3` and `f̂_L` is stage AE's
real accelerated combination `cubAE_fhatR`.

* `cubAH_p3 K`: the real pressure `p₃(K) = log 2 + Σ_i log cosh K_i + φ₃(|tanh K₁|, |tanh K₂|,
  |tanh K₃|)` for arbitrary finite real couplings (tex 1772-1778);
* `cubAH_phat L K` (`p̂_L`), `cubAH_eps L K` (`ε_L`), `cubAH_pplus L K` and `cubAH_pminus L K`
  (`p_L^± = p̂_L ± ε_L`), and the constant `cubAH_Cstar = C_* = 47 log 2 / 56` (tex 1783-1798);
* `cubAH_leftPartial p i K` and `cubAH_rightPartial p i K`: the left and right partial derivatives
  `∂_i^∓ p(K) = lim_{h ↓ 0}` of the left and right secants (tex 1804-1815), as `limUnder` along
  `𝓝[>] 0`;
* `cubAH_dminus L i h K` and `cubAH_dplus L i h K`: the computable secant bounds `d^∓_{L,h}(K)`
  of Theorem 9.1 (tex 1823-1832);
* `cubAH_B N i T`: the directional bond sum `B_i(σ) = Σ_{dir {u,v} = i} σ_u σ_v` over the edges of
  the open cube `C_N`, for the configuration with minus set `T` (tex 1846-1852).
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open Finset Filter Topology

/-- The real pressure for arbitrary finite real couplings (tex 1772-1778):
`p₃(K) = log 2 + Σ_i log cosh K_i + φ₃(|tanh K₁|, |tanh K₂|, |tanh K₃|)`. For `K_i ≥ 0` it is the
expression of eq. `bulk:physical-pressure`; `cubAH_I48_parity_pressure` shows that it is the
thermodynamic limit for every real `K`. -/
def cubAH_p3 (K : Fin 3 → ℝ) : ℝ :=
  Real.log 2 + ∑ i, Real.log (Real.cosh (K i)) + cubAD_phi3 fun i ↦ |Real.tanh (K i)|

/-- The accelerated finite-volume pressure (tex 1783-1788):
`p̂_L(K) = log 2 + Σ_i log cosh K_i + f̂_L(|tanh K|)`. -/
def cubAH_phat (L : ℕ) (K : Fin 3 → ℝ) : ℝ :=
  Real.log 2 + ∑ i, Real.log (Real.cosh (K i)) + cubAE_fhatR L fun i ↦ |Real.tanh (K i)|

/-- The enclosure half-width (tex 1789-1792):
`ε_L(K) = (47 / (168 L)) Σ_i log(1 + |tanh K_i|)`. -/
def cubAH_eps (L : ℕ) (K : Fin 3 → ℝ) : ℝ :=
  47 / (168 * (L : ℝ)) * ∑ i, Real.log (1 + |Real.tanh (K i)|)

/-- The upper finite-volume bound `p_L^+ = p̂_L + ε_L` (tex 1793). -/
def cubAH_pplus (L : ℕ) (K : Fin 3 → ℝ) : ℝ :=
  cubAH_phat L K + cubAH_eps L K

/-- The lower finite-volume bound `p_L^- = p̂_L - ε_L` (tex 1793). -/
def cubAH_pminus (L : ℕ) (K : Fin 3 → ℝ) : ℝ :=
  cubAH_phat L K - cubAH_eps L K

/-- The constant `C_* = 47 log 2 / 56` (tex 1795). -/
def cubAH_Cstar : ℝ :=
  47 * Real.log 2 / 56

/-- The left partial derivative (tex 1804-1815)
`∂_i^- p(K) = lim_{h ↓ 0} (p(K) - p(K - h e_i)) / h` of a real function `p` on `ℝ³`, as the
`limUnder` along `𝓝[>] 0` (its existence for `p₃` is part of `cubAH_I50_derivative_enclosure`). -/
def cubAH_leftPartial (p : (Fin 3 → ℝ) → ℝ) (i : Fin 3) (K : Fin 3 → ℝ) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) fun h ↦ (p K - p (K - h • Pi.single i 1)) / h

/-- The right partial derivative (tex 1804-1815)
`∂_i^+ p(K) = lim_{h ↓ 0} (p(K + h e_i) - p(K)) / h` of a real function `p` on `ℝ³`, as the
`limUnder` along `𝓝[>] 0`. -/
def cubAH_rightPartial (p : (Fin 3 → ℝ) → ℝ) (i : Fin 3) (K : Fin 3 → ℝ) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) fun h ↦ (p (K + h • Pi.single i 1) - p K) / h

/-- The computable lower secant bound of Theorem 9.1 (tex 1823-1827):
`d^-_{L,h}(K) = (p_L^-(K) - p_L^+(K - h e_i)) / h`. -/
def cubAH_dminus (L : ℕ) (i : Fin 3) (h : ℝ) (K : Fin 3 → ℝ) : ℝ :=
  (cubAH_pminus L K - cubAH_pplus L (K - h • Pi.single i 1)) / h

/-- The computable upper secant bound of Theorem 9.1 (tex 1828-1832):
`d^+_{L,h}(K) = (p_L^+(K + h e_i) - p_L^-(K)) / h`. -/
def cubAH_dplus (L : ℕ) (i : Fin 3) (h : ℝ) (K : Fin 3 → ℝ) : ℝ :=
  (cubAH_pplus L (K + h • Pi.single i 1) - cubAH_pminus L K) / h

/-- The directional bond sum `B_i(σ) = Σ_{{u,v} ∈ E(C_N), dir {u,v} = i} σ_u σ_v` of the spin
configuration on the open cube `C_N` with minus set `T` (tex 1846-1852). -/
def cubAH_B (N : ℕ) (i : Fin 3) (T : Finset Site) : ℝ :=
  ∑ e ∈ (latticeEdges (cubAD_cube N)).filter (fun e ↦ cubAA_dir e = i), pairSpin T e

end

end Ising3D
