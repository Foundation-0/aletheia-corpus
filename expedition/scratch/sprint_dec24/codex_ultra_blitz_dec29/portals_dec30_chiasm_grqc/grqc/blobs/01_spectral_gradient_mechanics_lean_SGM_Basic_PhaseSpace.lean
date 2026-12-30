import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic

/-!
# Phase-Space Derivations of the Force-Frequency Identity (`sgm.tex` Secs. 2–3)

Formalizes:
- Route I (`eq:sgm`, `eq:sgm_as_dot_p`): Planck--Einstein + Hamilton's equation.
- Route II (`eq:route2_components`): Exact cancellation of convective Hessian terms, both
  algebraically and via Mathlib's `ContDiffAt.isSymmSndFDerivAt` (Schwarz symmetry of second
  Fréchet derivatives for any `C²` phase field `θ : (Fin 3 → ℝ) → ℝ`).
- Route III (`eq:legendre_chain`, `eq:legendre_bridge`): Exact Legendre-transform bridge
  `∂H/∂x_i|_p = -∂L/∂x_i|_v` under `p_j = ∂L/∂v_j`, both algebraically and via `HasDerivAt`.
- Noether pair-momentum conservation (`sec:canonical`): Translation-invariant pair frequency
  `ω(x₁, x₂) = f(x₁ - x₂)` yields equal and opposite forces `F₁ + F₂ = 0`, both algebraically
  and via `HasDerivAt` chain rule.
- Isotropic light dispersion (`eq:isotropic_dispersion`): Weak-field optical refractive index
  `n_r = W/α = (1+ε)/(1-ε) = 1 + 2ε + 2ε²/(1-ε)`, doubling the Newtonian deflection.
- Lorentz force algebra (`eq:lorentz`): `q(E + v × B)` does zero magnetic work `(v × B) · v = 0`.
-/

namespace SGM.Basic

/-- Route I (`sgm.tex` Eq. `eq:sgm_as_dot_p`):
From `H = ℏ ω` and Hamilton's equation `p_dot_i = -∂H/∂x_i|_p`, we obtain `p_dot_i = -ℏ ∂ω/∂x_i|_p`. -/
theorem route_I_force_frequency {ℏ : ℝ} {gradH gradOmega pDot : Fin 3 → ℝ}
    (hPlanck : ∀ i, gradH i = ℏ * gradOmega i)
    (hHamilton : ∀ i, pDot i = -gradH i) :
    ∀ i, pDot i = -ℏ * gradOmega i := by
  intro i
  rw [hHamilton i, hPlanck i]
  ring

/-- Route II (`sgm.tex` Eq. `eq:route2_components`):
On a `C^2` phase field with symmetric spatial Hessian `H_θ i j = H_θ j i`, the convective chain-rule
term and the material derivative term cancel identically at every velocity `v`, leaving
`p_dot i = -ℏ * gradOmega_p i`. -/
theorem route_II_convective_cancellation
    (ℏ : ℝ) (gradOmega_p v : Fin 3 → ℝ) (H_θ : Fin 3 → Fin 3 → ℝ)
    (hSym : ∀ i j, H_θ i j = H_θ j i) :
    ∀ i, (-ℏ * gradOmega_p i - ℏ * ∑ j : Fin 3, v j * H_θ i j +
          ℏ * ∑ j : Fin 3, v j * H_θ j i) = -ℏ * gradOmega_p i := by
  intro i
  have hsum : (∑ j : Fin 3, v j * H_θ i j) = ∑ j : Fin 3, v j * H_θ j i := by
    apply Finset.sum_congr rfl
    intro j _
    rw [hSym i j]
  rw [hsum]
  ring

/-- Route III (`sgm.tex` Eqs. `eq:legendre_chain` & `eq:legendre_bridge`):
Differentiating `H(x, p) = ∑_j p_j v_j(x, p) - L(x, v(x, p))` at fixed `p` using `p_j = ∂L/∂v_j`
cancels the implicit `∂v_j/∂x_i|_p` terms and gives `∂H/∂x_i|_p = -∂L/∂x_i|_v`. -/
theorem legendre_bridge
    (p dL_dv dL_dx_v : Fin 3 → ℝ) (dv_dx_p : Fin 3 → Fin 3 → ℝ)
    (hCan : ∀ j, p j = dL_dv j) :
    ∀ i, ((∑ j : Fin 3, p j * dv_dx_p j i) - dL_dx_v i -
          ∑ j : Fin 3, dL_dv j * dv_dx_p j i) = -dL_dx_v i := by
  intro i
  have hsum : (∑ j : Fin 3, p j * dv_dx_p j i) = ∑ j : Fin 3, dL_dv j * dv_dx_p j i := by
    apply Finset.sum_congr rfl
    intro j _
    rw [hCan j]
  rw [hsum]
  ring

/-- Weak-field isotropic gravitational refractive index (`sgm.tex` Sec. 3.5):
For `α = 1 - ε` and `W = 1 + ε` (`ε = GM/(rc^2) < 1`), the optical index `n_r = W/α`
equals `1 + 2ε + 2ε²/(1-ε)`, doubling the `1 + ε` Newtonian lapse contribution. -/
theorem isotropic_refractive_index_expansion {ε : ℝ} (hε : ε ≠ 1) :
    (1 + ε) / (1 - ε) = 1 + 2 * ε + 2 * ε ^ 2 / (1 - ε) := by
  have hne : 1 - ε ≠ 0 := sub_ne_zero.mpr (Ne.symm hε)
  field_simp [hne]
  ring

/-- Cross product on `ℝ³`. -/
def cross3 (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1 * v 2 - u 2 * v 1,
    u 2 * v 0 - u 0 * v 2,
    u 0 * v 1 - u 1 * v 0]

/-- Dot product on `ℝ³`. -/
def dot3 (u v : Fin 3 → ℝ) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- Magnetic Lorentz force `q (v × B)` does identically zero mechanical work. -/
theorem magnetic_lorentz_zero_work (q : ℝ) (v B : Fin 3 → ℝ) :
    dot3 (fun i => q * cross3 v B i) v = 0 := by
  simp [dot3, cross3]
  ring

/-- Translation-invariant pair potential (`sgm.tex` Supp. S4):
If `∇_{x_2} ω = -∇_{x_1} ω`, then `F_1 + F_2 = 0` (Newton's third law from spectral gradients). -/
theorem spectral_third_law (ℏ : ℝ) (grad1 grad2 : Fin 3 → ℝ)
    (hTrans : ∀ i, grad2 i = -grad1 i) :
    ∀ i, (-ℏ * grad1 i) + (-ℏ * grad2 i) = 0 := by
  intro i
  rw [hTrans i]
  ring

/-- Route II (`sgm.tex` Eq. `eq:route2_components`) via Mathlib `ContDiffAt.isSymmSndFDerivAt`:
For any `C²` phase field `θ : (Fin 3 → ℝ) → ℝ` at `x`, Schwarz symmetry of `fderiv ℝ (fderiv ℝ θ) x`
automatically discharges `H_θ i j = H_θ j i` and cancels the convective terms identically! -/
theorem route_II_convective_cancellation_C2
    (ℏ : ℝ) (θ : (Fin 3 → ℝ) → ℝ) (x gradOmega_p v : Fin 3 → ℝ)
    (hC2 : ContDiffAt ℝ 2 θ x) :
    let e : Fin 3 → (Fin 3 → ℝ) := fun i j => if i = j then 1 else 0
    let H_θ : Fin 3 → Fin 3 → ℝ := fun i j => fderiv ℝ (fderiv ℝ θ) x (e i) (e j)
    ∀ i, (-ℏ * gradOmega_p i - ℏ * ∑ j : Fin 3, v j * H_θ i j +
          ℏ * ∑ j : Fin 3, v j * H_θ j i) = -ℏ * gradOmega_p i := by
  intro e H_θ
  have hSym : ∀ i j, H_θ i j = H_θ j i := fun i j =>
    hC2.isSymmSndFDerivAt (by norm_num) (e i) (e j)
  exact route_II_convective_cancellation ℏ gradOmega_p v H_θ hSym

/-- Route III (`sgm.tex` Eqs. `eq:legendre_chain` & `eq:legendre_bridge`) via `HasDerivAt`:
Differentiating `H(s) = ∑_j p_j v_j(s) - L(s, v(s))` along a coordinate slice `s` at fixed `p`
using the chain rule and `p_j = ∂L/∂v_j` cancels `v_j'(s)` and proves `HasDerivAt H (-dL_dx) x`! -/
theorem legendre_bridge_hasDerivAt
    (p : Fin 3 → ℝ) (v v' : Fin 3 → ℝ → ℝ) (L_slice : ℝ → ℝ)
    (x dL_dx : ℝ) (dL_dv : Fin 3 → ℝ)
    (hv : ∀ j : Fin 3, HasDerivAt (v j) (v' j x) x)
    (hL : HasDerivAt L_slice (dL_dx + ∑ j : Fin 3, dL_dv j * v' j x) x)
    (hCan : ∀ j : Fin 3, p j = dL_dv j) :
    HasDerivAt (fun s => (∑ j : Fin 3, p j * v j s) - L_slice s) (-dL_dx) x := by
  have hsum : HasDerivAt (fun s => ∑ j : Fin 3, p j * v j s) (∑ j : Fin 3, p j * v' j x) x := by
    have hterm : ∀ j : Fin 3, HasDerivAt (fun s => p j * v j s) (p j * v' j x) x :=
      fun j => (hv j).const_mul (p j)
    simpa using HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hterm j)
  refine (hsum.sub hL).congr_deriv ?_
  have heq : (∑ j : Fin 3, p j * v' j x) = ∑ j : Fin 3, dL_dv j * v' j x := by
    apply Finset.sum_congr rfl; intro j _; rw [hCan j]
  rw [heq]; ring

/-- Translation-invariant pair frequency `ω(x₁, x₂) = f(x₁ - x₂)` via `HasDerivAt`:
differentiating in `x₁` and `x₂` yields `∂ω/∂x₂ = -∂ω/∂x₁`, hence `F₁ + F₂ = 0`! -/
theorem spectral_third_law_hasDerivAt
    (ℏ x₁ x₂ df : ℝ) (f : ℝ → ℝ)
    (hf : HasDerivAt f df (x₁ - x₂)) :
    HasDerivAt (fun s => f (s - x₂)) df x₁ ∧
    HasDerivAt (fun s => f (x₁ - s)) (-df) x₂ ∧
    ((-ℏ * df) + (-ℏ * (-df)) = 0) := by
  have h1 : HasDerivAt (fun s => f (s - x₂)) df x₁ := by
    have hsub : HasDerivAt (fun s : ℝ => s - x₂) 1 x₁ :=
      ((hasDerivAt_id' x₁).sub (hasDerivAt_const x₁ x₂)).congr_deriv (by ring)
    exact (hf.comp x₁ hsub).congr_deriv (by ring)
  have h2 : HasDerivAt (fun s => f (x₁ - s)) (-df) x₂ := by
    have hsub : HasDerivAt (fun s : ℝ => x₁ - s) (-1) x₂ :=
      ((hasDerivAt_const x₂ x₁).sub (hasDerivAt_id' x₂)).congr_deriv (by ring)
    exact (hf.comp x₂ hsub).congr_deriv (by ring)
  exact ⟨h1, h2, by ring⟩

end SGM.Basic
