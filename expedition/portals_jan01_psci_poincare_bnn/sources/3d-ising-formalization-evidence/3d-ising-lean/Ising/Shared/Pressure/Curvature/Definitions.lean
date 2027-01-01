import Ising.Shared.Pressure.Coercivity.Anisotropic
import Ising.Shared.Lattice.Series.HTIdentity

/-!
# θ-curvature of the reduced pressure (CURVATURE-LOWER-BOUNDS-v1, θ-part): definitions

Definitions for the formalisation of the activity part of claim CURVATURE-LOWER-BOUNDS-v1 of
the upstream package (module `curvTheta_`). Write `q_d = tanh² K_d = e^{θ_d}`,
`Q = q₀ q₁ q₂` and `f(θ) = ψ(K(θ)) - log 2 - Σ_d log cosh K_d(θ)`. The claim is the Hessian floor
`∇²_θ f ⪰ (Q³ / 384) I₃` on the open orthant `θ < 0`, for the finite even tori and in the
thermodynamic limit. By the high-temperature identity, `f` is the normalised logarithm of the
generating function `Σ_A e^{θ · n(A)}` of the even subgraphs `A`, where `n_d(A)` is half the
number of bonds of direction `d` in `A`; its Hessian is the covariance of `n`.

* Generic weighted ensembles of edge sets: the additive weight `curvTheta_ell`, the partition
  function `curvTheta_Z`, averages `curvTheta_avg`, the variance `curvTheta_var`, the two-point
  variance `curvTheta_pairVar` of a cycle, closure under symmetric difference
  `curvTheta_Closed`.
* Generic lattices: a region `Λ` of an abelian group `G` with three unit steps `e d`; the bonds
  `curvTheta_bonds`, degrees `curvTheta_deg`, even subgraphs `curvTheta_even`, plaquettes
  `curvTheta_plaq`, the twelve edges of a unit cube `curvTheta_cube`.
* The physical objects: the coupling `curvTheta_K θ` with `tanh² K_d = e^{θ_d}`,
  `curvTheta_Q θ = Q`, the reduced pressure `curvTheta_boxF` of a free box, the thermodynamic
  reduced pressure `curvTheta_f`, and on the periodic torus `(ℤ/L)³` the partition function
  `curvTheta_torusZ` and the reduced pressure `curvTheta_torusF` of the upstream statement.
-/

open Filter Topology
open scoped symmDiff

namespace Ising3D

noncomputable section

/-! ### Weighted ensembles of edge sets -/

section Ensemble

variable {α : Type*} [DecidableEq α]

/-- The additive weight `ℓ_u(A) = Σ_{e ∈ A} u_e` of a finite edge set `A`. -/
def curvTheta_ell (u : α → ℝ) (A : Finset α) : ℝ := ∑ x ∈ A, u x

/-- The partition function `Z(u) = Σ_{A ∈ 𝒜} exp ℓ_u(A)` of a finite family of edge sets. -/
def curvTheta_Z (𝒜 : Finset (Finset α)) (u : α → ℝ) : ℝ :=
  ∑ A ∈ 𝒜, Real.exp (curvTheta_ell u A)

/-- The average of an observable `G` with respect to the weights `exp ℓ_u(A)` on `𝒜`. -/
def curvTheta_avg (𝒜 : Finset (Finset α)) (u : α → ℝ) (G : Finset α → ℝ) : ℝ :=
  (∑ A ∈ 𝒜, G A * Real.exp (curvTheta_ell u A)) / curvTheta_Z 𝒜 u

/-- The variance of the additive statistic `ℓ_v` with respect to the weights `exp ℓ_u`. -/
def curvTheta_var (𝒜 : Finset (Finset α)) (u v : α → ℝ) : ℝ :=
  curvTheta_avg 𝒜 u (fun A ↦ curvTheta_ell v A ^ 2) - curvTheta_avg 𝒜 u (curvTheta_ell v) ^ 2

/-- The two-point variance of the statistic `ℓ_v` when the cycle `C` is toggled at `A`: the
two states of `C` are `A ∩ C` and `C \ A`, with relative weights `exp ℓ_u`. -/
def curvTheta_pairVar (u v : α → ℝ) (C A : Finset α) : ℝ :=
  (curvTheta_ell v (A ∩ C) - curvTheta_ell v (C \ A)) ^ 2 *
      (Real.exp (curvTheta_ell u (A ∩ C)) * Real.exp (curvTheta_ell u (C \ A))) /
    (Real.exp (curvTheta_ell u (A ∩ C)) + Real.exp (curvTheta_ell u (C \ A))) ^ 2

/-- The family `𝒜` is closed under symmetric difference (a group of edge sets). -/
def curvTheta_Closed (𝒜 : Finset (Finset α)) : Prop := ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ∆ B ∈ 𝒜

end Ensemble

/-! ### Lattices with three unit steps -/

section Lattice

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- The bonds of a finite region `Λ`: the pair `(x, d)` is the bond `{x, x + e_d}`, and both of
its ends lie in `Λ`. -/
def curvTheta_bonds (e : Fin 3 → G) (Λ : Finset G) : Finset (G × Fin 3) :=
  (Λ ×ˢ Finset.univ).filter fun b ↦ b.1 + e b.2 ∈ Λ

/-- The number of bonds of `E` that meet the site `x`. -/
def curvTheta_deg (e : Fin 3 → G) (E : Finset (G × Fin 3)) (x : G) : ℕ :=
  (E.filter fun b ↦ b.1 = x ∨ b.1 + e b.2 = x).card

/-- The even subgraphs of `Λ`: sets of bonds of `Λ` in which every site has even degree. -/
def curvTheta_even (e : Fin 3 → G) (Λ : Finset G) : Finset (Finset (G × Fin 3)) :=
  (curvTheta_bonds e Λ).powerset.filter fun E ↦ ∀ x ∈ Λ, Even (curvTheta_deg e E x)

/-- The four bonds of the plaquette with lower corner `x` in the coordinate plane `(i, j)`. -/
def curvTheta_plaq (e : Fin 3 → G) (x : G) (i j : Fin 3) : Finset (G × Fin 3) :=
  {(x, i), (x + e i, j), (x + e j, i), (x, j)}

/-- The twelve bonds of the unit cube with lower corner `x` spanned by the directions
`i, j, k`. -/
def curvTheta_cube (e : Fin 3 → G) (x : G) (i j k : Fin 3) : Finset (G × Fin 3) :=
  [(x, i), (x + e j, i), (x + e k, i), (x + e j + e k, i),
    (x, j), (x + e i, j), (x + e k, j), (x + e i + e k, j),
    (x, k), (x + e i, k), (x + e j, k), (x + e i + e j, k)].toFinset

end Lattice

/-! ### The physical objects -/

/-- The coupling with activity `tanh² K_d = e^{θ_d}`: `K_d(θ) = artanh(e^{θ_d / 2})` (for
`θ_d < 0`). -/
def curvTheta_K (θ : Fin 3 → ℝ) : Fin 3 → ℝ := fun d ↦ Real.artanh (Real.exp (θ d / 2))

/-- `Q = q₀ q₁ q₂` with `q_d = e^{θ_d}`. -/
def curvTheta_Q (θ : Fin 3 → ℝ) : ℝ := ∏ d, Real.exp (θ d)

/-- The reduced pressure of the free box `B = [L₀] × [L₁] × [L₂]` (`N` sites) in the activity
coordinates: `N⁻¹ (log Z_B(K(θ)) - N log 2 - Σ_{b ∈ bonds B} log cosh K_{d(b)}(θ))`, the
normalised logarithm of the even-subgraph generating function of `B`. -/
def curvTheta_boxF (L : Fin 3 → ℕ) (θ : Fin 3 → ℝ) : ℝ :=
  (Real.log (partitionFn (box L) (curvTheta_K θ) 0) - (box L).card * Real.log 2 -
      ∑ b ∈ bonds (box L), Real.log (Real.cosh (curvTheta_K θ b.2))) / (box L).card

/-- The thermodynamic reduced pressure `f(θ) = ψ(K(θ)) - log 2 - Σ_d log cosh K_d(θ)`, with
`ψ = pressure · 0` the zero-field pressure. -/
def curvTheta_f (θ : Fin 3 → ℝ) : ℝ :=
  pressure (curvTheta_K θ) 0 - Real.log 2 - ∑ d, Real.log (Real.cosh (curvTheta_K θ d))

/-- The partition function of the periodic torus `V_L = (ℤ/L)³` with one bond in each positive
coordinate direction at every vertex:
`Z_L(K) = Σ_σ exp(Σ_d K_d Σ_v σ_v σ_{v + e_d})` (configurations by their minus sets). -/
def curvTheta_torusZ (L : ℕ) [NeZero L] (K : Fin 3 → ℝ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Fin 3 → ZMod L)).powerset,
    Real.exp (∑ d, K d * ∑ v : Fin 3 → ZMod L, spin S v * spin S (v + Pi.single d 1))

/-- The reduced torus pressure of the upstream statement:
`f_L(θ) = ψ_L(K(θ)) - log 2 - Σ_d log cosh K_d(θ)` with `ψ_L = L⁻³ log Z_L`. -/
def curvTheta_torusF (L : ℕ) [NeZero L] (θ : Fin 3 → ℝ) : ℝ :=
  Real.log (curvTheta_torusZ L (curvTheta_K θ)) / (L ^ 3 : ℕ) - Real.log 2 -
    ∑ d, Real.log (Real.cosh (curvTheta_K θ d))

end

end Ising3D
