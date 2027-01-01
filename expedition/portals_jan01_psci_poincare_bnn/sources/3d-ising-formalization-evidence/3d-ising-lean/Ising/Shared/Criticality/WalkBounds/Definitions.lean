import Ising.Shared.Criticality.WalkBounds.Walks
import Ising.Shared.Foundations.CriticalPoint

/-!
# EVAL-HT part A: anisotropic plus states, the plus spontaneous magnetization and `β_c`

The objects of part A of the upstream claim EVALUATED-HT-RADIAL-ANALYTICITY-v1 (nearest-neighbour
ferromagnetic Ising model on `ℤ³` with couplings `K = (K_0, K_1, K_2)`, `K_d` on the bonds
parallel to `e_d`).

* `quickEvalHt_gibbs Λ E K A`: the Gibbs expectation of the model with free spins on a finite
  region `Λ`, all spins outside `Λ` equal to `+1`, and a finite set `E` of bonds `{x, x + e_d}`
  (encoded as `(x, d)`) with couplings `K_d`. A configuration is its set `S ⊆ Λ` of minus spins
  (the convention of `spin`), so the spins outside `Λ` are automatically `+1`.
* `quickEvalHt_plusMag K Λ x = ⟨σ_x⟩⁺_{Λ,K}`: the **plus-boundary magnetization**, the case
  `E = quickEvalHt_plusBonds Λ` of all the bonds with at least one end in `Λ`. This is the
  upstream plus-boundary Hamiltonian verbatim: each internal edge once and each crossing edge
  `{x, y}`, `x ∈ Λ`, `y ∉ Λ`, once, with the outside spin fixed to `+1`; edges with both ends
  outside are omitted (they only contribute a constant).
* `quickEvalHt_spontMag K = lim_{n → ∞} ⟨σ_0⟩⁺_{[-n,n]³, K}`: the plus spontaneous
  magnetization (limit over the centred cubes `cube n`, as for `gibbsInf`).
* `quickEvalHt_betaC J = inf {β ≥ 0 : m*(βJ) ≠ 0} ∈ [0, ∞]` (an `EReal`, `inf ∅ = ∞`): the
  critical inverse temperature along the ray `β ↦ βJ`, defined through the plus spontaneous
  magnetization, as upstream (section 1 of the statement: "`β_c(J)` its usual critical inverse
  temperature, defined through plus spontaneous magnetization").
* `quickEvalHt_OmegaNB = {K ∈ (0, ∞)³ : Σ_i e^{-2K_i} > 2}`, the upstream set (1).
* `quickEvalHt_exitDist Λ x = L_Λ(x) = dist_{ℤ³}(x, Λᶜ)`, the `ℓ¹` distance to the complement.

Lattice steps: a signed direction `e = (i, s) : Fin 3 × Bool` is `+e_i` (`s = true`) or `-e_i`;
`quickEvalHt_step u e = u ± e_i` and `quickEvalHt_bond u e` is the bond `{u, u ± e_i}` (as
`(u, i)` or `(u - e_i, i)`).

Justification of `quickEvalHt_betaC`. For ferromagnetic couplings `β ↦ m*(βJ)` is nondecreasing
(second Griffiths inequality, not formalised here), so the usual forms of the threshold agree:
`sup {β ≥ 0 : m*(βJ) = 0} = inf {β ≥ 0 : m*(βJ) > 0} = inf {β ≥ 0 : m*(βJ) ≠ 0}`. Without that
monotonicity, the `≠ 0` infimum is at most the `> 0` infimum, so a lower bound for it gives the
same lower bound for the latter; the upstream inference "zero plus spontaneous magnetization on
`(0, 1 + ε]`, hence `β_c ≥ 1 + ε`" is exactly a lower bound of this infimum. The supremum form is
bounded separately (`quickEvalHt_betaC_sup_ge` in `QuickEvalHtMain`). The value is taken in
`EReal` to avoid the junk value `sInf ∅ = 0` of `ℝ` (no Peierls bound, which would make the set
nonempty, is formalised). `QuickEvalHtIso` identifies `m*` at isotropic couplings with the
library's `spontaneousMagnetization` (the right field derivative of the pressure).
-/

noncomputable section

open Filter Topology

namespace Ising3D

/-! ### The finite-volume model with plus spins outside the region -/

/-- The bonds `{x, x + e_d}` of `ℤ³`, encoded as `(x, d)`, with at least one end in `Λ`: the
internal bonds of `Λ` and the bonds crossing its boundary. -/
def quickEvalHt_plusBonds (Λ : Finset Site) : Finset (Site × Fin 3) :=
  (Λ ×ˢ Finset.univ) ∪ (Λ ×ˢ Finset.univ).image fun b ↦ (b.1 - unitVec b.2, b.2)

/-- The energy `Σ_{(x, d) ∈ E} K_d σ_x σ_{x + e_d}` of the bonds `E` in the configuration with set
of minus spins `S`. -/
def quickEvalHt_energy (E : Finset (Site × Fin 3)) (K : Fin 3 → ℝ) (S : Finset Site) : ℝ :=
  ∑ b ∈ E, K b.2 * (spin S b.1 * spin S (b.1 + unitVec b.2))

/-- The unnormalised expectation `Σ_{S ⊆ Λ} A(S) exp(energy_E(S))`. The spins outside `Λ` are `+1`
(as `S ⊆ Λ`); the partition function is the value at the observable `1`. -/
def quickEvalHt_sum (Λ : Finset Site) (E : Finset (Site × Fin 3)) (K : Fin 3 → ℝ)
    (A : Finset Site → ℝ) : ℝ :=
  ∑ S ∈ Λ.powerset, A S * Real.exp (quickEvalHt_energy E K S)

/-- The Gibbs expectation `⟨A⟩_{Λ,E,K}` of the model with free spins on `Λ`, spins `+1` outside
`Λ`, and the bonds `E` with couplings `K`. -/
def quickEvalHt_gibbs (Λ : Finset Site) (E : Finset (Site × Fin 3)) (K : Fin 3 → ℝ)
    (A : Finset Site → ℝ) : ℝ :=
  quickEvalHt_sum Λ E K A / quickEvalHt_sum Λ E K fun _ ↦ 1

/-- **The anisotropic plus-boundary magnetization** `⟨σ_x⟩⁺_{Λ,K}`: free spins on `Λ`, every
spin outside `Λ` equal to `+1`, and the energy `Σ K_d σ_y σ_{y + e_d}` over the bonds
`{y, y + e_d}` with at least one end in `Λ`, each counted once. -/
def quickEvalHt_plusMag (K : Fin 3 → ℝ) (Λ : Finset Site) (x : Site) : ℝ :=
  quickEvalHt_gibbs Λ (quickEvalHt_plusBonds Λ) K fun S ↦ spin S x

/-! ### Distances and lattice steps -/

/-- The `ℓ¹` norm `Σ_i |v_i|` of a lattice vector (the graph distance of `ℤ³` from `0`). -/
def quickEvalHt_l1 (v : Site) : ℕ := ∑ i, (v i).natAbs

/-- `L_Λ(x) = dist_{ℤ³}(x, Λᶜ)`: the least `ℓ¹` distance from `x` to a site outside `Λ`. -/
def quickEvalHt_exitDist (Λ : Finset Site) (x : Site) : ℕ :=
  sInf {n | ∃ z ∉ Λ, quickEvalHt_l1 (z - x) = n}

/-- The lattice vector `±e_i` of the signed direction `e = (i, s)` (`+` for `s = true`). -/
def quickEvalHt_vec (e : Fin 3 × Bool) : Site := if e.2 then unitVec e.1 else -unitVec e.1

/-- The step `u ↦ u ± e_i` in the signed direction `e = (i, s)`. -/
def quickEvalHt_step (u : Site) (e : Fin 3 × Bool) : Site := u + quickEvalHt_vec e

/-- The bond `{u, u ± e_i}` crossed by the step from `u` in the direction `e = (i, s)`, encoded as
`(u, i)` for `s = true` and `(u - e_i, i)` for `s = false`. -/
def quickEvalHt_bond (u : Site) (e : Fin 3 × Bool) : Site × Fin 3 :=
  if e.2 then (u, e.1) else (u - unitVec e.1, e.1)

/-! ### The infinite-volume quantities -/

/-- **The plus spontaneous magnetization** `m*(K) = lim_{n → ∞} ⟨σ_0⟩⁺_{[-n,n]³, K}`, the limit
of the plus-boundary magnetizations at the origin over the centred cubes (`limUnder`; where
`QuickEvalHtMain` uses it, it also proves that the limit exists). -/
def quickEvalHt_spontMag (K : Fin 3 → ℝ) : ℝ :=
  limUnder atTop fun n : ℕ ↦ quickEvalHt_plusMag K (cube n) 0

/-- **The critical inverse temperature along a ray**, defined through the plus spontaneous
magnetization: `β_c(J) = inf {β ≥ 0 : m*(βJ) ≠ 0}`, in `EReal` (`β_c(J) = ∞` if `m*(βJ) = 0`
for all `β ≥ 0`). -/
def quickEvalHt_betaC (J : Fin 3 → ℝ) : EReal :=
  sInf ((fun β : ℝ ↦ (β : EReal)) ''
    {β : ℝ | 0 ≤ β ∧ quickEvalHt_spontMag (fun i ↦ β * J i) ≠ 0})

/-- The upstream set (1): `Ω_NB = {K ∈ (0, ∞)³ : e^{-2K_0} + e^{-2K_1} + e^{-2K_2} > 2}`. -/
def quickEvalHt_OmegaNB : Set (Fin 3 → ℝ) :=
  {K | (∀ i, 0 < K i) ∧ 2 < ∑ i, Real.exp (-2 * K i)}

end Ising3D
