import Ising.Shared.Pressure.LeeYang.LeeYangDefs

/-!
# The Lee–Yang / boundary-series chain for arbitrary nonnegative couplings: definitions

Module ANISO (prefix `anisoBS`). The library proves the constructive solution of the pressure
for the isotropic coupling; this module proves it (i) for an arbitrary finite graph with
arbitrary nonnegative pair couplings (finite-volume boundary series) and (ii) for the
anisotropic simple-cubic lattice with couplings `K : Fin 3 → ℝ`, `K i ≥ 0`.

This file contains the objects of the locked statements,

* `anisoBS_isCut`, `anisoBS_graphPoly`, `anisoBS_graphLogCoeff` (finite graphs);
* `anisoBS_cutEnergy`, `anisoBS_gasPoly`, `anisoBS_gasLogCoeff`, `anisoBS_mayerCoeff`,
  `anisoBS_fieldSeries` (the lattice);

two auxiliary objects through which both cases are treated at once,

* `anisoBS_logCoeff P n`, the coefficient of `zⁿ` of the formal logarithm of a polynomial `P`;
* `anisoBS_setPoly Λ W = Σ_{S ⊆ Λ} W(S) z^{|S|}`, the generating polynomial of a set weight;

and the consistency of the lattice objects with the isotropic library objects
(`anisoBS_gasPoly_const`, `anisoBS_mayerCoeff_const`).

Conventions. `S = K 0 + K 1 + K 2`; `z = e^{-2h}`; the field series is
`Ψ(K, h) = S + h + Σ_{n ≥ 1} J_n(K) zⁿ` with `J_n = anisoBS_mayerCoeff n K`.
-/

open Filter Topology
open scoped Polynomial PowerSeries

namespace Ising3D

noncomputable section

open Classical

/-! ## Finite graphs with arbitrary couplings -/

section Graph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The edge `e` is cut by the set `S`: one end in `S`, the other outside (loops are never
cut). -/
def anisoBS_isCut (S : Finset V) (e : Sym2 V) : Prop :=
  (∃ x ∈ e, x ∈ S) ∧ ∃ y ∈ e, y ∉ S

/-- The lattice-gas (cut) polynomial of a finite graph with edge set `E` and couplings `J`:
`P_G(z) = Σ_{S ⊆ V} z^{|S|} exp(-2 Σ_{e ∈ ∂S} J_e)`. -/
def anisoBS_graphPoly (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) : ℝ[X] :=
  ∑ S : Finset V, Polynomial.monomial S.card
    (Real.exp (-2 * ∑ e ∈ E.filter (anisoBS_isCut S), J e))

/-- The coefficient of `zⁿ` of the formal logarithm of `P_G` (not normalised). -/
def anisoBS_graphLogCoeff (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (n : ℕ) : ℝ :=
  PowerSeries.coeff n ((PowerSeries.log ℝ).subst
    (((anisoBS_graphPoly E J : ℝ[X]) : ℝ⟦X⟧) - 1))

end Graph

/-! ## The anisotropic simple-cubic lattice -/

/-- The anisotropic cut energy `Σ_{b ∈ ∂_Λ S} K_{dir b}` of a set `S` of minus spins. -/
def anisoBS_cutEnergy (Λ : Finset Site) (K : Fin 3 → ℝ) (S : Finset Site) : ℝ :=
  ∑ b ∈ (bonds Λ).filter (fun b ↦ ¬(b.1 ∈ S ↔ b.1 + unitVec b.2 ∈ S)), K b.2

/-- The anisotropic lattice-gas polynomial `Ξ_Λ(z) = Σ_{S ⊆ Λ} z^{|S|} e^{-2 Σ_{b ∈ ∂S} K_b}`;
`Z_Λ(K, h) = e^{Σ_b K_b + h |Λ|} Ξ_Λ(e^{-2h})`. -/
def anisoBS_gasPoly (Λ : Finset Site) (K : Fin 3 → ℝ) : ℝ[X] :=
  ∑ S ∈ Λ.powerset, Polynomial.monomial S.card
    (Real.exp (-2 * anisoBS_cutEnergy Λ K S))

/-- The coefficient of `zⁿ` of `log Ξ_Λ` (not normalised). -/
def anisoBS_gasLogCoeff (Λ : Finset Site) (K : Fin 3 → ℝ) (n : ℕ) : ℝ :=
  PowerSeries.coeff n ((PowerSeries.log ℝ).subst
    (((anisoBS_gasPoly Λ K : ℝ[X]) : ℝ⟦X⟧) - 1))

/-- The anisotropic Mayer coefficient `J_n(K)`: the coefficientwise box limit. -/
def anisoBS_mayerCoeff (n : ℕ) (K : Fin 3 → ℝ) : ℝ :=
  limUnder atTop fun L : Fin 3 → ℕ ↦
    anisoBS_gasLogCoeff (box L) K n / ((L 0 * L 1 * L 2 : ℕ) : ℝ)

/-- The field series `S + h + Σ_{n ≥ 1} J_n(K) e^{-2hn}`. -/
def anisoBS_fieldSeries (K : Fin 3 → ℝ) (h : ℝ) : ℝ :=
  (K 0 + K 1 + K 2) + h +
    ∑' n : ℕ, anisoBS_mayerCoeff (n + 1) K * Real.exp (-2 * h * ((n : ℝ) + 1))

/-! ## Auxiliary objects -/

/-- The coefficient of `zⁿ` of the formal logarithm `log P` of a real polynomial `P` (meaningful
when `P(0) = 1`). -/
def anisoBS_logCoeff (P : ℝ[X]) (n : ℕ) : ℝ :=
  PowerSeries.coeff n ((PowerSeries.log ℝ).subst ((P : ℝ⟦X⟧) - 1))

/-- The generating polynomial `Σ_{S ⊆ Λ} W(S) z^{|S|}` of a weight `W` on the subsets of a finite
set `Λ`. -/
def anisoBS_setPoly {α : Type*} (Λ : Finset α) (W : Finset α → ℝ) : ℝ[X] :=
  ∑ S ∈ Λ.powerset, Polynomial.monomial S.card (W S)

/-- The graph coefficient is the logarithmic coefficient of the graph polynomial. -/
theorem anisoBS_graphLogCoeff_eq {V : Type*} [Fintype V] (E : Finset (Sym2 V))
    (J : Sym2 V → ℝ) (n : ℕ) :
    anisoBS_graphLogCoeff E J n = anisoBS_logCoeff (anisoBS_graphPoly E J) n := rfl

/-- The lattice coefficient is the logarithmic coefficient of the lattice-gas polynomial. -/
theorem anisoBS_gasLogCoeff_eq (Λ : Finset Site) (K : Fin 3 → ℝ) (n : ℕ) :
    anisoBS_gasLogCoeff Λ K n = anisoBS_logCoeff (anisoBS_gasPoly Λ K) n := rfl

/-- The graph polynomial is the generating polynomial of the cut weight
`W(S) = exp(-2 Σ_{e ∈ ∂S} J_e)` on the subsets of the vertex set. -/
theorem anisoBS_graphPoly_eq_setPoly {V : Type*} [Fintype V] (E : Finset (Sym2 V))
    (J : Sym2 V → ℝ) :
    anisoBS_graphPoly E J = anisoBS_setPoly Finset.univ
      fun S ↦ Real.exp (-2 * ∑ e ∈ E.filter (anisoBS_isCut S), J e) := by
  rw [anisoBS_graphPoly, anisoBS_setPoly, Finset.powerset_univ]

/-- The lattice-gas polynomial is the generating polynomial of the cut weight
`W(S) = exp(-2 Σ_{b ∈ ∂S} K_b)` on the subsets of the region. -/
theorem anisoBS_gasPoly_eq_setPoly (Λ : Finset Site) (K : Fin 3 → ℝ) :
    anisoBS_gasPoly Λ K = anisoBS_setPoly Λ
      fun S ↦ Real.exp (-2 * anisoBS_cutEnergy Λ K S) := rfl

/-! ## Consistency with the isotropic objects -/

/-- At constant couplings the cut energy is `K` times the number of cut bonds. -/
theorem anisoBS_cutEnergy_const (Λ : Finset Site) (K : ℝ) (S : Finset Site) :
    anisoBS_cutEnergy Λ (fun _ ↦ K) S =
      K * (((bonds Λ).filter fun b ↦ ¬(b.1 ∈ S ↔ b.1 + unitVec b.2 ∈ S)).card : ℝ) := by
  rw [anisoBS_cutEnergy, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Consistency with the library (isotropic case): the anisotropic polynomial at constant
couplings is `latticeGasPoly`. -/
theorem anisoBS_gasPoly_const (Λ : Finset Site) (K : ℝ) :
    anisoBS_gasPoly Λ (fun _ ↦ K) = latticeGasPoly Λ K := by
  rw [anisoBS_gasPoly, latticeGasPoly]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [anisoBS_cutEnergy_const, mul_assoc]

/-- Consistency with the library (isotropic case): the anisotropic finite-volume coefficient at
constant couplings is `gasLogCoeff`. -/
theorem anisoBS_gasLogCoeff_const (Λ : Finset Site) (K : ℝ) (n : ℕ) :
    anisoBS_gasLogCoeff Λ (fun _ ↦ K) n = gasLogCoeff Λ K n := by
  rw [anisoBS_gasLogCoeff, anisoBS_gasPoly_const, gasLogCoeff]

/-- Consistency with the library: `J_n(K, K, K) = b_n(K)`. -/
theorem anisoBS_mayerCoeff_const (n : ℕ) (K : ℝ) :
    anisoBS_mayerCoeff n (fun _ ↦ K) = mayerCoeff n K := by
  rw [anisoBS_mayerCoeff, mayerCoeff]
  simp only [anisoBS_gasLogCoeff, anisoBS_gasPoly_const]

end

end Ising3D
