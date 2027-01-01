import Ising.Shared.Foundations.EnergyShells
import Ising.Shared.Criticality.InfraredBounds.Definitions

/-!
# Zero-field reductions: definitions

Definitions for the zero-field module of the upstream 3D Ising pressure package (claims
ZF-ENDPOINT-v3, ZF-DECIMATE-v1, ZF-CYCLE-v1, RG-SECOND-v1, LOOP-THERMAL-BRIDGE-v1). Free boxes
are the library's `box`; periodic tori are the library's `InfraSite L` (`(ℤ/L)³`) with bond set
`infraEdges L`.

* Endpoint (free boxes): `zeroField_cube`, `zeroField_double`, the balanced-sector partition
  function `zeroField_balancedZ`, the thermal response `zeroField_U`.
* Tori: the zero-field partition function `zeroField_torusZ`.
* Decimation: `zeroField_Lj`, the coefficients `zeroField_c0`, `zeroField_c2`, `zeroField_c4`,
  `zeroField_c6`, the elementary symmetric polynomials `zeroField_E`, the even sublattice
  `zeroField_evenSites`, the neighbour spins `zeroField_nbSpins`, the octahedral partition
  function `zeroField_octZ`.
* Cycle space: edge vectors `zeroField_EdgeVec`, Hamming weight `zeroField_wt`, the boundary map
  `zeroField_bdry`, the cycle space `zeroField_cycles`, plaquettes `zeroField_plaqEdges`,
  `zeroField_Plaq`, `zeroField_plaqVec`, the null-homologous cycles `zeroField_trivCycles`, the
  enumerators `zeroField_W`, `zeroField_W0`, `zeroField_Wpoly`, the plaquette gauge partition
  function `zeroField_gaugeZ`.
* Second elimination: the modular code `zeroField_phi`, the block weight `zeroField_Wsecond`.
-/

open Filter Topology MeasureTheory
open scoped Polynomial

namespace Ising3D

noncomputable section

open Classical

/-! ## Part 1. Balanced sector and thermal response (free boxes) -/

/-- The free cube `[0, L)³`. -/
def zeroField_cube (L : ℕ) : Finset Site := box fun _ ↦ L

/-- The double cube `R_L = [0, 2L) × [0, L)²`. -/
def zeroField_double (L : ℕ) : Finset Site := box ![2 * L, L, L]

/-- `Z⁰_{R_L}(K)`: the partition function of `R_L` restricted to total spin zero (exactly
`L³` minus spins among the `2L³` sites). -/
def zeroField_balancedZ (L : ℕ) (K : ℝ) : ℝ :=
  ∑ S ∈ (zeroField_double L).powerset.filter (fun S ↦ S.card = L ^ 3),
    boltzmann (zeroField_double L) (fun _ ↦ K) 0 S

/-- The thermal response `U(s) = ⟨ε₀⟩_s`, the energy density of the free infinite-volume
state. -/
def zeroField_U (s : ℝ) : ℝ := gibbsInf s (energyAt 0)

/-! ## Part 2. Periodic tori -/

/-- The zero-field partition function of the torus `(ℤ/L)³`. -/
def zeroField_torusZ (L : ℕ) [NeZero L] (K : ℝ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (InfraSite L)).powerset,
    Real.exp (∑ e ∈ infraEdges L, K * pairSpin S e)

/-! ### Decimation -/

/-- `L_j(K) = log(2 cosh(jK))`. -/
def zeroField_Lj (j : ℕ) (K : ℝ) : ℝ := Real.log (2 * Real.cosh (j * K))

/-- The decimation coefficient `c₀ = (L₆ + 6 L₄ + 15 L₂ + 10 L₀) / 32` of (D3). -/
def zeroField_c0 (K : ℝ) : ℝ :=
  (zeroField_Lj 6 K + 6 * zeroField_Lj 4 K + 15 * zeroField_Lj 2 K + 10 * zeroField_Lj 0 K) / 32

/-- The decimation coefficient `c₂ = (L₆ + 2 L₄ - L₂ - 2 L₀) / 32` of (D3). -/
def zeroField_c2 (K : ℝ) : ℝ :=
  (zeroField_Lj 6 K + 2 * zeroField_Lj 4 K - zeroField_Lj 2 K - 2 * zeroField_Lj 0 K) / 32

/-- The decimation coefficient `c₄ = (L₆ - 2 L₄ - L₂ + 2 L₀) / 32` of (D3). -/
def zeroField_c4 (K : ℝ) : ℝ :=
  (zeroField_Lj 6 K - 2 * zeroField_Lj 4 K - zeroField_Lj 2 K + 2 * zeroField_Lj 0 K) / 32

/-- The decimation coefficient `c₆ = (L₆ - 6 L₄ + 15 L₂ - 10 L₀) / 32` of (D3). -/
def zeroField_c6 (K : ℝ) : ℝ :=
  (zeroField_Lj 6 K - 6 * zeroField_Lj 4 K + 15 * zeroField_Lj 2 K - 10 * zeroField_Lj 0 K) / 32

/-- The elementary symmetric polynomial `E_k(s)` of six spins. -/
def zeroField_E (k : ℕ) (s : Fin 6 → ℝ) : ℝ :=
  ∑ A ∈ (Finset.univ : Finset (Fin 6)).powersetCard k, ∏ i ∈ A, s i

/-- The even sublattice `A = {x : Σ_i x_i even}` of the torus (well defined for even `L`). -/
def zeroField_evenSites (L : ℕ) [NeZero L] : Finset (InfraSite L) :=
  Finset.univ.filter fun x ↦ Even (∑ i, (x i).val)

/-- The six neighbour spins of `y` in the configuration `τ` (minus-set), ordered
`±e₀, ±e₁, ±e₂`. -/
def zeroField_nbSpins (L : ℕ) [NeZero L] (τ : Finset (InfraSite L)) (y : InfraSite L) :
    Fin 6 → ℝ :=
  fun k ↦ spin τ (if k.val % 2 = 0 then y + infraUnit L ⟨k.val / 2, by omega⟩
    else y - infraUnit L ⟨k.val / 2, by omega⟩)

/-- The octahedral retained-spin partition function of (D6) (without the constant prefactor). -/
def zeroField_octZ (L : ℕ) [NeZero L] (K : ℝ) : ℝ :=
  ∑ τ ∈ (zeroField_evenSites L).powerset, Real.exp (∑ y ∈ (zeroField_evenSites L)ᶜ,
    (zeroField_c2 K * zeroField_E 2 (zeroField_nbSpins L τ y) +
      zeroField_c4 K * zeroField_E 4 (zeroField_nbSpins L τ y) +
      zeroField_c6 K * zeroField_E 6 (zeroField_nbSpins L τ y)))

/-! ### Cycle space -/

/-- Edge vectors over `F₂` on the torus bonds. -/
abbrev zeroField_EdgeVec (L : ℕ) [NeZero L] : Type := ↥(infraEdges L) → ZMod 2

/-- Hamming weight. -/
def zeroField_wt {ι : Type*} [Fintype ι] (c : ι → ZMod 2) : ℕ :=
  (Finset.univ.filter fun i ↦ c i ≠ 0).card

/-- The boundary map `∂₁ : C₁ → C₀` over `F₂`. -/
def zeroField_bdry (L : ℕ) [NeZero L] :
    zeroField_EdgeVec L →ₗ[ZMod 2] (InfraSite L → ZMod 2) where
  toFun c v := ∑ e ∈ Finset.univ.filter (fun e : ↥(infraEdges L) ↦ v ∈ (e : Sym2 _)), c e
  map_add' a b := by
    funext v
    simp [Finset.sum_add_distrib]
  map_smul' r a := by
    funext v
    simp [Finset.mul_sum]

/-- The cycle space `C = ker ∂₁` (even edge sets). -/
def zeroField_cycles (L : ℕ) [NeZero L] : Submodule (ZMod 2) (zeroField_EdgeVec L) :=
  LinearMap.ker (zeroField_bdry L)

/-- The four edges of the plaquette at `x` in the coordinate plane `(i, j)`. -/
def zeroField_plaqEdges (L : ℕ) [NeZero L] (x : InfraSite L) (i j : Fin 3) :
    Finset (Sym2 (InfraSite L)) :=
  {s(x, x + infraUnit L i), s(x + infraUnit L i, x + infraUnit L i + infraUnit L j),
    s(x + infraUnit L j, x + infraUnit L i + infraUnit L j), s(x, x + infraUnit L j)}

/-- Plaquettes: a base point and an ordered pair `i < j`. -/
abbrev zeroField_Plaq (L : ℕ) : Type := InfraSite L × {p : Fin 3 × Fin 3 // p.1 < p.2}

/-- The boundary `∂₂ p` of a plaquette as an edge vector. -/
def zeroField_plaqVec (L : ℕ) [NeZero L] (p : zeroField_Plaq L) : zeroField_EdgeVec L :=
  fun e ↦ if (e : Sym2 _) ∈ zeroField_plaqEdges L p.1 p.2.1.1 p.2.1.2 then 1 else 0

/-- The null-homologous cycles `C_triv = im ∂₂`. -/
def zeroField_trivCycles (L : ℕ) [NeZero L] : Submodule (ZMod 2) (zeroField_EdgeVec L) :=
  Submodule.span (ZMod 2) (Set.range (zeroField_plaqVec L))

/-- `W(t) = Σ_{c ∈ C} t^{|c|}`. -/
def zeroField_W (L : ℕ) [NeZero L] (t : ℝ) : ℝ :=
  ∑ c ∈ Finset.univ.filter (· ∈ zeroField_cycles L), t ^ zeroField_wt c

/-- `W₀(t) = Σ_{c ∈ C_triv} t^{|c|}` (the trivial homology sector). -/
def zeroField_W0 (L : ℕ) [NeZero L] (t : ℝ) : ℝ :=
  ∑ c ∈ Finset.univ.filter (· ∈ zeroField_trivCycles L), t ^ zeroField_wt c

/-- The unfrustrated plaquette gauge partition function on the dual torus:
`Z_g⁰(K*) = Σ_{a : plaquettes → F₂} exp(K* Σ_e (-1)^{(∂₂ a)_e})`. -/
def zeroField_gaugeZ (L : ℕ) [NeZero L] (Kd : ℝ) : ℝ :=
  ∑ a : zeroField_Plaq L → ZMod 2, Real.exp (Kd * ∑ e : ↥(infraEdges L),
    (if (∑ p, a p • zeroField_plaqVec L p) e = 0 then (1 : ℝ) else -1))

/-- The cycle polynomial `W` as a polynomial. -/
def zeroField_Wpoly (L : ℕ) [NeZero L] : ℝ[X] :=
  ∑ c ∈ Finset.univ.filter (· ∈ zeroField_cycles L), Polynomial.X ^ zeroField_wt c

/-! ### Second elimination -/

/-- The modular code `φ(x) = x₁ + 3x₂ + 5x₃ mod 12` on a torus with `12 ∣ L`. -/
def zeroField_phi (L : ℕ) (h : 12 ∣ L) (x : InfraSite L) : ZMod 12 :=
  ZMod.castHom h (ZMod 12) (x 0 + 3 * x 1 + 5 * x 2)

/-- The second-stage block weight `W_K(H₁, …, H₆)`. -/
def zeroField_Wsecond (K : ℝ) (H : Fin 6 → ℝ) : ℝ :=
  ∏ i, 2 * Real.cosh (K * (H i + 1)) + ∏ i, 2 * Real.cosh (K * (H i - 1))

end

end Ising3D
