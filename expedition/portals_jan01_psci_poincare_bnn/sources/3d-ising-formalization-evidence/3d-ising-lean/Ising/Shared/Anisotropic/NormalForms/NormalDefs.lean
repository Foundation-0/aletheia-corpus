import Ising.Shared.Strips.Bonds.BondAmp
import Ising.Shared.Strips.Bonds.BondStripDefs

/-!
# The resonant normal form: definitions

Definitions behind the statements of Lemma `aniso:normal` (resonant normal form) and Lemma
`aniso:ends` (minimal transition amplitudes) of the anisotropic section
(`CombAnisoAuxNormal.lean`).

Setting. `Ω` is a finite transverse grid with bonds `𝔅`; the states are the even subsets of `Ω`;
`k(S) = |S|/2` and `D = diag(q^{k(S)})`; `X_b` flips the two ends of the bond `b`; in the
variables `c_b = artanh w_b` the transfer matrix is `T = C_G D exp W₀`, `W₀ = Σ_b c_b X_b`, with
the central scalar `C_G = ∏_b (1 - w_b²)^{1/2}`. Since `C_G` is central, the conjugation identity
of the normal form is stated for `D exp W₀`. Matrices have entries in `BondSeries` (formal power
series in one variable `c_b` per bond, coefficients in `ℚ(q)`); "regular at `ζ`" means that all
coefficients lie in `regAt ζ`; identities "mod degree `> 2m`" compare all coefficients of total
degree `≤ 2m`, and `exp` is truncated at degree `2m` (exact modulo degree `> 2m` for matrices
without constant term).
-/

open Finset

namespace Ising3D

/-- The states of the transverse grid `Ω`: its even subsets. -/
abbrev combA_State (Ω : Finset Site) : Type := ↥(evenStates Ω)

/-- Matrices on the states of `Ω` with entries in `BondSeries`. -/
abbrev combA_Mat (Ω : Finset Site) : Type :=
  Matrix (combA_State Ω) (combA_State Ω) BondSeries

/-- The empty state. -/
def combA_vac (Ω : Finset Site) : combA_State Ω :=
  ⟨∅, mem_evenStates.2 ⟨Finset.empty_subset Ω, by simp⟩⟩

/-- The bond flip `X_b`: the entry from `S` to `S'` is `1` if `S' = S Δ ∂b` and `0` otherwise. -/
noncomputable def combA_flip (Ω : Finset Site) (b : Bond) : combA_Mat Ω := fun S' S ↦
  if (S' : Finset Site) = symmDiff (S : Finset Site) {b.1, b.1 + unitVec b.2} then 1 else 0

/-- The diagonal matrix `D = diag(q^{k(S)})`, `k(S) = |S|/2`. -/
noncomputable def combA_diagD (Ω : Finset Site) : combA_Mat Ω :=
  Matrix.diagonal fun S ↦ MvPowerSeries.C ((RatFunc.X : RatFunc ℚ) ^ ((S : Finset Site).card / 2))

/-- The exponent `W₀ = Σ_{b ∈ 𝔅} c_b X_b` of the transfer matrix in the variables `c_b`. -/
noncomputable def combA_W0 (Ω : Finset Site) (𝔅 : Finset Bond) : combA_Mat Ω :=
  ∑ b ∈ 𝔅, (MvPowerSeries.X b : BondSeries) • combA_flip Ω b

/-- The exponential truncated at degree `d`: `Σ_{k ≤ d} W^k / k!`. -/
noncomputable def combA_expTrunc {Ω : Finset Site} (W : combA_Mat Ω) (d : ℕ) : combA_Mat Ω :=
  ∑ k ∈ Finset.range (d + 1),
    (MvPowerSeries.C ((k.factorial : RatFunc ℚ)⁻¹) : BondSeries) • W ^ k

/-- Two matrices agree modulo terms of total degree `> d`. -/
def combA_EqModDeg {Ω : Finset Site} (d : ℕ) (M N : combA_Mat Ω) : Prop :=
  ∀ S' S : combA_State Ω, ∀ μ : Bond →₀ ℕ, μ.degree ≤ d →
    MvPowerSeries.coeff μ (M S' S) = MvPowerSeries.coeff μ (N S' S)

/-- The boundary `∂ν` of a multidegree: the odd sites of the bonds of odd multiplicity. -/
noncomputable def combA_bdry (ν : Bond →₀ ℕ) : Finset Site :=
  oddSites (ν.support.filter fun b ↦ Odd (ν b))

/-- The properties of the exponent `W'` of the resonant normal form: every coefficient is
regular at `ζ`, there is no constant term, the coefficient of `c^ν` carries `S` to `S Δ ∂ν`
(boundary multigrading), only resonant entries occur (`k(S') - k(S) ∈ rℤ`), the edge support of
`ν` is connected, and the coefficient acts as the identity on the sites outside the support
(its entries depend only on the restriction of the state to the sites of the support). -/
structure combA_IsResonantNormal {Ω : Finset Site} (ζ : ℂ) (r : ℕ) (W : combA_Mat Ω) :
    Prop where
  /-- Every coefficient is regular at `ζ`. -/
  regular : ∀ S' S, seriesRegAt ζ (W S' S)
  /-- No constant term. -/
  noConst : ∀ S' S, MvPowerSeries.constantCoeff (W S' S) = 0
  /-- Boundary multigrading. -/
  grading : ∀ S' S (ν : Bond →₀ ℕ), MvPowerSeries.coeff ν (W S' S) ≠ 0 →
    (S' : Finset Site) = symmDiff (S : Finset Site) (combA_bdry ν)
  /-- Only resonant entries. -/
  resonant : ∀ S' S (ν : Bond →₀ ℕ), MvPowerSeries.coeff ν (W S' S) ≠ 0 →
    (r : ℤ) ∣ (((S' : Finset Site).card / 2 : ℕ) : ℤ) - (((S : Finset Site).card / 2 : ℕ) : ℤ)
  /-- Connected edge support. -/
  connected : ∀ S' S (ν : Bond →₀ ℕ), MvPowerSeries.coeff ν (W S' S) ≠ 0 →
    bondConnects ν.support (sitesOf ν.support)
  /-- Identity on the remaining sites. -/
  localized : ∀ (ν : Bond →₀ ℕ) (S T S' T' : combA_State Ω),
    (S : Finset Site) ∩ sitesOf ν.support = (T : Finset Site) ∩ sitesOf ν.support →
    (S' : Finset Site) = symmDiff (S : Finset Site) (combA_bdry ν) →
    (T' : Finset Site) = symmDiff (T : Finset Site) (combA_bdry ν) →
    MvPowerSeries.coeff ν (W S' S) = MvPowerSeries.coeff ν (W T' T)

/-- A resonant normal form of the transfer matrix through degree `2m`, `m = 2r - 1`: an invertible
matrix `A = I + O(c)` regular at `ζ` (inverse `B`) and an exponent `W'` with the properties of
`combA_IsResonantNormal`, such that `A (D exp W₀) A⁻¹ ≡ D exp W'` modulo degree `> 2m`. -/
def combA_IsNormalForm (ζ : ℂ) (r : ℕ) (Ω : Finset Site) (𝔅 : Finset Bond)
    (A B W : combA_Mat Ω) : Prop :=
  A * B = 1 ∧ B * A = 1 ∧
    (∀ S' S, MvPowerSeries.constantCoeff (A S' S) = if S' = S then 1 else 0) ∧
    (∀ S' S, seriesRegAt ζ (A S' S)) ∧ combA_IsResonantNormal ζ r W ∧
    combA_EqModDeg (2 * (2 * r - 1))
      (A * (combA_diagD Ω * combA_expTrunc (combA_W0 Ω 𝔅) (2 * (2 * r - 1))) * B)
      (combA_diagD Ω * combA_expTrunc W (2 * (2 * r - 1)))

end Ising3D
