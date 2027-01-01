import Ising.Shared.Strips.Slices.StripLayers

/-!
# Strips with one variable per bond

The transfer recursion of a strip with a fixed finite cross-section `Ω`, with an independent
variable `w_b` for every bond `b` of the cross-section and coefficients that are rational
functions of `q = x²`. Only the even subsets of `Ω` occur as states. The kernel is
`T(S', S) = τ(S Δ S') q^{|S|/2}`, where `τ(D)` is the generating polynomial of the sets of bonds
whose set of odd sites is `D`.
-/

namespace Ising3D

/-- Formal power series in one variable per bond, with coefficients rational in `q`. -/
abbrev BondSeries : Type := MvPowerSeries Bond (RatFunc ℚ)

/-- The monomial `∏_{b ∈ B} w_b`. -/
noncomputable def bondMonomial (B : Finset Bond) : BondSeries := ∏ b ∈ B, MvPowerSeries.X b

/-- `τ_𝔅(D) = Σ_{B ⊆ 𝔅, ∂B = D} ∏_{b ∈ B} w_b`: the sets of bonds of `𝔅` with odd sites `D`. -/
noncomputable def bondSource (𝔅 : Finset Bond) (D : Finset Site) : BondSeries :=
  ∑ B ∈ 𝔅.powerset.filter (fun B ↦ oddSites B = D), bondMonomial B

/-- The states of the strip: the subsets of the cross-section with an even number of sites. -/
def evenStates (Ω : Finset Site) : Finset (Finset Site) :=
  Ω.powerset.filter fun S ↦ Even S.card

/-- The transfer kernel `T(S', S) = τ(S Δ S') q^{|S|/2}`. -/
noncomputable def bondKernel (𝔅 : Finset Bond) (S' S : Finset Site) : BondSeries :=
  bondSource 𝔅 (symmDiff S S') * MvPowerSeries.C ((RatFunc.X : RatFunc ℚ) ^ (S.card / 2))

/-- `(lam, xi)` is the formal eigenpair of the strip `(Ω, 𝔅)` on the branch of the empty state:
`T xi = lam xi`, `xi_∅ = 1`, `lam = 1 + O(w)` and `xi_S = O(w)` for `S ≠ ∅`. -/
structure IsBondEigenpair (Ω : Finset Site) (𝔅 : Finset Bond) (lam : BondSeries)
    (xi : Finset Site → BondSeries) : Prop where
  /-- The eigenvalue is `1` at `w = 0`. -/
  constantCoeff_lam : MvPowerSeries.constantCoeff lam = 1
  /-- Normalisation of the eigenvector. -/
  xi_empty : xi ∅ = 1
  /-- The other components of the eigenvector vanish at `w = 0`. -/
  constantCoeff_xi : ∀ S ∈ evenStates Ω, S ≠ ∅ → MvPowerSeries.constantCoeff (xi S) = 0
  /-- The eigen-equation. -/
  eigen : ∀ S' ∈ evenStates Ω, lam * xi S' = ∑ S ∈ evenStates Ω, bondKernel 𝔅 S' S * xi S

end Ising3D
