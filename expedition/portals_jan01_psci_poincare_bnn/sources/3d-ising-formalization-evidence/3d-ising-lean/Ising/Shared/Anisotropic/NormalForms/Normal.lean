import Ising.Shared.Anisotropic.NormalForms.NormalEnds
import Ising.Shared.Anisotropic.NormalForms.NormalExist

/-!
# The resonant normal form and the minimal transition amplitudes

Locked statements of Lemma `aniso:normal` (resonant normal form) and Lemma `aniso:ends` (minimal
transition amplitudes) of the anisotropic section, in the manuscript's own form. The definitions
are in `CombAnisoAuxNormalDefs.lean`.

* `combA_minimal_transition` (Lemma `aniso:ends`) holds for every normal form: the proof
  (`CombAnisoAuxNormalEnds.lean`) compares `A ψ`, `ψ = D ξ` the eigenvector of the strip with one
  variable per bond, with the vacuum row of the normal form, and reads off the residue of `ξ_X`
  (`coeff_bondXi_residue`); the value at `ζ` does not depend on the choice of the normal form.
* `combA_resonant_normal_form` (Lemma `aniso:normal`): the normal form is built by induction
  over the degree (`CombAnisoAuxNormalExist.lean`): the homological step divides the
  non-resonant part of the new terms by the units `q^{k(S) - k(S')} - 1`; locality is preserved
  by products (`CombAnisoAuxNormalLoc.lean`), and connectedness of the new terms follows from the
  cluster property of products of exponentials of connected local generators
  (`CombAnisoAuxNormalClus.lean`), which replaces the Baker–Campbell–Hausdorff argument.
-/

open Finset

namespace Ising3D

/-- **Resonant normal form (Lemma `aniso:normal`).** For a primitive `r`-th root of unity `ζ`
(`r ≥ 2`) and a finite transverse grid `(Ω, 𝔅)`, the transfer matrix has a resonant normal form
through degree `2m`, `m = 2r - 1`. -/
theorem combA_resonant_normal_form {ζ : ℂ} {r : ℕ} (hr : 2 ≤ r) (hζ : IsPrimitiveRoot ζ r)
    (Ω : Finset Site) (𝔅 : Finset Bond) (h𝔅 : 𝔅 ⊆ bonds Ω) :
    ∃ A B W : combA_Mat Ω, combA_IsNormalForm ζ r Ω 𝔅 A B W :=
  combAN_resonant_normal_form hr hζ Ω 𝔅 h𝔅

open Classical in
/-- **Minimal transition amplitudes (Lemma `aniso:ends`).** In any resonant normal form, the
coefficient of `c^ν` (`|ν| = m = 2r - 1`) of the transition from the empty state to a state `X`
of `2r` sites, evaluated at `ζ`, is `a_F(ζ)` if `ν = 1_F` for an all-odd spanning tree `F ⊆ 𝔅` of
`X` and `0` otherwise; for the reverse transition `a_F(ζ)` is replaced by `a_F(ζ⁻¹)`. -/
theorem combA_minimal_transition {ζ : ℂ} {r : ℕ} (hr : 2 ≤ r) (hζ : IsPrimitiveRoot ζ r)
    (Ω : Finset Site) (𝔅 : Finset Bond) (h𝔅 : 𝔅 ⊆ bonds Ω) (A B W : combA_Mat Ω)
    (hW : combA_IsNormalForm ζ r Ω 𝔅 A B W) (X : combA_State Ω)
    (hX : (X : Finset Site).card = 2 * r) (ν : Bond →₀ ℕ) (hν : ν.degree = 2 * r - 1) :
    ratEval ζ (MvPowerSeries.coeff ν (W X (combA_vac Ω))) =
        ∑ F ∈ 𝔅.powerset.filter (fun F ↦ IsOddSpanTree F X ∧ bondExp F = ν),
          ratEval ζ (bondAmp F) ∧
      ratEval ζ (MvPowerSeries.coeff ν (W (combA_vac Ω) X)) =
        ∑ F ∈ 𝔅.powerset.filter (fun F ↦ IsOddSpanTree F X ∧ bondExp F = ν),
          ratEval ζ⁻¹ (bondAmp F) :=
  combAN_minimal_transition hr hζ Ω 𝔅 h𝔅 A B W hW X hX ν hν

end Ising3D
