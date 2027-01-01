import Ising.PaperII.Automata.GreenFunctions.Definitions
import Ising.PaperII.Cubic.Lattices.Phi
import Ising.Shared.ClosedForms.Onsager.Definitions

/-!
# Stage NoGoD: the decomposition `F₃ = ½ TM log det 𝒜 + F_int` (definitions only)

The definitions of the stage, shared with the stages NoGoE and NoGoF. They are frozen: other
stages start from this file.

* `noGoD_lau`: the transport of the Laurent polynomial ring `Λ = ℤ[X₁^{±1}, X₂^{±1}, X₃^{±1}]`
  of stage AK (`cubAK_Lau`, exponents `Fin 3 → ℤ`) into the angle ring `onsager_Angle 3` of the
  Onsager class (complex coefficients, exponents `Fin 3 →₀ ℤ`).
* `noGoD_symPoly`: the symbol `𝒜(z, X) = A₀ + z 𝒜₁` as an `18 × 18` matrix of polynomials in the
  coupling `z` (variable `0` of `Fin 1`) with Laurent-polynomial coefficients in three angles.
* `noGoD_P`: the Onsager symbol `det 𝒜(z, X)` of the Pfaffian part.
* `noGoD_tau k`: `τ_k = [z^k X^0] Tr(𝒜₁ 𝒢)`, defined structurally as the constant term in the
  angles of the trace of `𝒜₁ · [z^k] 𝒢`.
* `noGoD_Fpf`: the Pfaffian part `F_pf = ∑_{n ≥ 1} τ_{n-1} zⁿ / (2n)`.
* `noGoD_Fint`: the interacting part `F_int = F₃ - F_pf`.
* `noGoD_S L`: the ratio `S_L = Haf W_L / Pf A_L ∈ ℤ⟦z⟧` on the decorated torus of size `L`.
-/

set_option autoImplicit false

namespace Ising3D

/-- The Laurent polynomial ring of stage AK inside the angle ring of the Onsager class. -/
noncomputable def noGoD_lau : cubAK_Lau →+* onsager_Angle 3 :=
  (AddMonoidAlgebra.mapRingHom (Fin 3 →₀ ℤ) (Int.castRingHom ℂ)).comp
    (AddMonoidAlgebra.mapDomainRingHom ℤ
      (Finsupp.addEquivFunOnFinite (ι := Fin 3) (M := ℤ)).symm.toAddMonoidHom)

/-- The symbol `𝒜(z, X) = A₀ + z 𝒜₁` as a matrix of polynomials in the coupling `z` (variable
`0` of `Fin 1`) with Laurent-polynomial coefficients in three angles. -/
noncomputable def noGoD_symPoly :
    Matrix (Fin 18) (Fin 18) (MvPolynomial (Fin 1) (onsager_Angle 3)) :=
  cubAK_A0 (MvPolynomial (Fin 1) (onsager_Angle 3)) +
    (MvPolynomial.X 0 : MvPolynomial (Fin 1) (onsager_Angle 3)) •
      cubAK_A1.map fun f ↦ MvPolynomial.C (noGoD_lau f)

/-- The Onsager symbol of the Pfaffian part: `det 𝒜(z, X)`. -/
noncomputable def noGoD_P : MvPolynomial (Fin 1) (onsager_Angle 3) :=
  noGoD_symPoly.det

/-- `τ_k = [z^k X^0] Tr(𝒜₁ 𝒢)`: the constant term in the angles of the trace of `𝒜₁ · [z^k] 𝒢`
(defined structurally; the explicit Green coefficients are `noGoD_tau_eq`). -/
noncomputable def noGoD_tau (k : ℕ) : ℤ :=
  (Matrix.trace (cubAK_A1 * cubAK_G.map (PowerSeries.coeff k))).coeff 0

/-- The Pfaffian part `F_pf = ½ TM log det 𝒜 = ∑_{n ≥ 1} τ_{n-1} zⁿ / (2n)`. -/
noncomputable def noGoD_Fpf : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ if n = 0 then 0 else (noGoD_tau (n - 1) : ℚ) / (2 * n)

/-- The interacting part `F_int = F₃ - F_pf`. -/
noncomputable def noGoD_Fint : PowerSeries ℚ :=
  cubAB_F3 - noGoD_Fpf

/-- The ratio `S_L = Haf W_L / Pf A_L ∈ ℤ⟦z⟧`. -/
noncomputable def noGoD_S (L : ℕ) [NeZero L] : PowerSeries ℤ :=
  cubAI_Haf (cubAK_WL (PowerSeries ℤ) L PowerSeries.X) *
    Ring.inverse (cubAI_Pf (cubAK_AL (PowerSeries ℤ) L PowerSeries.X))

end Ising3D
