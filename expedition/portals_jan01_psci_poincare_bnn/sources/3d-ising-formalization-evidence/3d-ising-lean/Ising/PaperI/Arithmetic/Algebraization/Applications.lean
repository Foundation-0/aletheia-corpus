import Ising.PaperI.ComplexAnalysis.GreenFunctions.HarnackChain
import Ising.PaperI.Arithmetic.Algebraization.Pole
import Ising.PaperI.Arithmetic.Algebraization.Hilbert
import Ising.PaperI.Arithmetic.LocalFields.WeierstrassMain

/-!
# Residual gaps of the verifying audit in the later sections and appendices (leaf of `CombQ2X*`)

The verifying audit (`evidence/audit3_2026_12_01/AUDIT4_verification_2026_12_01.txt`) listed
places of `manuscript/ising_obstructions_combined.tex` where the library did not state what the
tex says. Those in the isotropic proofs and the appendices are closed in the files imported
here; this file gives one entry point per item.

* **X1** (LOp1, Weierstrass clause, l.3178-3190): in the tex's own field `E`, the coefficient
  field, `O_E ≅ K₀⟦t⟧`, the Eisenstein polynomial `Q` of the uniformiser over `K₀⟦w⟧`, the
  division `W(T) - w = A Q` with `A` a unit, and `v(Q_T(t)) = v(W'(t)) = exp(-δ)`
  (`CombQ2XWeier*.lean`).
* **X2** (POp3, l.2001-2015): the chain-rule identity displayed at l.2008 and the pole bound it
  gives, with the valuation hypothesis discharged (`CombQ2XPole.lean`).
* **X3** (HIp1, l.2222-2240): the separant step at the field `ℚ((z))` with `d/dz`
  (`CombQ2XHilbert.lean`).
* **X4** (l.2460-2473): the Harnack chain at the points of the fibre over `0` and the lower bound
  `r_R ≥ c log R - C` with `c = (1 + Σ_i e_i C_i)⁻¹`, along the tex's derivation
  (`CombQ2XGreen.lean`).
-/

set_option autoImplicit false

namespace Ising3D

/-- **X1** (l.3178-3190): the Weierstrass clause of Appendix D in the field `E`. -/
alias combQ2X_main_X1 := combQ2X_we_LOp1_weierstrass

/-- **X2** (l.2008): the chain-rule identity `Σ_j B_j(b) w^j = 𝓡_B(v(w))`. -/
alias combQ2X_main_X2 := combQ2X_chain_inverse

/-- **X2** (l.2010-2015): the pole bound in norm units. -/
alias combQ2X_main_X2_pole := combQ2X_pole_B_norm

/-- **X3** (l.2222-2240): the separant step at `ℚ((z))` with `d/dz`. -/
alias combQ2X_main_X3 := combQ2X_hilbert_algebra_laurent

/-- **X4** (l.2460-2472): the Harnack chain at the fibre points. -/
alias combQ2X_main_X4 := combQ2X_green_harnack_chain

/-- **X4** (l.2470-2472): `r_R ≥ c log R - C` with the explicit `c`. -/
alias combQ2X_main_X4_lower := combQ2X_green_lower_explicit

end Ising3D
