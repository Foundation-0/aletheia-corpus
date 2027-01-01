import Ising.PaperII.Numerics.TreeBounds.NumericData

/-!
# Order-34 speed-up S4: the numerical check at `z = 1` (II.9)

Kernel computation (`decide +kernel` on natural-number lists): the certificate of
`BndNumericData.lean` evaluated at `z = 1` is a fixed point of the majorant system truncated to
`x`-degree `< 35`, and its `B_L` entry is `Σ_r x^r (1 + r A_H)^6` (`bndN_sysOK`).  With
`bndN_eval_P` this gives the values `P_m(1)` of `P_m = 2 Maj_m`, which bound its coefficients.
-/

set_option autoImplicit false

namespace Ising3D

/-- `A_L = Σ_r x^r (1 + r A_H)^5` at `z = 1`, modulo `x^35`. -/
theorem bndN_check1_AL : bndN_evalL 1 bndN_certAL =
    bndN_lightL 35 1 5 (bndN_pows 35 (bndN_evalL 1 bndN_certAH) 5) := by
  decide +kernel

/-- `A_H = x Q^5 + x Q^6 A_H` with `Q = 1 + A_L` at `z = 1`, modulo `x^35`. -/
theorem bndN_check1_AH : bndN_evalL 1 bndN_certAH =
    bndN_add 35 (bndN_shift 35 (bndN_pow 35 (bndN_affine 35 1 (bndN_evalL 1 bndN_certAL)) 5))
      (bndN_shift 35 (bndN_mul 35 (bndN_pow 35 (bndN_affine 35 1 (bndN_evalL 1 bndN_certAL)) 6)
        (bndN_evalL 1 bndN_certAH))) := by
  decide +kernel

/-- `B_H = x Q^6 (1 + B_H)` at `z = 1`, modulo `x^35`. -/
theorem bndN_check1_BH : bndN_evalL 1 bndN_certBH =
    bndN_shift 35 (bndN_mul 35 (bndN_pow 35 (bndN_affine 35 1 (bndN_evalL 1 bndN_certAL)) 6)
      (bndN_affine 35 1 (bndN_evalL 1 bndN_certBH))) := by
  decide +kernel

/-- `B_L = Σ_r x^r (1 + r A_H)^6` at `z = 1`, modulo `x^35`. -/
theorem bndN_check1_BL : bndN_evalL 1 bndN_certBL =
    bndN_lightL 35 1 6 (bndN_pows 35 (bndN_evalL 1 bndN_certAH) 6) := by
  decide +kernel

/-- The four checks at `z = 1`. -/
theorem bndN_check1 : bndN_sysOK 1 (bndN_evalL 1 bndN_certAL) (bndN_evalL 1 bndN_certAH)
    (bndN_evalL 1 bndN_certBH) (bndN_evalL 1 bndN_certBL) :=
  ⟨bndN_check1_AL, bndN_check1_AH, bndN_check1_BH, bndN_check1_BL⟩

end Ising3D
