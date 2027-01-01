import Ising.PaperII.Numerics.TreeBounds.NumericCheck01

/-!
# Order-34 speed-up S4: the numerical check at `z = 2^128` (II.9)

Kernel computation (`decide +kernel` on natural-number lists): the certificate of
`BndNumericData.lean` evaluated at `z = B = 2^128` is a fixed point of the majorant system
truncated to `x`-degree `< 35`, and its `B_L` entry is `Σ_r x^r (1 + r B A_H)^6`
(`bndN_sysOK`).  With `bndN_eval_P` this gives the values `P_m(B)` of `P_m = 2 Maj_m`, whose
base-`B` digits are its coefficients.
-/

set_option autoImplicit false

namespace Ising3D

/-- `A_L` evaluated at `z = B`, modulo `x^35`. -/
def bndN_AL_B : List ℕ := bndN_evalL bndN_B bndN_certAL

/-- `A_H` evaluated at `z = B`, modulo `x^35`. -/
def bndN_AH_B : List ℕ := bndN_evalL bndN_B bndN_certAH

/-- `B_H` evaluated at `z = B`, modulo `x^35`. -/
def bndN_BH_B : List ℕ := bndN_evalL bndN_B bndN_certBH

/-- `B_L` evaluated at `z = B`, modulo `x^35`. -/
def bndN_BL_B : List ℕ := bndN_evalL bndN_B bndN_certBL

/-- `A_L = Σ_r x^r (1 + r B A_H)^5` at `z = B`, modulo `x^35`. -/
theorem bndN_checkB_AL : bndN_AL_B = bndN_lightL 35 bndN_B 5 (bndN_pows 35 bndN_AH_B 5) := by
  decide +kernel

/-- `A_H = x Q^5 + x Q^6 A_H` with `Q = 1 + B A_L` at `z = B`, modulo `x^35`. -/
theorem bndN_checkB_AH : bndN_AH_B =
    bndN_add 35 (bndN_shift 35 (bndN_pow 35 (bndN_affine 35 bndN_B bndN_AL_B) 5))
      (bndN_shift 35 (bndN_mul 35 (bndN_pow 35 (bndN_affine 35 bndN_B bndN_AL_B) 6)
        bndN_AH_B)) := by
  decide +kernel

/-- `B_H = x Q^6 (1 + B_H)` at `z = B`, modulo `x^35`. -/
theorem bndN_checkB_BH : bndN_BH_B =
    bndN_shift 35 (bndN_mul 35 (bndN_pow 35 (bndN_affine 35 bndN_B bndN_AL_B) 6)
      (bndN_affine 35 1 bndN_BH_B)) := by
  decide +kernel

/-- `B_L = Σ_r x^r (1 + r B A_H)^6` at `z = B`, modulo `x^35`. -/
theorem bndN_checkB_BL : bndN_BL_B = bndN_lightL 35 bndN_B 6 (bndN_pows 35 bndN_AH_B 6) := by
  decide +kernel

/-- The four checks at `z = B`. -/
theorem bndN_checkB : bndN_sysOK bndN_B bndN_AL_B bndN_AH_B bndN_BH_B bndN_BL_B :=
  ⟨bndN_checkB_AL, bndN_checkB_AH, bndN_checkB_BH, bndN_checkB_BL⟩

end Ising3D
