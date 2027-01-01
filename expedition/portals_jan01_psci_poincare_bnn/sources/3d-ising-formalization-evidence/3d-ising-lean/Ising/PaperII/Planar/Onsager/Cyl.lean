import Ising.PaperII.Planar.Onsager.CylAmp
import Ising.PaperII.Planar.Onsager.CylFree

set_option autoImplicit false

/-!
# Onsager's formula: the cylinder and its transfer matrix (stage P2U)

* `p2U_cyl_free`: the cylinder and the free box of the library differ by the `m + 1` closing bonds;
* `p2U_cyl_amp`: the partition function of the cylinder is the vacuum amplitude of the transfer
  matrix in the flip basis.
-/

open Finset Matrix

namespace Ising3D

/-- The partition functions of the cylinder and of the free box `n × (m + 1)` differ by the bonds
that close the rows: `|log Z_cyl - log Z_free| ≤ |K₁| (m + 1)`. -/
theorem p2U_cyl_free (n m : ℕ) [NeZero n] (K₁ K₂ : ℝ) :
    |Real.log (p2U_Zcyl n m K₁ K₂) - Real.log (p2N_ZF (p2N_box ![n, m + 1]) ![K₁, K₂] 0)| ≤
      |K₁| * (m + 1) :=
  p2U_cyl_free_aux n m K₁ K₂

/-- `Z_cyl = 2^n (2 cosh K₂)^{nm} ⟨∅| D (T D)^m |∅⟩`. -/
theorem p2U_cyl_amp (n m : ℕ) [NeZero n] (K₁ K₂ : ℝ) :
    (p2U_Zcyl n m K₁ K₂ : ℂ) =
      2 ^ n * (2 * (Real.cosh K₂ : ℂ)) ^ (n * m) * p2U_amp n m K₁ K₂ :=
  p2U_cyl_amp_aux n m K₁ K₂

end Ising3D
