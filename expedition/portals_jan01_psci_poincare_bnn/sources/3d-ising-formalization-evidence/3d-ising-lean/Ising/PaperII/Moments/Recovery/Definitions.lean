import Ising.PaperII.Moments.Transforms.Bal
import Ising.PaperII.Moments.Heights.Definitions

/-!
# Stage ExAF: residues of the moment polynomials and the arithmetic kernel (frozen definitions)

Definitions of section 3.3.2 of
`manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex` ("On the exact solution
of the three-dimensional Ising model"), convention E5 of the stage plan.

* `exAF_b n k`, the residue `b_{n,k} = [y^k] B_n(y) mod 2^{9n}` of (ons:residues), tex 577-581,
  as an element of `ZMod (2^(9n))`;
* `exAF_Aiso y ξ`, the arithmetic generating kernel
  `A_iso(y, ξ) = Σ_{n ≥ 1} ξ^n Σ_{k=0}^{2n} y^k bal_{2^{9n}}(b_{n,k})` of (ons:arithmetic-kernel),
  tex 586-589, with the balanced residue `exAA_bal` applied to the canonical representative of
  `b_{n,k}`, exactly as printed (the kernel is built from the residues, not from `B_n`).

That the balanced residues are the coefficients of `B_n` (ons:recovery) and that the kernel is
`Σ_n B_n(y) ξ^n` are theorems of the stage (files `ExAFRecovery.lean`, `ExAFMain.lean`).

Nothing is evaluated at numerals: every later statement about these objects is universally
quantified.
-/

open Polynomial

set_option autoImplicit false

namespace Ising3D

noncomputable section

/-- The residue `b_{n,k} = [y^k] B_n(y) mod 2^{9n}` of (ons:residues), tex 577-581. -/
def exAF_b (n k : ℕ) : ZMod (2 ^ (9 * n)) := ((exAE_B n).coeff k : ZMod (2 ^ (9 * n)))

/-- The arithmetic generating kernel
`A_iso(y, ξ) = Σ_{n ≥ 1} ξ^n Σ_{k=0}^{2n} y^k bal_{2^{9n}}(b_{n,k})` of (ons:arithmetic-kernel),
tex 586-589; the index `n ≥ 1` is written `n + 1`, and the balanced residue is applied to the
canonical representative `(b_{n,k}).val` of the residue. The value is the `tsum`, so it is
meaningful where the series is summable (see `exAF_Aiso_hasSum`). -/
def exAF_Aiso (y ξ : ℝ) : ℝ :=
  ∑' n : ℕ, ξ ^ (n + 1) * ∑ k ∈ Finset.range (2 * (n + 1) + 1),
    y ^ k * (exAA_bal (2 ^ (9 * (n + 1))) ((exAF_b (n + 1) k).val : ℤ) : ℝ)

end

end Ising3D
