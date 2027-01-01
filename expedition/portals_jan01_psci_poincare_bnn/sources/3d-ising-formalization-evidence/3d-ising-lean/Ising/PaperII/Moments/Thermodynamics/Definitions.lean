import Ising.Shared.Pressure.LeeYang.LeeYangMeasure
import Ising.PaperII.Moments.Recovery.Definitions

/-!
# Stage ExAG: the thermodynamic measure, the magnetization and the regularized kernel
# (definitions)

Definitions of section 3.3 of
`manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex` ("On the exact solution
of the three-dimensional Ising model"), tex 592-685, conventions E3, E5, E6 of the stage plan.

* `exAG_mu K`: the Lee–Yang measure `μ_K` of the library on the unit circle (the measure of
  `exists_leeYang_measure`; it is unique, see `exAG_mu_unique`);
* `exAG_nu K`: the thermodynamic measure `ν_K` on `[0,1]`, the push-forward of `μ_K` under the
  fold `e^{iθ} ↦ λ = cos²(θ/2) = (1 + cos θ)/2` of (ons:fold);
* `exAG_mag K h`: the magnetization `m(K, h) = ∂_h ψ₃(K, h)` of (ons:field-mag);
* `exAG_kernel K u`: the regularized kernel `𝒦(K, u)` of (ons:regularized-kernel), built from the
  arithmetic kernel `exAF_Aiso` (balanced residues), exactly as printed;
* `exAG_AisoB y ξ`, `exAG_kernelB K u`: the same two kernels with the moment polynomials `B_n`
  themselves in place of the balanced residues of their coefficients (the "`B_n` form" in which
  the stage is proved first);
* `exAG_Recovery`: the recovery identity (ons:recovery) of stage ExAF, as a proposition; it is
  the only input of the stage that comes from stage ExAF, and it identifies the two forms.

The paper constructs `ν_K` as the weak limit of the folded empirical measures of the zeros on
tori; that this construction gives `exAG_nu K` is a bridge theorem of stage ExAH. Here `ν_K` is
characterised by its moments (`ExAGMeasure.lean`).
-/

open MeasureTheory Polynomial

set_option autoImplicit false

namespace Ising3D

noncomputable section

/-- The Lee–Yang measure `μ_K` on the unit circle: for `K ≥ 0` the inversion-invariant probability
measure with cosine moments `-n b_n(K)` given by `exists_leeYang_measure` (unique by
`leeYang_measure_form`); the Dirac mass at `1` for `K < 0` (junk value, never used). -/
def exAG_mu (K : ℝ) : Measure Circle :=
  if hK : 0 ≤ K then Classical.choose (exists_leeYang_measure K hK) else Measure.dirac 1

/-- The thermodynamic measure `ν_K` of tex 639-644: the push-forward of the Lee–Yang measure under
the fold `z = e^{iθ} ↦ λ = cos²(θ/2) = (1 + Re z)/2` of (ons:fold). -/
def exAG_nu (K : ℝ) : Measure ℝ := (exAG_mu K).map fun z : Circle ↦ (1 + (z : ℂ).re) / 2

/-- The magnetization `m(K, h) = ∂_h ψ₃(K, h)` of (ons:field-mag), tex 652-655, as the derivative
of the library pressure in the field. For `K ≥ 0` and `h > 0` it is a genuine derivative
(`exAG_mag_hasDerivAt`). -/
def exAG_mag (K h : ℝ) : ℝ := deriv (fun h : ℝ ↦ pressure (fun _ ↦ K) h) h

/-- The regularized kernel `𝒦(K, u) = (2u/(1 - u²)) A_iso(y, d(K)(1 - u²))` of
(ons:regularized-kernel), tex 601-603, with `y = e^{-4K}`, `d(K) = (1 - y)/4`. The paper uses it
for `0 < u < 1`; the values at the endpoints are junk (at `u = 1` a division by zero) and the
endpoint behaviour is stated through limits and a continuous extension. -/
def exAG_kernel (K u : ℝ) : ℝ :=
  2 * u / (1 - u ^ 2) * exAF_Aiso (exAE_y K) (exAE_d K * (1 - u ^ 2))

/-- The arithmetic kernel in `B_n` form: `Σ_{n ≥ 1} ξ^n B_n(y)`, the series (ons:arithmetic-kernel)
with the recovered polynomial `B_n(y)` of (ons:recovery) in place of
`Σ_k y^k bal(b_{n,k})`. The index `n ≥ 1` is written `n + 1`; the value is a `tsum`, meaningful
where the series is summable. -/
def exAG_AisoB (y ξ : ℝ) : ℝ := ∑' n : ℕ, ξ ^ (n + 1) * aeval y (exAE_B (n + 1))

/-- The regularized kernel in `B_n` form: (ons:regularized-kernel) with `exAG_AisoB` in place of
the arithmetic kernel. -/
def exAG_kernelB (K u : ℝ) : ℝ :=
  2 * u / (1 - u ^ 2) * exAG_AisoB (exAE_y K) (exAE_d K * (1 - u ^ 2))

/-- The recovery identity (ons:recovery) of Theorem ons:height, as a proposition: for every
`n ≥ 1` and every `k`, the balanced residue modulo `2^{9n}` of the canonical representative of
`b_{n,k}` is the coefficient `[y^k] B_n`. It is a theorem of stage ExAF (`exAF_recovery`); stage
ExAG uses it as its single hypothesis `hrec` to pass from the `B_n` forms to the residue forms. -/
def exAG_Recovery : Prop :=
  ∀ n k : ℕ, 1 ≤ n → exAA_bal (2 ^ (9 * n)) ((exAF_b n k).val : ℤ) = (exAE_B n).coeff k

end

end Ising3D
