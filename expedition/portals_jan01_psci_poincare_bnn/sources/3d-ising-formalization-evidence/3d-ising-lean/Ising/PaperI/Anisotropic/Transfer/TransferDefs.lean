import Ising.Shared.Anisotropic.NormalForms.Normal

/-!
# The transfer matrix `T = C_G D exp W₀`: definitions (audit entry NF0)

Definitions for the identity `T = C_G D exp W₀`, `c_e = artanh w_e`,
`C_G(w) = ∏_e (1 - w_e²)^{1/2}`, `W₀ = Σ_e c_e X_e` of
`manuscript/ising_obstructions_combined.tex`, l.565-575, in both sets of variables.

* One-variable series over `ℚ(q)`: `combQA_coshS`, `combQA_sinhS`, `combQA_sechS = 1/cosh`,
  `combQA_tanhS = sinh/cosh`, `combQA_artanhS = Σ_{n odd} xⁿ/n` and
  `combQA_sqrtS = exp(½ log(1 - x²)) = (1 - x²)^{1/2}`; their values at the bond variable
  (`combQA_tanh b`, `combQA_sech b`, `combQA_artanh b`, `combQA_sqrt b`).
* `combQA_kernel t Ω 𝔅`: the matrix `∏_{b ∈ 𝔅} (I + t_b X_b)` in expanded form, with entry
  `Σ_{B ⊆ 𝔅, ∂B = S Δ S'} ∏_{b ∈ B} t_b` from `S` to `S'`. For `t_b = w_b` it is the kernel
  `combAN_Pi` of the library; for `t_b = tanh c_b` it is the same matrix in the variables
  `c_b = artanh w_b` (`combQA_PiC`).
* `combQA_Tw = D ∏ (I + w_b X_b)` and `combQA_Tc = D ∏ (I + tanh(c_b) X_b)`: the transfer matrix
  (eq. `aniso:transfer`) in the variables `w` and `c`.
* `combQA_CGw = ∏ (1 - w_b²)^{1/2}` and `combQA_CGc = ∏ sech c_b` (the same scalar in the
  variables `c`), and the exponents `combA_W0` (variables `c`, library) and `combQA_W0w`
  (`Σ_b artanh(w_b) X_b`, variables `w`).
* `combQA_exp W`: the exponential of a matrix without constant term, defined coefficientwise:
  the coefficient of a monomial of degree `d` is that of `Σ_{k ≤ d} W^k/k!`.
-/

set_option autoImplicit false

open Finset

namespace Ising3D

/-! ### One-variable series -/

/-- `cosh x = Σ_{n even} xⁿ/n!` over `ℚ(q)`. -/
noncomputable def combQA_coshS : PowerSeries (RatFunc ℚ) :=
  PowerSeries.mk fun n ↦ if Even n then ((n.factorial : RatFunc ℚ))⁻¹ else 0

/-- `sinh x = Σ_{n odd} xⁿ/n!` over `ℚ(q)`. -/
noncomputable def combQA_sinhS : PowerSeries (RatFunc ℚ) :=
  PowerSeries.mk fun n ↦ if Odd n then ((n.factorial : RatFunc ℚ))⁻¹ else 0

/-- `sech x = 1/cosh x`. -/
noncomputable def combQA_sechS : PowerSeries (RatFunc ℚ) := combQA_coshS⁻¹

/-- `tanh x = sinh x / cosh x`. -/
noncomputable def combQA_tanhS : PowerSeries (RatFunc ℚ) := combQA_sinhS * combQA_sechS

/-- `artanh x = Σ_{n odd} xⁿ/n`. -/
noncomputable def combQA_artanhS : PowerSeries (RatFunc ℚ) :=
  PowerSeries.mk fun n ↦ if Odd n then ((n : RatFunc ℚ))⁻¹ else 0

/-- `(1 - x²)^{1/2} = exp(½ log(1 - x²))`. -/
noncomputable def combQA_sqrtS : PowerSeries (RatFunc ℚ) :=
  (PowerSeries.exp (RatFunc ℚ)).subst ((2 : RatFunc ℚ)⁻¹ •
    (PowerSeries.log (RatFunc ℚ)).subst (-(PowerSeries.X : PowerSeries (RatFunc ℚ)) ^ 2))

/-! ### The series of a bond variable -/

/-- `tanh c_b`. -/
noncomputable def combQA_tanh (b : Bond) : BondSeries :=
  combQA_tanhS.subst (MvPowerSeries.X b : BondSeries)

/-- `sech c_b = (1 - tanh² c_b)^{1/2}`. -/
noncomputable def combQA_sech (b : Bond) : BondSeries :=
  combQA_sechS.subst (MvPowerSeries.X b : BondSeries)

/-- `artanh w_b`. -/
noncomputable def combQA_artanh (b : Bond) : BondSeries :=
  combQA_artanhS.subst (MvPowerSeries.X b : BondSeries)

/-- `(1 - w_b²)^{1/2}`. -/
noncomputable def combQA_sqrt (b : Bond) : BondSeries :=
  combQA_sqrtS.subst (MvPowerSeries.X b : BondSeries)

/-- The scalar `C_G = ∏_b (1 - w_b²)^{1/2}` in the variables `w`. -/
noncomputable def combQA_CGw (𝔅 : Finset Bond) : BondSeries := ∏ b ∈ 𝔅, combQA_sqrt b

/-- The scalar `C_G = ∏_b sech c_b = ∏_b (1 - tanh² c_b)^{1/2}` in the variables
`c_b = artanh w_b`. -/
noncomputable def combQA_CGc (𝔅 : Finset Bond) : BondSeries := ∏ b ∈ 𝔅, combQA_sech b

/-! ### The transfer matrix -/

/-- The matrix `∏_{b ∈ 𝔅} (I + t_b X_b)` in expanded form: the entry from `S` to `S'` is
`Σ_{B ⊆ 𝔅, ∂B = S Δ S'} ∏_{b ∈ B} t_b`. -/
noncomputable def combQA_kernel (t : Bond → BondSeries) (Ω : Finset Site) (𝔅 : Finset Bond) :
    combA_Mat Ω := fun S' S ↦
  ∑ B ∈ 𝔅.powerset.filter (fun B ↦ oddSites B = symmDiff (S : Finset Site) S'), ∏ b ∈ B, t b

/-- The matrix `∏_b (I + tanh(c_b) X_b)`: the kernel of the strip in the variables
`c_b = artanh w_b`. -/
noncomputable def combQA_PiC (Ω : Finset Site) (𝔅 : Finset Bond) : combA_Mat Ω :=
  combQA_kernel combQA_tanh Ω 𝔅

/-- The transfer matrix `T = D ∏_b (I + w_b X_b)` (eq. `aniso:transfer`) in the variables `w`. -/
noncomputable def combQA_Tw (Ω : Finset Site) (𝔅 : Finset Bond) : combA_Mat Ω :=
  combA_diagD Ω * combAN_Pi Ω 𝔅

/-- The transfer matrix `T = D ∏_b (I + tanh(c_b) X_b)` in the variables `c_b = artanh w_b`. -/
noncomputable def combQA_Tc (Ω : Finset Site) (𝔅 : Finset Bond) : combA_Mat Ω :=
  combA_diagD Ω * combQA_PiC Ω 𝔅

/-- The exponent `W₀ = Σ_b artanh(w_b) X_b` in the variables `w`. -/
noncomputable def combQA_W0w (Ω : Finset Site) (𝔅 : Finset Bond) : combA_Mat Ω :=
  ∑ b ∈ 𝔅, combQA_artanh b • combA_flip Ω b

/-- The exponential `exp W = Σ_k W^k/k!` of a matrix of series without constant term, defined
coefficientwise: the coefficient of a monomial `μ` is that of the exponential truncated at the
degree of `μ` (the terms `W^k/k!` with `k > |μ|` do not contribute). -/
noncomputable def combQA_exp {Ω : Finset Site} (W : combA_Mat Ω) : combA_Mat Ω := fun S' S ↦
  (fun μ : Bond →₀ ℕ ↦ MvPowerSeries.coeff μ (combA_expTrunc W μ.degree S' S) : BondSeries)

end Ising3D
