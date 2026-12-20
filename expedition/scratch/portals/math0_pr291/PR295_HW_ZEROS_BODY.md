Stacked on #294 (`4fdfc2be41b05b609a6ebdbedb185af6d6e83d57`) and built strictly on the same 1,378-module subset of `HasseWeilRat` (no Weak BSD dependency; ellipticity `[E.IsElliptic]` is the only curve hypothesis).

### What this adds
- **`HasseWeilZeros.lean`** (10 theorems in `Math0.HasseWeilZeros`):
  - Euler-product zero-free half-plane `Re(s) > 3/2` (`LSeries_ne_zero_of_three_halves_lt`)
  - Closed critical strip confinement `1/2 ≤ Re(s) ≤ 3/2` for the completed `Λ(E, s)` (`lambda_ne_zero_outside_critical_strip`, `lambda_zero_mem_critical_strip`)
  - Complete classification of zeros left of `Re(s) = 1/2` (`trivial_zeros_iff`), exact simplicity at every `s = -k` (`trivial_zero_simple`), and closed-form derivative at every trivial zero (`trivial_zero_deriv`)
  - Global reflection symmetry of zero multiplicities across `s ↔ 2 - s` (`lambda_reflect_eq_zero_iff`, `analyticOrderAt_lambda_reflect`, `analyticOrderAt_lambda_ne_top`)
- **`HasseWeilRealAxis.lean`** (16 theorems in `Math0.HasseWeilRealAxis`):
  - Exact Schwarz reflection on all of `ℂ` (`L_conj`, `lambda_conj`) and real-valuedness on `ℝ` (`L_real_im`, `lambda_real_im`)
  - Strict positivity on `(3/2, ∞)` (`L_pos_of_three_halves_lt`, `lambda_pos_of_three_halves_lt`) and sign law on `(-∞, 1/2)` (`lambda_real_sign_of_lt_half`)
  - Exact special-value derivative identity at `s = 0`:
    `deriv (L E) 0 = sign E * ((level E : ℂ) / (4 * Real.pi ^ 2)) * E.LSeries 2`
    (`deriv_L_zero_eq_LSeries_two`), analytic sign characterization of the global root number (`sign_eq_one_iff_deriv_L_zero_pos`, `sign_eq_neg_one_iff_deriv_L_zero_neg`), and alternating sign law at every trivial zero `s = -k` (`trivial_zero_deriv_sign`)
  - Exact 4-fold zero-multiplicity symmetry `{s, 2 - s, conj s, 2 - conj s}` (`analyticOrderAt_lambda_conj`, `analyticOrderAt_lambda_reflect_conj`) and finiteness of critical-strip zeros in every bounded-height strip `|Im(s)| ≤ T` (`finite_zeros_of_abs_im_le`, `finite_L_zeros_in_strip_of_abs_im_le`)
- Updated `CheckFE.lean`, `lakefile.toml`, `README.md`, and `.github/workflows/bsd-further-transfers-ci.yml`.

### Scope & Verification
- Closed critical strip `[1/2, 3/2]` allows boundary zeros and makes no critical-line / GRH claim.
- Lean 4.34.1 (`-DautoImplicit=false -DwarningAsError=true`): full `lake build` passed (`10,316` jobs, `0` warnings).
- `leanchecker -v HasseWeilZeros` and `leanchecker -v HasseWeilRealAxis` both exit `0`.
- `CheckFE.lean`: `52/52` `#print axioms` checks report only `[propext, Classical.choice, Quot.sound]`.
