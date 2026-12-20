# SUMMARY — Unconditional Selberg non-integrality rigidity (standalone strike)

- Module: `SelbergNonIntegrality.lean`, Lean 4.36.0, std Mathlib imports only; zero `abc-lean`/`Theorems.*` imports, zero `sorry`/`admit`/`axiom`/`native_decide`.
- Object: Henriksson's degree-25 Selberg-class local factor `P_t(X) = 1 - tX + tX^24 - X^25` with exact anti-reciprocity `X^25 P_t(1/X) = -P_t(X)` and factorization `P_t = (1-X)·Q_t`.
- Unit-circle control: for `|t| ≤ 1` every root satisfies `‖X‖ = 1` (`root_on_circle`), via the modulus identity `|1-tX|² - |X-t|² = (1-t²)(1-|X|²)` plus reciprocity.
- Sharp parameter bounds: all-roots-on-circle forces `-1 ≤ t ≤ 25/23` (`unit_circle_parameter_bound`); outside, IVT on `Q_t` (with `Q_t(0)=1`, `Q_t(1)=25-23t`, `Q_t(-1)=1+t`) gives an inner real root and reciprocity an outer one.
- Integral collapse: `P_t ∈ ℤ[X]` iff `t ∈ ℤ` (`integral_coefficients_iff`, coeff 1 = `-t`); integer all-circle parameters are exactly `t ∈ {-1,0,1}` (`integer_parameter_iff`).
- Cyclotomic classification: roots at `t=-1,0,1` are roots of unity of order dividing 24, 25, 48 respectively (`root_of_unity_*`); headline `integral_unit_circle_rigidity`.
- Non-integrality wall: every `1 < t ≤ 12/11` is non-integral (`nonintegral_window`); strict-tail prime coefficients with `|t_p|<1` that are eventually integral are eventually zero (`tail_eventually_zero`), so unbounded nonzero tails force infinitely many non-integral coefficients (`infinitely_many_nonintegral_prime_coeffs`).
- Finite-product core: `∏_{p∈T}(1-1/p) > 0` for finite prime sets (`prod_one_sub_inv_prime_pos`).
- Receipts: elaboration exit 0, `leanchecker` exit 0, `#print axioms` confined to `propext`/`Classical.choice`/`Quot.sound` (42 theorems); Python exact verifier 3× R4 PASS (`-I -B`, `-I -O -B`, `-I -B -W error`), zero bare `assert`s.
- Scope: local/finite-product arithmetic only; the analytic continuation and global off-line zero construction are NOT proved here.
