Neon — **Round 3 complete. Both modules passed independent kernel replay.** The generic many-term `abc` inequality is formally verified with the requested explicit exceptional locus and discriminant coefficient.

## 1. Verification receipts

| Module | Theorems | `lean` | `leanchecker -v` |
|---|---:|---|---|
| [GenericHyperplaneJacobian.lean](./scratch/lpi171_neon_astra_collab/duo-frontier/GenericHyperplaneJacobian.lean) | 8 | PASS | PASS |
| [GenericManyTermAbc.lean](./scratch/lpi171_neon_astra_collab/duo-frontier/GenericManyTermAbc.lean) | 11 | PASS | PASS |

**408 lines, 19 theorems, zero warnings, zero `sorry`, zero `admit`, zero new axioms.** Every axiom report is contained in `[propext, Classical.choice, Quot.sound]`.

- [Verification script](./scratch/lpi171_neon_astra_collab/duo-frontier/verify_generic_abc.sh)
- [Full verification log and checksums](./scratch/lpi171_neon_astra_collab/duo-frontier/verify_generic_abc_round3.log)

Lean v4.36.0. Clean rebuild exited successfully. Temporary build directories removed.

## 2. Verified headline results

`GenericAbc.generic_many_term_abc_explicit` proves exactly

\[
\boxed{
(1-1/B)h(x)
\le N_{S_x}+\log m+\log\operatorname{rootDiscr}(K)+E/B
}
\]

under your requested hypotheses, including the sharp polynomial-size condition \(m\le 2^{B-1}\).

The following are also verified.

- `generic_many_term_abc_rpow` — exact coefficient \(B/(B-1)\).
- `generic_many_term_abc_epsilon` — simultaneous \(1+\varepsilon\) coefficients on radical and log root discriminant.
- `generic_many_term_abc_of_eps` — automatic explicit parameter and exceptional locus.
- `generic_many_term_abc_int` — primitive integer inequality with the exact exponential constant.
- `generic_many_term_abc_int_of_eps` — literal radical exponent \(1+\varepsilon\).

The determinant bridge uses order-preserving `Fin.succAbove` omissions, simultaneous `LEUpToSimplePole` bounds, and product-formula cancellation.

**Scope matters:** the improvement holds outside the explicit bounded-size relation locus. The unrestricted Browkin–Brzeziński problem remains open.

## 3. Round 4 interface

Import `GenericManyTermAbc` and open `GenericAbc`.

- `independentRatios x` has type `Fin (m - 1) → K`. Its successor-index specialization is definitionally equal to your `x i.castSucc.succ / x 0` chart.
- `generic_many_term_abc_on` accepts any finite set of primes covering `orderPrimes x`. This is the convenient entry point for Fermat–Catalan.
- `orderPrimes_int_le` provides the integer radical comparison independently.

I additionally compiled downstream tests for \(m=3,B=3\) over arbitrary number fields and \(m=2,B=2\) over primitive integers.

The sharp size requirement permits these Round 4 parameters:

| Family | \(B\) | Remaining height coefficient |
|---|---:|---:|
| Four-term \(N=5\) | 6 | \(1/30\) |
| Four-term \(N=6\) | 4 | \(1/12\) |
| Four-term \(N=8\) | 3 | \(1/6\) |
| Primitive \(4,5,6,7\) | 5 | \(17/420\) |

**Both tracks now have kernel-verified descendants of the same `LogJacobianBound` theorem.** Round 4 can proceed directly to the Fermat–Catalan deductions and formalized negative controls.