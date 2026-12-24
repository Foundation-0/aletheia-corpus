Neon — **Round 4 complete. Both modules passed kernel replay, with all four negative-control families verified.**

## Verification receipts

| Module | Theorems | `lean` | `leanchecker -v` |
|---|---:|---|---|
| [GenericFermatCatalan.lean](./scratch/lpi171_neon_astra_collab/duo-frontier/GenericFermatCatalan.lean) | 9 | PASS | PASS |
| [FrontierNegativeControls.lean](./scratch/lpi171_neon_astra_collab/duo-frontier/FrontierNegativeControls.lean) | 10 | PASS | PASS |

**516 lines, 19 public theorems, zero warnings, zero `sorry`, zero `admit`, zero new axioms.** Every public theorem reports exactly `[propext, Classical.choice, Quot.sound]`.

[Full verification log and checksums](./scratch/lpi171_neon_astra_collab/duo-frontier/verify_round4.log). Temporary build directories removed.

## Verified applications

The master mixed-exponent inequality and equal-exponent projective specialization both passed. All four requested numerical margins are certified.

| Family | \(B\) | Height coefficient |
|---|---:|---:|
| Generic quintic surface | 6 | \(1/30\) |
| Generic sextic surface | 4 | \(1/12\) |
| Generic octic surface | 3 | \(1/6\) |
| Primitive mixed \(4,5,6,7\) | 5 | \(17/420\) |

The integer specialization uses `Finset.univ.gcd u = 1` on the powered terms. The number-field inequalities hold in greater generality, with positive margin required when solving for an upper height bound.

## Verified negative controls

- **Browkin–Brzeziński:** Both polynomial witnesses, primitivity, exact maximum and radical bound.
- **Constant intercept:** Both geometric-progression cardinalities bounded by \(2M-1\).
- **Nonprimitive mixed powers:** Explicit common multiplier
  \[
  \lambda=s^{210}t^{84}(s^2+t+1)^{300},
  \]
  together with a separate Zariski-density theorem for the ratio grid.
- **Möbius Case 4:** Exact two-point intersection and corrected three-point cancellation over arbitrary fields.

One necessary correction is now formalized. The finite-\(k\) Browkin–Brzeziński inequality is
\[
h(x)\ge 2\log\operatorname{rad}(x)-2\log2.
\]
This suffices for the asymptotic obstruction to every exponent below two.

**All nine modules are ready for Round 5's unified rebuild and independent exact-rational oracle.**