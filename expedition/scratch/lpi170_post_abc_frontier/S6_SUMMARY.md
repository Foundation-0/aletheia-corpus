# LPI-170 S6 Summary

## Target 1: New slope `181/16 = 11.3125` beats `91/8 = 11.375` (k=32 vs k=16)
- `S6RationalTighter.lean` compiled, `leanchecker -v` exit 0
- All 7 theorems: `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- Zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`
- `strict` theorem: for `n ≥ 4464`, `181n/16 + 362 < 91n/8 + 84`

## Slope family (exact Fraction sweep)
| k | slope | decimal |
|---|-------|---------|
| 16 | 91/8 | 11.375000 |
| **32** | **181/16** | **11.312500** |
| 64 | 361/32 | 11.281250 |
| 128 | 45/4 | 11.250000 |
| 256 | 719/64 | 11.234375 |
| 512 | 2875/256 | 11.230469 |
| **lim** | **1437/128** | **11.2265625** |

Asymptotic infimum: `lim_{k→∞} slope(k) = 2·2874/512 = 1437/128 = 11.2265625`.
Compiled k=32 sits 0.0859 above the limit; not attained at any finite k.

## Target 2: `dotProduct_pow_ne_zero` × `power_sum_index` — OBSTRUCTION
- `dotProduct_pow_ne_zero`: concludes sum **≠ 0**, needs `nondegenerate` (no ratio root of unity) + large `n`
- `power_sum_index`: assumes sum **= 0**, bounds `m` from **above**, needs `subsum` + valuation equalities
- **N0**: opposite conclusion polarities (≠0 vs =0)
- **N1**: `nondegenerate` has no counterpart in `power_sum_index` (`ea`/`eb` are valuation-equal, not root-of-unity)
- **N2**: exponent direction clash (large-n lower bound vs upper bound on m)
- No braid possible; no `S6PowerSumBraid.lean` produced.
