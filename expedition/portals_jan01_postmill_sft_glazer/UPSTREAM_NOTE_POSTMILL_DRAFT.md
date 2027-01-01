# Offline Technical Notes for Post-Millennium.Problems (`AWAITING_PI_SIGN_OFF`)

Status: offline draft only. No public issue or PR has been opened.

## 1. Factor-of-7 redundancy in `G449.lean` (`49x` smaller norm check)

In `PostMillenniumProblems/Combinatorics/G449.lean`, `g449Array` encodes 449 vectors in `Z[zeta_42] / 49` and `z42NormSqEq49Sq` checks reduced norm squared `2401 = 7^4`. Every one of the `449 * 12 = 5,388` integer coordinates in `g449Array` is divisible by `7`.

Dividing every coordinate by `7` places all 449 vertices in `Z[zeta_42] / 7` with reduced norm squared `49 = 7^2`, giving the identical 2,198-edge unit-distance graph (`deg_min = 5`, `deg_max = 25`, `483` triangles, `0` copies of `K_4`) with 49x smaller norm arithmetic.

## 2. Kernel discharge and narrow phase window for `H54` (`H54DP.lean`, `H54Correctness.lean`)

In `PostMillenniumProblems/Combinatorics/H54Correctness.lean`, `h54_refutes_fixed_posts` takes `hgap : h54GapCounts.1 < h54GapCounts.2` as an undischarged hypothesis, while `H54DP.lean` checks the gap `-44048346544912417043202761606423595644343` with `#guard` in the VM.

Checkpointing the 51 column vectors `D_0 .. D_50` (each of length 52) with a precomputed `52 x 52` gluing sign table (`691` stay-only pairs and `329` cross-only pairs) allows discharging `hgap` inside the Lean kernel without relying on the VM.

Extending the exact rational DP from `p = 1/2` across `p in (0, 1)` shows that `H54` violates the fixed-post bunkbed inequality only inside `(0.495, 0.550)`: `stay - cross` is positive at `p = 495/1000`, negative on `{50/100, 51/100, 52/100, 53/100, 54/100, 545/1000}`, and positive again at `p = 55/100`.
