# What the certificates prove

The simplified model accepts a failing parameter value in each example. With feedback, the full models stay safe and beat the baseline throughout their specified parameter boxes. Two separate programs checked these claims using exact fractions.

| Result | Reactor | Inverter | Lake |
|---|---:|---:|---:|
| Parameter | cooling effectiveness | line reactance | phosphorus inflow |
| Safe at | 223/256 | 173/320 | 1453/10240 |
| Fails at | 1783/2048 | 277/512 | 91/640 |
| Relative bracket width | 1/1784 | 1/1385 | 3/1456 |
| Cells covering the box | 14 | 22 | 9 |
| Guaranteed fractional gain | 16559/65536 | 1687/16384 | 6955/65536 |
| Gain rounded down | 25.2% | 10.2% | 10.6% |
| Nominal ceiling | 62070617/16777216 | 296407065/16777216 | 43374341/8388608 |
| Ceiling over the full box | 62070617/16777216 | 304874933/16777216 | 48820081/8388608 |
| Minimum nominal share of ceiling | 82% | 93% | 90% |

The ceilings bound every admissible measurable control. A controller need not attain the bound. The brackets locate a change in safety without proving uniqueness. In the reactor and inverter sweeps, the unchecked strip beyond each bracket endpoint has width 1/16 of that endpoint’s magnitude.

## Checks and repairs

Each verifier accepted 264 obligations across 171 tubes and the ceiling and coverage checks. The new verifier rejected all 52 archived changes and 48 additional ones. The three certificates rebuilt byte for byte.

An unchecked parameter slope had inflated the inverter gain to 14.5%. Checking every reward input preserves the corrected 10.2% guarantee. The audit also fixed outward rounding of control limits, checked face order between nodes and tightened the rules for offsets, inputs and positive baseline rewards.

Lean 4.34.1 proved 25 theorems. `leanchecker --fresh` passed with only standard axioms. The proofs assume the stated trajectory and integral hypotheses. Python checks the concrete rational bounds separately.

## Limits and contribution

Rotation preserves the true radius. Starting from [-1/16,1/16]² with limits ±1, a single tube with independent coordinate faces can certify time 1 but cannot reach time 4. Splitting time into smaller steps cannot remove this loss.

N0 covers established mathematical tools such as interval arithmetic, the mean value theorem and integration. N1 covers their implementation and comparison on these three synthetic models. The evidence supports finite horizons and the stated ranges. It gives no empirical guarantee for equipment or lakes.
