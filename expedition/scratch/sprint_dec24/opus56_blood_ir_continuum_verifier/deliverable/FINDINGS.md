# Round 3 verification results

All 18 certificates passed independent replay with 42 explicit claims. The interval solver proved 11 systems with the same splits. Float results are diagnostic only. Rates use the [quadratic conventions](THEOREMS.md#5-slopes-and-quadratic-decrease).

| ID | System | Certified property | Claims | Interval | Affine | Float | Checker |
| --- | --- | --- | ---: | --- | --- | --- | --- |
| T01 | golden_cf | [3/2, 2], κ = 16/81 | 3 | pass | pass | pass | accept |
| T02 | silver_cf | [2, 5/2], κ = 1/16 | 2 | pass | pass | pass | accept |
| T03 | golden_angle | [0, 1], positive derivative, κ = 16/625 | 3 | pass | pass | fail | accept |
| T04 | sierpinski_ifs | Sum 1, common-word κ = 1/4 per step | 4 | fail | pass | pass | accept |
| T05 | heptagon_cycle | Fixed point (4, 2, 1)/7, γ = 63/64 | 1 | pass | pass | pass | accept |
| T06 | kleetope_ratio | [6/5, 5/4], increasing in r | 4 | fail | pass | pass | accept |
| T07 | kleetope_unbounded | s ≥ 1, excess in [0, 1/20] | 2 | pass | pass | fail | accept |
| T08 | count_min | Fixed point 1/15, γ = 35/36 | 2 | pass | pass | pass | accept |
| T09 | cubic_descent | Image in [−3/4, 3/4], γ = 7/16 | 2 | fail | pass | pass | accept |
| T10 | gradient_flow_map | κ = 5/6, γ = 1/6 at the origin | 2 | fail | pass | pass | accept |
| T11 | gradient_flow_ode | Invariant [−1, 1]², pairwise γ = 3/2 | 2 | fail | pass | pass | accept |
| T12 | damped_oscillator | x in [−9/4, 9/4], γ = 1 | 2 | fail | pass | pass | accept |
| T13 | damped_pendulum | γ = 1/20, level 18/5 | 2 | pass | pass | pass | accept |
| T14 | van_der_pol_reversed | γ = 1/10, level 1/2 | 1 | pass | pass | pass | accept |
| T15 | lotka_volterra_logistic | (1, 1), γ = 1/20, level 7/200 | 1 | pass | pass | pass | accept |
| T16 | lotka_volterra_competition | Invariant [1/2, 3/2]², γ = 4/5 | 2 | fail | pass | pass | accept |
| T17 | horizon_clock_rate | d/2 ≤ N² ≤ d, invariant [0, 1], γ = 1 | 6 | pass | pass | pass | accept |
| T18 | thermostat | [0, 7/4], trap unreachable | 1 | pass | pass | pass | accept |

- Exact witnesses refuted 21/21 false controls. Both exact modes rejected all 21 and 6 additional invalid cases. Naive floats accepted growth by 1 + 2⁻⁶⁰.
- The checker rejected 54/54 forgeries and 144/144 edits. All 88 probes failed for the expected reasons. The suite recorded 40,428 exact sample comparisons with zero violations.
- [Round 3 evidence](THEOREMS.md#8-round-3-regression-evidence) covers the zero-split false proof, missed loop checks, ambiguous JSON, float ingress, malformed IR, invalid claims and incomplete witness checks. All 18 regenerated files matched the originals.
- Mutations progressed from 145/145 to 161/163 to **163/163 killed**. The final totals were 105 checker, 46 domain and 12 IR mutants, with zero survivors, invalid mutants or excuses.
- All three R4 modes exited 0 with empty stderr and byte-identical stdout per script. The checker ran in isolation. There were zero bare assertions.
- Suite stdout SHA-256 `b4994547905e6e3511a1add41cdb995e528c72ea9e01d04926dee62f929b63c9`
- Checker stdout SHA-256 `1bac15daea537929c497bb9fd099aafcfad999f4a4b688ec0004d286823cd4a0`
- `SHA256SUMS` covers 26 files, excluding itself. All 26 passed verification.
