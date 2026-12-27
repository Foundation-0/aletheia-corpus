# How the certificates bound the model

The generator proposes bounds for the primary mean temperature T. An independent verifier checks them over each whole time interval using integers and fractions. The four limits apply until the first trip. A later violation supplies a deadline for that trip.

## Heat and circulation

For time t in seconds, set x = t + 10, y = x + 63072000 and A = 160000 × (311/5000) × decay multiplier. The shifted Way-Wigner law gives decreasing power `Q = A (x^(-1/5) - y^(-1/5))` in kW. Cumulative heat I is the change in `(5A/4) (x^(4/5) - y^(4/5))` since shutdown. The verifier checks both sides of each root by integer powers. The full ANS decay model is outside scope.

For mass flow m, head H and core rise D, the assumed balances are K m² = βρg H D and m cp D = Q. Thus m³ = βρg H Q/(K cp). D grows as Q to the power 2/3 at fixed H. Decay power sets the core rise even when exchanger duty differs. The difference heats or cools the primary. The hot and cold legs are T plus and minus D/2.

Cladding has no separate heat storage. Its temperature equals the hot leg plus peak flux divided by the flow-dependent film coefficient. Peak flux is 2Q/580. The critical-flux proxy is (87/100) m cp (330 - T + D/2)/580. Their ratio increases with T and D for T below 330 C. The cross-multiplied test for a violation increases in both variables even at zero inlet subcooling.

The ratio limit 4/5 corresponds to a reciprocal margin of 5/4 under this proxy. The [NRC definition of DNBR](https://www.nrc.gov/reading-rm/basic-ref/glossary/departure-from-nucleate-boiling-ratio-dnbr) uses critical flux divided by actual flux. This model has no measured boiling correlation.

## Water and exposure

Pool heat E equals I minus 150000(T - 285) in kJ. Water warms to 100 C. Each kilogram supplied from the gravity tank then absorbs its own sensible heat and 2257 kJ of latent heat while keeping the pool level fixed. After makeup ends, each further 2257 kJ boils off one kilogram.

Dividing compartment mass by kilograms per metre gives water height. Each bank contributes its area share times the submerged fraction of its height. The head is the wet area centroid above the core. Adding wet area at the top can only raise the centroid. The 1/50 wet limit corresponds to 60720 kg in the single pool and 6720 kg in the dual pool.

Exchanger duty equals conductance times the difference between T and pool temperature. Exposed area retains 1/50 weight. Film, wall, fouling and gas resistances add in series. In the box, index s sets fouling to 1/20 + 3s/20 and initial gas fraction to 1/50 + s/25. They vary together. The vent is an assumed cap on gas buildup.

## Continuous bounds

At fixed cumulative heat, increasing T reduces E, keeps the pool cooler or equally hot and can only improve coverage and head. All lower bounds stay above the pool boiling point. Exchanger duty therefore increases with T. The laws join continuously when boiling starts, makeup ends or a bank edge emerges.

For an upper line segment, the verifier multiplies its slope by primary heat capacity. This must exceed or equal maximum power minus minimum duty. It uses the lower of the two line endpoints, the largest cumulative heat, gas and fouling, the warmest starting water and the lowest power for flow. The lower segment reverses each bound.

These inequalities prevent a crossing anywhere in the step. The largest separation occurs at a node, so the maximum width bounds combined truncation and rounding error. The nominal single-bank safe tube spans at most 1356235/1048576 K. One-sided trip proofs only need a lower bound. A cell may reach a different limit before its stated deadline.

## Necessary energy test

The nominal calculation fixes initial water at 30 C, primary heat capacity at 150000 kJ/K, resistance at 2/5 and head at most 12 m. Saturated steam at 100 C carries heat away. There is no other sink. The primary may store at most 150000(315 - D/2 - 285) kJ, with minimum D at maximum head.

Each cell uses the lowest decay multiplier and coldest water for the most generous ceiling. The adjacent second labelled `ceiling_feasible` passes only the energy inequality. For the conductance floor, divide the heat left after allowing 4500000 kJ of storage by elapsed seconds and the 285 K maximum driving difference.

## Fault tests

Body edits get new embedded digests. The tests require specific rejection messages with and without pins. For 26 verifier faults the input stays genuine. Four omitted checks require false witnesses. Private test pins let those witnesses reach the proof checks in both modes. The suite detects each omission when the altered verifier accepts a witness that the reference rejects.
