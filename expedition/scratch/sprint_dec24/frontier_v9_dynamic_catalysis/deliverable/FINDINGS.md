# Dynamic nitrogen reduction under a power constraint

**PARTIAL.** A model pulse produces more ammonia than a static surface at the same input power. The calculation uses illustrative rates and a reversible anode. One turnover consumes one nitrogen molecule.

| Comparison | Static | Pulse |
|---|---:|---:|
| Rate per site per second at nominal 50% efficiency | 0.00054135121612 | 0.060695651278 |
| Rate at a budget of 0.85435197501 eV per site per second | 0.0103664678251 | 0.060695651278 |
| Efficiency at 0.060695651278 turnovers per site per second | 2.690870075% | 50.000000724% |

**VERIFIED in the stated model.** The first ratio is 112.11880471. Both designs deliver about 4.43415 × 10¹⁷ turnovers per joule. The equal-power ratio is 5.855. The numerical upper bracket for that static rate is 0.010367504472.

At 2.360625523 Hz the pulse alternates between -0.18956946 and +0.03583359 V. Counting positive Faradaic charge gives 71.31% nitrogen efficiency. Counting positive phase hydrogen output gives 81.02%. The calculation bills hydrogen consumed during recovery.

**OBSTRUCTION.** Including resistance, double-layer charging and a finite nitrogen film lowers the original pulse to 49.615387% energy efficiency. At 1 MHz it falls to 0.000199%. Three of four ramp designs miss 50% after step refinement. The pulsed pair reduces to identical sites.

Reducing the swing by 3% at fixed mean gives 0.05197437013/s and 50.167348% in the circuit and film model. This is 5.513 times a feasible static rate at equal power. The result requires the assumed gas activities and reversible product steps.

A static design delivering 0.05197437013/s within 0.7291507935 eV per site per second in the same model would refute that advantage. Extra losses above 0.5865 µW/cm² would put it below 50% at the same rate. No experiment or global waveform optimum is claimed.

The two verifiers rejected 18/18 and 14/14 controls. Across 32 sweep points the maximum periodic state error was below 2 × 10⁻¹³. Halving steps changed rate by at most 6.632 parts per million. Lean replay passed 25 theorems on rates, resonance, switching and energy.

**N0** covers the Sabatier trade-off and prior dynamic catalysis. **N1** covers the matched comparisons and numerical counterexamples here. [The audit](AUDIT_FINDINGS.md) gives the assumptions, literature, corrections and tests. [The proof guide](THEOREM_AND_LEAN_BLUEPRINT.md) states the exact scope.
