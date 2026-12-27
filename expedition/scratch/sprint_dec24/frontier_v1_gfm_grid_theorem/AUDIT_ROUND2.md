# Adversarial audit of current-limited grid synchronisation

The release supports a regional result for an unfiltered algebraic network. A separate filtered controller had the highest survival count in the matched tests. The unfiltered controller failed all 64 EMT cases. The origin is an equilibrium, so convergence to an energised grid from every initial state is false.

## Independent checks and corrections

I read all eight original files. I ran the symbolic identities, both certificate routines and the benchmark functions against a temporary build of the original kernel. The original benchmark needed a driver. Its first 80 shuffled cases per plant gave 77 algebraic and 56 dynamic passes. These samples were diagnostic only.

The original verifier exited 1 despite accepting all 46 certificates and 196 trajectories. Its saturated drift test measured about -0.438 rad/s with retraction. Intermediate integration stages could move inside the circle and deactivate the multiplier. Sequentially projecting weighted increments also changed the numerical update.

The kernel now keeps outward predictors on the active circle and projects the combined increment once. Independent polar integration and the steady rotating equations agree at -0.905542 and -0.204272 rad/s for gains 0 and 5. Eight compiled probes exercised both plants and two time steps.

| Problem | Correction and evidence |
| --- | --- |
| Reconstructing the coefficient from a proposed equilibrium made the equilibrium test circular. | The stored controller coefficients enter the independent raw field directly. Altering a coefficient fails the test. |
| The two local coefficient vectors were called equal within a tolerance. | Exact post-trip decay uses the specified target coefficient. Keeping the original coefficient gives a bound on limiting storage below 9.35e-10 times the threshold. |
| The network residual preceded rounding and the solve cache ignored branch data. | Both checks test the actual rounded bus solutions. The cache includes complete network data. A changed line fails after a previous solve. |
| The clearing argument permitted an upward approximation to the exit radius. | Both checks compare the squared bound against the exact target magnitude and include coefficient error during the fault. |
| A random test could shrink voltage after approximate phase alignment. | The revised test differentiates the exact phase minimum using rational comparisons. It counts accepted probes separately. |
| The symbolic matrix examples used an exact inverse. | The derivative now tests the signed inverse defect with an arbitrary matrix. The exact quadratic forms retain that term. |
| Some trajectory samples missed clearing. Missing traces and invalid domains could pass. | The verifier requires every certificate and bus pair, the complete time grid, finite data and valid scalar domains. |
| The judge could miss excursions between nonreference inverters and count divergence as a slip. | It now checks all pairs at each sample, includes the final state and reports divergence separately. |
| Nominal demand was described as a physical cut fraction. | The revised ratio uses actual prefault real load and the global current bound at the observed voltage magnitudes. |

## Attempts to falsify the result

The two assembly methods accepted 46 witnesses. Eight of 54 searches lacked a certificate. Only 24 witnesses certify a positive fault time, eight with retraction. Of 475 exact state probes, 173 had a nonzero normal and 35 engaged retraction. The largest sampled clearing storage was 0.821206 of the certificate threshold.

Every one of 196 clamped fault traces passed. The checker reads samples and the peak from the simulator. It does not independently integrate every network trajectory. The independent integrator covers a single clamped terminal.

All 40 sabotage controls were rejected. They include changed network and equilibrium data, rate and coercivity failures, insufficient saturation slack, excessive clearing time, tampered trajectories and reversed gains. Baseline gain checks enforce the registered configurations. They do not prove general stability of droop or dVOC.

The 16 weak-line trials used 3 and 9 buses, doubled reactance, X/R of 0.25 or 100, a 5 to 1 current rating spread, a zero-voltage short, one line trip and reconnection. Both plants passed at both step sizes. The four extra unfiltered EMT failures persisted after step halving. Their voltage magnitudes varied with step size.

The sole filtered algebraic failure was triangle case 35 in generation order. A 150 ms fault and line trip left a 0.1049546 per unit voltage error. The 9 bus demand step passed at 0.97 and failed at 0.98. Opposing 1 Hz clock errors produced a 39.0593 radian excursion. A seeded 0.01 per unit start recovered. The exact origin cannot start itself.

Across 15 bolted algebraic faults the filtered controller passed the full duration grid through 5 s in 14 cases. The shortest successful prefix ended at 2 s. The stronger dVOC setting reached the grid maximum in 11 cases. With retraction disabled the filtered controller reached it in eight. These are sampled prefixes. No exact critical clearing time follows.

The loading sweep tied at the last successful prefault dispatch for all compared controllers. The measured fractions of the real-power bound were 94.08%, 95.73% and 98.40%. For 75% and 100% regularised constant power share, filtered EMT survival was 0/18 at each level.

## Release evidence

The default replay uses the supplied witnesses. A fresh three-bus search produced the same design constants and clearing times, with up to 2e-14 variation in current components. All 12 new candidates passed both checks. Floating search is outside the trusted acceptance test.

Lean 4.37.1 compiled the Init module. Fresh replay exited 0. The printed dependencies contained only propext, Classical.choice and Quot.sound. The Lean result covers rational algebra and the clipping witnesses. The continuous-time proof and the numerical matrix checks are separate.

The optional extended benchmark ran 3,002 jobs and matched the saved comparison. The separate extended and fresh Lean commands took 152.98 and 156.32 seconds under shared CPU load. The 90 second budget applies to the default replay.

The three release documents passed the strict duplicate and prose checks with zero warnings. The findings occupy 39 lines. The 18 payload files are covered by the manifest. Its SHA-256 digest is `81e4f5317990047edebd65c0789ffd3a064a7369b01141b392aa12076f06bdd8`.

The sealed CPU replay completed in 41.65 seconds. It ran 944 benchmark jobs plus the certificate traces and focused probes. Halving the EMT step preserved all 24 comparison verdicts. The checksum command passed before and after replay. The release contained no shared libraries, Lean objects or Python caches.

The verdict covers the reproducible release and the restricted theorem. Global recovery, hardware protection and convergence of the filtered dynamic controller remain unproved.

VERDICT: PASS
