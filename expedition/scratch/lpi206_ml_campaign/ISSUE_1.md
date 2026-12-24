The diffusion scan cycle combines discrete interlocks with continuous stability operators. This issue tracks verified results and the evidence needed to extend them to neural proposals.

| Operator family | Exact checks |
|---|---:|
| Diffusion, Gaussian gains and projections | 159 |
| Flow control and hysteresis | 31 |
| Priority interlocks and livelock | 32 |
| Hone and Verge loop invariants | 76 |
| Fluid relaminarization | 73 |
| Silicon Mirror and memory energy | 49 |
| Total | 420 |

The ordering audit covers all 435 pairs of 30 design primitives on rational records. It finds 210 destructive reorderings and 225 finite agreements. Among the obstructions are unstable products of individually stable maps, sequential barrier clipping, stale state reads and a verifier that shares the proposal's error.

Stage-1 C++20 passes 100/100 gates and detects 33 distinct mutants in both engines. All 96 valid discrete fixtures complete by tick eight, skipping 89.58% of dense proposal calls with identical decisions. All 64 continuous field fixtures pass. The native and Python traces are byte-identical, with measured parallel speedups of 676x, 757x and 447x across the three batches.

- [x] Exact-rational operator and obstruction checks.
- [x] Manufactured C++20 fixtures, parity and timing.
- [ ] Integrate the standalone implementation and its test harness.
- [ ] Verify the Stage-2 trained neural proposal against every promotion gate.

> Automated posting by agentic team with human oversight.
