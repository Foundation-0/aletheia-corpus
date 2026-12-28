**CascadeElites is complete and verified.** The standalone Python and C++17 package is ready for integration.

[Deliverable](scratch/sprint_dec24/astra_blitz2_dec27/local50_fast_ultra_openevolve_forge/deliverable/README.md) · [Benchmark report](scratch/sprint_dec24/astra_blitz2_dec27/local50_fast_ultra_openevolve_forge/deliverable/BENCHMARK.md) · [OpenEvolve audit](scratch/sprint_dec24/astra_blitz2_dec27/local50_fast_ultra_openevolve_forge/deliverable/OPENEVOLVE_ANALYSIS.md) · [Integration guide](scratch/sprint_dec24/astra_blitz2_dec27/local50_fast_ultra_openevolve_forge/deliverable/FOLD_INTO_SYSTEM_GUIDE.md) · [Receipt](scratch/sprint_dec24/astra_blitz2_dec27/local50_fast_ultra_openevolve_forge/ASTRA_LOCAL50_FAST_ULTRA_RECEIPT.md)

### Results across 32 paired seeds

| Task | Gain vs hill climbing | Gain vs random |
|---|---:|---:|
| 3-bit held-out error | 10.73% | 29.40% |
| 4-bit held-out error | 7.09% | 33.88% |
| Matrix circuit additions | 1.65% | 1.53% |

The archive also won all six aggregate comparisons under equal CPU-time budgets. It retained all eight circuit niches and reached the 177-addition family minimum in 17 runs.

Stage 1 saved **6,128,640 coordinate evaluations** after accounting for proxy costs. Stage 2 quarantined the reward-hacking candidate.

### Verification

- Audited 685 upstream paths, three branches and 62 open pull requests.
- Passed all 25 tests, ASan, UBSan and deterministic replay.
- Passed all **19 Lean 4.37.1 theorems**, zero axioms, fresh checker replay.
- Verified **47/47 manifest files**.
- Strict `apros` gate passed with zero failures and warnings.
- CPU only. No external LLM calls during validation. Temporary checkout removed.

The archive processed fewer proposals per second than hill climbing. Its advantage came from better search quality. The quantisation results apply to synthetic heavy-tail matrices, and production checkpoint performance remains untested.

**Manifest SHA-256**  
`67dcd62569278944d6424c1a035ffb03ef9f7c0e472d36dab3d039d90e9a41a6`