# GridSchur-PMU release receipt

- Public PR in `aska-physical/works`, folder `projects/gridschur-pmu`. [Pull request](https://github.com/aska-physical/works/pull/49)
- Head `da9b415f0e56207721f20838008760aa1107f09a`. Clean worktree. [CPU verification passed](https://github.com/aska-physical/works/actions/runs/51757119524/job/160003402119)
- CPU only with `CUDA_VISIBLE_DEVICES=""`. Each of `-I -B`, `-I -O -B` and `-I -B -W error` passed 5/5 exact and 120/120 full-suite checks. Outputs matched byte for byte.
- Primary snapshot passed 117/117 full-suite checks in each mode. Its exact script defined the oracle and ran zero standalone checks.
- `sha256sum -c SHA256SUMS` exit 0 for all 40 project files listed. The checksum list excludes itself.
- `verify_apros_gate.py --dupes` exit 0 with zero errors and warnings for the README and the PR body, including the fetched public copies.
- All 20 benchmark JSON files regenerated. The source archive and wheel built, and the installed wheel loaded the CPU kernels.

## Accuracy and islanding

| Grid | Outage sets checked | Max flow error vs. sparse DC solve (pu) | Triples checked / mismatches |
| --- | ---: | ---: | ---: |
| IEEE 14 | 1,350 | 1.15463e-14 | 1,140 / 0 |
| IEEE 30 | 5,861 | 1.82077e-14 | 10,660 / 0 |
| IEEE 57 | 8,240 | 1.68754e-14 | 82,160 / 0 |
| IEEE 118 | 22,391 | 6.79456e-14 | 1,055,240 / 0 |
| Synthetic 500 | 10,750 | 7.57172e-14 | 70,031,500 / 0 |

## Recall, throughput and PMU placement

- IEEE 118 top-1% recall (eight-mode ranking / initial-loading ranking). Loading N-2 67.10% / 10.32%, N-3 34.49% / 16.23% and cascade N-2 0.58% / 16.86%, N-3 2.10% / 12.92%. All pairs and triples.
- Synthetic 500 top-1% recall (eight-mode ranking / initial-loading ranking). Loading N-2 4.92% / 8.72%, N-3 6.35% / 7.89% and cascade N-2 54.81% / 15.92%, N-3 20.60% / 9.35%. All pairs and 1,000,000 sampled triples.
- Synthetic 500 N-3 screened 70,031,500 triples in 13.1835 s on one CPU thread and 3.5052 s with up to eight (19,979,422/s). One-thread speedup 94.508x vs. compiled refactorization and 4061.796x vs. projected independent sparse solves.
- Separate cascade run processed 24,004,513 flagged triples in 124.1778 s after screening. 112,181 shed over 10% of demand. Worst modeled shed was 43.9737%.
- At a shared noise weight of 0.9, gains compare shared noise placement with independent noise placement. Detection rates go from independent to shared placement at 1% false alarms.
  - IEEE 14 gained 0.000% information. Detection 78.434% to 78.434%.
  - IEEE 30 gained 26.737% information. Detection 76.042% to 89.598%.
  - IEEE 57 gained 5.257% information. Detection 84.174% to 84.796%.
  - IEEE 118 gained 3.619% information. Detection 84.576% to 85.730%.
  - Synthetic 500 gained 9.051% information. Detection 70.193% to 78.755%.
- The cascade uses linear DC at one operating point, fixed thermal trips and proportional island balancing. The 500-bus topology and ratings are generated. Placement uses a greedy search, and detection uses simulated Gaussian noise and five modeled signatures. Full AC flow and relay timing are outside these tests.
