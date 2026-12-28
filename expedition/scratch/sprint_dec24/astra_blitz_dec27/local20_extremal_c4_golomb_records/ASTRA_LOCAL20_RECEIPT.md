# Eight improved bounds for graphs of girth at least five

The graphs below beat the highest published edge counts located by 27 December 2026. They also beat every induced graph of the same order in the published 145-vertex example.

| Vertices | Published | Certified | Gain |
| ---: | ---: | ---: | ---: |
| 137 | 712 | 715 | +3 |
| 138 | 719 | 724 | +5 |
| 139 | 727 | 733 | +6 |
| 140 | 735 | 742 | +7 |
| 141 | 743 | 750 | +7 |
| 142 | 752 | 759 | +7 |
| 143 | 761 | 767 | +6 |
| 144 | 770 | 776 | +6 |

A further 23 certified counts improve the tables. Each is also reachable by adding or deleting vertices in published examples. The [findings](deliverable/FINDINGS.md) separate those rows. All counts are lower bounds. Global optimality and priority beyond the [sources checked](deliverable/data/sources.json) remain open.

* The C++17 search reproduced all 31 edge lists. A separate reader checked 26,571 edges by counting closed walks.

* Both Python verifiers passed all three modes. They rejected 372 planted cycles and 60 damaged files.

* Lean 4.37.1 built the proof with only `Init`. The fresh kernel check exited 0. All 63 axiom reports list only standard axioms.

* All 19 manifest entries matched in the folder and in a fresh extraction. The strict writing checks passed without warnings.

[Archive](girth-five-graphs.zip) · [Verification instructions](deliverable/README.md) · [Report](deliverable/REPORT.md) · [Proof](deliverable/lean/Girth.lean)

Archive SHA-256

```text
7b174a3b1b2aa4936661014d90bb7a10795a3165711f6e3bea2c21f93a19b7c6
```
