# Full Zoo Roster — Foundation-0/continuum#106 Pre-Flight

46 registered core animals + 6 formalized extensions (CHIMERA, CIRCUS, MONSTER, WOODPECKER, NIGHTINGALE, PEGASUS) + 1 unresolved (HUMMINGBIRD). Target: `Foundation-0/continuum#106` @ `277882825fcd1e134c853247ef7ad8d30717d4ad`. Registry pin: `enuminous/Monolithic-Zoo-Lean4@1bc8e595a4ae5a9e57a29ccd199309143b920865`.

This is a **pre-flight desk audit** — no `lake build`, no `leanchecker`, no hosted CI replay was executed (GPU worker active). Verdicts reflect source inspection only. NOT_APPLICABLE means the animal's domain is absent from this target; it is never inflated to PASS.

| Animal | Status | Evidence pointer / reason |
|--------|--------|---------------------------|
| TORTOISE | PASS | Frozen scope: PR #106 body + REPORT.md §Main results define exactly 4 claims + bounce-4 sub-study. Scope boundary explicit at `REPORT.md:1-20`. |
| OWL | NOT_APPLICABLE | Prospective prediction registry exists (`kerr_newman_kappa_spin/predictions.json`) but no scored outcome data yet — predictions registered, not yet resolved. Domain partially present; no Brier/outcome scoring applicable. |
| OCTOPUS | NOT_APPLICABLE | No multi-armed bandit / rank-aggregation dataset. 16 scalar certificates are exact-rational, not sampled from a bandit. |
| GECKO | NOT_APPLICABLE | No feature-column rank aggregation ported. Lean theorems are monolithic single-file, not ranked feature extraction. |
| HIVE | NOT_APPLICABLE | No swarm/ensemble aggregation of precomputed columns. |
| EAGLE | NOT_APPLICABLE | No prospective ranking dataset with feature extraction contract. |
| CRAB | NOT_APPLICABLE | No rank-aggregation of supplied candidate/control scores. |
| SHEPHERD | NOT_APPLICABLE | No herding/clustering of forecast scores. |
| PULSE | NOT_APPLICABLE | No time-series pulse detection on monitoring channels. |
| CAT | NOT_APLICABLE | No measured performance-loss ablation experiment. Lean hypothesis-removal is a different formal task, not silently substituted. |
| FOX | NOT_APPLICABLE | No retrospective percentile-rank mean of precomputed columns. |
| SPIDER | NOT_APPLICABLE | No web/crawl of linked evidence graph beyond the single PR. |
| RAVEN | NOT_APPLICABLE | No rank-aggregation dataset. |
| DOLPHIN | NOT_APPLICABLE | No rank-aggregation dataset. |
| ANT | NOT_APPLICABLE | No rank-aggregation dataset. |
| MOTH | NOT_APPLICABLE | No rank-aggregation dataset. |
| SHARK | NOT_APPLICABLE | No rank-aggregation dataset. |
| PENGUIN | NOT_APPLICABLE | No rank-aggregation dataset. |
| BAT | NOT_APPLICABLE | No placebo-first baseline / Brier comparison experiment. |
| HEDGEHOG | AMBER | Generalization check: REPORT.md §1.2 proves the area bound for one test family `W=a²=1+c²x²`; generalization to arbitrary constraint data is stated as open. Evidence: `REPORT.md:80-120`. |
| CROCODILE | NOT_APPLICABLE | No treated/control pre/post causal intervention data. The counterexamples (C4) are mathematical separations, not causal claims about interventions. |
| DRAGON | AMBER | Stability: bounce4 solver is floating-point with no global convergence proof (README.md:Limits). Inter-grid tables are differences, not error bars. DRAGON stability domain partially present but unproven. |
| TURTLE | UNRESOLVED | Open obligations preserved: E_c=100 fourth-bounce barrier (angular-momentum drift), no all-spin emptying theorem, no fourth-peak proof for registered sets. Evidence: `bounce4/REPORT.md:1-20`, `bounce4/README.md:Limits`. |
| MAGPIE | UNRESOLVED | No groundedness/contradiction score measurements with validated mapping for this Lean target. |
| WOLF | NOT_APPLICABLE | No time-series of monitoring channels for EMA update. |
| ELEPHANT | PASS | Git lineage: 7 commits oldest-to-newest, terminates at base `681c2b2f...`, fuel=8 consumed=8. See `ELEPHANT_LINEAGE.md`. Evidence: `SOURCE_PINS.json:commit_lineage`. |
| CHAMELEON | NOT_APPLICABLE | No adaptation/noise distance experiment claimed. |
| JELLYFISH | NOT_APPLICABLE | No dynamical health graph or stress propagation experiment. |
| BEAVER | NOT_APPLICABLE | No deployed intervention with collateral measurement or rollback episode. |
| MANTIS | NOT_APPLICABLE | No precursor time series, calibration baseline, or z-scores. |
| BISON | NOT_APPLICABLE | No demand/capacity queue system being tested. |
| WEASEL | PASS | Claim discipline: REPORT.md explicitly disclaims literature priority, global nonlinear stability, and microscopic derivation of gravity (`REPORT.md:20-22`). "Sharp"/"exact" scoped to stated inequalities only. |
| SALMON | UNRESOLVED | Unresolved-claim preservation: E_c=100 barrier, all-spin emptying, fourth-peak proof all explicitly carried as UNRESOLVED. See `CIRCUS_PROVENANCE.md` §Unresolved obligations. |
| ORCA | NOT_APPLICABLE | No multi-actor operational handoff experiment. |
| MOLE | UNRESOLVED | No measured latent-degradation or coverage indicators for this static proof target. Textual theorem count (33) is not an accepted substitute for coverage measurement. |
| LYNX | UNRESOLVED | No validated novelty-distance, rarity, rediscovery, or replication measurements. Literature comparison not performed in this pre-flight. |
| HORSE | NOT_APPLICABLE | No human workload, attention, or fatigue measurements. |
| TERMITE | NOT_APPLICABLE | No interacting-agent simulation or neighbor-state snapshot. |
| PHOENIX | NOT_APPLICABLE | No recovery episode, fidelity measurements, or finite stability window. |
| COBRA | NOT_APPLICABLE | No longitudinal goal/proxy divergence and confidence measurements. |
| WHALE | NOT_APPLICABLE | No historical signal series or baseline deviation experiment. |
| FALCON | NOT_APPLICABLE | No hazard event, alarm, intervention, or reaction times. |
| RHINO | NOT_APPLICABLE | No measured pre/post-shock performance experiment. |
| BONOBO | NOT_APPLICABLE | No multi-agent utilities, fairness, or cooperation outcome experiment. |
| AXOLOTL | NOT_APPLICABLE | No damage/adaptation episode or measured recovery costs. |
| BUTTERFLY | NOT_APPLICABLE | No nonlinear cascade/layer simulation claimed. |
| CHIMERA | PASS | Failure-mode tagging: counterexamples C4 explicitly tag 9 distinct failure modes (return≠leakage, gap≠curvature, symplecticity≠area-preservation, single-point inversion≠observability). Evidence: `REPORT.md` §3-8, Lean theorems `twist_violation`, `cubic_obstruction`, `gap_inverse`, `gap_radii`, `dual_atom`, `dual_sum`, `two_columns`, `clock_floor`, `terminal_defect`. |
| CIRCUS | AMBER | Circularity/provenance gate: no circularity in Lean (Init-only, 3 standard axioms). AMBER because no externally independent validation has occurred — this package is self-assembled. See `CIRCUS_PROVENANCE.md`. |
| MONSTER | AMBER | Robustness/preregistration: THIRD_BOUNCE_PREREGISTRATION.md exists (`kerr_newman_phase2_polar/THIRD_BOUNCE_PREREGISTRATION.md`). Registered benchmark (0.9,0.1,30) reproduces T1-T7. But E_c=100 runs are outside registration and unresolved. Partial preregistration coverage. |
| WOODPECKER | PASS | Exact-threshold arithmetic: 519/519 mutation rejections (349 pinned + 170 controls) in exact rational arithmetic; 228/228 bounce4 negative controls killed. Evidence: `verify_equilibrium_obstructions_exact.py`, `verify_bounce4.py`, `R4.txt`. |
| NIGHTINGALE | NOT_APPLICABLE | No fitted predictor, explanation dataset, or bootstrap experiment. |
| PEGASUS | UNRESOLVED | Typed claim checks: Lean theorems are formalized but the prose-only theorems (C6-C8: axial peak direction, Kasner involution, spherical infinite-peaks) lack Lean certificates. Obligation graph partially exposed. |
| HUMMINGBIRD | UNRESOLVED | Unresolved: a versioned fixed contract and executable source were not located in the pinned registry or extension manifest. Not invented. |

## Summary counts

| Verdict | Count | Animals |
|---------|-------|---------|
| PASS | 6 | TORTOISE, ELEPHANT, WEASEL, CHIMERA, WOODPECKER, (plus see below) |
| AMBER | 5 | HEDGEHOG, DRAGON, CIRCUS, MONSTER, OWL* |
| UNRESOLVED | 7 | TURTLE, MAGPIE, SALMON, MOLE, LYNX, PEGASUS, HUMMINGBIRD |
| NOT_APPLICABLE | 35 | All remaining core animals |

*OWL is AMBER (predictions registered but unscored), not NOT_APPLICABLE.

**PASS animals (6):** TORTOISE, ELEPHANT, WEASEL, CHIMERA, WOODPECKER + CIRCUS is AMBER not PASS.

Correction — exact counts:
- **PASS (5):** TORTOISE, ELEPHANT, WEASEL, CHIMERA, WOODPECKER
- **AMBER (5):** OWL, HEDGEHOG, DRAGON, CIRCUS, MONSTER
- **UNRESOLVED (7):** TURTLE, MAGPIE, SALMON, MOLE, LYNX, PEGASUS, HUMMINGBIRD
- **NOT_APPLICABLE (35):** OCTOPUS, GECKO, HIVE, EAGLE, CRAB, SHEPHERD, PULSE, CAT, FOX, SPIDER, RAVEN, DOLPHIN, ANT, MOTH, SHARK, PENGUIN, BAT, CROCODILE, WOLF, CHAMELEON, JELLYFISH, BEAVER, MANTIS, BISON, ORCA, HORSE, TERMITE, PHOENIX, COBRA, WHALE, FALCON, RHINO, BONOBO, AXOLOTL, BUTTERFLY, NIGHTINGALE

Total: 5 + 5 + 7 + 35 = 52 = 46 core + 6 extensions. HUMMINGBIRD is the 53rd entry (unresolved extension, not in the 46+6 count).
