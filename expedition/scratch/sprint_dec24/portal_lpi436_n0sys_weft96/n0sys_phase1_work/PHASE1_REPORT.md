# n0sys Phase 1: Exact Adjudication Verification Report

Phase 1 extends the R4-sealed Phase 0 baseline with three exact canonical
JSON fixtures (F5, F6, F7) and an anti-self-seal verification suite.
The benchmark counts and bounds are recomputed from the fixture JSON by
`n0sys/independent_checks.py`, which imports only the Python standard library.
`n0sys/verify_phase1.py` checks the same fixtures against the graph API.

F5 through F7 use allowlisted synthetic proof witnesses. Their `verified`
results depend on the fixture harness. For those promotions, the stock engine
returns `rejected_unsupported_promotion`. The fixtures also supply the
`refutes` and `retracts` edges that drive the withdrawal cases.

This report covers verification of the synthetic fixtures. The discovery
benchmark also called Phase 1 in [the experiment brief](docs/ISSUE1_EXCERPT.md)
has yet to run.

## F5: 72-Chain Singleton vs. Contested Adjudication Benchmark

Fixture: `fixtures/F5_singleton_vs_contested_72.json`

### Composition

| Category | Count | Exact rational score | Expected status |
|---|---|---|---|
| Weak closure-valid singletons | 52 | 1/4 | verified |
| Strong closure-valid singletons | 20 | 3/4 (x10), 7/8 (x10) | verified |
| Contested pairs (invalid competitor) | 10 | 1/2 | refuted |
| Contested pairs (valid winner) | 10 | 3/4 | verified |
| Revoked singletons (transitive retracts) | 5 | 3/4 | refuted |

Total valid singletons: 72 (52 weak + 20 strong).

### Threshold impossibility (exact rational sweep)

An exhaustive sweep over every interval partition induced by the score set
{1/4, 1/2, 3/4, 7/8}, under both `<` and `<=` conventions, proves:

- **0** single global rational thresholds achieve perfect separation (all
  72 valid singletons accepted AND all 10 contested pairs correctly
  arbitrated).

- When a threshold correctly separates all 10 contested pairs (accepts 3/4,
  rejects 1/2), it achieves AT MOST **20**/72 valid singletons (the 52 weak
  singletons at 1/4 are necessarily rejected).

- Accepting all 52 weak singletons requires `tau < 1/4` for `score > tau`
  and `tau <= 1/4` for `score >= tau`. Either convention also accepts the
  invalid competitors at 1/2 and fails all 10 contested pairs.

### Split protocol results (n0sys closure eligibility + contested arbitration)

| Metric | Result |
|---|---|
| Valid singletons verified | 72/72 |
| Contested pairs correctly arbitrated | 10/10 |
| Revoked singletons refuted | 5/5 |

The split protocol uses the proof closure and its witnesses to determine
eligibility. It resolves the fixture's withdrawals across the transitive
closure. The table records the results with the synthetic witnesses enabled.

## F6: Pairwise-Indistinguishability and 4-World Probe Impossibility

Fixture: `fixtures/F6_pairwise_impossibility_G1_G2.json`

### G1 vs G2 witness

- G1 has original nodes A, B and C. The support edge from A to B supplies
  the fixture witness for the promotion of B.

- G2 has the identical records and appends the withdrawal from C to A.

- The local pairwise feature tuple (src_statement, dst_statement, edge_kind)
  on edge (A, B) is **byte-identical** in G1 and G2:
  `("Statement A holds", "Statement B holds", "supports")`.

- Both proof closures contain A, B and the promoted B. They have the same
  `dependency_closure_hash`. The withdrawal appears in G2's conflict witnesses.

- Adjudication verdicts are **opposite**: G1 returns `verified`, G2 returns
  `refuted` (the retracts edge from C to A propagates transitively through
  the supports edge from A to B).

A classifier that sees only the statement pair and edge kind on (A, B)
gets the same input in both graphs. The withdrawal changes the correct verdict.

### 4-world <=2-probe impossibility witness

Four probe worlds (W0, W1, W2, W3), each with exactly 2 edges. All nodes
share the same statement text "S", so the pairwise feature tuples are
byte-identical across all 4 worlds:

- Edge 0: `("S", "S", "supports")` in all 4 worlds

- Edge 1: `("S", "S", "retracts")` in all 4 worlds

The worlds differ only in global graph topology (which node IDs the edges
connect), producing a 2-2 verdict split:

| World | Second edge | Verdict on B |
|---|---|---|
| W0 | (C, A, retracts) | refuted |
| W1 | (C, B, retracts) | refuted |
| W2 | (A, C, retracts) | verified |
| W3 | (B, C, retracts) | verified |

Any deterministic pairwise-only decision rule sees byte-identical input in
all 4 worlds and must output the same verdict for all 4.
With a 2-2 split, the maximum achievable accuracy is exactly **1/2** (2/4).

Exhaustive enumeration of 202 deterministic decision trees with up to 2 probes
confirms this ceiling: there is exactly 1 observable feature-group
containing all 4 worlds, and the best any rule can do within that group
is max(2, 2) = 2 correct out of 4.

## F7: 1/4 < 1/2 < 3/4 Exact Non-Separability Witness

Fixture: `fixtures/F7_threshold_impossibility_quarter_half_threequarters.json`

Three claim nodes with exact rational scores:

| Node | Score | True label | n0sys status |
|---|---|---|---|
| N_quarter | 1/4 | valid singleton | verified |
| N_half | 1/2 | invalid contested competitor | refuted |
| N_three_q | 3/4 | valid contested winner | verified |

### Exhaustive threshold sweep

The 7 interval partitions induced by {1/4, 1/2, 3/4} are:
`< 1/4`, `= 1/4`, `(1/4, 1/2)`, `= 1/2`, `(1/2, 3/4)`, `= 3/4`, `> 3/4`.

Under BOTH `<` and `<=` conventions (14 total threshold-convention pairs),
**0** single global thresholds achieve 3/3 accuracy. The fundamental
obstruction: score 1/4 is valid (must accept) and score 1/2 is invalid
(must reject), but any threshold accepting 1/4 also accepts 1/2.

### Split protocol result

The n0sys split protocol (closure eligibility + contested arbitration)
achieves exactly **3/3**: N_quarter verified (closure-valid singleton),
N_half refuted (targeted by refutes edge from N_three_q), N_three_q
verified (closure-valid contest winner).

## Verification suite summary

| Tool | Checks | Result |
|---|---|---|
| `verify_phase0.py` | 67 | PASS (Phase 0 non-regression) |
| `mutate_phase0.py` | 112 mutants | ALL KILLED (Phase 0 non-regression) |
| `verify_phase1.py` | 62 | PASS |
| `mutate_phase1.py` | 89 mutants | ALL KILLED |
| `independent_checks.py` | 27 | PASS (standard-library imports only) |

| Campaign | Phase 0 killed | Phase 1 killed |
|---|---|---|
| Implementation mutations | 31 | 59 |
| Verifier behaviour and input mutations | 4 | 4 |
| Assertion sensitivity | 73 | 26 |
| CLI mutations | 4 | 0 |
| Checks with an implementation kill | 14/67 | 32/62 |

An implementation kill requires a clean failure at the check named by the
mutant. Each designated check must have an implementation kill. The crash
controls verify that an unexpected exception earns no kill credit.

All 5 tools run in 3 isolated Python modes (`-I -B`, `-I -O -B`,
`-I -B -W error`) with byte-identical stdout.
Strict CLI probes exit 2 with clean stderr.
AST lint: 0 float/complex, 0 bare assert, 0 true division.
Cleanliness scan: 0 internal IDs, 0 home paths, 0 em/en dashes.
Zero `__pycache__`.
