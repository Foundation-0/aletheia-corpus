# Round 2 findings: OpenStriker and SMAT

**Audit of round 1**
- Holds: decimal bypass, four-corner products, log tail bound, and rho = 3/5 for the odd cycle. I re-derived rho by enumerating all 12 polytope vertices. The 32 corners give 32 unique at 59/100, 31 unique + 1 tie with M_1 at 3/5, 31 unique + 1 loss by 1/40 at 61/100.
- Missed: **duplicate JSON keys** still pass its patch (16 of 16).
- Missed: string verdicts depend on the Python version (`"1_1/2"` from 3.11, `"1/ 2"` from 3.12), and `"1e999999999"` asks for a billion digits.
- Not a bypass: booleans were already rejected, but only because `str(True)` is not a number. An `isinstance(x, int)` fix would have accepted them.
- Overstated: its 792 "series" cases covered log only and used the same formula as reference. Its interval helper does not refuse negative scales.

**Deliverable 1, statement-bound certificates** (verifier vs oracle: 20,852 decisions, 0 disagreements)

| Set | Stock accepts | Round 1 accepts | Parser + binding |
|---|---|---|---|
| 120 paired permutations | 120 | 120 | 120 ACCEPT |
| 118 unmatched / 2 unchanged | 0 / 2 | 0 / 2 | 118 MATH_REJECT / 2 ACCEPT |
| 96 encoding perturbations | 74 | 26 | 96 SCHEMA_REJECT |
| 32 shifted LPs vs original | 32 | 32 | 32 BINDING_MISMATCH |
| 32 shifted LPs vs own manifest | 32 | 32 | 32 ACCEPT |

- 93,636 interval pairs: four corners 0 wrong. Same-endpoint rule wrong 19,376 / 19,202 / 16,771 / 12,096 times, 0 when nonnegative.
- 792 log + 792 exp cells: 0 misses. The alternating bracket fails in 384 of 384 cells with t < 0.
- SHA-256 in all three Python modes: `5955b574601d9d0feea02fe24042696669a5c2e8d197462beb3d81c64df922e4`.

**Deliverable 2, evidence board** (4,790,016 orders per policy, 18 writer/key cells)
- Selective and full replay: 0 stale accepts, and identical final decisions after one quiescent retry.
- Cached verdicts: 2,648,448 stale accepts, 1,355,904 of them false. Final decisions: 1,232,352 wrong accepts, 1,435,104 wrong rejects.
- **Savings gate depends on the measure.** Recheck calls 50.00%, all calls over 8-write traces 44.44%, but all calls with a single writer operation **23.99%, below 25%**.
- Delete/recreate: 0 stale accepts. A counter reset on delete gives 570,240 false ones. A hidden dependency is refused in 4,790,016 of 4,790,016 commits. Trusting it gives 338,976 false accepts.
- SHA-256 in all three modes: `bf05f0586b39752dde1c79d1a5479e4f371f3939e138474a1e2c990c3b7dde6c`.

**Deliverable 3, upstream PR: ready for human review, not submitted**
- `unittest`: 37 pass (33 before) on 3.9, 3.10, 3.12, 3.14. Preflight exit 0. `verify_apros_gate.py` exit 0, 0 failures, 0 warnings. `SHA256SUMS` clean.
- Maintainer decision: patch 1 also rejects decimal strings such as `"0.5"`, which upstream reads exactly today.
**Limits:** one AI agent wrote both implementations. The board has no crash, multi-host or real-thread tests.
