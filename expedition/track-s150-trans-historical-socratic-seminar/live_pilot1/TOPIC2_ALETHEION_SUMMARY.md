# Pilot 1 — Topic 2 (`Foundation-0/aletheion`): Zero-Overhead Self-Checking Non-Prose Telemetry & Bounded-Chatter Control

Live 3-round, 7-seat adaptive seminar (Variation A `scholars`, chair `aletheia`). Every turn passed the turn-schema / anti-theater gate and was executed by the isolated pure-Z/Q referee (`python3 -I -B`, zero floats).

## Session Metrics

- Turns: **21** (`16` `PASS_WITNESS`, `5` `MINIMAL_COUNTEREXAMPLE`)
- Max DAG depth: **3**; DAG edges: `14`
- Counterexample repairs: **8**; cross-seat compositions: **8**
- Bidirectional pollination: historical -> SEAT-0 edges `2`, SEAT-0 -> historical edges `1`
- `S150-G2` dynamic compounding: **PASS**; `S150-G5` bidirectional pollination: **PASS**
- `transcript_sha256`: `a2ef42a15ac872fdc923dab3a8c96565d18767458661baffb2880c5769a6c13b`

## Synthesis (R3 chair turn `CONJ-T2-R3-SEAT-0-CRTVALVESEAL`)

The seminar converged on a single self-auditing telemetry invariant built from four exact operators. (1) A non-coprime CRT layer: for moduli with `lcm <= 4096`, exhaustive enumeration, the pairwise-gcd criterion and the extended-gcd merge fold agree on solvability and the unique timestamp, and `prod(m_i) == lcm` exactly when the moduli are pairwise coprime. (2) A coprime stride `gcd(s mod n, n) = 1` traverses the `n = lcm` slots as one cycle. (3) An inclusive hysteresis valve over the traversal-order stream of exact rationals has maximal runs that tile `[0, n)` and satisfy the bounded-chatter laws `F = R - 1 + [state_0 != init]`, `F <= 2*min(H, L) + 1`, and `(F - 1)(hi - lo) <= TV`, where `TV` is the exact total variation. (4) A deterministic half-split tree checksum over the run leaves is the compressed record's self-check. Every claimed tag (timestamp, single-cycle flag, intervals, flips, ON count, root, TV) is recomputed from integers, and the earlier counterexamples (slot-coordinate run leaves, the inconsistent `[6,10]/[3,8]` residues, a non-coprime stride) are all rejected. No energy or power claim is made; hysteresis is treated as a combinatorial dead-band automaton only. Novelty grade N1: the components are classical; the joint CRT-traversal-valve-checksum certificate is the claimed contribution.

## Turn Ledger

| Turn | Mode | Target | Verdict | Cases | DAG depth |
|---|---|---|---|---|---|
| `R1-SEAT-0` | compose | `SEAT-1` | `PASS_WITNESS` | 7/7 | 1 |
| `R1-SEAT-1` | compose | `SEAT-4` | `MINIMAL_COUNTEREXAMPLE` | 2/7 | 1 |
| `R1-SEAT-2` | compose | `SEAT-5` | `MINIMAL_COUNTEREXAMPLE` | 0/4 | 1 |
| `R1-SEAT-3` | compose | `SEAT-1` | `PASS_WITNESS` | 7/7 | 1 |
| `R1-SEAT-4` | compose | `SEAT-2` | `MINIMAL_COUNTEREXAMPLE` | 2/8 | 1 |
| `R1-SEAT-5` | compose | `SEAT-1` | `PASS_WITNESS` | 5/5 | 1 |
| `R1-SEAT-6` | compose | `SEAT-4` | `PASS_WITNESS` | 5/5 | 1 |
| `R2-SEAT-0` | repair | `R1-SEAT-4` | `PASS_WITNESS` | 8/8 | 2 |
| `R2-SEAT-1` | repair | `R1-SEAT-1` | `PASS_WITNESS` | 8/8 | 2 |
| `R2-SEAT-2` | repair | `R1-SEAT-2` | `PASS_WITNESS` | 6/6 | 2 |
| `R2-SEAT-3` | repair | `R1-SEAT-1` | `PASS_WITNESS` | 8/8 | 2 |
| `R2-SEAT-4` | repair | `R1-SEAT-4` | `PASS_WITNESS` | 7/7 | 2 |
| `R2-SEAT-5` | repair | `R1-SEAT-2` | `PASS_WITNESS` | 8/8 | 2 |
| `R2-SEAT-6` | repair | `R1-SEAT-1` | `MINIMAL_COUNTEREXAMPLE` | 3/8 | 2 |
| `R3-SEAT-0` | repair | `R2-SEAT-6` | `PASS_WITNESS` | 8/8 | 3 |
| `R3-SEAT-1` | compose | `R2-SEAT-4` | `PASS_WITNESS` | 8/8 | 3 |
| `R3-SEAT-2` | compose | `R2-SEAT-5` | `MINIMAL_COUNTEREXAMPLE` | 3/6 | 3 |
| `R3-SEAT-3` | compose | `R2-SEAT-0` | `PASS_WITNESS` | 8/8 | 3 |
| `R3-SEAT-4` | compose | `R2-SEAT-3` | `PASS_WITNESS` | 6/6 | 3 |
| `R3-SEAT-5` | compose | `R2-SEAT-4` | `PASS_WITNESS` | 7/7 | 3 |
| `R3-SEAT-6` | repair | `R2-SEAT-6` | `PASS_WITNESS` | 8/8 | 3 |

## Artifacts

- `topic2_aletheion_session.json` (`sha256 = 07ef6a712a1c8acd5186f27cd2c8d8232cd9128d0cb703a93f58d4ee6d745ea8`)
- `topic2_aletheion_turns.json` (`sha256 = a978f5dce78d9343b2749d5b73a090a1c9ecd44e8d4b089b4e99638a917421ba`)
