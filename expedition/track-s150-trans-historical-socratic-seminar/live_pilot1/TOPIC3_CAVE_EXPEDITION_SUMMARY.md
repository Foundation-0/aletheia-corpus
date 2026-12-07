# Pilot 1 — Topic 3 (`Foundation-0/cave-expedition`): Schur Elimination Congruence vs. Block Reduction & GF(2)/Eulerian Generalizations

Live 3-round, 7-seat adaptive seminar (Variation A `scholars`, chair `aletheia`). Every turn passed the turn-schema / anti-theater gate and was executed by the isolated pure-Z/Q referee (`python3 -I -B`, zero floats).

## Session Metrics

- Turns: **21** (`19` `PASS_WITNESS`, `2` `MINIMAL_COUNTEREXAMPLE`)
- Max DAG depth: **3**; DAG edges: `14`
- Counterexample repairs: **7**; cross-seat compositions: **13**
- Bidirectional pollination: historical -> SEAT-0 edges `1`, SEAT-0 -> historical edges `7`
- `S150-G2` dynamic compounding: **PASS**; `S150-G5` bidirectional pollination: **PASS**
- `transcript_sha256`: `afff3a9cb98987772e51f30d92036b09f70b128246c4771b9848aef792df7aca`

## Synthesis (R3 chair turn `CONJ-T3-R3-SEAT-0-UNIFIED-SCHUR-WITT-FOLD`)

The seminar unified Schur elimination, integral congruence, GF(2) folding and Eulerian mirror curves for symmetric integer block matrices `M = [[A, B], [B^T, D]]` with `d = det A`, `X = A^{-1} B`, `S = D - B^T X`. (1) If `d != 0`, an explicit unimodular-over-Q shear gives the exact congruence `P^T M P = A (+) S` with `det M = d * det S`, and the fraction-free integer shear gives an exact integer congruence onto `diag(d^2 A, d^2 D - d B^T adj(A) B)`. (2) The canonical shear is a GL(Z) congruence exactly when `X` is integral (then `S` is integral); the converse fails. (3) For a 1x1 lower block, `M` is Q-congruent to `A (+) D` iff `s*D` is a nonzero rational square (or `s = D = 0`), certified either by an explicit rational witness or by determinant square-class / rank; this refuted an earlier unconditional "block drop iff `B^T adj(A) B = 0`" claim with `M = [[3,3],[3,4]]`. (4) The GF(2) fold is defined iff `d` is odd, in which case `S mod 2 = D + B^T (A mod 2)^{-1} B` and even `M` gives even `diag(S)`. (5) The exact doubled-coordinate mirror-curve billiard on a `p x q` grid has `gcd(p, q)` closed curves, with a Euclid unimodular matrix sending `(p, q)` to `(gcd, 0)`; the "single shear iff `p | q`" reading is refuted at `(2, 3)`. Every case was confirmed by the isolated referee. Novelty grade N1: the components are classical; the joint congruence/GF(2)/Eulerian certificate is the claimed contribution.

## Turn Ledger

| Turn | Mode | Target | Verdict | Cases | DAG depth |
|---|---|---|---|---|---|
| `R1-SEAT-0` | compose | `SEAT-1` | `MINIMAL_COUNTEREXAMPLE` | 2/8 | 1 |
| `R1-SEAT-1` | challenge | `SEAT-2` | `PASS_WITNESS` | 8/8 | 1 |
| `R1-SEAT-2` | compose | `SEAT-1` | `PASS_WITNESS` | 6/6 | 1 |
| `R1-SEAT-3` | compose | `SEAT-7` | `MINIMAL_COUNTEREXAMPLE` | 6/8 | 1 |
| `R1-SEAT-4` | compose | `SEAT-7` | `PASS_WITNESS` | 7/7 | 1 |
| `R1-SEAT-5` | challenge | `SEAT-3` | `PASS_WITNESS` | 8/8 | 1 |
| `R1-SEAT-6` | challenge | `SEAT-4` | `PASS_WITNESS` | 8/8 | 1 |
| `R2-SEAT-0` | repair | `R1-SEAT-0` | `PASS_WITNESS` | 8/8 | 2 |
| `R2-SEAT-1` | repair | `R1-SEAT-0` | `PASS_WITNESS` | 8/8 | 2 |
| `R2-SEAT-2` | repair | `R1-SEAT-0` | `PASS_WITNESS` | 9/9 | 2 |
| `R2-SEAT-3` | repair | `R1-SEAT-0` | `PASS_WITNESS` | 8/8 | 2 |
| `R2-SEAT-4` | repair | `R1-SEAT-0` | `PASS_WITNESS` | 8/8 | 2 |
| `R2-SEAT-5` | repair | `R1-SEAT-0` | `PASS_WITNESS` | 8/8 | 2 |
| `R2-SEAT-6` | repair | `R1-SEAT-0` | `PASS_WITNESS` | 12/12 | 2 |
| `R3-SEAT-0` | repair | `R2-SEAT-3` | `PASS_WITNESS` | 8/8 | 3 |
| `R3-SEAT-1` | compose | `R2-SEAT-6` | `PASS_WITNESS` | 8/8 | 3 |
| `R3-SEAT-2` | compose | `R2-SEAT-1` | `PASS_WITNESS` | 8/8 | 3 |
| `R3-SEAT-3` | compose | `R2-SEAT-6` | `PASS_WITNESS` | 8/8 | 3 |
| `R3-SEAT-4` | compose | `R2-SEAT-3` | `PASS_WITNESS` | 8/8 | 3 |
| `R3-SEAT-5` | compose | `R2-SEAT-6` | `PASS_WITNESS` | 8/8 | 3 |
| `R3-SEAT-6` | compose | `R2-SEAT-0` | `PASS_WITNESS` | 9/9 | 3 |

## Artifacts

- `topic3_cave_expedition_session.json` (`sha256 = ebe554553716ef8fe37f3325541386489f17977e49a3e98904b600c579355c72`)
- `topic3_cave_expedition_turns.json` (`sha256 = 28c56bc2a46ebceb9bb737768553aaeb02b19b8c2f098d29184679d7919e1ddd`)
