# Pilot 1 — Topic 1 (`Foundation-0/continuum`): Finite-Net Rational Approximation vs. Non-Abelian Holonomy

Live 3-round, 7-seat adaptive seminar (Variation A `scholars`, chair `aletheia`). Every turn passed the turn-schema / anti-theater gate and was executed by the isolated pure-Z/Q referee (`python3 -I -B`, zero floats).

## Session Metrics

- Turns: **21** (`16` `PASS_WITNESS`, `5` `MINIMAL_COUNTEREXAMPLE`)
- Max DAG depth: **3**; DAG edges: `14`
- Counterexample repairs (broken -> repaired by a later PASS): **5**; cross-seat compositions: **9**
- Bidirectional pollination: historical -> SEAT-0 edges `2`, SEAT-0 -> historical edges `3`
- `S150-G2` dynamic compounding: **PASS**; `S150-G5` bidirectional pollination: **PASS**
- `transcript_sha256`: `33895402c91b5328404f46788d37e5fab2db4a251df7069f48cd071a5effcfd9`

## Synthesis (R3 chair turn)

The seminar converged on a single polynomial, the Fricke discriminant `kappa(a,b,x,y,z) = 4ab - b x^2 - a y^2 - z^2 + xyz`, which equals the reduced norm of the additive commutator `gh - hg` in any quaternion algebra over Q, with `trd[g,h] = 2 - kappa/(ab)`. On the definite (Hurwitz/Lipschitz) side `kappa = 2D >= 0` with `D = |A_vec x B_vec|^2/8` (odd Hurwitz pairs reach `D = 1`, halving the commutator gap constant `2 -> 1`); the induced SO(3) Frobenius defect clears to `F~ = 8D(2ab - D)` with the parity-transfer law `F~ = 8D mod 16` and SO(3) kernel `D in {0, 2ab}`. On the split side, continued-fraction transpose pairs `(W, W^T)` give `kappa = -[(p-s')^2 + (q+r)^2](q-r)^2 <= 0`, vanishing exactly on palindromic continued fractions, and the determinant-twisted Fricke trace corrects the naive SL2 polynomial by exactly `2(1-s)t^2`. Novelty grade N1: the classical identities are known; the single-polynomial two-signature unification, transpose-pair factorization, and mod-16 parity transfer are the claimed contribution.

## Turn Ledger

| Turn | Mode | Target | Verdict | Cases | DAG depth |
|---|---|---|---|---|---|
| `R1-SEAT-0` | compose | `SEAT-4` | `PASS_WITNESS` | 6/6 | 1 |
| `R1-SEAT-1` | compose | `SEAT-4` | `MINIMAL_COUNTEREXAMPLE` | 5/8 | 1 |
| `R1-SEAT-2` | compose | `SEAT-4` | `PASS_WITNESS` | 4/4 | 1 |
| `R1-SEAT-3` | challenge | `SEAT-6` | `MINIMAL_COUNTEREXAMPLE` | 0/8 | 1 |
| `R1-SEAT-4` | compose | `SEAT-2` | `MINIMAL_COUNTEREXAMPLE` | 2/4 | 1 |
| `R1-SEAT-5` | compose | `SEAT-1` | `PASS_WITNESS` | 4/4 | 1 |
| `R1-SEAT-6` | obstruct | `SEAT-4` | `MINIMAL_COUNTEREXAMPLE` | 1/6 | 1 |
| `R2-SEAT-0` | repair | `R1-SEAT-3` | `PASS_WITNESS` | 8/8 | 2 |
| `R2-SEAT-1` | repair | `R1-SEAT-1` | `PASS_WITNESS` | 8/8 | 2 |
| `R2-SEAT-2` | compose | `R1-SEAT-0` | `PASS_WITNESS` | 6/6 | 2 |
| `R2-SEAT-3` | repair | `R1-SEAT-3` | `PASS_WITNESS` | 8/8 | 2 |
| `R2-SEAT-4` | repair | `R1-SEAT-4` | `PASS_WITNESS` | 7/7 | 2 |
| `R2-SEAT-5` | compose | `R1-SEAT-0` | `PASS_WITNESS` | 7/7 | 2 |
| `R2-SEAT-6` | repair | `R1-SEAT-6` | `PASS_WITNESS` | 8/8 | 2 |
| `R3-SEAT-0` | compose | `R2-SEAT-1` | `PASS_WITNESS` | 8/8 | 3 |
| `R3-SEAT-1` | compose | `R2-SEAT-4` | `PASS_WITNESS` | 8/8 | 3 |
| `R3-SEAT-2` | compose | `R2-SEAT-0` | `PASS_WITNESS` | 6/6 | 3 |
| `R3-SEAT-3` | compose | `R2-SEAT-0` | `MINIMAL_COUNTEREXAMPLE` | 4/8 | 3 |
| `R3-SEAT-4` | compose | `R2-SEAT-1` | `PASS_WITNESS` | 8/8 | 3 |
| `R3-SEAT-5` | compose | `R2-SEAT-1` | `PASS_WITNESS` | 5/5 | 3 |
| `R3-SEAT-6` | compose | `R2-SEAT-3` | `PASS_WITNESS` | 5/5 | 3 |

## Artifacts

- `topic1_continuum_session.json` (`sha256 = de1963774eabc3d6c74f96c3eca679063c54684b52efe2935d60b68da9c4906d`)
- `topic1_continuum_turns.json` (`sha256 = 53cd982ffc120f5a451ebdb94d3ed8cc99ce8853fd7da96b99302ad2736fc104`)
