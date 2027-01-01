# FMM Witt-1 Record Hunt — Fast Audit-Only Summary

Scope: read-only audit of `./audit/` (8 logs + `manifest.sha256` line count). No other directories scanned; no C++ searches run.

## 1. Top-Line Verdict

**`STRUCTURAL_OBSTRUCTION_RESULT_NO_NEW_RECORD`**

No new world rank record over Z, Q, or F2 was beaten. Every audited candidate at target ranks (R=95, R=96) either failed exact verification or reduced to an already-known rank. Literature baselines stand (`drop.log`, `literature/*.bz2`, all Z errors 0, max denominator 1):

| Tensor | Best rank | Tensor | Best rank |
|---|---|---|---|
| <3,4,5> | 47 | <4,5,5> | 76 |
| <3,5,5> | 58 | <5,5,5> | 93 |
| <4,4,5> | 61 | (<4,4,4> | 48 over Q, denom 8) |

**95/96 padded-ghost check: evidenced in `audit/`.** `artifacts.log` lists ghost artifacts `descent/w17_r93_ghost.json` (18, no witness), `w17_r94_ghost.json` (9, none), `w17_r95_ghost.json` (36, witness [88]), `17_r96_ghost.json` (9, [47]). `drop.log` telemetry: `visits95: 5324351210` with `reductionsFrom95: 0`; `visits96: 2163166588` with `reductionsFrom96: 19822516` — rank-96 states were visited and reduced from, but no exact rank-95 solution was ever certified; the r95/r96 ghosts are padded/non-exact, not records. All `sym/*_r93/r96.in` and `lower_runs/*_r95.in` entries re-verify EXACT only at their known ranks (93/95/96), with `binary+integer errors=0/15625` — they reproduce known results, not beat them.

## 2. Summary Table of Audited Tensor Families

Counts as evidenced in `rect.log`, `four.log`, `pairs.log`, `artifacts.log`:

| Family | States | Oriented flips | Cells | Components | Integer-liftable | Obstructed | d0/d1/d2 |
|---|---|---|---|---|---|---|---|
| <3,4,5> | 4032 checked | 48384 | 3600 | full 4032x1 | 1890x1 | 2142x1 | 1890/1890/252 |
| <3,5,5> | 264 | 15120 | 5625 | 355 certified int. block substs | 264 (all) | 0 at audited rank | n/a |
| <4,4,5> | 89 (445), 89 (445z) | 933/929 bridge edges; F2 runs 1.2B steps each | 6400 | see global structure below | drops=13 (445), 17 (445z) in F2 runs | obstructed hardpairs present | n/a |
| <4,5,5> | 54 | 13947137604 | 10000 | 455 certified int. block substs | 54 (all) | 0 at audited rank | n/a |
| <5,5,5> | 19050 vertices | see four.log | 15625 | 971 components | see below | see below | n/a |

Global flip-graph structure (`four.log`: 19050 vertices, 971 components):

| Component size | 12 | 57 | 303 | 345 | 1368 |
|---|---|---|---|---|---|
| Count | 946 | 13 | 6 | 3 | 3 |

Cumulative coverage: 100 comps = 1200 vertices, 500 comps = 10770, 971 comps = 19050 (full).

<3,4,5> exact multiplicities (`rect.log`): obstructed 2142x1, integer 1890x1, full 4032x1; nearest exact flip distances **d0=1890, d1=1890, d2=252** (unordered edges LL 10269, LO 3402, OO 10521).

Integer-liftable vs obstructed (`drop.log`): every audited `sym/*` and `lower_runs/*` input reports `binary+integer errors=0/15625` (coefficients in {-1,0,1}, a few ±2/±3 for 34_r96/40_r96) — verified solutions are integer-liftable; the obstruction is structural (flip-graph connectivity / circuit weights), not arithmetic.

**Dual certificate counts (`dual.log`): 1105 + 12366 + 16 = 13487 total** (independent 1105, early 12366, triples 16). Corroborated by `four.log`/`pairs.log`: `certs 1105 min 253 max 1096`; `pairs needing split by mode 6`.

**Minimal obstruction circuit weights (`rect.log`):** 2142 circuits weights 265..678 (<3,4,5> obstructed components); 1 circuit weight 351; 30 circuits weights 274..692; 25000 probe circuits (probe1..5.jsonl.gz, 5000 each) weights 245..932.

Hard-pair obstruction table (identical in `four.log`, `pairs.log`): pairs (34,26), (39,26), (39,34) split 8/16 by mode; pairs (38,23), (43,9), (46,19) show 0/0 (fully obstructed).

## 3. Exact Verification Receipts

| Receipt | Status | Evidence |
|---|---|---|
| `artifacts.log` | PASS | 49 parity matches True; 445 four flips match True; ghost files enumerated |
| `drop.log` | PASS | literature Z/Q checks 0 errors; all sym/lower_runs EXACT at known ranks; chain contractions passed; all `verified=Nx15625` replays |
| `dual.log` | counts | 1105 / 12366 / 16 dual checks |
| `four.log` | PASS | 19050 vertices, 971 comps; certs 1105 min 253 max 1096 |
| `pairs.log` | PASS | same cert range; 6 pairs needing split by mode |
| `rect.log` | PASS | 345/355/455 censuses; 109709 flips replayed, one reduction to 62 |
| `replay-proofs.log` | PASS | 16 proof replays (defect-1 weights 772..1244; defect-0 weights 0); 4 ghost lines err 9..36 |
| `replay-rect.log` | PASS | 31 rect runs at R=62, ranks 3241..3264, witnesses 274..692 |
| `manifest.sha256` | 908 entries | `wc -l` = 908 |

Caveat: `artifacts.log` flags `incomplete four/early.log` and `incomplete four/triples.log`; `four/early.jsonl`, `four/groups.jsonl`, `four/nested.jsonl` each contain one `truncated` record — the four-family enumeration was not fully complete, though every replay/verification log itself ends in PASS.

## 4. Honest Escalation Decision

**`HOLD_NO_PR`**

1. No exact solution at rank 95 or 96 for <5,5,5> (or any family below its literature rank) exists in `audit/`; every EXACT line in `drop.log` corresponds to an already-known rank.
2. The r95/r96 ghost artifacts are padded ghosts (witnesses [88]/[47], err 9..36 in `replay-proofs.log`), not valid decompositions.
3. The positive result is structural: 2142 obstructed <3,4,5> components with minimal obstruction circuits of weight 265..678 (probes down to 245), 13487 dual certificates, and a 971-component flip graph on 19050 vertices — this explains why local search cannot cross to a lower rank, but it is not a new rank record.
4. Telemetry (`reductionsFrom95: 0` over 5.32B visits to rank-95 states) is consistent with a genuine barrier at rank 95 for the audited symmetric family, but absence of a found solution is not a proof of nonexistence; no lower-bound certificate at rank 94/95 is claimed.

No PR, no public claim of a new FMM rank record. At most an `OPTIONAL_STRUCTURAL_NOTE_ON_MATH0_629` could describe the obstruction circuit weights and dual-certificate counts as evidence of a structural barrier — optional, and worded as a structural observation, never as a record.
