# Brief: Wave-A Reality (`RP-1..RP-7`) Surgical R3 Closure (`0 P0 | 1 P1 | 7 P2` from `AUDIT_REALITY_WAVEA_R2_DEC05.md`)

## Objective
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/AUDIT_REALITY_WAVEA_R2_DEC05.md` and close the **SINGLE remaining `P1-1` + all `7 P2` polishes** cleanly and deterministically (`$0`, `cartography/*` RO).

## Exact Closures
1. **`P1-1` (`RP-5`, `DOC:89` & `PY:1750-1758`):**
   - Add the explicit 5-erasure check (`C(15, 5) = 3,003` patterns -> `2,982/3,003` recoverable, explicit unrecoverable 5-erasure fail witness `(1, 2, 5, 8, 9)` -> `d <= 5`) alongside the exhaustive 4-erasure check (`1,365/1,365` recoverable -> `d >= 5`), genuinely proving exact distance **`d = 5`** in both code and `DOC:89`!
2. **All `7 P2` polishes from `AUDIT_REALITY_WAVEA_R2_DEC05.md`:**
   - Fix `DOC:74` typo (`-3.124e-3` -> `-3.124e-2`), `Minkowski conj()`, `N1` scope wording, `3` comment slips, `TWO_BPW`/`12x12` wording, `alg_ub` link, and verify `braid_matcher` / `PREVIEW` consistency (keeping shared `cartography/operator_cards.json` strictly RO until R3 `PASS`!).

## Mandatory Verification
- Run `5x -I -B` bit-exact determinism check + `--selftest` (`-I -B` and `-O`) -> confirm `10/10` R5 controls PASS, `0` float/Div/Pow/pow/assert, `PYCACHE=0`.
- Run single-path `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check <PATH> --safety-scan` on all modified files & receipt.
- Write concise receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/REALITY_WAVEA_R3_CLOSURE_RECEIPT.md` with exact SHAs.
- In your FINAL turn, post `<=8L` / `<=1,500 B` `[done]` message (closure summary, exact `d=5` `2,982/3,003` + witness `(1,2,5,8,9)`, `5x` SHA, receipt path + SHA-256) AND call `swarm_wait(since=<head>)` in the same turn.
