# Track S151 — Open-Room Multi-Modal Sensor Window × Global Historical Exact-Operator Interposition

Pure-Python verification bundle and offline null-controlled analyzer for `PREREG-W20` (`EXP-Q38a..c`), testing 7 preregistered interposition hypotheses (`H20-A1..C2`) across a 65-minute strictly passive, zero-raw-media 5-modality sensor acquisition (`04:40:01 -> 05:45:05 CST`, `3,898` synchronized 1 Hz frames, `129` `4×4` Hermitian CSD snapshots, `65` optical flicker PSDs).

## Artifacts

- `s151_live_sensor_collector.py` — Strictly passive, zero-raw-media, zero-identifier in-memory reducer with hard-coded wall-clock shutoff ceiling (`HARD_STOP_EPOCH = 1795693500`, `05:45:00 CST`).
- `s151_analyze_interpositions.py` — Deterministic offline null-controlled analyzer (`B = 2,500` circular-shift, vectorized IAAFT, spatially-shuffled, and jittered-peak nulls + exact Holm–Bonferroni correction and pure-$\mathbb{Z}/\mathbb{Q}$ operator checks).
- `s151_open_room_interposition_results.json` — Anonymized numeric invariant results certificate (`results_sha256: a96701251165a68fad97d325e0b5aacf7508c1421a541040650c8883abbb0d51`, zero raw media, zero SSIDs/MACs, zero host paths, zero laptop energy claims).
- `verify_s151_sensor_interposition.py` — Pure-stdlib fail-closed verifier (`python3 -I`, `-I -O`, `-I -W error`) re-verifying dual SHA-256 digests, privacy/shutoff guardrails, exact $\mathbb{Z}/\mathbb{Q}$ operators (`cmpPower`, Haynsworth inertia, Qin/Maya CRT, Pāṇini `C1P`), Holm–Bonferroni p-values, and honest Law-4 verdicts.
- `test_s151_r5.py` — R5 must-fail and full mutation-killing suite (`8/8 OK`, `75/75 = 100.0%` mutate default & `--guards require_ok`, `28/28 = 100.0%` AST `BoolOp`).
- `REPORT_S151_OPEN_ROOM_HISTORICAL_INTERPOSITION.md` — Complete quantitative report (`3 CONFIRMED`, `3 PARTIAL`, `1 FALSIFIED`).

## Quick Verification

```bash
python3 -I -B verify_s151_sensor_interposition.py --check s151_open_room_interposition_results.json
python3 -I -B test_s151_r5.py -v
```
