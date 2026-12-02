# M6-v2 (aletheia-harness-oracle) R2 Blinded Audit (Second External Family)

- Source log: `$HOME/Projects/expedition/scratch/M6_V2_R2_AUDIT_muse.log` (`sha256:ff0c936c260238e7`)

R2_AUDIT_VERDICT: **CONDITIONAL**

1. **Leakage/Promotion:** PASS — group-disjoint fail-closed, all features/weights/tau fit on train only, `B2_dense_mlp` is genuine val argmax (`0.8106`), test single-shot.
2. **INT8 Parity/Latency:** PASS on sealed gates — genuine per-row INT8, joint 3-head agreement `1.0000`, `max_abs_err = 0.014547`, lane-F1 diff `0.0`, p50 `0.4257` / p99 `1.3367` ms, stdlib-only pre-parse SHA verification; CLI percentile labels defective (below).
3. **Test Integrity:** PASS — zero bare asserts, live ID-aligned INT8/FP32 re-derivation `<= 1e-4`, honest `R5_null` collapse and `KG-1 PARTIAL` / `KG-2 PASS` / `KG-3 PASS` recomputation, no verdict contradictions.
4. **Report/Law-4/Hygiene:** CONDITIONAL — `KG-1` `+0.0063 < +0.05` `PARTIAL` honestly disclosed, no raw home paths/secrets, but two report numbers drift from verdict and two prose numbers are not sealed in `STAGE_M6_VERDICT.json`.

DEFECTS:
1. `oracle_infer.py:463` **P1** — CLI `latency_ms.p50`/`p99` both duplicate the mean `each_ms`, not measured percentiles (sealed verdict timing itself is genuine via train/test re-timing).
2. `STAGE_M6_REPORT.md:17` **P2** — `max = 3.2051 ms` contradicts `STAGE_M6_VERDICT.json:71` `max: 1.471954` (p50/p99 do match).
3. `STAGE_M6_REPORT.md:63` **P2** — `train_wall_seconds = 8.13 s` contradicts `STAGE_M6_VERDICT.json:352` `7.606534` (gate `<= 60 s` unaffected).
4. `STAGE_M6_REPORT.md:70` **P2** — per-seed R5 AUROCs (`0.446`/`0.689`/`0.674`) and MoE val parity `<= 0.019` (line 71) appear nowhere in verdict/aligned artifacts; unverifiable as sealed.
