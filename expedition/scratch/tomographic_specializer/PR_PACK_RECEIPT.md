# PR Pack Receipt — feat/tomographic-specializer

- **Branch:** `feat/tomographic-specializer` (from `main`)
- **Commit:** `a863d5cde6c30e82ccb5921ad18d0d145c941117`
- **Repo:** `Moissanite-Labs/transverse-interp` (local only — no push, no `gh`)

## Files (9)
```
tomographic-specializer/{README.md, docs/MECHANISTIC_ANALYSIS.md,
  results/{audit_result,inkling2_specialization_blueprint,
           transfer_verdict_qwen25_05b_cpu}.json,
  src/{deconfound_gini,deterministic_auditor,
       tomographic_specializer_engine,whitebox_specializer_transfer}.py}
```

## R4 parity (3× each: `-I -B` / `-I -O -B` / `-I -B -W error`)
- Engine self-test: `5202011d…f4552` ×3 identical
- Transfer self-test: `8651290d…68caf` ×3 identical
- Auditor + deconfound: parse clean, `--help` OK

## Grep audit (entire folder)
- `/home/` or `shahid`: **0** | Internal IDs: **0** | Bare asserts: **0**
- Binary weights: **0** | `Direction-[0-9]`: **0** | `Law N`/`Arm N`: **0**

## Corrections applied
- E8M0: `changed_rate` 0.2050 = **20.5% changed / 79.5% unchanged** (was inverted)
- 1-D norm PR/min 0.0004 = dimensional artifact, not matrix rank-1 discovery

## Full report (not committed, 2.36 MB)
SHA-256: `d64bad2d15d9e1d109989a5e19e573bd72e59d8f62dd9d76f3172bb373755215`
