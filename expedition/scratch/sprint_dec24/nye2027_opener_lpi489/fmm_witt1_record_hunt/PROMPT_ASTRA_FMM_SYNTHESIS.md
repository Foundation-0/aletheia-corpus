# Finalize & Verify `FMM_2027_RECORD_HUNT_REPORT.md`

The prior Astra ULTRA search completed its C++ experiments across `drop/`, `rect/`, `four/`, `proofs/`, `slabs/`, and `guided/` inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/nye2027_opener_lpi489/fmm_witt1_record_hunt/` and hit its wall-clock timeout right before writing `FMM_2027_RECORD_HUNT_REPORT.md`.

## Task
1. Inspect every summary, proof, and verification log in `drop/`, `rect/`, `four/`, `proofs/`, `slabs/`, and `guided/` (including `rect/search_summary.json`, `drop/combined.log`, `drop/compressed.log`, `rect/verify*.log`, `four/independent.log`, `proofs/*`).
2. Re-run the exact independent verification checks on ANY claimed rank reduction, new scheme, exact integer lifting / obstruction circuit, or `4×4×4` / `4×4×5` / `5×5×5` result so every number reported is freshly verified.
3. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/nye2027_opener_lpi489/fmm_witt1_record_hunt/FMM_2027_RECORD_HUNT_REPORT.md` with brutal honesty (`SURVIVED` / `FALSIFIED` / `NEGATIVE_RESULT` / `NEW_RECORD`):
   - Executive Verdict Table (every target `<5,5,5>`, `<4,4,4>`, `<4,4,5>`, `<3,4,5>`, `<3,5,5>`, `<4,5,5>`: best $\mathbb{F}_2$ rank, best exact $\mathbb{Z}/\mathbb{Q}$ rank, whether any world record was beaten, and what exact structural obstruction/theorem was proved!).
   - Exact details of the `F2 445` (`13` drops) / `F2 445z` (`17` drops) schemes — what rank did they reach, and do any lift to $\mathbb{Z}/\mathbb{Q}$?
   - Exact details of the `<3,4,5>` `4,032`-state census (`1,890` integer vs `2,142` obstructed, exact distances `d0=1890, d1=1890, d2=252`), `<3,5,5>` & `<4,5,5>` integer block substitutions, `<5,5,5>` split/flip/merge descent paths (`peak=123..129`), and `<4,4,4>` `four/` exact obstruction / hardpair analysis.
   - Exact reproducible verification commands and top 1–2 Phase-2 Lean/R4 PR candidates (or `HOLD_NO_PR` where negative).
