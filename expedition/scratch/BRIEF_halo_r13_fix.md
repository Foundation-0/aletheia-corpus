# Brief: HALO R13 Surgical Closure (`0 P0 | 3 P1` in `modal_halo_hf_upload.py` + `tests/` ONLY, `$0`)

## Objective
`modal_halo_eval_h200.py` and `eval_orthtriad_wc.py` ALREADY passed R12 with **`0 P0 | 0 P1`**!
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/AUDIT_HALO_R12_DEC05.md` and surgically close ONLY the **`3 P1`s in `modal_halo_hf_upload.py` + `tests/`** (DO NOT touch `modal_halo_eval_h200.py` or `eval_orthtriad_wc.py`!):

1. **`P1-1` (`modal_halo_hf_upload.py:872-949,1151`):**
   - Strictly require `v1` eval-summary schema (`overall_pass is True`, matching `target`, ALL required `v1` fields present and strictly typed — REMOVE the loose `else:` fallback that accepted non-`v1` or `overall_pass: False` JSON!).
   - Fix `README` builder `:1151` so it NEVER re-sanitizes `eval_schema` through an `else:` fallback.
2. **`P1-2` (`modal_halo_hf_upload.py:979-994`):**
   - Fix `training_metrics_override` so it CANNOT spoof `audited_default_run` via `setdefault` (strictly validate provenance / separate custom vs audited-default metadata!).
3. **`P1-3` (`tests/`):**
   - Add negative unit tests covering: rejected non-`v1` / `overall_pass: False` / wrong-target `eval_summary_override`, rejected `training_metrics_override` spoofing `audited_default_run`, and non-40-hex revision rejection!

## Mandatory Verification (`$0`, ZERO live cloud calls)
- Confirm `modal_halo_eval_h200.py` & `eval_orthtriad_wc.py` are UNCHANGED (`git diff --stat` touches ONLY `modal_halo_hf_upload.py` and test file(s)!).
- Run `3x -I -B` full `wc-opti` unittest suite + `-O`/`-W error` -> bit-exact deterministic, `0` failures.
- Run `3x` deterministic `--dry-run` checks (`5/5`).
- Run single-path `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check <PATH> --safety-scan` on modified scripts & receipt.
- Confirm `0` `halo-private` tracked, `WEIGHTS=0`, `PYCACHE=0`, `dirty=0`, `wc-showcase#1` untouched.
- Commit cleanly on `wc-opti` `feat/orthtriad-qsi-gate-p441` (DO NOT push yet), write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/HALO_R13_FIX_RECEIPT.md`.
- In your FINAL turn, post `<=8L` / `<=1,500 B` `[done]` message (new `wc-opti` SHA, `3/3 P1` closure summary, test counts, receipt path + SHA-256) AND `swarm_wait(since=<head>)` in the same turn.
