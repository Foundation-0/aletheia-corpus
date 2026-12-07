# Track S205 R2 Final Audit Closure (`s205-r2-fixer-cpu`) — CPU-Only

## Mission
Close the FINAL `2 HIGH` + `1 MEDIUM` + `R2-L1..L2` items from `$HOME/Projects/expedition/verification/reports/AUDIT-S205-SILISENSE-CLOCK-R2.md` (`da36407c...`) inside `$HOME/Projects/expedition/track-s205-silisense-clock/` (strictly read-only NVML, `0` CUDA/clock-mut/PyTorch/Claude, `0` edits to `AUDIT_LOG.md` or upstream `silisense`).

## Exact Closures (Read `AUDIT-S205-SILISENSE-CLOCK-R2.md` in Bounded `<=120L` Slices)
1. `R2-H1` (`:1141, 1183, 1191`): Reject mixed `THROTTLE_GPU_IDLE` + active sample windows from classifying as `NOMINAL_UNCLAMPED` / `STABLE_ACTIVE` (emit explicit `MIXED_IDLE_ACTIVE` / `UNSTABLE_IDLE_TRANSITION` regime fail-closed!).
2. `R2-H2` (`:1085-1095`): Include `max_graphics_clock_mhz <= 0` (and `max_sm_clock_mhz <= 0` / non-positive denominators) in `missing_fields` -> `TELEMETRY_INCOMPLETE` so `graphics=135/max=0` NEVER passes!
3. `R2-M1` (`:1339, 1467`): Enforce `open_device(idx)` / `gpu_index` validation on `DIRECT` pre-init backends too (never skip index validation!).
4. Fix `R2-L1` (`PATCH_READINESS_REPORT.md:27,34` exact line anchors) & `R2-L2..L6` quick hygiene items.
5. Add explicit **R5 must-fail regression tests** for `R2-H1`, `R2-H2`, and `R2-M1` in `test_clock_regime_telemetry.py` and `run_s205_check.py`.
6. Re-verify live read-only NVML snapshot (`0` CUDA ctx, `0` VRAM), `aletheia mutate --max-mutants 0` (`100%` target), `unittest` (`3x -I`), `3x -I` bit-identical `--check` (`rederived == STAGE1_VERDICT.json`, `report == rendered`), and `PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" python3 -B -m aletheia audit-check "$HOME/Projects/expedition/track-s205-silisense-clock" --safety-scan --include-host-hygiene` PASS!

## Handoff
Keep context `< 250K`. Post a **`<= 8`-line and `<= 1,500 B`** `@coordinator [done]` summary (`2/2 H + 1/1 M + L1..L2` closed, R5/mutate counts, `3x -I` SHA-256, `audit-check` PASS, updated SHA-256s) AND call `swarm_wait` in the same final turn!
