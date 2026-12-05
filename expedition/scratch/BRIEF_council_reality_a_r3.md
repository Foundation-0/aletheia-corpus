# Brief: Blinded Tier-P1 R3 Delta Sign-Off — Wave-A Reality (`RP-1..RP-7`, `1 P1 + 7 P2` Closure)

## Objective
Run a fast, adversarial **Blinded Tier-P1 Multi-Arch Council (R3)** on the R3-closed Wave-A Reality Spelunking (`RP-1..RP-7`) artifacts (`#6772`: `verify 891c159a`, `VERDICT 4006d35d`, `CARDS 1529475c`, `PREVIEW 91a8649a`, `DOC b0cd23fc`, `scratch/REALITY_WAVEA_R3_CLOSURE_RECEIPT.md @ 2b24a415`, plus `AUDIT_REALITY_WAVEA_R2_DEC05.md`) to verify closure of `P1-1` (`RP-5` exact `d = 5` via exhaustive `C(15,5)=3,003` -> `2,982/3,003` + witness `(1,2,5,8,9)`) and `P2-1..7` and certify **`PASS`** vs **`REVISE_STAGE1`** (`SOP-11`, `H4` 0-Claude, `$0`).

## Blinded Panel (`H4` 0-Claude, Tier-P1, `$0` via `scripts/ext_worker_run.py`)
- Stage clean read-only snapshot in `$HOME/.cache/aletheia-snaps/reality_a_r3_audit/` (ZERO model/vendor/CLI names in reviewer prompts!).
- **Reviewer 1:** `hermes` -> `deepseek/deepseek-v4.1-flash-1017`
- **Reviewer 2:** `vibe` -> `mistral-large-4-0` (`--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`, parallel `read_file`-only)
- Delete + `rmdir` snapshot before exit (`SNAP_GONE=1`).

## Host Verification Gates (`$0`, targets & `cartography/*` RO)
- Confirm exact SHAs (`verify 891c159a`, `VERDICT 4006d35d`, `CARDS 1529475c`, `PREVIEW 91a8649a`, `DOC b0cd23fc`).
- Run `5x -I -B` determinism -> bit-exact `4006d35d` (`payload:0263d7ba`), `--selftest` (`-I -B` & `-O`) OK, `10/10` R5, AST `0/0/0/0/gcd`.
- Run single-path `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check <PATH> --safety-scan` on targets and your R3 audit report.
- Confirm `PYCACHE=0` and `0` mutations to targets or `cartography/*`.

## Deliverables
- Adjudicate every reviewer finding directly against host code/execution.
- Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/AUDIT_REALITY_WAVEA_R3_DEC05.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/BLIND_AUDIT_REALITY_WAVEA_R3_CRITIQUES.md`, append verdict row to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md`.
- Delete snapshot (`SNAP_GONE=1`). In your FINAL turn, post `<=8L` / `<=1,500 B` `[done]` verdict (`PASS` or `REVISE_STAGE1`, exact `P0|P1|P2`, report path + SHA-256) AND `swarm_wait(since=<head>)` in the same turn.
