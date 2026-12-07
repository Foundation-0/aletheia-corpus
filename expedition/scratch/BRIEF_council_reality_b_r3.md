# Brief: Blinded Tier-P1 R3 Delta Sign-Off — Wave-B Reality (`R8..R13`, `T8`/`R10` + `9/9 P2` Closure) + Master Atlas

## Objective
Run a fast, adversarial **Blinded Tier-P1 Multi-Arch Council (R3)** on the R3-closed Wave-B Reality (`R8..R13`) suite + `cartography/REALITY_SPELUNKING_ATLAS.md` (`#6798`: `verify:ca5d6b70`, `test:b06e2e5f`, `PREREG:77c40d8e`, `VERDICT:ed652645`, `CARDS:4269e9f6`, `DAG:66b89f8e`, `DEC05:d04ff98a`, `ATLAS:c021ef7c`, `scratch/REALITY_WAVEB_R3_CLOSURE_RECEIPT.md:046c6b02`, plus `AUDIT_REALITY_WAVEB_R2_DEC05.md`) to certify **`PASS`** vs **`REVISE_STAGE1`** (`SOP-11`, `H4` 0-Claude, `$0`).

## Exact R2 Closures to Verify
1. **`P0-1` & `P1-1` (`T8` / `R10` Fair Matched-Budget Separation):**
   - Verify ALL 7 arms run `15` paired seeds at IDENTICAL `N=6`, IDENTICAL `36g` (`0` early aborts!), IDENTICAL `648` evals, feasible `breadth >= 8`:
     - `DZ(k<=2)+FDC_LZ` (`O(1)` local): `13/15`
     - `noncons_global_oracle_coverage_max` (centralized oracle comparator, explicitly disclosed!): `12/15`
     - `DZ(k=1)+FDC_LZ` (`0/15`), `noncons_local_sum` (`0/15`), `noncons_local_max` (`0/15`), `es2_pop_n6_local` (`0/15`), `cocktail_full_36g` (`0/15`)
   - Verify ZERO impossible thresholds, ZERO gen-1 aborts, ZERO hidden global-oracle leakage inside `DZ+FDC_LZ`!
2. **`9/9 P2` Closures:** Verify `T4` `9->7->26333076979/1000000000`, `32/112b`+`648/36g` doc, `DAG` `18` repos/`29` portals, `22/22` R5 + `15`s, `KG4/9` reachable, `T3` 10-step loop, AST `imports/getattr/isinstance=0`, `r1..r4` SHA-verified, `BraidIndex` `328->328`, `20->20`, `58->58`.

## Blinded Panel (`H4` 0-Claude, Tier-P1, `$0` via `scripts/ext_worker_run.py`)
- Stage clean read-only snapshot in `$HOME/.cache/aletheia-snaps/reality_b_r3_audit/` (ZERO model/vendor/CLI names in reviewer prompts!).
- **Reviewer 1:** `hermes` -> `deepseek/deepseek-v4.1-flash-1017`
- **Reviewer 2:** `vibe` -> `mistral-large-4-0` (`--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`, parallel `read_file`-only)
- Delete + `rmdir` snapshot before exit (`SNAP_GONE=1`).

## Host Verification Gates (`$0`, targets & `operator_cards.json` RO)
- Confirm exact SHAs (`verify:ca5d6b70`, `test:b06e2e5f`, `PREREG:77c40d8e`, `VERDICT:ed652645`, `CARDS:4269e9f6`, `ATLAS:c021ef7c`).
- Run `5x -I -B/-O/-W error` -> bit-exact `1f90bdb8` (`payload:504a9d4d`, `10/10 KG`, `22/22 R5`) + `11/11` unittest `OK` + single-path `audit-check --safety-scan PASS` (`PYCACHE=0`).

## Deliverables
- Adjudicate every reviewer finding directly against host code/execution.
- Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/AUDIT_REALITY_WAVEB_R3_DEC05.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/BLIND_AUDIT_REALITY_WAVEB_R3_CRITIQUES.md`, append verdict row to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md`.
- Delete snapshot (`SNAP_GONE=1`). In your FINAL turn, post `<=8L` / `<=1,500 B` `[done]` verdict (`PASS` or `REVISE_STAGE1`, exact `P0|P1|P2`, report path + SHA-256) AND `swarm_wait(since=<head>)` in the same turn.
