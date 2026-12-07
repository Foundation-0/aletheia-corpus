# Brief: Blinded Tier-P1 R2 Audit — Wave-B Reality Spelunking (`R8..R13`) + Master Atlas (`4 P0 + 10 P1 + 10 P2` Closure)

## Objective
Run an independent, adversarial **Blinded Tier-P1 Multi-Arch Council (R2)** on the rebuilt Wave-B Reality Spelunking (`R8..R13`) artifacts and `cartography/REALITY_SPELUNKING_ATLAS.md` from `#6780` (`PY:38395b3d`, `TEST:dc5494a3`, `PREREG:2bcc118b`, `VERDICT:aba0ff36`, `CARDS:4cea925b`, `DAG:3ad98396`, `DEC05:fb664863`, `ATLAS:78f6e892`, `scratch/REALITY_WAVEB_R2_CLOSURE_RECEIPT.md @ 1e2364c2`, plus `AUDIT_REALITY_WAVEB_R1_DEC05.md`) to verify ALL `4 P0 + 10 P1 + 10 P2` closures and certify **`PASS`** vs **`REVISE_STAGE1`** (`SOP-11`, `H4` 0-Claude, `$0`).

## Exact R1 Closures to Verify Under Microscope
1. **`P0-1` (`T7` / `R9` SSH & Cayley):** Verify real damped Cayley (`15/15`) + RREF SSH `R_odd` (`dim ker R=1, R^T=0`, `15/15` edge decay `k2>k1`, `0/15` swapped, `dim ker R_triv=0`) — ZERO hardcoded constant `16/25 < 1` or forced `k2/k1 >= 5/2`!
2. **`P0-2` (`T8` / `R10` Immune `DZ+LZ`):** Verify fair matched-budget (`648` evals) antagonistic 3-epitope landscape where `DZ(k<=2)+FDC_LZ` (`13/15`) beats ALL 6 uncrippled baselines (`0/15` `DZ(k=1)` / `noncons_sum,min,max` / ES `min,sum` / 36g cocktail) — verify ZERO crippled baselines, ZERO literal founder hacks, and genuine non-additive separation!
3. **`P0-3` (`T6` / `R8` Bioelectric):** Verify independent ODE `u*`, `15/15` `[-1/2, +1/2]` core vs `0/15` ungated `r=1`, AND honest ectopic `-1` (`~1.9155`) sharpness wall disclosure!
4. **`P0-4` (Cards & Atlas Verbatim Integrity):** Verify `15` seeds on `T1..T9`, `6/6 CONDITIONAL`, verbatim `BraidIndex` (`328->328`, `58->58`), ZERO fabricated scores/tags, and exact sync with `cartography/REALITY_SPELUNKING_ATLAS.md` (`operator_cards.json` strictly RO!).
5. **`P1-1..10` & `P2-1..10`:** Verify DFS `rho*` (`3x3` + `K_{3,3}`), honest `N0` scope, `T5` `<=30b/101b` & `<=1.12e-6` LP gate, `T9` signed Burgers `Pi_w > 0` (`15/15`) + 5-Hölder `a=1/3` `[0.9658, 1.0677]`, `T1` 3 graphs + raw `mu=2=0/15`, `SOP-9` `6/6` (`47` nodes), `21/21` real R5 controls!

## Blinded Panel (`H4` 0-Claude, Tier-P1, `$0` via `scripts/ext_worker_run.py`)
- Stage clean read-only snapshot in `$HOME/.cache/aletheia-snaps/reality_b_r2_audit/` (ZERO model/vendor/CLI names in reviewer prompts!).
- **Reviewer 1:** `hermes` -> `deepseek/deepseek-v4.1-flash-1017`
- **Reviewer 2:** `vibe` -> `mistral-large-4-0` (`--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`, parallel `read_file`-only)
- Delete + `rmdir` snapshot before exit (`SNAP_GONE=1`).

## Host Verification Gates (`$0`, targets & `cartography/*` RO)
- Confirm exact SHAs (`PY:38395b3d`, `TEST:dc5494a3`, `PREREG:2bcc118b`, `VERDICT:aba0ff36`, `CARDS:4cea925b`, `ATLAS:78f6e892`).
- Run `5x -I -B` + `-O` + `-W error` determinism -> confirm bit-exact `a13a475b` (`payload:cdd86b52`), `9/9` unittest `OK`, `21/21` R5, `0` float/Div/Pow/assert.
- Run single-path `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check <PATH> --safety-scan` on targets & your R2 report (`PYCACHE=0`).

## Deliverables
- Adjudicate every reviewer finding directly against host code/execution.
- Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/AUDIT_REALITY_WAVEB_R2_DEC05.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/BLIND_AUDIT_REALITY_WAVEB_R2_CRITIQUES.md`, append verdict row to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md`.
- Delete snapshot (`SNAP_GONE=1`). In your FINAL turn, post `<=8L` / `<=1,500 B` `[done]` verdict (`PASS` or `REVISE_STAGE1`, exact `P0|P1|P2`, report path + SHA-256) AND `swarm_wait(since=<head>)` in the same turn.
