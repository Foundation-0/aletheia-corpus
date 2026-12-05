# Brief: Blinded Tier-P1 R2 Audit — Wave-A Reality Spelunking (`RP-1..RP-7` R1 Closure)

## Objective
Run an independent, adversarial **Blinded Tier-P1 Multi-Arch Council (R2)** on the rebuilt Wave-A Reality Spelunking (`RP-1..RP-7`) artifacts from `#6756` (`DOC 0434704d`, `PY f95fb2e8`, `CARDS dff204db`, `PREVIEW 3a22058a`, plus `AUDIT_REALITY_WAVEA_R1_DEC05.md`) to verify closure of all `2 P0 + 9 P1 + 7 P2` and hunt for any remaining algebraic, oracle, or Law-4/Law-5 defects (`SOP-11`, `H4` 0-Claude, `$0`).

## Exact R1 Closures to Verify
1. **`P0-1` & `P0-2` (Fabricated Tags & Law-5 Anti-Smuggling):** Confirm `PROVED_LEAN`/`BLIND_15_SEED`/`VERIFIED`/`sm_86` stripped; `7/7` cards carry honest `CONDITIONAL` + `STAGE1_EXACT_Q` (`ORACLE=exact`, `0` resurrections); `RP-1,3..7` have `["NO_FORCED_BRIDGE"]` (`CAUSAL_DAG` forbidden on `RP-1/6`), only `RP-2 -> kill:qsa_zero_shot_cataglyphis` (`328->330`).
2. **`P1-1..P1-9` Mathematical & Algorithmic Verification:**
   - `RP-1`: Spanning in-trees `t0..t2 == Kirchhoff` on 6 rings + `TUR >= 2` + 9 Hopfield tuples.
   - `RP-2`: `240` $\mathbb{R}^8$ `E8` roots + `O_8` `[120,120]`, `0/1364` deg `1..11` `S^3` monomial fails in `QSqrt5` (`D4` fails) + `SL(4,Z)` *Girih*.
   - `RP-3`: 5-rate `c*(k)` + genuine algebraic/interval `dV/dt < 0` across `36/36` points.
   - `RP-4`: 16-pt Bloch `R_T`, 12-site ring (`dim ker R = dim ker R^T = 1`), `9->7`-bar truss (`18:1` `disp_sq`), `9x9` `B^T B`.
   - `RP-5`: $\mathbb{F}_2$ Bell `[[20,6]]` (`305:323`) & cyclic `{5,4}` `[[15,1,5]]` (`1365:1365` 4e, `137:143` 6e).
   - `RP-6`: `Q(i*sqrt(1-a^2))` `K_eig` (`10000:199`) + Cayley `54.3145x` vs `t=10` `[54.269,54.270]`.
   - `RP-7`: `modinv_egcd` `(6,4)` `2120:2120` + sharp `0->2431` rejected in `(7,4)` / `0` in `(8,4)` + `143b` `(12,9)`.
   - `R5` & `--selftest`: `10/10` real domain-valid R5 controls (0 self-throws, 0 early masks), `0` float/Div/Pow/pow/assert.

## Blinded Panel (`H4` 0-Claude, Tier-P1, `$0` via `scripts/ext_worker_run.py`)
- Stage a clean read-only snapshot in `$HOME/.cache/aletheia-snaps/reality_a_r2_audit/` (ZERO vendor/model/CLI names in prompts!).
- **Reviewer 1:** `hermes` -> `deepseek/deepseek-v4.1-flash-1017`
- **Reviewer 2:** `vibe` -> `mistral-large-4-0` (`--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`, parallel `read_file`-only)
- Delete + `rmdir` snapshot before exit (`SNAP_GONE=1`).

## Host Verification Gates (`$0`, RO on targets & `cartography/*`)
- Confirm exact SHAs (`DOC 0434704d`, `PY f95fb2e8`, `CARDS dff204db`, `PREVIEW 3a22058a`).
- Run `5x -I -B` determinism check -> confirm bit-exact SHA-256 matches `eec5c628` (`payload:2a82902e`) + `--selftest` OK + `-O` OK.
- Run single-path `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check <PATH> --safety-scan` on each target file and your R2 audit report.
- Confirm `PYCACHE=0` and `0` mutations to targets or `cartography/*`.

## Deliverables
- Adjudicate every reviewer finding directly against host code/execution (promote real `P0`/`P1`, refute false positives with line-level proof).
- Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/AUDIT_REALITY_WAVEA_R2_DEC05.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/BLIND_AUDIT_REALITY_WAVEA_R2_CRITIQUES.md`, append verdict row to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md`.
- Delete snapshot (`SNAP_GONE=1`). In your FINAL turn, post `<=8L` / `<=1,500 B` `[done]` verdict (`PASS` or `REVISE_STAGE1`, exact `P0|P1|P2`, report path + SHA-256) AND `swarm_wait(since=<head>)` in the same turn.
