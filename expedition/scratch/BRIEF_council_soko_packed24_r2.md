# Brief: Blinded Tier-P1 R2 Sign-Off — `ahrazzle/soko` `Packed24` + Flow-Cut Lean `4.36.0` (`200/200 []`) & C11 Transfer

## Objective
Run a fast, adversarial **Blinded Tier-P1 Multi-Arch Council (R2)** on `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/soko_packed24_transfer/` (`#6808`: `scratch/SOKO_PACKED24_R2_CLOSURE_RECEIPT.md @ be2af99e`, plus `AUDIT_SOKO_PACKED24_R1_DEC05.md`) verifying closure of ALL `1 P0 + 5 P1 + 9 P2` and certifying **`PASS`** vs **`REVISE_STAGE1`** (`SOP-11`, `H4` 0-Claude, `$0`).

## Exact R1 Closures to Verify
1. **`P0-1` (`verify_packed24_ternary.py`):** Concrete 4x5 `roomIII14Geom` Sokoban BFS (`48` states, `7` cons + `1` drain `9->8`, deficit `10` unreachable) + `R5_09` teleport (`ERR_CONSERVATION_BREACH`) — ZERO dummy loops!
2. **`P1-1` (`packed24_lut.c`):** Fair aligned `4096/5120/6400/11008` (no `4160` rigging!), exact `-20.000%` (`4:5`) bytes on `5120`/`6400`, honest 1-core AVX2 ratios (`0.62..1.00x`, disclosing multi-core bandwidth need!), matched scalar LUT `1.05..1.87x`.
3. **`P1-2..4` (Lean `4.36.0` `200/200 []`):** Concrete 243-LUT `T_A11` (`Packed24Ternary` `96/96 []`), concrete 2D Sokoban `T_B4b` (`FlowCutConservation` `104/104 []`), `3x lake build` (`0`w) + `leanchecker --fresh RC=0`, fail-closed `verify_lean_axioms.py` (`2/2` R5: `propext` + omit rejected!).
4. **`P1-5`:** Asserted PQ (`20>=15`, `5>=1`) & computed Lawler (`0` vs `10`) gates, `9/9` R5, C↔Py golden parity (`7` edge shapes + `13` sentinels, `c0afe527`), `ASan+UBSan` scalar+AVX2 `PASS` (`0` stderr, delete compiled binaries so `ELF=0`!).

## Blinded Panel (`H4` 0-Claude, Tier-P1, `$0` via `scripts/ext_worker_run.py`)
- Stage clean read-only snapshot in `$HOME/.cache/aletheia-snaps/soko_pack_r2_audit/` (ZERO model/vendor/CLI names in reviewer prompts!).
- **Reviewer 1:** `hermes` -> `deepseek/deepseek-v4.1-flash-1017`
- **Reviewer 2:** `vibe` -> `mistral-large-4-0` (`--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`, parallel `read_file`-only)
- Delete + `rmdir` snapshot before exit (`SNAP_GONE=1`).

## Host Gates (`$0`, `ELF=0`, `PYCACHE=0`, targets RO)
- Run live `lake build`, `verify_lean_axioms.py` (`200/200 []`), `leanchecker --fresh RC=0`, `5x -I -B/-O/-W error` Python (`c4ffe726`), temp-dir C11 `ASan+UBSan` + C↔Py golden check (delete binary -> `ELF=0`!), and single-path `audit-check --lean-audit --safety-scan PASS`.
- Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/AUDIT_SOKO_PACKED24_R2_DEC05.md` + `scratch/BLIND_AUDIT_SOKO_PACKED24_R2_CRITIQUES.md` + `AUDIT_LOG.md` row.
- Delete snapshot (`SNAP_GONE=1`). Post `<=8L` `[done]` (verdict + `P0|P1|P2` + path + SHA-256) + `swarm_wait`.
