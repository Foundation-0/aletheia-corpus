# Brief: Blinded Tier-P1 R2 Sign-Off — `HBRI` Pure-`Init` Lean `4.36.0` (`353/353 []`, `#6815`)

## Objective
Run a fast, adversarial **Blinded Tier-P1 Multi-Arch Council (R2)** on `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/hbri_lean4/` (`HBRIIntertwiner.lean @ f8be7df1`, `VerifyAxioms.lean @ a3e67952`, `check_axioms_strict.py @ 43636d5a`, `scratch/HBRI_LEAN4_R2_CLOSURE_RECEIPT.md @ c2ea96d3`, plus `AUDIT_HBRI_LEAN4_R1_DEC05.md`) to verify closure of ALL `1 P0 + 4 P1 + 8 P2` and certify **`PASS`** vs **`REVISE_LEAN`** (`SOP-11`, `H4` 0-Claude, `$0`).

## Exact R1 Closures to Verify Under Microscope
1. **`P0-1`:** Confirm `ccaOperator` is genuinely independent of `hbriOperator` (no `Omega_B` in `ccaOperator`, genuine read-weighting in `hbriOperator`), `hFullRead -> T_HBRI == T_CCA` uses `hFullRead` non-trivially (`0` `rfl`), and `Omega_B != I` separation (`T1_12`, `T1_14`: `||T_HBRI - T_CCA||_F^2 = 2r > 0`) is genuine!
2. **`P1-1..2`:** Confirm `CertifiedWhitening` & `CertifiedCanonicalSVD` genuinely couple `M_A, M_B, U_r, V_r` to `C_white` / `hbriCoreGL`; confirm computable `topRBasis` derives `[0, 1]` vs `[2, 3]` from actual correlations vs variances (not hardcoded!).
3. **`P1-3` & `P2-1..8`:** Confirm `SO(2)` polar `R_BA_2D, R_CB_2D, R_AC_2D`, `RLoop2D`, `LoopABCA_fitted -> 8/325` derived from `EPlaneA/B/C`; confirm `0` internal IDs or host paths in `.lean` files.
4. **`P1-4`:** Confirm `check_axioms_strict.py` runs `3x -I/-O/-W error RC=0` (`353/353 []`, `4/4` negative controls `RC=1`, `2/2 leanchecker --fresh RC=0`).

## Blinded Panel (`H4` 0-Claude, Tier-P1, `$0` via `scripts/ext_worker_run.py`)
- Stage clean read-only snapshot in `$HOME/.cache/aletheia-snaps/hbri_lean4_r2_audit/` (ZERO model/vendor/CLI names in reviewer prompts!).
- **Reviewer 1:** `hermes` -> `deepseek/deepseek-v4.1-flash-1017`
- **Reviewer 2:** `vibe` -> `mistral-large-4-0` (`--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`, parallel `read_file`-only)
- Delete + `rmdir` snapshot before exit (`SNAP_GONE=1`).

## Host Gates (`$0`, `ELF=0`, `PYCACHE=0`, `DOT_LAKE=0`, targets RO)
- Run `3x lake build RC=0` (`0`w), `check_axioms_strict.py` (`353/353 []`, `4/4` neg `RC=1`, `2/2 leanchecker --fresh RC=0`), single-path `audit-check --lean-audit --safety-scan PASS` on all targets & report.
- Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/AUDIT_HBRI_LEAN4_R2_DEC05.md` + `scratch/BLIND_AUDIT_HBRI_LEAN4_R2_CRITIQUES.md` + `AUDIT_LOG.md` row.
- Delete snapshot (`SNAP_GONE=1`). Post `<=8L` `[done]` (verdict + `P0|P1|P2` + path + SHA-256) + `swarm_wait`.
