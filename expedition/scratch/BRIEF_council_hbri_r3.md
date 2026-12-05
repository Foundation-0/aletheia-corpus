# Brief: Blinded Tier-P1 R3 Verification — HBRI Stage-1 (`1 P0 + 5 P1 + 10 P2` Closure)

## Objective
Run an independent, adversarial **Blinded Tier-P1 Multi-Arch Council (R3)** on the R3-rebuilt HBRI Stage-1 suite (`#6759`: `PY:0de61ca7`, `PREREG:1ad6802a`, `VERDICT:04c78b03`, `REPORT:dc32a9c0`, `CARDS:fd05a6c3`, `scratch/HBRI_R3_CLOSURE_RECEIPT.md @ 0b4d6335`, plus `AUDIT_HBRI_STAGE1_R2_DEC05.md`) to confirm complete closure of ALL `1 P0 + 5 P1 + 10 P2` and certify **`PASS`** vs **`REVISE_STAGE1`** (`SOP-11`, `H4` 0-Claude, `$0`).

## Exact R2 Closures to Verify
1. **`P0-1` (`T2` `mKNN` zero-`q_b`):** Confirm ZERO `q_b_l2` leakage anywhere in `w_l1_to_l2_res`; verify observable OLS `L1->L2` (`z_b_l1, z_b_l2`) yields `120/120` nonzero `phi` and fair comparison (`mKNN 1/60`, `PCA-3 0`, `CCA-3 0`, `HBRI-3 1`) + `R5_R3_MKNN_ZERO_PHI_GUARD`.
2. **`P1-1` (`CCA` equivalence):** Confirm canonical-truncation `fit_hbri_balanced_q` matches `CCA` (`0`) on `Omega=I_4, r=2` vs varPCA (`4`) and matches exact theorem in `REPORT §5`.
3. **`P1-2` (`s_pk=1` removal):** Confirm `silent_s_pk_fallbacks == 0`, zero silent fallback paths, honest rational-PSD domain disclosure.
4. **`P1-3` (`VecMap` unsupervised init):** Confirm ZERO oracle `[(i,i)]` init; genuine unsupervised Artetxe init on deranged 16-profile `Z_B` (`16/16` init/CSLS, `1` clean / `0` nuis).
5. **`P1-4` (Causal CSR edit):** Confirm real causal logit comparison on `orig` vs `edited_graph` (`edited_graph != orig`, `delta>0` on edited targets, `3/3` can/acr/2-hop, `0/21` + `0/5` vs dense `16/21`, ZERO `f(x)-f(x)=0`).
6. **`P1-5` (`T4` non-identity hub & `P2-1..10`):** Confirm `6->4->6` non-identity (`||T_bh T_hb - I_4||^2 = 2`), disjoint splits + held-out, fitted loop `8/325`, `24/24 R5`, hardened AST purity (`0/0/0/0/0`), clean card tags.

## Blinded Panel (`H4` 0-Claude, Tier-P1, `$0` via `scripts/ext_worker_run.py`)
- Stage clean read-only snapshot in `$HOME/.cache/aletheia-snaps/hbri_r3_audit/` (ZERO model/vendor/CLI names in reviewer prompts!).
- **Reviewer 1:** `hermes` -> `deepseek/deepseek-v4.1-flash-1017`
- **Reviewer 2:** `vibe` -> `mistral-large-4-0` (`--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`, parallel `read_file`-only)
- Delete + `rmdir` snapshot before exit (`SNAP_GONE=1`).

## Host Verification Gates (`$0`, RO on targets & `cartography/*`)
- Confirm exact SHAs (`PY:0de61ca7`, `PREREG:1ad6802a`, `VERDICT:04c78b03`, `REPORT:dc32a9c0`, `CARDS:fd05a6c3`).
- Run `5x -I -B` determinism -> confirm bit-exact `04c78b03` (`payload:7e5359aa`) + `3x -I -B` `9/9` unittest `OK` + `-O` OK.
- Run single-path `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check <PATH> --safety-scan` on targets and your R3 audit report.
- Confirm `PYCACHE=0`, `0` mutations to targets or `cartography/*`.

## Deliverables
- Adjudicate every reviewer finding directly against host code/execution.
- Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/AUDIT_HBRI_STAGE1_R3_DEC05.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/BLIND_AUDIT_HBRI_R3_CRITIQUES.md`, append verdict row to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md`.
- Delete snapshot (`SNAP_GONE=1`). In your FINAL turn, post `<=8L` / `<=1,500 B` `[done]` verdict (`PASS` or `REVISE_STAGE1`, exact `P0|P1|P2`, report path + SHA-256) AND `swarm_wait(since=<head>)` in the same turn.
