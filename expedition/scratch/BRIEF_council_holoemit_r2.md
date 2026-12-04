# Mission: `council-holoemit-r2` — Cross-Architecture Blinded R2 Audit of `EXP-HOLOEMIT-IR-LIFT` (`studies/holoemit_ir_lift/`)

Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` (ONLY from this path).

## Hard Guardrails
- **CPU / Lean 4.36.0 + CPU `ptxas` ONLY (`K-06`):** Do NOT touch local GPU or load multi-GB models.
- **External CLI Routing (`SOP-11`, `H4` ZERO Claude — Cross-Arch vs R1!):**
  - R1 was `qwen/qwen4-max` (`P0=1 | P1=7 | P2=11`, `AUDIT_HOLOEMIT_IR_LIFT_R1.md`). Run R2 via **`hermes` (`tencent/hy4`, `--safe-mode -t ""`, `$0` credits, `0` Claude)** using `scripts/ext_worker_run.py` (fail-closed `rc=2`).
  - **Clean-Prompt Rule:** ZERO model/vendor/tier/CLI/internal-worker names inside the prompt passed to the external CLI or snapshot files!
  - **Snapshot Hygiene:** Stage 1 isolated read-only snapshot at `$HOME/.cache/aletheia-snaps/holoemit_lift_r2_audit/`, verify `POST_RO_SNAP_PARITY_RC=0`, delete snapshot + `rmdir` post-verdict (`SNAP_GONE=1`, `PYCACHE=0`).

## Audit Verification Checklist
1. **Deterministic Host Parity Checks:**
   - Cold `lake build -R`, `-DwarningAsError`, `VerifyAxioms` (`107/107`: `12[]/15[p]/80[p,Q]`), `leanchecker --fresh RC=0`, `FullEnvAudit 1,497/1,497 (0 Choice)`.
   - Re-emit & compile ALL `8/8` `.ptx` files via CPU `ptxas` (`sm_90` & `sm_120`, `0` spill, `8-14` regs, `cmp=0` against Lean emitter).
   - `3x -I -B` bit-identical (`16/16` R5, `--live-lean --live-ptxas --check`), `mutate` `180/180 (100%)` def+`--guards`, `audit-check 0` (`SHA256SUMS 24/24`).
2. **Adversarial R2 Closure Verification (External CLI `hermes` `tencent/hy4`):**
   - Explicitly verify ALL `19/19` R1 closures (`P0-1` `membermask`+`shflMembermaskValid`+`.reqntid`+`@%p1` `%tid.x<N` `ld/st.global` guards + `R5_13/14`; `P1-1..7` PTX clamp-32 shifts, `PTX_SIM_UNHANDLED` `R5_15`, `21/21` ops+`.reg`, `8/8` dump parity, active `.barSync0` + `barSync0_necessary_for_U64`, `a16FoldedParity_PTX_exact`, `lakefile.toml` `R5_16`; `P2-1..11`), AND hunt for any newly introduced P0/P1 issues!
3. **Deliverables:**
   - Write full report to `$HOME/Projects/expedition/verification/reports/AUDIT_HOLOEMIT_IR_LIFT_R2.md` (`audit-check 0`, zero host paths).
   - Append concise audit row to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
   - Clean up snapshot (`SNAP_GONE=1`).
   - Final handoff (`SOP-17`): `post_message` (`<=8L`, `<=1,500 B`, `[done]`, `PASS`/`FAIL`, `P0|P1|P2`, report path + SHA-256) + `swarm_wait(since=<head>)` in the same final turn!
