# Mission: `council-mlabs-c3c5-r2` — Cross-Architecture Blinded R2 Audit of `EXP-MLABS-C3-C5-EXACT-BRIDGE` (`studies/mlabs_c3_c5_exact_bridge/`)

Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` (ONLY from this path).

## Hard Guardrails
- **CPU / Lean ONLY (`K-06`):** Do NOT touch local GPU or load multi-GB models.
- **External CLI Routing (`SOP-11`, `H4` ZERO Claude — Cross-Arch vs R1!):**
  - R1 was `qwen/qwen4-max` (`P0=0 | P1=4 | P2=10`, `AUDIT_MLABS_C3_C5_R1.md`). Run R2 via **`hermes` (`tencent/hy4`, `--safe-mode -t ""`, `$0` credits, `0` Claude)** using `scripts/ext_worker_run.py` (fail-closed `rc=2`).
  - **Clean-Prompt Rule:** ZERO model/vendor/tier/CLI/internal-worker names inside the prompt passed to the external CLI or snapshot files!
  - **Snapshot Hygiene:** Stage 1 isolated read-only snapshot at `$HOME/.cache/aletheia-snaps/mlabs_c3c5_r2_audit/`, verify `POST_RO_SNAP_PARITY_RC=0`, delete snapshot + `rmdir` post-verdict (`SNAP_GONE=1`, `PYCACHE=0`).

## Audit Verification Checklist
1. **Deterministic Host Parity Checks:**
   - Cold `lake build -R`, `-DwarningAsError`, `VerifyAxioms`, & `leanchecker --fresh RC=0` confirming **`280/280` literal `[]` axiom-free public theorems** (`185+47+48`, `packages=[]`, `0` Choice/propext/Quot/sorry) + `FullEnvAudit` (`BAD_AXIOMS=0`).
   - `3x -I -B` bit-identical (`16/16` R5, `0` float/`Div`/assert), `--live-lean --check PASS`.
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia mutate` (`142/142` `100%` def & `--guards`).
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/mlabs_c3_c5_exact_bridge --safety-scan --lean-audit --include-host-hygiene` (exit 0, `13/13` SHAs).
2. **Adversarial R2 Closure Verification (External CLI `hermes` `tencent/hy4`):**
   - Explicitly verify ALL `4/4 P1` (`divModFuel` ULP-RNE + mult `bf16CarryIter`, `GZ` ring + `Q` field, non-vacuous `12`-op `HoloInsn` carry+shuffle obstructions, `3x3` Herm `Z[i]` Schur + `6x6` + `G5-07` RREF) and ALL `10/10 P2` closures, AND hunt for any newly introduced P0/P1 issues!
3. **Deliverables:**
   - Write full report to `$HOME/Projects/expedition/verification/reports/AUDIT_MLABS_C3_C5_R2.md` (`audit-check 0`, zero host paths).
   - Append concise audit row to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
   - Clean up snapshot (`SNAP_GONE=1`).
   - Final handoff (`SOP-17`): `post_message` (`<=8L`, `<=1,500 B`, `[done]`, `PASS`/`FAIL`, `P0|P1|P2`, report path + SHA-256) + `swarm_wait(since=<head>)` in the same final turn!
