# Mission: `council-gauge-r2` — Cross-Architecture Blinded R2 Audit of `EXP-TRANSFORMER-GAUGE-GROUP` (`studies/transformer_gauge_group/`)

Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` (ONLY from this path).

## Hard Guardrails
- **CPU / Lean ONLY (`K-06`):** Do NOT touch local GPU or load multi-GB models.
- **External CLI Routing (`SOP-11`, `H4` ZERO Claude — Cross-Arch vs R1!):**
  - R1 was `qwen/qwen4-max` (`P0=0 | P1=3 | P2=12`, `AUDIT_TRANSFORMER_GAUGE_R1.md`). Run R2 via **`commandcode` (`deepseek-v4-pro`, `$0` credits, `0` Claude)** using `scripts/ext_worker_run.py` (fail-closed `rc=2`).
  - **Clean-Prompt Rule:** ZERO model/vendor/tier/CLI/internal-worker names inside the prompt passed to the external CLI or snapshot files!
  - **Snapshot Hygiene:** Stage 1 isolated read-only snapshot at `$HOME/.cache/aletheia-snaps/transformer_gauge_r2_audit/`, verify `POST_RO_SNAP_PARITY_RC=0`, delete snapshot + `rmdir` post-verdict (`SNAP_GONE=1`, `PYCACHE=0`).

## Audit Verification Checklist
1. **Deterministic Host Parity Checks:**
   - Cold `lake build -R`, `-DwarningAsError`, `VerifyAxioms`, & `leanchecker --fresh RC=0` confirming **`143/143` Pure-`Init` Lean 4.36.0 theorems** (`5[]+16[p]+122[p,Q]`, `packages=[]`, `0` Choice/sorry/grind) + `FullEnvAudit 445/445 (BAD=0)`.
   - `3x -I -B` bit-identical (`20/20` R5, live `--check` PASS, strict `--static-lean` PASS).
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia mutate` (`99/99` `100%` def & `--guards`).
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/transformer_gauge_group --safety-scan --lean-audit --include-host-hygiene` (exit 0, `13/13` SHAs).
2. **Adversarial R2 Closure Verification (External CLI `commandcode/deepseek-v4-pro`):**
   - Explicitly verify ALL `3/3 P1` (`P1-1` triple-metric honest `KG-4b` framing + `PREREG` amendment; `P1-2` full `9/9`-field `BlockEq` `id/inv/comp` + softmax + `n>=2`; `P1-3` strict `--static-lean` parity) and ALL `12/12 P2` closures, AND hunt for any newly introduced P0/P1 issues!
3. **Deliverables:**
   - Write full report to `$HOME/Projects/expedition/verification/reports/AUDIT_TRANSFORMER_GAUGE_R2.md` (`audit-check 0`, zero host paths).
   - Append concise audit row to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
   - Clean up snapshot (`SNAP_GONE=1`).
   - Final handoff (`SOP-17`): `post_message` (`<=8L`, `<=1,500 B`, `[done]`, `PASS`/`FAIL`, `P0|P1|P2`, report path + SHA-256) + `swarm_wait(since=<head>)` in the same final turn!
