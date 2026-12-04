# Mission: `council-loom-r3` — 3-Architecture Blinded R3 Audit of `EXP-BASETEN-RECURSIVE-LOOM` (`studies/baseten_recursive_loom/`)

Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` (ONLY from this path).

## Hard Guardrails
- **CPU / Offline Receipt Replay + Local Lean Check ONLY (`$0` GPU, `ACTIVE_CONTAINERS=0`, `K-06`):** Do NOT launch Baseten sandboxes or Modal GPUs or touch local GPU.
- **External CLI Routing (`SOP-11`, `H4` ZERO Claude — 3rd Arch vs R1 `qwen4-max` & R2 `hy4`!):**
  - Run R3 via **`vibe` (`$HOME/.local/bin/vibe`, `mistral-large-4-0`, `--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`, parallel `read_file`-only, 0 bash, `$0` credits, `0` Claude)** — fallback `qwen` (`qwen4-max`) ONLY if `vibe` hits `rc=3` cap — using `scripts/ext_worker_run.py` (fail-closed `rc=2`).
  - **Clean-Prompt Rule:** ZERO model/vendor/tier/CLI/internal-worker names inside the prompt passed to the external CLI or snapshot files!
  - **Snapshot Hygiene:** Stage 1 isolated read-only snapshot at `$HOME/.cache/aletheia-snaps/baseten_loom_r3_audit/`, verify `POST_RO_SNAP_PARITY_RC=0`, delete snapshot + `rmdir` post-verdict (`SNAP_GONE=1`, `PYCACHE=0`).

## Audit Verification Checklist
1. **Deterministic Host Parity Checks:**
   - Verify `0` secrets, `0` host paths, `WEIGHTS=0`, `PYCACHE=0`, `ACTIVE_CONTAINERS=0`, `SHA256SUMS 28/28`.
   - Re-verify Lean 4.36.0 (`96/96` ref, `20/20` W2, `4/4` W1, `leanchecker --fresh RC=0`, `0` bad axioms).
   - `3x -I -B` bit-identical (`verify_study.py` `8/8`, `pytest 21/21`, `0` asserts), `mutate` `151/151` def | `208/208` std | `215/215` ext (`verify 51/51`), `audit-check 0`.
2. **Adversarial R3 Closure Verification (`mistral-large-4-0`):**
   - Explicitly verify closure of the R2 reopened `P1-5` (`verify_study.py` `--skip-sha256sums`/`--skip-stage1-disk` sets skipped `G7`/`G8=False`, `partial_skipped`, `overall_pass=False`, `rc=1`) + ALL `4 P2`s (`G7` exact `28`-file set, `compile_betaedit_nullspace_patch` rank-0 reject, `modal_recursive_loom.py` derived `forbidden_axioms_after`, `_require_bool` `51/51`), AND hunt for any newly introduced P0/P1 issues!
3. **Deliverables:**
   - Write full report to `$HOME/Projects/expedition/verification/reports/AUDIT_BASETEN_LOOM_R3.md` (`audit-check 0`, zero host paths).
   - Append concise audit row to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
   - Clean up snapshot (`SNAP_GONE=1`).
   - Final handoff (`SOP-17`): `post_message` (`<=8L`, `<=1,500 B`, `[done]`, `PASS`/`FAIL`, `P0|P1|P2`, report path + SHA-256) + `swarm_wait(since=<head>)` in the same final turn!
