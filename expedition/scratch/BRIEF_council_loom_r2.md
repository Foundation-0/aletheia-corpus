# Mission: `council-loom-r2` — Cross-Architecture Blinded R2 Audit of `EXP-BASETEN-RECURSIVE-LOOM` (`studies/baseten_recursive_loom/`)

Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` (ONLY from this path).

## Hard Guardrails
- **CPU / Offline Receipt Replay + Local Lean Check ONLY (`$0` GPU, `K-06`):** Do NOT launch Baseten sandboxes or Modal H200 GPUs or touch local GPU.
- **External CLI Routing (`SOP-11`, `H4` ZERO Claude — Cross-Arch vs R1!):**
  - R1 was `qwen/qwen4-max` (`P0=1 | P1=7 | P2=9`, `AUDIT_BASETEN_LOOM_R1.md`). Run R2 via **`hermes` (`tencent/hy4`, `--safe-mode -t ""`, `$0` credits, `0` Claude)** using `scripts/ext_worker_run.py` (fail-closed `rc=2`).
  - **Clean-Prompt Rule:** ZERO model/vendor/tier/CLI/internal-worker names inside the prompt passed to the external CLI or snapshot files!
  - **Snapshot Hygiene:** Stage 1 isolated read-only snapshot at `$HOME/.cache/aletheia-snaps/baseten_loom_r2_audit/`, verify `POST_RO_SNAP_PARITY_RC=0`, delete snapshot + `rmdir` post-verdict (`SNAP_GONE=1`, `PYCACHE=0`).

## Audit Verification Checklist
1. **Deterministic Host Parity Checks:**
   - Verify `0` secrets, `0` host paths, `WEIGHTS=0`, `PYCACHE=0`, `ACTIVE_CONTAINERS=0`, `SHA256SUMS 28/28`.
   - Re-verify Lean 4.36.0 (`96/96` ref, `20/20` W2, `4/4` W1, `leanchecker --fresh RC=0`, `0` bad axioms).
   - `3x -I -B` bit-identical (`verify_study.py` `8/8`, `pytest 21/21`, `0` bare `assert`s).
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia mutate` (`208/208` `--guards` / `151/151` def across `loom 61, verify 46, fs 81, pur 12, env 8`).
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/baseten_recursive_loom --safety-scan --include-host-hygiene` (exit 0).
2. **Adversarial R2 Closure Verification (External CLI `hermes` `tencent/hy4`):**
   - Explicitly verify ALL `17/17` R1 closures (`P0-1` honest `dw_adv_raw` `FALSIFIED_INITIAL_GATE` at `0.45`, synthetic R5 distinction, `post_hoc_diagnostic prereg=False`; `P1-1..7` fail-closed `parse_print_axioms` & `certified_basis=None`, honest `in_sample`/`4/45L`/`1L warp`/`12 tmpl` scope, `verify_study` `8/8` + `208/208` mutate; `P2-1..9`), AND hunt for any newly introduced P0/P1 issues!
3. **Deliverables:**
   - Write full report to `$HOME/Projects/expedition/verification/reports/AUDIT_BASETEN_LOOM_R2.md` (`audit-check 0`, zero host paths).
   - Append concise audit row to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
   - Clean up snapshot (`SNAP_GONE=1`).
   - Final handoff (`SOP-17`): `post_message` (`<=8L`, `<=1,500 B`, `[done]`, `PASS`/`FAIL`, `P0|P1|P2`, report path + SHA-256) + `swarm_wait(since=<head>)` in the same final turn!
