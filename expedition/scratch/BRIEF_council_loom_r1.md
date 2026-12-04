# Mission: `council-loom-r1` — Blinded External R1 Audit of `EXP-BASETEN-RECURSIVE-LOOM` (`studies/baseten_recursive_loom/`)

Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` (ONLY from this path).

## Hard Guardrails
- **CPU / Offline Receipt Replay + Local Lean Check ONLY (`K-06`):** Do NOT launch Baseten sandboxes or Modal H200 GPUs or touch local GPU — verify deterministically against the saved receipts & local Lean 4.36.0!
- **External CLI Routing (`SOP-11`, `H4` ZERO Claude):**
  - Run blinded external audit via **`qwen` (`qwen4-max`, `--max-session-turns 42 --max-wall-time 900`, `<=500L` slices, `$0` credits, `0` Claude)** using `scripts/ext_worker_run.py` (fail-closed `rc=2`).
  - **Clean-Prompt Rule:** ZERO model/vendor/tier/CLI/internal-worker names inside the prompt passed to the external CLI or snapshot files!
  - **Snapshot Hygiene:** Stage 1 isolated read-only snapshot at `$HOME/.cache/aletheia-snaps/baseten_loom_r1_audit/`, verify `POST_RO_SNAP_PARITY_RC=0`, delete snapshot + `rmdir` post-verdict (`SNAP_GONE=1`, `PYCACHE=0`).

## Audit Verification Checklist
1. **Deterministic Host Parity Checks:**
   - Verify `0` secrets, `0` host paths, `WEIGHTS=0`, `PYCACHE=0`, `ACTIVE_CONTAINERS=0`.
   - Re-verify all `20/20` saved W2 Lean 4.36.0 proofs locally via `leanchecker --fresh` / `#print axioms` (`0` Choice/sorry/forbidden axioms) AND verify `0` overlap between training deltas and `eval_48`!
   - Run `3x -I -B` bit-identical (`verify_study.py` `8/8`, tests, `0` bare `assert`s).
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia mutate` on `verify_study.py` & core gate modules (verify `40/40` `100%` default + check `--guards` if applicable).
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/baseten_recursive_loom --safety-scan --include-host-hygiene` (exit 0, `SHA256SUMS 20/20`).
2. **External CLI (`qwen4-max`) Adversarial Critique:**
   - Aggressively hunt for:
     - `eval_48` leakage or prompt/format artifact (`1/48 -> 17/48` `p=0.000145`, `19/48` `p=0.000040`, `T4 0/12->12/12`, `W1 0/48->4/48` `p=0.125`), exact McNemar two-sided binomial `p`-values, `BetaEdit` `4/4` `0.0` leak & `keep NLL Δ=-0.0898`.
     - Zero-oracle `Certified Rank-Growth` (`alpha1=0.99998` vs R5 `3/3` rollback `0.0579 ms`) — verify ZERO hidden oracle shortcuts or synthetic mock substitutions!
     - Live Baseten MicroVM (`loom-oracle-610dc69332`, `$0.004029`) `4/4` `oracle_lock_fs` & `20/20` Lean receipt authenticity & spend parity (`$2.624129`).
     - `halo_env/` `EnvironmentBase` + `4`-tool MCP & `truss_model/` validity, R5 falsification controls (`0` self-throws), strict JSON/report parity.
3. **Deliverables:**
   - Write full report to `$HOME/Projects/expedition/verification/reports/AUDIT_BASETEN_LOOM_R1.md` (`audit-check 0`, zero host paths).
   - Append concise audit row to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
   - Clean up snapshot (`SNAP_GONE=1`).
   - Final handoff (`SOP-17`): `post_message` (`<=8L`, `<=1,500 B`, `[done]`, `PASS`/`FAIL`, `P0|P1|P2`, report path + SHA-256) + `swarm_wait(since=<head>)` in the same final turn!
