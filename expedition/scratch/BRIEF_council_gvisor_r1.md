# Mission: `council-gvisor-r1` — Blinded External R1 Audit of `EXP-GVISOR-NOFOLLOW-HARDEN` (`studies/gvisor_oracle_harden/` + `aletheia` gVisor fixes)

Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` (ONLY from this path).

## Hard Guardrails
- **CPU ONLY (`K-06`):** Do NOT touch local GPU or load multi-GB models.
- **External CLI Routing (`SOP-11`, `H4` ZERO Claude):**
  - Run blinded external audit via **`vibe` (`$HOME/.local/bin/vibe`, `mistral-large-4-0`, `$0` credits, 0 Claude — `--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`, parallel `read_file`-only, 0 bash)** using `scripts/ext_worker_run.py` (fail-closed `rc=2`). If `vibe` hits a transient infra error, fallback cleanly to `opencode-go` (`glm-5.3`, `$0` credits, 0 Claude).
  - **Clean-Prompt Rule:** ZERO model/vendor/tier/CLI/internal-worker names inside the prompt passed to the external CLI or snapshot files!
  - **Snapshot Hygiene:** Stage 1 isolated read-only snapshot at `$HOME/.cache/aletheia-snaps/gvisor_harden_r1_audit/` containing `studies/gvisor_oracle_harden/` AND the 4 patched `aletheia/{zone_b_fuzzer,claim_witness,flow_audit,magnetic_field_v21}.py` files (+ their 4 test files), verify `POST_RO_SNAP_PARITY_RC=0`, delete snapshot + `rmdir` post-verdict (`SNAP_GONE=1`, `PYCACHE=0`).

## Verification Scope (`scratch/GVISOR_HARDEN_RECEIPT.md`)
1. **Deterministic Host Parity Checks:**
   - Run `3x -I -B` bit-identical pytest/unittest on `studies/gvisor_oracle_harden/` (`5/5` tests) and the 4 patched `aletheia` test suites (`47/47`).
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia mutate` on `studies/gvisor_oracle_harden/oracle_lock_fs.py` (confirm `74/74` `100%` kill rate).
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/gvisor_oracle_harden --safety-scan --include-host-hygiene` (exit 0).
2. **Adversarial External CLI (`mistral-large-4-0`) Security Audit:**
   - Hunt aggressively for remaining TOCTOU races, `openat` dirfd fd leaks, `O_PATH`/`O_NONBLOCK`/FIFO/device-node/mountpoint/hardlink/relative-path/root-escape bypasses, gVisor `O_DIRECTORY|O_NOFOLLOW` edge cases (e.g., symlink swapped between `lstat` and `open` or `fstat` `st_dev/st_ino` mismatch handling, symlinked parent directories above root, `S_ISDIR`/`S_ISREG` checks, exception cleanup closing opened fds!).
3. **Deliverables:**
   - Write full report to `$HOME/Projects/expedition/verification/reports/AUDIT_GVISOR_HARDEN_R1.md` (`audit-check 0`, zero host paths).
   - Append concise audit row to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
   - Clean up snapshot (`SNAP_GONE=1`).
   - Final handoff (`SOP-17`): `post_message` (`<=8L`, `<=1,500 B`, `[done]`, `PASS`/`FAIL`, `P0|P1|P2`, report path + SHA-256) + `swarm_wait(since=<head>)` in the same final turn!
