# Mission: `council-mlabs-c3c5-r1` — Blinded External R1 Audit of `EXP-MLABS-C3-C5-EXACT-BRIDGE` (`studies/mlabs_c3_c5_exact_bridge/`)

Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` (ONLY from this path).

## Hard Guardrails
- **CPU / Lean ONLY (`K-06`):** Do NOT touch local GPU or load multi-GB models.
- **External CLI Routing (`SOP-11`, `H4` ZERO Claude):**
  - Run blinded external audit via **`qwen` (`qwen4-max`, `$0` credits, 0 Claude — `--max-session-turns 40 --max-wall-time 900`, `<=500L` slices + `1L/thm`)** using `scripts/ext_worker_run.py` (fail-closed `rc=2`).
  - **Clean-Prompt Rule:** ZERO model/vendor/tier/CLI/internal-worker names inside the prompt passed to the external CLI or snapshot files!
  - **Snapshot Hygiene:** Stage 1 isolated read-only snapshot at `$HOME/.cache/aletheia-snaps/mlabs_c3c5_r1_audit/`, verify `POST_RO_SNAP_PARITY_RC=0`, delete snapshot + `rmdir` post-verdict (`SNAP_GONE=1`, `PYCACHE=0`).

## Audit Verification Checklist
1. **Deterministic Host Parity Checks:**
   - Cold `lake build -R` + `-DwarningAsError` + `leanchecker --fresh RC=0` on all Lean modules + `VerifyAxioms.lean` confirming **`190/190` literal `[]` axiom-free theorems** (`0` `Classical.choice`/`propext`/`Quot.sound`/`sorry`/`ofReduceBool`, `packages = []`).
   - `3x -I -B` bit-identical runs (`14/14` R5 controls, `0` floats/bare `assert`s), `--live-lean --check PASS`.
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia mutate` (`100/100` default and check `--guards` if applicable).
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/mlabs_c3_c5_exact_bridge --safety-scan --lean-audit --include-host-hygiene` (exit 0, `13/13` SHAs).
2. **External CLI (`qwen4-max`) Adversarial Critique:**
   - Hunt aggressively for: Lean theorem vacuity / trivial `rfl` inflation / definition smuggling across the `190` C5 (`cliff_exact_iff`/`cliff_failure_witness`) & C3 (Schur/Farkas/Krein/GL2) theorems; exact-$\mathbb{Q}$ oracle float leakage or boundary bugs; `holoemit@e0e843e3a118` & 18-repo parity-report accuracy (`MLABS_C3_C5_PARITY_REPORT.md`); R5 falsification control realness (0 self-throws); strict JSON/SHA parity.
3. **Deliverables:**
   - Write full report to `$HOME/Projects/expedition/verification/reports/AUDIT_MLABS_C3_C5_R1.md` (`audit-check 0`, zero host paths).
   - Append concise audit row to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
   - Clean up snapshot (`SNAP_GONE=1`).
   - Final handoff (`SOP-17`): `post_message` (`<=8L`, `<=1,500 B`, `[done]`, `PASS`/`FAIL`, `P0|P1|P2`, report path + SHA-256) + `swarm_wait(since=<head>)` in the same final turn!
