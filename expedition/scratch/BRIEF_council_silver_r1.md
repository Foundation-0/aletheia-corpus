# Mission: `council-silver-r1` — Blinded External R1 Audit of `EXP-SILVER-POLYTOPE-RESCUE` (`studies/silver_polytope_rescue/`)

Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` (ONLY from this path).

## Hard Guardrails
- **CPU / Lean / exact-Q ONLY (`K-06`):** Do NOT touch local GPU or load multi-GB models.
- **External CLI Routing (`SOP-11`, `H4` ZERO Claude):**
  - Run blinded external audit via **`commandcode` (`deepseek-v4-pro`, `$0` credits, 0 Claude)** using `scripts/ext_worker_run.py` (fail-closed `rc=2`).
  - **Clean-Prompt Rule:** ZERO model/vendor/tier/CLI/internal-worker names inside the prompt passed to the external CLI or inside snapshot files!
  - **Snapshot Hygiene:** Stage 1 isolated read-only snapshot at `$HOME/.cache/aletheia-snaps/silver_polytope_r1_audit/`, verify `POST_RO_SNAP_PARITY_RC=0`, delete snapshot + `rmdir` post-verdict (`SNAP_GONE=1`, `PYCACHE=0`).

## Audit Verification Checklist (Both Deterministic + Adversarial External CLI)
1. **Deterministic Host Parity Checks (inside snapshot or clean `-I -B`):**
   - Cold `lake build -R` + `leanchecker --fresh` (`RC=0`) on all Lean modules + `VerifyAxioms.lean` (`212` Pure-`Init` thms / `290` decls, `packages: []`, `0` `Classical.choice`/`sorry`/`ofReduceBool`/`dsimp`/`simp`).
   - `3x` bit-identical `python3 -I -B` runs (all tests pass, `0` bare `assert`s, `results/*.json` SHA-256 identical across 3 runs).
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia mutate` (verify kill rate — both default and `--guards` if applicable).
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/silver_polytope_rescue --safety-scan --lean-audit --include-host-hygiene` (exit 0).
   - `sha256sum -c SHA256SUMS` (all match).
2. **External CLI (`commandcode` `deepseek-v4-pro`) Adversarial Critique:**
   - Instruct the external auditor to aggressively hunt for:
     - Lean proof vacuity, hidden axioms, `let`/definition smuggling, or theorem-statement vs prose mismatch across the `212` theorems (`5` modules).
     - Exact $\mathbb{Q}(\sqrt{2})$ oracle bugs, float leakage, Pell-Lucas / Farkas / `CaB_6` SOS edge cases, or `274,625`-cell `d=64, L=3` census errors (`630.90x` `min_r`).
     - Arm B2 `d=64` Silver-RVQ vs `BW_16^int` / `U_64+NVFP4` bit-accounting fairness (verify whether the `FALSIFIED` verdict is genuinely fair and not an artifact of mis-matched bpw, bad scale-factor tuning, or buggy RVQ decoding!).
     - R5 falsification controls (verify domain-valid controls on real code, 0 self-throws).
     - Strict JSON/SHA parity and residual container paths / host hygiene leaks.
3. **Deliverables:**
   - Write full audit report to `$HOME/Projects/expedition/verification/reports/AUDIT_SILVER_POLYTOPE_R1.md` (`audit-check 0`, zero host paths).
   - Append concise audit row to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
   - Clean up snapshot (`SNAP_GONE=1`).
   - Final handoff (`SOP-17`): `post_message` (`<=8L`, `<=1,500 B`, `[done]`, `PASS`/`FAIL`, `P0|P1|P2` counts, report path + SHA-256) + `swarm_wait(since=<head>)` in the same final turn!
