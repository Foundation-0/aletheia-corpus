# Mission: `council-hy4-sihlq-r2` — Cross-Architecture Blinded R2 Audit of `EXP-HY4-SIHLQ-STEALTH-BBP` (`studies/hy4_sihlq_certified_bbp/`)

Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` (ONLY from this path).

## Hard Guardrails
- **CPU / Lean ONLY (`K-06`):** Do NOT touch local GPU or load multi-GB models.
- **External CLI Routing (`SOP-11`, `H4` ZERO Claude — Cross-Arch vs R1!):**
  - R1 was `commandcode/deepseek-v4-pro` (`P0=1 | P1=2 | P2=5`, `AUDIT_HY4_SIHLQ_BBP_R1.md`). Run R2 via **`hermes` (`tencent/hy4`, `--safe-mode -t ""`, `$0` credits, `0` Claude)** using `scripts/ext_worker_run.py` (fail-closed `rc=2`).
  - **Clean-Prompt Rule:** ZERO model/vendor/tier/CLI/internal-worker names inside the prompt passed to the external CLI or snapshot files!
  - **Snapshot Hygiene:** Stage 1 isolated read-only snapshot at `$HOME/.cache/aletheia-snaps/hy4_sihlq_r2_audit/`, verify `POST_RO_SNAP_PARITY_RC=0`, delete snapshot + `rmdir` post-verdict (`SNAP_GONE=1`, `PYCACHE=0`).

## Audit Verification Checklist
1. **Deterministic Host Parity Checks:**
   - Cold `lake build -R` + `VerifyAxioms` + `leanchecker --fresh RC=0` (`86/86` Pure-`Init` thms `20/20/13/21/12`, `BAD_AXIOMS=0`, `0` Choice/sorry).
   - Standalone check (copy to `/tmp` or snapshot with ZERO `p400` sibling present!): `3x -I -B` bit-identical (`11/11` tests, `0` bare `assert`s).
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia mutate` (verify BOTH default `154/154` and `--guards` `210/210`, `100%` kill rate).
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/hy4_sihlq_certified_bbp --safety-scan --lean-audit --include-host-hygiene` (exit 0, `15/15` SHAs).
2. **Adversarial R2 Closure Verification (External CLI `hermes` `tencent/hy4`):**
   - Explicitly verify closure of ALL R1 findings (`P0-1` unified `sup>=1` + `T=6/10` honest separation of spike blindspots vs `A3/C2` alignment blindness; `P1-1` complete removal of `sigma2_ref=1.0` oracle + honest zero-oracle vs `step0` empirical baseline reporting + scale-invariance; `P1-2` explicit `synthetic_proxy` `file_io=False` labeling + `kappa=8.193e6` calibration; `P2-1..5` standalone BBP, Lean `20/20/13/21/12`, programmatic report parity, `BW16 |z|=13` & `--guards`), AND hunt for ANY newly introduced P0/P1 bugs!
3. **Deliverables:**
   - Write full report to `$HOME/Projects/expedition/verification/reports/AUDIT_HY4_SIHLQ_BBP_R2.md` (`audit-check 0`, zero host paths).
   - Append concise audit row to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
   - Clean up snapshot (`SNAP_GONE=1`).
   - Final handoff (`SOP-17`): `post_message` (`<=8L`, `<=1,500 B`, `[done]`, `PASS`/`FAIL`, `P0|P1|P2`, report path + SHA-256) + `swarm_wait(since=<head>)` in the same final turn!
