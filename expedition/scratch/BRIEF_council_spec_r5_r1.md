# Mission: `council-spec-r5-r1` — Concurrent Blinded External R1 Audit of `Foundation-0/wc-spec` Round 05 (`origin/main@b16cec8223d5`)

Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` (ONLY from this path).

## Hard Guardrails
- **CPU / Lean ONLY (`K-06`):** Do NOT touch local GPU or load multi-GB models.
- **External CLI Routing (`SOP-11` / `SOP-11b`, `H4` ZERO Claude):**
  - Run blinded external audit via **`hermes` (`tencent/hy4`, `--safe-mode -t ""`, `$0` credits, 0 Claude — explicitly cleared for private competition repo `Foundation-0/wc-spec`)** using `scripts/ext_worker_run.py` (fail-closed `rc=2`).
  - **Clean-Prompt Rule:** ZERO model/vendor/tier/CLI/internal-worker names inside the prompt passed to the external CLI or inside snapshot files!
  - **Snapshot Hygiene:** Stage 1 isolated read-only snapshot of `Foundation-0/wc-spec` (at commit `b16cec8223d5`) under `$HOME/.cache/aletheia-snaps/wc_spec_r05_r1_audit/`, verify `POST_RO_SNAP_PARITY_RC=0`, delete snapshot + `rmdir` post-verdict (`SNAP_GONE=1`, `PYCACHE=0`).

## Verification Scope (`Foundation-0/wc-spec@b16cec8223d5`, receipt `scratch/WC_SPEC_R05_RECEIPT.md`)
1. **Deterministic Host Parity Checks:**
   - Verify `git rev-parse HEAD` matches `b16cec8223d5`, `DIFF_R14=0` (zero edits to immutable R03/R04 artifacts), `WEIGHTS=0`, `PYCACHE=0`.
   - Re-verify Lean 4.36.0 `198/198` proof artifacts + `leanchecker --fresh RC=0`, `0` forbidden axioms (`Classical.choice`/`sorry`/`grind`/`ofReduceBool`).
   - Run `3x` bit-identical `python3 -I -B` verification + R5 falsification controls (`24/24` R5) + R03/R04/readiness tests.
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia mutate` on R05 verifiers/scripts (confirm `102/102` or report exact kill rate).
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check <wc-spec-dir> --safety-scan` (exit 0, `r4=2/2`, `0` secrets/host paths).
2. **Adversarial External CLI (`hermes` `tencent/hy4`) Audit:**
   - Aggressively audit:
     - All `120`-problem unseen benchmark scoring (`pass@1=54/120`, `pass@4=69/120`, `K=2=73/120`, `p@4|K=2=80/120`), exact McNemar `p`-value calculations (`0.0037`, `0.0336`, `3.6e-5`, `2e-6`), and verify ZERO data leakage between Stage-4 training proofs and the `120` unseen benchmark theorems!
     - Live `CISPO` (`G6 PASS`, `-x.clamp(0)` entropy fix, `8/8` steps, `min_ent=0.1763`, `3.76%` dead-zone rescue, locked `sft_fallback` `9/30` vs `10/30`).
     - Live `G10_BBP` (`9` ckpts `L15..L55`, step-80 stop vs val `5->10/30`) & `Riccati 2048` (`0` prompt truncs, `rho=0.4217`, `47/66` contractive).
     - Spend & wall-time gate accounting (`$7.2921 <= $7.50`, honest `G5 FAIL` `48.476 GB`, honest `G9 FAIL_SPEND` `96.37m > 95m`) & strict JSON/report parity against raw receipts.
     - R5 falsification controls (verify domain-valid controls on real verifiers, zero self-throws).
3. **Deliverables:**
   - Write full report to `$HOME/Projects/expedition/verification/reports/AUDIT_WC_SPEC_R05_R1.md` (`audit-check 0`, zero host paths).
   - Append concise audit row to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
   - If verdict is **`PASS` (`P0=0 | P1=0`)**, post a crisp `[BLINDED PASS]` signpost comment on `Foundation-0/wc-spec#1` (`gh issue comment 1 --repo Foundation-0/wc-spec`, standalone cmd, 0 secrets/host paths/internal IDs); if `FAIL`, do NOT post `[BLINDED PASS]` — just report exact `P0/P1/P2` so coordinator dispatches a surgical fix!
   - Clean up snapshot (`SNAP_GONE=1`).
   - Final handoff (`SOP-17`): `post_message` (`<=8L`, `<=1,500 B`, `[done]`, `PASS`/`FAIL`, `P0|P1|P2`, report path + SHA-256) + `swarm_wait(since=<head>)` in the same final turn!
