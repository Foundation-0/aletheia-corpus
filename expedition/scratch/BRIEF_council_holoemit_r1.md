# Mission: `council-holoemit-r1` — Blinded External R1 Audit of `EXP-HOLOEMIT-IR-LIFT` (`studies/holoemit_ir_lift/`)

Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` (ONLY from this path).

## Hard Guardrails
- **CPU / Lean + CPU `ptxas` ONLY (`K-06`):** Do NOT touch local GPU or load multi-GB models.
- **External CLI Routing (`SOP-11`, `H4` ZERO Claude):**
  - Run blinded external audit via **`commandcode` (`deepseek-v4-pro`, `$0` credits, `0` Claude)** using `scripts/ext_worker_run.py` (fail-closed `rc=2`).
  - **Clean-Prompt Rule:** ZERO model/vendor/tier/CLI/internal-worker names inside the prompt passed to the external CLI or snapshot files!
  - **Snapshot Hygiene:** Stage 1 isolated read-only snapshot at `$HOME/.cache/aletheia-snaps/holoemit_lift_r1_audit/`, verify `POST_RO_SNAP_PARITY_RC=0`, delete snapshot + `rmdir` post-verdict (`SNAP_GONE=1`, `PYCACHE=0`).

## Audit Verification Checklist
1. **Deterministic Host Parity Checks:**
   - Cold `lake build -R`, `-DwarningAsError`, `VerifyAxioms`, & `leanchecker --fresh RC=0` confirming **`89/89` Pure-`Init` Lean 4.36.0 theorems** (`12[]/12[p]/65[p,Q]`, `packages=[]`, `0` Choice/sorry/ofReduceBool) + `FullEnvAudit` (`BAD_AXIOMS=0`).
   - Re-verify ALL **`8/8` emitted `.ptx` files** via CPU `ptxas` (`sm_90` & `sm_120`, confirm `0` stack/spill, `8-14` regs, PTX `8.5/8.7`) AND verify that the emitted `.ptx` files actually match the Lean emitter output (no hand-edited PTX mismatch!).
   - `3x -I -B` bit-identical (`12/12` R5, `0` bare `assert`s, `0` float/`Div` in exact-$\mathbb{Z}$ oracle).
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia mutate` (`138/138` `100%` def + `--guards`).
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/holoemit_ir_lift --safety-scan --lean-audit --include-host-hygiene` (exit 0, `24/24` SHAs).
2. **External CLI (`commandcode/deepseek-v4-pro`) Adversarial Critique:**
   - Aggressively hunt for: Lean vacuity/triviality/semantics gaps between `compileTier1ToPTX_end_to_end_sound` / `compileWHT_to_PTX_end_to_end_sound` and real NVIDIA PTX semantics (`shfl.sync.bfly.b32` mask `0xffffffff`, signed 32-bit wrap vs no-overflow guard, `.shared` + `bar.sync 0` 2-warp `U_64` combine, `133144/133145` INT8 cliff); emitted `.ptx` fidelity vs Lean AST; R5 controls (domain-valid, 0 self-throws); strict JSON/SHA parity.
3. **Deliverables:**
   - Write full report to `$HOME/Projects/expedition/verification/reports/AUDIT_HOLOEMIT_IR_LIFT_R1.md` (`audit-check 0`, zero host paths).
   - Append concise audit row to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
   - Clean up snapshot (`SNAP_GONE=1`).
   - Final handoff (`SOP-17`): `post_message` (`<=8L`, `<=1,500 B`, `[done]`, `PASS`/`FAIL`, `P0|P1|P2`, report path + SHA-256) + `swarm_wait(since=<head>)` in the same final turn!
