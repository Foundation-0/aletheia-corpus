# Mission: `council-f0-bayt-r1` — Blinded External R1 Audit of `EXP-F0-BAYT-C1-UNIFY` (`studies/f0_bayt_c1_unify/`)

Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` (ONLY from this path).

## Hard Guardrails
- **CPU / Lean ONLY (`K-06`):** Do NOT touch local GPU or load multi-GB models.
- **External CLI Routing (`SOP-11`, `H4` ZERO Claude):**
  - Run blinded external audit via **`opencode-go` (`glm-5.3`, 20x ZDR flat, `$0` credits, 0 Claude)** — fallback `vibe` (`mistral-large-4-0`) if needed — using `scripts/ext_worker_run.py` (fail-closed `rc=2`). (Great for 16-file Lean+Python study with zero turn truncation!)
  - **Clean-Prompt Rule:** ZERO model/vendor/tier/CLI/internal-worker names inside the prompt passed to the external CLI or snapshot files!
  - **Snapshot Hygiene:** Stage 1 isolated read-only snapshot at `$HOME/.cache/aletheia-snaps/f0_bayt_c1_r1_audit/`, verify `POST_RO_SNAP_PARITY_RC=0`, delete snapshot + `rmdir` post-verdict (`SNAP_GONE=1`, `PYCACHE=0`).

## Audit Verification Checklist
1. **Deterministic Host Parity Checks:**
   - Cold `lake build -R`, `VerifyAxioms -DwarningAsError`, & `leanchecker --fresh RC=0` (`F0BaytC1Unify` & `VerifyAxioms`) confirming **`107/107` literal `[]` axiom-free public theorems** (`45/26/24/12`, `packages=[]`, `0` `Classical.choice`/`propext`/`Quot.sound`/`sorry`/`native_decide`).
   - `3x -I -B` bit-identical (`oracle.py` `0` float/`Div`/assert, `12/12` R5, `--live-lean --check` exact).
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia mutate` (verify `157/157` default + check `--guards` if applicable).
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/f0_bayt_c1_unify --safety-scan --lean-audit --include-host-hygiene` (exit 0, `15/15` SHAs).
2. **External CLI (`opencode-go` `glm-5.3`) Adversarial Critique:**
   - Aggressively hunt for: Lean vacuity/triviality/definition smuggling across `C1` (`Quat4Z <-> QuatZ`, `comm_w = ||A||^2||B||^2 - 2*crossSq`, Hurwitz/`SU(2)`/`SO(3)`/Krein/Bianchi, split `GL(2)` `-1156<0`) & `C2` (Shift/Tusi/DFT4/Walsh 4D&16D/Flux-Helicity + obstructions); `oracle.py` float/Div leaks or non-exact checks; Seed Bridge 3 staged patch (`bayt-al-hikma` `Topic2ValveKhipu.lean:132` `2->0` Choice fix & `VerifyAxioms.lean` additions — verify patch validity and zero regression); R5 controls (domain-valid, 0 self-throws); strict JSON/SHA parity.
3. **Deliverables:**
   - Write full report to `$HOME/Projects/expedition/verification/reports/AUDIT_F0_BAYT_C1_R1.md` (`audit-check 0`, zero host paths).
   - Append concise audit row to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
   - Clean up snapshot (`SNAP_GONE=1`).
   - Final handoff (`SOP-17`): `post_message` (`<=8L`, `<=1,500 B`, `[done]`, `PASS`/`FAIL`, `P0|P1|P2`, report path + SHA-256) + `swarm_wait(since=<head>)` in the same final turn!
