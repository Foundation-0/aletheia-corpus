# Mission: `fix-gauge-r1` — Close ALL `P1=3 | P2=12` from Blinded R1 Audit (`AUDIT_TRANSFORMER_GAUGE_R1.md`) on `EXP-TRANSFORMER-GAUGE-GROUP` (`0` GPU)

Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` (ONLY from this path).

## Hard Guardrails
- **CPU / Lean 4.36.0 ONLY (`K-06`):** Do NOT load multi-GB models or touch local GPU.
- **Preregistration Discipline:** Close all `3 P1 + 12 P2` cleanly without breaking `PREREG` parity or weakening any kill gate!
- **Zero Auditor Names / Host Paths** in study artifacts.

## Required Closures (Read `$HOME/Projects/expedition/verification/reports/AUDIT_TRANSFORMER_GAUGE_R1.md` Completely!)
1. **`[P1-1]` `KG-4b` Framing Honesty:** Report BOTH the preregistered direct `pu_Full - nu_Full` comparison (honestly marking `INT4_g64` `+0.0529 dB` `3/5` as `PARTIAL` or exact pass-rate!) AND the within-regime `pu_Full > pu_Diag` (`5/5`) & DiD (`+0.6084 dB` `5/5`) cleanly with zero silent substitution!
2. **`[P1-2]` Complete `free_gauge_id/inv/comp` Group Laws:** Prove `free_gauge_id`, `free_gauge_inv`, and `free_gauge_comp` over ALL `9/9` fields of the joint block gauge structure (matching `PREREG:43`, Pure-`Init` Lean 4.36.0, `0` Choice/sorry/`grind`, `leanchecker --fresh RC=0`)!
3. **`[P1-3]` Strict `--static-lean` Verification Mode:** Make `--static-lean` check `kill_gates`, `lean_verification`, `source_sha256`, and report parity faithfully (never silently skipping fields or emitting fake live PASS; tag `verification_scope` honestly!).
4. **Close ALL `12 P2` findings** cleanly (`sigma_eff_h` doc, `Had.16.3`/`det_q`, `blockFullForward`/maximality/$n>=2$, lexer/banned tokens, AST `ImportFrom`, `SHA256SUMS` `13/13`, `run_check` exit/`is_strict_int`, `test_gauge` `18`/bench R5, `PREREG:40` `lam!=0`/`KG-5` scope).
5. **Final Verification Gates:**
   - Cold `lake build -R`, `-DwarningAsError`, `VerifyAxioms`, `leanchecker --fresh RC=0`, `FullEnvAudit BAD=0`.
   - `3x -I -B` bit-identical (`oracle.py`, `bench_gauge.py`, `test_gauge.py`, `--live-lean --check` PASS, `18/18+` R5).
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia mutate` (`100%` default AND `--guards`).
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/transformer_gauge_group --safety-scan --lean-audit --include-host-hygiene` (exit 0, `SHA256SUMS` regenerated & verified).
   - Append R1-fix row to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
   - Final handoff (`SOP-17`): `post_message` (`<=8L`, `<=1,500 B`, `[done]`, paths + SHA-256 + updated theorem count + mutate + audit-check 0) + `swarm_wait(since=<head>)` in the same final turn!
