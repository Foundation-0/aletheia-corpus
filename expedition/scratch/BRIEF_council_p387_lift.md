# Brief: `council-p387-lift` — Blinded Independent External-CLI Audit (R1) of `EXP-P387-H4-HAD16-LIFT`

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` first (NEVER load from `publish/aletheia-corpus/`). Keep context `<250K`. Strict `H4`: ZERO Claude models/tools.

## Mission
Run a blinded, independent R1 external-CLI audit of `$HOME/Projects/expedition/studies/p387_h4_had16_lift/` (`102/102` Pure-`Init` Lean 4.36.0 theorems in `H4Had16Lift.lean`, `verify_h4_had16_lift.py`, `results.json`, `REPORT.md`) using `scripts/ext_worker_run.py` pinned to **`commandcode`** / **`deepseek-v4-pro`** (fallback **`qwen`** / **`qwen4-max`** if transient error; native CLI, RO snapshot, strictly non-Claude `H4`).

## Strict Blindness & Snapshot Discipline (`SOP-11`)
1. Copy `$HOME/Projects/expedition/studies/p387_h4_had16_lift/` (excluding `.lake/` & `__pycache__`) into ONE read-only snapshot `$HOME/.cache/aletheia-snaps/p387_h4_had16_lift_audit/r1/`.
2. **ZERO model/vendor/tier/CLI names** in the prompt sent to the external auditor! Instruct the auditor to inspect EVERY file in the snapshot for:
   - Mathematical soundness, non-vacuity, and axiom hygiene of all `102/102` Lean 4.36.0 theorems (`H_4 (x) H_16 == H_64`, non-symmetry/non-involutivity `U^T`, `2x` Walsh cross-coherence cap `<=8`, `(1/4)(I_4 (x) H_16)` `BW_16^int^4` invariance, and 3-tier obstruction of `(1/8)(H_4 (x) H_16)`).
   - `verify_h4_had16_lift.py` exactness, zero-env `3x -I` determinism, R1-R5 controls, CVP exactness, honest `PROMOTE` kill-gate evaluation (`98.085%` pooled closure, `-9.525%` drift, `+3.679 dB` Walsh diag), and `REPORT.md` <-> `results.json` exact parity.
   - Emit `P0/P1/P2` findings + `PASS`/`NEEDS-FIX` verdict.
3. Independently confirm `lake build` + `VerifyAxioms` + `leanchecker --fresh` + zero-env `3x -I` parity (`-I -B`, `-I -O -B`, `-I -B -W error`) + `audit-check --lean-audit --safety-scan --include-host-hygiene` (`0` findings).
4. Write `$HOME/Projects/expedition/verification/reports/AUDIT_P387_H4_HAD16_LIFT_R1.md` + append to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
5. Clean up `$HOME/.cache/aletheia-snaps/p387_h4_had16_lift_audit/` (`chmod -R u+w`, `rm -rf`, `rmdir`). Run `audit-check --safety-scan --include-host-hygiene` on `AUDIT_P387_H4_HAD16_LIFT_R1.md` (`0` findings).
6. Close your final turn with `post_message` (`<=8L`, `<=1500 B`, `[done]`, R1 verdict + P0/P1/P2 counts + report path & SHA-256) AND `swarm_wait(since=5901)` in the same turn.
