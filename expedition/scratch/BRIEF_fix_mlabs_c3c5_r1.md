# Mission: `fix-mlabs-c3c5-r1` — Close ALL `P1=4 | P2=10` from Blinded R1 Audit (`AUDIT_MLABS_C3_C5_R1.md`) on `EXP-MLABS-C3-C5-EXACT-BRIDGE` (`0` GPU)

Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` (ONLY from this path).

## Hard Guardrails
- **CPU / Lean 4.36.0 ONLY (`K-06`):** Do NOT load multi-GB models or touch local GPU.
- **Zero Vacuity / Zero Tautology (Laws 2, 3 & 5):** Replace every flagged `rfl`/`false=false`/`0!=1` or constant stub with a GENUINE, non-vacuous Pure-`Init` Lean 4.36.0 theorem (`packages=[]`, `0` Choice/sorry/`grind`/`ofReduceBool`, `lake build -R` + `-DwarningAsError` + `leanchecker --fresh RC=0`).
- **Zero Auditor Names / Host Paths** in study artifacts.

## Required Closures (Read `$HOME/Projects/expedition/verification/reports/AUDIT_MLABS_C3_C5_R1.md` Completely!)
1. **`[P1-1]`** Fix `subUnityRneCarry` clamp (`509!=508`) & genuine recursive/non-constant `bf16CarryIter` (never constant `512`!).
2. **`[P1-2]`** Prove the missing `Q`/`GZ` ring laws cleanly in Lean 4.36.0!
3. **`[P1-3]`** Replace vacuous `holoemit_ir_arithmetic_gap_obstruction` (`false=false rfl`) with a genuine structural theorem over `holoemit`'s actual 12-op inductive IR type (proving non-reachability of integer carry/addition or multi-lane shuffle from bitwise-only `UInt32` ops!).
4. **`[P1-4]`** Replace tautology `g5_07_diag32_refuted` (`0!=1`) with a real non-vacuous matrix/determinant obstruction proof AND strengthen `KG2` beyond bare `s2_det=76`.
5. **Close ALL `10 P2` findings** cleanly (INT8 peaks, 1-binade RNE, FP32 text, encoder float, `--emit`/subproc/live-names, lexer `Char`/interp, C3 guards, `R5_04`/`0x5A3`/`Q_stack=0`/plane label, README `--scripts` & §2.2/§1 pins, dead `h2b_sq`).
6. **Final Verification Gates:**
   - Cold `lake build -R` + `-DwarningAsError` + `VerifyAxioms` + `leanchecker --fresh RC=0` (`0` Choice/sorry).
   - `3x -I -B` bit-identical (`oracle.py` 0 float/`Div`/assert, `14/14+` R5 controls), `--live-lean --check PASS`.
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia mutate` (`100%` default AND `--guards`).
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/mlabs_c3_c5_exact_bridge --safety-scan --lean-audit --include-host-hygiene` (exit 0, `SHA256SUMS` regenerated & verified).
   - Append R1-fix row to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
   - Final handoff (`SOP-17`): `post_message` (`<=8L`, `<=1,500 B`, `[done]`, paths + SHA-256 + updated theorem count + mutate + audit-check 0) + `swarm_wait(since=<head>)` in the same final turn!
