# Mission: `fix-spec-r5-r1` — Surgically Close ALL `P1=2 | P2=7` from Blinded R1 Audit (`AUDIT_WC_SPEC_R05_R1.md`) on `Foundation-0/wc-spec` (`0` GPU)

Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` (ONLY from this path).

## Hard Guardrails
- **CPU / Lean ONLY (`K-06`):** ZERO GPU spend / ZERO H200 re-run! All `198/198` live proofs & `modal_raw` telemetry ALREADY verified real (`P0=0`)!
- **Immutable Guard:** `DIFF_R14=0` (ZERO edits to R01..R04 immutable artifacts or raw `modal_raw` telemetry files!).
- **Standalone Unsandboxed Commands (`SOP-20`):** Run `git -C <wc-spec> push origin main` standalone (no `&&`/`;`/`||`/`$(...)`).
- **Zero Auditor Names / Host Paths:** Do NOT include external auditor CLI/model names or host paths (`unix_home_path`) in repo files.

## Required Closures (Read `$HOME/Projects/expedition/verification/reports/AUDIT_WC_SPEC_R05_R1.md` Completely!)
1. **`[P1-1]` `verify.py` Non-Vacuous `modal_raw` & `score_round5` Re-Derivation:**
   - Wire `verify.py` so it strictly loads & verifies `modal_raw` artifacts, invokes `score_round5` (non-vacuous `G1/G3` with explicit `len > 0` guards — NEVER pass vacuously at `0`!), and checks strict JSON/disk parity against `results/` + `SHA256SUMS`!
   - Add domain-valid R5 falsification controls proving that corrupted/empty `modal_raw` or tampered `G1/G3` scores are REJECTED (fail-closed!).
2. **`[P1-2]` Explicit Preregistration Deviation Ledger & Resume Telemetry Honesty:**
   - Document EVERY preregistration runtime deviation transparently & explicitly in the R05 report & deviation table (`CISPO 40->28`, `bs 8->10`, `119` SFT / `tier_seen=960`), AND fix/document the C1 hardcoded resume (`tokens=0`, unbacked `BOS 1,214` claim — remove any unbacked `BOS 1,214` claim or compute exact verified value from disk artifacts!).
3. **ALL `7 P2` Findings:**
   - Fix 3-way split docs/accounting, `2/6` `G2` scan coverage (scan all `6/6` cleanly!), CISPO dips transparency, Riccati `54/73` alignment, R03 yaml parity, `HOST_PATH_RE` tightening, and `eta*1.001` & `r5_selfchecks` parity!
4. **Verification & Push:**
   - Re-verify `DIFF_R14=0`, `WEIGHTS=0`, `PYCACHE=0`.
   - `3x -I -B` bit-identical (`verify.py` + tests + R01–R04 parity).
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia mutate` (`100%` kill rate, `0` survivors).
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check <wc-spec-dir> --safety-scan --include-host-hygiene` (exit 0, `r4=2/2`, `--prereg-check PASS`).
   - Commit cleanly on `Foundation-0/wc-spec` `main`, push standalone `git -C <wc-spec> push origin main`.
   - Update `$HOME/Projects/expedition/verification/AUDIT_LOG.md` with R1-fix SHA.
   - Final handoff (`SOP-17`): `post_message` (`<=8L`, `<=1,500 B`, `[done]`, new `wc-spec` commit SHA + `mutate` kill rate + `audit-check 0` + `DIFF_R14=0`) + `swarm_wait(since=<head>)` in the same final turn!
