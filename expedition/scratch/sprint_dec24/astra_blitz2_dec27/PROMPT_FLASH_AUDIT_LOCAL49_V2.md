# Task: Blinded Independent Technical & Prose Audit — FMM Oblique & Fast Matrix Multiplication Deliverable

You are an independent, adversarial technical auditor. Audit the candidate deliverable at:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local49_fast_ultra_fmm_oblique_cross/deliverable/`

## Strict Rules
- **READ-ONLY on source tree** — NEVER modify any file inside `deliverable/`.
- First remove any stale leftover workspace `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_local49` (`chmod -R u+w` + `rm -rf`). Copy `deliverable/` into `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_local49/deliverable/` before running tests, and remove `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_local49/` cleanly after finishing.
- **ZERO GPU (`CUDA_VISIBLE_DEVICES=""`), `PYTHONDONTWRITEBYTECODE=1`, `OMP_NUM_THREADS=2`.**
- **ZERO `sleep` commands and ZERO slow multi-minute external repo replays!** Run every local verification step synchronously (e.g. `tests/` scripts, exact verifier, `lake build --wfail`, `leanchecker --fresh`) so the entire audit finishes in <= 10 minutes.
- **Blinded review:** Do NOT mention any model, vendor, CLI, or tier name anywhere in the audit report.

## 7-Point Mandatory Audit Battery (Report PASS/FAIL on Each)
1. **Manifest & File Integrity:** Run `sha256sum -c SHA256SUMS` inside the source tree (`166/166 OK`? zero extra/unverified files, zero `__pycache__`, zero `.o`/binaries). Run a **case-insensitive** grep for `/home/|sprint_dec|local4[0-9]|local5[0-9]|lpi-|exp-q|sop-|cs-|track s|\.html|co-authored-by` across all staged files — report EVERY match with exact file:line!
2. **Clean Rebuild & Exact Identity Verification:** In `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_local49/deliverable/`, run the deliverable's verification scripts across `-I -B`, `-I -O -B`, and `-I -B -W error` (skip any slow network/external-repo download flag if `reproduce.sh` has one, and note what was run vs skipped!). Confirm all 8 exact improvements (Sym 4x4 rank 32 Z: 126 sums, F2: 118 XORs; Sym 4x4 rank 30 dyadic: 157 sums; Skew 4x4 rank 22 height 1; Binary 4x4x5 rank 60: 206 XORs; Int 2x6x8: 301 sums; Int 3x8x8: 485 sums; Oblique 9x11x11 max denom 16), all 58 oblique identities, all 117 reduced schedules, and the 7 mod-4 lifting obstructions verify cleanly.
3. **Adversarial Tamper & Negative Tests:** Verify zero bare `assert`s in `tests/` and `src/`, and confirm corrupting a single coefficient or XOR term in one of the improved schemes triggers an explicit exact-arithmetic verification failure (no vacuous passes).
4. **Lean 4.37.1 Fresh Replay & Axiom Audit:** In the temp copy, run `lake build --wfail` and `lake env "$HOME/.local/bin/leanchecker" --fresh -v <Module>` for EVERY Lean module (4 modules, 90 theorems); confirm 0 `sorry`, 0 `axiom`, 0 Mathlib dependencies, exact theorem count, and clean `#print axioms`.
5. **Mathematical & Claims Honesty Check:** Compare every headline claim in `README.md` and docs against verified code and Lean proofs (including honest citation of upstream Issue #37 and noting no general small-shape rank breakthrough was claimed).
6. **Prose & Privacy Gate (`apros`):** Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <md> --dupes --strict` on ALL markdown files in the deliverable. Report exact `0 failures, 0 warnings` or list every violation.
7. **Ship-Readiness, CodeQL Pre-Check & Target Repo:** Check any C/C++ files (if present) for `cpp/int-overflow` hazards; confirm canonical target repo (`Foundation-0/math0`) and confirm whether the two staged upstream reader fixes should be logged in `UPSTREAM_PR_QUEUE.md` awaiting PI approval.

## Output
Write a crisp, evidence-backed verdict (`<= 45 lines`, ending with `## OVERALL VERDICT: PASS (7/7)` or `## OVERALL VERDICT: FAIL (<N>/7)`) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local49_fast_ultra_fmm_oblique_cross/AUDIT_FLASH_LOCAL49_VERDICT.md`
