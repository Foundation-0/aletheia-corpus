# Focused Blinded Delta Verification Audit: Quantization, KL-Gated Policy & Rank-1 SSM Convergence Study

**Audit Target (Read-Only Snapshot):** `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/nvidia_quant_rl_ssm_delta_audit`
**Prior Review Reference (Included Read-Only in Snapshot as `PRIOR_AUDIT_REFERENCE.md`):** Confirm whether ALL 5 prior findings (`P1-1`, `P1-2`, `P2-1`, `P2-2`, `P2-3`) are genuinely closed with zero regressions.
**Verdict Output Path (REQUIRED):** `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/nvidia_quant_rl_ssm_delta_audit_verdict.md`

## Hard Rules
- **CPU ONLY (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`). DO NOT EXECUTE `gpu_validate_nvidia_convergence.py`!**
- **DO NOT MODIFY** any file inside the read-only snapshot directory. Run all mutation/resealing experiments ONLY inside a temporary directory under `/tmp/audit_quant_ssm_delta/` and **DELETE `/tmp/audit_quant_ssm_delta/` cleanly before exiting**!
- Always run Python with `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B`.
- First line of your verdict file MUST be exact:
  `VERDICT: PASS | P0:0 | P1:0 | P2:0` (or `PASS_WITH_FIXES` / `FAIL` with exact integer counts `P0:<n> | P1:<n> | P2:<n>`).

## Focused Delta Verification Checklist
1. **Immutable Custody & Clean Replay:**
   - Verify `sha256sum -c SHA256SUMS.txt` (`14/14` files OK) and `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --check --jobs 2` (`212/212` mutants killed, `PYCACHE=0`).
   - Confirm the 3 frozen GPU-custody files match their exact prior digests verbatim:
     - `gpu_results.json`: `d34da1ab578dd7ea345dac8af751bd86f9f02ba72c2c18e6ddd97ca39833fc76`
     - `DESIGN.md`: `0b2afe8bb8f65cbbbac9e33533f749f631056a6c572f3388d90916a076cd15c3`
     - `gpu_validate_nvidia_convergence.py`: `9bcde7b6ad20ac34ae0c05806e4713ff9c8adfb8f1ea62efe4f33c5b9f4025e1`
   - Confirm ZERO bare `assert`s, ZERO float/complex literals in CPU exact modules, and ZERO internal/host/account identifier leaks (plain OR AST-constant-folded) across all 14 manifested files (`P2-3`).
2. **Closure of `P1-1` (Prose Binding, `DESIGN.md` Cross-Check, Pinned Mutant Count, Independent Oracle):**
   - Inspect `report.py`, `verify_nvidia_convergence.py`, `independent_checks.py`, and `run_r4.py`.
   - Test in `/tmp/audit_quant_ssm_delta/` copies:
     (a) Mutate a key formula in `exact.py` AND re-run `assemble.py` + `run_r4.py --write --jobs 2` -> confirm `independent_checks.py` / `verify_nvidia_convergence.py` **REJECTS** the falsified write!
     (b) Weaken a preregistered gate in `verify_nvidia_convergence.py` (e.g., `1e-10 -> 1e-6` or `0.05 -> 0.1`) AND run `run_r4.py --write --jobs 2` -> confirm `DESIGN.md` cross-check **REJECTS** it!
     (c) Alter a key bound or verdict in `MANUSCRIPT.md` or `STUDY_REPORT.md` -> confirm `verify_nvidia_convergence.py` catches it!
     (d) Drop a mutant from `mutate_nvidia_convergence.py` -> confirm exact mutant count pin (`212`) **REJECTS** silent drops!
3. **Closure of `P1-2` (Genuine Source-Code Logic Mutations):**
   - Inspect the `36` source-code mutations in `mutate_nvidia_convergence.py` to confirm they perform real semantic logic edits across `exact.py`, `verify_nvidia_convergence.py`, `report.py`, and `independent_checks.py` with clean attribution (`0` survivors, `0` misattributions, `0` exception-only kills) and leave no temp garbage.
4. **Closure of `P2-1` & `P2-2` (Prose Accuracy & Guard Documentation):**
   - Confirm `STUDY_REPORT.md` honestly includes the upward-E2 double-precision observation-arm disclaimer matching `MANUSCRIPT.md` (`P2-1`).
   - Confirm `STUDY_REPORT.md` and `MANUSCRIPT.md` clearly document CPU standalone replay vs. guarded execution requirement for unmodified `gpu_validate_nvidia_convergence.py` (`P2-2`).
5. **Cleanup & Verdict:**
   - Remove `/tmp/audit_quant_ssm_delta/` cleanly and verify `test ! -e /tmp/audit_quant_ssm_delta/`.
   - Write your concise, evidence-backed delta verdict table (`P1-1`, `P1-2`, `P2-1`, `P2-2`, `P2-3` status + any new findings) to `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/nvidia_quant_rl_ssm_delta_audit_verdict.md`.
