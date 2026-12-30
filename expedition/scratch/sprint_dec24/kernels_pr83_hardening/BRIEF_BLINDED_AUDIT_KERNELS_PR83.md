SINGLE agent; 0 workflow tools.

# Blinded Independent Audit: `Moissanite-Labs/kernels` Hardening PR (`lut4_decode` + Decode-Fiber Invariance)

Audit the proposed PR patch and PR body in complete isolation without modifying any source files.

Inputs (READ-ONLY — NEVER edit):
- Local base clone: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/kernels_pr83_hardening/repo_kernels` (use `git rev-parse main` as base; clone ONLY `main` cleanly!)
- Proposed patch: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/kernels_pr83_hardening/patch.diff`
- Proposed PR body: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/kernels_pr83_hardening/pr_body.md`

Working copy for isolated audit ONLY:
- Create `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/kernels_pr83_hardening/.audit_snap/repo` via `git clone --no-hardlinks --branch main [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/kernels_pr83_hardening/repo_kernels ...` (verify `git status --short` is clean before applying).
- Delete `.audit_snap/` completely (`chmod -R u+w` then `rm -rf`) BEFORE exiting.

## 6 Gates (ALL MUST PASS for `# VERDICT: PASS`)
1. **Gate 1 — Clean Patch Apply & Reversibility:**
   - Record exact SHA-256 of `patch.diff` and `pr_body.md`, and `git rev-parse HEAD` of base `main`.
   - Inside `.audit_snap/repo`, run `git apply --check patch.diff`, apply it, verify `git status -s` shows ONLY the expected 4 files (`.github/workflows/ci.yml`, `lut4_decode/gemma4_lut4.py`, `lut4_decode/runtime.py`, `tests/test_decode_fiber_invariance.py`), and verify `git apply -R --check patch.diff` exits 0.
   - Parse `.github/workflows/ci.yml` with `yaml.safe_load` and confirm valid YAML.
2. **Gate 2 — Code Quality & R4 3-Mode Parity (CPU):**
   - Check `python3 -I -B -m py_compile`, `python3 -I -O -B -m py_compile`, and `python3 -I -B -W error -m py_compile` on `lut4_decode/runtime.py`, `lut4_decode/gemma4_lut4.py`, and `tests/test_decode_fiber_invariance.py`.
   - Confirm ZERO bare `assert` statements inside production files `lut4_decode/runtime.py` and `lut4_decode/gemma4_lut4.py`.
   - Inspect `lut4_decode/runtime.py` and `lut4_decode/gemma4_lut4.py` directly to verify that fused decode for `1 <= m <= 4` reads BOTH centroids from the supplied 16-entry `LUT` tensor (NO hardcoded Gaussian `prmt` table overriding custom/relabeled LUTs!).
   - Run CPU-mode tests (`CUDA_VISIBLE_DEVICES="" [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B -m pytest tests/test_decode_fiber_invariance.py`) and verify all CPU cases pass (also check any existing CI test commands defined in `.github/workflows/ci.yml`!).
3. **Gate 3 — Real GPU Hardware Verification (STRICTLY Guarded!):**
   - Wrap GPU execution in:
     `python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --min-mem-gib 10 --require-gpu-idle --wait-seconds 900 --timeout-seconds 300 -- [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B -m pytest -v tests/test_decode_fiber_invariance.py`
   - Verify EVERY CUDA test case passes (including `m ∈ {1, 2, 3, 4, 8, 16, 64}`, affine permutation `π(i) = (5i+3) mod 16`, custom non-Gaussian codebooks, and exact Gaussian LUT parity `max_abs_diff == 0.0`).
   - Verify `nvidia-smi --query-gpu=memory.used --format=csv,noheader` returns `< 50 MiB` after the test run.
4. **Gate 4 — Claim Alignment (`pr_body.md` vs Measured Reality):**
   - Verify every numerical claim in `pr_body.md` (CPU case count, CUDA case count, GPU name `RTX 3080 Laptop GPU`, `0.0` error after fix, changed files, no false claims).
5. **Gate 5 — External Prose Gate (`apros`) & Privacy/Hygiene Scan:**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/kernels_pr83_hardening/pr_body.md` -> MUST exit 0 with `0 failure(s), 0 warning(s)`.
   - Verify ZERO `/home/`, `/Users/`, internal IDs (`LPI-*`, `SOP-*`, `Track S*`, `EXP-Q*`, `CS-*`, `KG-*`, `AUDIT-*`), em dashes (`—`), or secrets across `patch.diff` and `pr_body.md`.
6. **Gate 6 — Clean Teardown & Source Immutability:**
   - Remove `.audit_snap/` completely (`chmod -R u+w` then `rm -rf`).
   - Confirm `patch.diff` and `pr_body.md` SHA-256s are unchanged.

## Output
Write a concise report (`<= 25 lines`) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/kernels_pr83_hardening/BLINDED_AUDIT_KERNELS_PR83.md`
First line MUST be `# VERDICT: PASS` or `# VERDICT: FAIL`. List every gate with exact counts, exit codes, GPU MiB after teardown, and SHA-256s.
