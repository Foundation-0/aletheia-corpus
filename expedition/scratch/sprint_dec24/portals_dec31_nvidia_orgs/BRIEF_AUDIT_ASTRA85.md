# Independent Blinded Technical Review: Quantization, KL Control, and Gated Linear Recurrence Study

You are performing a rigorous, independent, blinded mathematical, statistical, and software verification audit of a read-only study bundle located in your current working directory (`.`).

**Output File (REQUIRED):** Write your complete verdict report to:
`../nvidia_quant_rl_ssm_audit_verdict.md`
(i.e. one directory up from the read-only snapshot directory).

**Strict Rules:**
- **CPU ONLY.** Do NOT invoke CUDA/GPU or re-run device training/probes. Keep `CUDA_VISIBLE_DEVICES=""` and `PYTHONDONTWRITEBYTECODE=1`.
- **Do NOT modify any file inside the read-only snapshot.** If you run perturbation or mutation experiments, copy the snapshot to a temporary directory under `/tmp/audit_nv_qrs/` first and **delete `/tmp/audit_nv_qrs/` cleanly** before writing your verdict.
- **Zero shared code for independent mathematical verification.** Recompute exact rounding-cell extrema, KL/variance bounds, crest/inverse Hadamard identities, int32 overflow thresholds, characteristic polynomial/WY factorization, rank-1 downdate vs shifted PSD conditioning, rotation/monomial obstruction, final-token deletion bound, and state-drift formulas from scratch using pure Python (`int`, `fractions.Fraction`) without importing any module from the bundle.
- **Line 1 of `../nvidia_quant_rl_ssm_audit_verdict.md` MUST follow the exact format:**
  `VERDICT: <PASS | PASS_WITH_FIXES | FAIL> | P0:<int> | P1:<int> | P2:<int>`

## Audit Checklist

1. **Custody & Replay Integrity:**
   - Run `sha256sum -c SHA256SUMS.txt` and `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --check --jobs 2`.
   - Confirm `PYCACHE=0` (`find . -name __pycache__ -o -name "*.pyc" | wc -l` == `0`), zero bare `assert`s, zero hidden floats in exact arithmetic modules (`exact.py`, `verify_nvidia_convergence.py`), and zero host paths / account names / non-public identifiers across ALL 13 shipped files (including `.py` scripts!).
   - Verify whether `DESIGN.md`, `MANUSCRIPT.md`, `STUDY_REPORT.md`, `gpu_results.json`, `nvidia_convergence_certificates.json`, and `R4_RECEIPT.json` are mutually consistent with zero silent omissions or softened kill gates.

2. **Independent Exact-Arithmetic Verification (Zero Shared Code):**
   Re-derive and check every core mathematical claim independently:
   - **Rounding-cell extrema & signed residuals:** Verify E4 (`127` levels, radius `16`, full sup `436736`, spike sup `6509560025/67108864`, raw self-dot error `-97`, rotated `-98`) and E2 (`8` levels, radius `1`, full sup `166`, spike sup `16745/16`, self-dot error `514`).
   - **Softmax / KL / ratio-variance bounds:** Verify common-shift invariance, binary range-factor-2 variance `1/8`, certified rational intervals for sharp transcendental envelopes, and the exact obstruction preventing zero KL restoration under nonconstant reward at equality.
   - **Block-Hadamard crest reduction & inverse reversal:** Verify factor `2` (width `4`) and `4` (width `16`) crest bounds, exact reversal under matched inverse alignment, and check whether the reported width-4 E2 failure (`PASS/PASS` vs `FAIL/FAIL`) is faithfully reported from `gpu_results.json`.
   - **32-bit signed offset overflow:** Verify exact first unsafe flat count `2147483649` and first unsafe row count `262145` (row index `262144`) at stride `8192`.
   - **Gated linear recurrence & WY / rank-1 downdate:** Verify mixed-decay characteristic polynomial (`det = 3/64`), zero-decay step prefix `(71/128, 467/64)`, triangular Gram determinant `1`, rank-1 downdate singularity at coefficient `1`, and whether mixed `bf16` failure (`0.06086777`) and `J` failure (`1.117953e-6`) are reported honestly against `DESIGN.md`.
   - **Rotation equivariance obstruction & final-token deletion:** Verify exact rational channel-gate rotation discrepancy `209/1000`, monomial necessity statement & scope (noting repeated joint eigenspaces), and exact `2a` final-token deletion bound (equal-score witness `1`).
   - **Quantized SSM state drift:** Verify the upward-scale E2 overflow mechanism and check that all three `FAIL` verdicts at threshold `0.1` are faithfully documented alongside the double-precision observation arm disclaimer.

3. **Adversarial Perturbation & Resealing Audit (on temp copy under `/tmp/audit_nv_qrs/`):**
   - Test fresh perturbations NOT in `mutate_nvidia_convergence.py`:
     a) Single prose edits in `MANUSCRIPT.md` and `STUDY_REPORT.md` (changing key exact numbers or flipping a PASS/FAIL verdict).
     b) Source-code perturbations inside `exact.py` and `verify_nvidia_convergence.py` (altering formulas, thresholds, or sign checks) BOTH under `--check` AND under a fresh `--write` reseal!
     c) Certificate / `gpu_results.json` perturbations (changing a telemetry number, precision, or seed count).
   - Check explicitly whether `mutate_nvidia_convergence.py` covers real code/logic mutations inside `exact.py`/`verify_nvidia_convergence.py` or only input/text corruption, and whether resealed prose edits are caught by live value bindings.

4. **Honesty, Scope & Clean-Room Hygiene:**
   - Verify novelty tags (`N0` vs `N1_prov`, zero overclaimed `N2_prov`), clear disclosure of synthetic single-device scope vs upstream kernels, and absence of copied upstream code or leaked personal identifiers across all 13 files.

## Severity Rubric
- **P0:** Mathematical error, false theorem, ungrounded/fabricated empirical number, silent exception swallowing, or hidden softening of a preregistered kill gate.
- **P1:** Significant software-verification or test-coverage gap (e.g., hardcoded check bypassing derivation, resealed prose/code edit escaping `--write`, missing coverage of a primary claim).
- **P2:** Documentation clarity, minor polish, or small hygiene cleanup that does not affect mathematical validity or verification soundness.

Delete `/tmp/audit_nv_qrs/` before writing `../nvidia_quant_rl_ssm_audit_verdict.md`.
