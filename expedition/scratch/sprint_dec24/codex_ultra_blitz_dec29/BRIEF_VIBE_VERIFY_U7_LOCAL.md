# Local R4 3/3 Extraction & Independent Re-Verification of CLOUD-U7

**Model/Role:** Non-frontier local extraction & R4 verifier (`vibe mistral-5-0-flash`).
**Input Report:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/cloud_u7_nextgen_inference/CLOUD_U7_REPORT.md`
**Working Dir:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/cloud_u7_nextgen_inference`

## Tasks
1. Read Sections 9, 10, 11, and 12 of `CLOUD_U7_REPORT.md` and extract the exact verbatim Python source files (reference engine + verifier/benchmark suite) into standalone `.py` files in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/cloud_u7_nextgen_inference/`.
2. Audit the extracted Python files: verify 0 bare `assert` statements (or flag honestly if any exist), verify SHA-256 against Section 11.3 of `CLOUD_U7_REPORT.md`, and run all three R4 modes on CPU (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`):
   - `python3 -I -B <verifier.py>`
   - `python3 -I -O -B <verifier.py>`
   - `python3 -I -B -W error <verifier.py>`
3. Compare the local stdout byte-for-byte across all 3 R4 modes AND compare every reported metric (1,536/1,536 $S_5$ prefixes, 1,536/1,536 graph reachability/distances, 0.0 birth loss change, SNR gains, matched nulls, 6 fault-injection checks) against Section 12 of `CLOUD_U7_REPORT.md`.
4. Write a concise, exact verification receipt to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/cloud_u7_nextgen_inference/LOCAL_R4_VERIFY_RECEIPT.md`
   including exact file SHA-256s, R4 3/3 exit codes, stdout SHA-256 parity, and exact match/mismatch verdict against Cloud stdout.
