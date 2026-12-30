# Finalize Complete Hagihara Conjecture 3.3 Verification & Seal Blinded Audit Snapshot

## Objective
Complete the final mechanical verification & report completion for the all-cases Hagihara Conjecture 3.3 proof in:
- Working directory: `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus54_hagihara_conj33_complete`
- Deliverable receipt: `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus54_hagihara_conj33_complete/OPUS54_FINALIZE_AND_BLIND_RECEIPT.md`
- Blinded read-only snapshot to seal: `$HOME/.cache/aletheia-snaps/hagihara_conj33_complete_blinded_r1`

## Context
The mathematical proof (`OPUS54_HAGIHARA_CONJ33_COMPLETE_REPORT.md`), specification (`CLAIMS_SPEC.md`), certificate (`cert/conj33_certificate.json`), trusted verifier (`verify_conj33_complete.py`, `ACCEPT (14 checks)`), independent re-checker (`independent_recheck.py`, `ALL 11 IDENTITY CLAIMS (R1-R11) AND 16 WITNESSES (R12) VERIFIED`), mutation harness (`mutation_test.py`), and R4 script (`run_r4.sh`) are all already written on disk. The previous session timed out right before finishing `run_r4.sh`, replacing the single placeholder `__VERIFICATION_RESULTS__` at line 598 of `OPUS54_HAGIHARA_CONJ33_COMPLETE_REPORT.md`, and writing `SHA256SUMS`.

## Exact Steps
1. **Run Full Verification Suite (in `opus54_hagihara_conj33_complete`):**
   - Inspect `mutation_test.py` and `run_r4.sh`. Run `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 bash run_r4.sh` (verify `9/9` R4 runs exit 0, `0` stderr bytes, byte-identical stdout parity per script: `verify_conj33_complete.py`, `independent_recheck.py`, `mutation_test.py`).
   - Record exact mutant kill counts from `R4_logs/mutation_test.IB.out` (verifier input mutants, verifier source mutants, re-checker source mutants — MUST be `100%` killed, `0` survivors, `0` crashes!).
   - If `mutation_test.py` fails or hits a trivial bug on `independent_recheck.py` (which finished shortly before the prior timeout), diagnose carefully and fix ONLY the mutation harness / report plumbing (do NOT alter mathematical claims or weaken any check; if any genuine math/verifier defect is found, stop and report it honestly!).
2. **Replace `__VERIFICATION_RESULTS__` Placeholder & Generate `SHA256SUMS`:**
   - Replace the final `__VERIFICATION_RESULTS__` marker at the end of `OPUS54_HAGIHARA_CONJ33_COMPLETE_REPORT.md` with clean, exact verification subsections (`11.3 Independent re-checker`, `11.4 Adversarial mutation harness`, `11.5 R4 parity & SHA-256 manifest`) quoting exact measured numbers, SHA-256 digests, and reproducible commands. Confirm `rg -n 'PLACEHOLDER|__VERIFICATION_RESULTS__|TODO|TBD' OPUS54_HAGIHARA_CONJ33_COMPLETE_REPORT.md` returns 0 matches.
   - Generate `SHA256SUMS` covering the release artifacts (`OPUS54_HAGIHARA_CONJ33_COMPLETE_REPORT.md`, `CLAIMS_SPEC.md`, `build_cert.py`, `verify_conj33_complete.py`, `independent_recheck.py`, `mutation_test.py`, `run_r4.sh`, `R4.json`, `cert/conj33_certificate.json`) and verify `sha256sum -c SHA256SUMS` passes 100%.
3. **Seal Zero-Leak Read-Only Blinded Snapshot:**
   - Target path: `$HOME/.cache/aletheia-snaps/hagihara_conj33_complete_blinded_r1` (remove cleanly first if it exists, `chmod -R u+w`).
   - Copy ONLY the clean release files (NO `.log` files, NO `BRIEF_*.md` files, NO `explore/` scratch, NO `R4_logs/`), renaming `OPUS54_HAGIHARA_CONJ33_COMPLETE_REPORT.md` -> `HAGIHARA_CONJ33_COMPLETE_REPORT.md`.
   - Scrub ALL internal/model/vendor/CLI/path identifiers inside the snapshot copy (`opus54`/`OPUS54` -> neutral `conj33-complete` / `hagihara-conj33-complete-v1`, including regenerating `cert/conj33_certificate.json` via `build_cert.py` inside the snapshot if `FORMAT` is pinned in `verify_conj33_complete.py` / `mutation_test.py` / `conj33_certificate.json`, and updating `R4.json` + `SHA256SUMS` inside the snapshot!).
   - Run FULL verification INSIDE the snapshot BEFORE locking read-only:
     - `sha256sum -c SHA256SUMS` -> 100% OK
     - `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 bash run_r4.sh` -> `9/9` exit 0, `0` stderr, stdout parity `YES`, `100%` mutation kills
     - Remove `R4_logs/` inside snapshot after verifying (or keep clean) and re-check `sha256sum -c SHA256SUMS`!
     - Strict leak scan inside the snapshot:
       `rg -in '(opus|claude|anthropic|astra|codex|openai|gpt-|gemini|vibe|mistral|aletheia|lpi-|sop-|shahid)' "$SNAP"` MUST return **`0` matches (`SNAP_LEAK_SCAN=0`)**!
   - Lock the snapshot read-only (`chmod -R a-w "$SNAP"`).
4. **Write Receipt:**
   - Write `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus54_hagihara_conj33_complete/OPUS54_FINALIZE_AND_BLIND_RECEIPT.md` summarizing:
     - Exact R4 results (`9/9`, hashes), exact mutation kill counts (verifier input / verifier source / re-checker source),
     - Exact `SHA256SUMS` status for both working dir and blinded snapshot,
     - Exact `SNAP_LEAK_SCAN=0` confirmation and read-only seal status of `$HOME/.cache/aletheia-snaps/hagihara_conj33_complete_blinded_r1`.
