# Independent Blinded Delta Re-Audit — Erdős Problem #36 Minimum Overlap Study (15 P1 + 5 P2 Closure)

## Role & Rules
You are an independent adversarial pure-mathematics and formal-verification code auditor conducting a **delta re-audit** of a revised clean-room exact-rational study of Erdős Problem #36.
- Read-only snapshot directory (DO NOT modify any file inside):
  `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/erdos36_min_overlap_delta_audit`
- Prior audit report (`PASS_WITH_FIXES | P0: 0 | P1: 15 | P2: 5`, read-only):
  `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/erdos36_min_overlap_delta_prior_verdict.md`
- Author's item-by-item repair summary (read-only):
  `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/erdos36_min_overlap_delta_repair_summary.md`
- Write your complete verdict ONLY to:
  `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/erdos36_min_overlap_delta_audit_verdict.md`
- Any scratch replay or adversarial mutation scripts MUST be placed in `/tmp` and deleted before finishing.
- Pure CPU only (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`).

## Mandatory Audit Checklist
1. **Snapshot Integrity & Independent R4 Replay:**
   - Verify `sha256sum -c SHA256SUMS.txt` (7/7 OK) BEFORE and AFTER your tests.
   - Replay `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C python3 -I -B run_r4.py --check --jobs 2` inside the read-only snapshot (confirm exit 0, `96/96` checks, `172/172` killed mutants, `0` survivors, `0` misattributed, `0` exception-only, `0` invalid, 3 interpreter modes byte-identical, `0` `__pycache__`).
2. **Audit ALL 15 Prior P1 Items (`P1-01`..`P1-15`) + ALL 5 Prior P2 Items (`P2-01`..`P2-05`) (Zero Trust of Repair Summary):**
   - **P1-01 (Theorem 7 quantifiers):** Verify `MANUSCRIPT.md` and `STUDY_REPORT.md` state unambiguously that Theorem 7 obstructs any single convex relaxation valid throughout $B$.
   - **P1-02 (Upward rounding of upper bounds):** Independently check EVERY quoted decimal upper bound (including Haugland 1996, White/Haugland, study upper witnesses, and `run_r4.py` quoted-number check) against exact rational inequalities to confirm zero downward truncation.
   - **P1-03 .. P1-15 (All 13 prior surviving adversarial mutations):** Independently replay ALL 13 prior adversarial edits on a `/tmp` copy of `verify_erdos36.py` + `erdos36_certificates.json` and confirm EVERY SINGLE ONE now exits 1 cleanly on an intended check failure (not an unhandled crash)! Also invent **at least 6 NEW adversarial mutations** targeting the newly added checks (input validation, interval coverage, outward error bounds, independent trigonometric enclosures) and report any survivor as P1.
   - **P2-01 .. P2-05:** Verify exact integer long division transcription in `MANUSCRIPT.md`, documented fixed-point error budgets & outward corrections on bath-floor/wall proximity, clean-room author citations (zero tool/system names or task/Axis-3 labels), `"provisionally identified results"` + Wetch MathWorld credit + authenticated upper-bound sources, and strict JSON input validation (unique keys/orbits, exact integer types, matching lengths, valid positive denominators, separate pair-diagonal checks).
3. **Regression & Clean-Room Check:**
   - Verify no new mathematical error, hidden assumption, float contamination, bare `assert`, host path, internal tracking ID, or model/vendor/CLI name was introduced.

## Verdict Format
First two lines of `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/erdos36_min_overlap_delta_audit_verdict.md` MUST be:
```
VERDICT: PASS | PASS_WITH_FIXES | FAIL
P0: <int> | P1: <int> | P2: <int>
```
Followed by an itemized closure table covering `P1-01..P1-15` and `P2-01..P2-05`, independent `/tmp` replay of the 13 prior + `>= 6` fresh adversarial mutations, and custody/SHA confirmation.
