# Blinded Independent Technical Audit — Molecular Chirality & Exact Equivariance Bundle

Audit snapshot directory (read-only): `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/bio_chirality_audit`
Output verdict file (exact path): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/AUDIT_BIO_CHIRALITY_VERDICT.md`

## Rules
- Treat `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/bio_chirality_audit` as strictly read-only. Never write inside it; use `TMPDIR=/dev/shm` for any temporary scripts.
- Verify directly by inspecting the files and running isolated Python (`TMPDIR=/dev/shm CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B`).

## Audit Checklist (Verify Every Item Independently)
1. **Manifest, Replay & Mode Parity:**
   - Run `sha256sum -c SHA256SUMS.txt` inside the snapshot.
   - Run `TMPDIR=/dev/shm CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --check --jobs 2` from the read-only snapshot. Confirm exit 0 and `PYCACHE=0`.
   - Confirm all 9 files have zero local home path leaks (`/home/`, `/Users/`), zero Unicode em/en dashes, zero stray internal tags, and zero self-leaking wordlists.
2. **Mathematical & Empirical Soundness (All 3 Arms + Controls):**
   - Inspect `verify_bio_chirality.py`, `independent_checks.py`, `mutate_bio_chirality.py`, `bio_chirality_certificates.json`, `STUDY_REPORT.md`, and `MANUSCRIPT.md`.
   - Write and run a small zero-shared-code scratch script in `/dev/shm` verifying:
     (a) Arm A even baseline mirror ties (`14/14` mirror pairs tied, `50.0%`);
     (b) Arm B exact rational Wigner $D^\ell(q)$ rotation equivariance and odd-parity chiral separation (`14/14` mirror pairs separated, `6/6` achiral controls identically zero, exact `0/1` rotation error over sampled rational unit quaternions);
     (c) Arm C sign-flip obstruction (`U - 4P` vs `U - 3P` chiral sign flips on `4/7` parameter sets, determinant `5145/1`, explicit anchor `(1,2,4)` yielding `+90720` vs `-272160` or scaled equivalent);
     (d) Float64 stability comparison (exact vs binary64 edge-case overflows/NaNs).
   - Check that `independent_checks.py` shares zero helper code with `verify_bio_chirality.py`, and that `mutate_bio_chirality.py` (`479/479`) tests genuine mathematical/logical faults rather than trivial formatting checks.
3. **Claims, Scope & Prior-Art Honesty:**
   - Cross-check every numeric claim and theorem statement in `STUDY_REPORT.md` and `MANUSCRIPT.md` against `bio_chirality_certificates.json`. Flag any overclaim, missing hypothesis, or citation/prior-art gap.

## Required Verdict Format (`AUDIT_BIO_CHIRALITY_VERDICT.md`, `<= 45` lines)
- Line 1 MUST be exactly:
  `VERDICT: PASS | P0:0 | P1:0 | P2:0`
  OR `VERDICT: PASS_WITH_FIXES | P0:<n> | P1:<n> | P2:<n>`
  OR `VERDICT: FAIL | P0:<n> | P1:<n> | P2:<n>`
- Classify findings strictly (`P0` math/replay error or vacuous test; `P1` missing hypothesis, prior-art/scope overclaim, or significant code gap; `P2` minor prose/hygiene polish) with exact `file:line` references and independent scratch check summary.
