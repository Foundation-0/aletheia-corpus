# Independent Blinded Verification Audit: `bio_chirality_avgflow_u3p`

You are performing a rigorous, independent, zero-shared-code blinded audit of the read-only mathematical & molecular-chirality bundle in the current working directory.

## Audit Protocol
Copy the read-only snapshot into a fresh temporary working directory under `/tmp` (clean up `/tmp` copy before exiting!) and test BOTH the read-only snapshot directly (does `run_r4.py --check --jobs 2` work cleanly from a read-only directory?) AND the writable `/tmp` copy:
1. **Integrity, Hygiene & R4 Audit:**
   - Verify `sha256sum -c SHA256SUMS.txt` (all files OK) and `PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --check --jobs 2` (exit 0, 3-mode byte parity, `PYCACHE=0`).
   - Run your OWN AST hygiene check on every `.py` file: 0 bare `assert`, 0 `eval`/`exec`, exact arithmetic strictly separated from the binary64 probe, folded-string cleanliness scan (zero host paths, internal tracking codes, or vendor/model names).
   - Inspect whether `independent_checks.py` genuinely shares zero arithmetic code with `verify_bio_chirality.py`, whether mutation categories (`data`, `encoding`, `logic`, `prose`, `refusal`) are reported honestly and computed from observed outcomes (not hardcoded `0`s), and whether prose statements / numerals in `MANUSCRIPT.md` and `STUDY_REPORT.md` are bound to computed templates and refuse false fresh `--write` edits!
2. **Independent Zero-Shared-Code Mathematical Recomputation (Write your OWN tiny script in `/tmp`, importing NOTHING from the bundle):**
   - Independently construct the `(1,2,4)` 12-point chiral cloud and recompute exact `U - 3P` and `U - 4P` from raw `int`/`Fraction` definitions (verify `+21` vs `-63`).
   - Independently test at least 4 of the 14 chiral molecular/geometric mirror pairs + achiral controls under exact rational `Spin(3)` / `SO(3)` rotations, confirming Arm A ties (`50%`), Arm B separates (`100%`) with `0/1` rotation error and `0` on achiral controls, and Arm C (`U - 4P`) exhibits genuine opposite-sign flips among chiral clusters (confirming no constant rescaling exists!).
   - Verify the binary64 probe claims (naive NaN ratios / infinite angle derivatives vs rational zero-singularity path).
3. **Prior Art, Novelty & Scope Check:**
   - Check that HKL (1999) eq. 16 (`cond-mat/9901174`), Wigner D-matrix / `Spin(3)` representations, and molecular-chirality / `SO(3)`-equivariant frame background are cited properly with traceable references and honest `N0` / `N1_prov` / `N2_prov` scoping (zero overclaims beyond the verified finite benchmark clusters + algebraic identities).

## Output
Write your structured audit verdict (`<= 90 lines`) to `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/bio_chirality_audit_verdict.md` starting on line 1 with:
`VERDICT: PASS | P0:0 | P1:0 | P2:<N>` (or `PASS_WITH_FIXES` / `FAIL` with exact counts).
Clearly separate `## P0`, `## P1`, and `## P2` findings with exact `file:line` references and concrete repair instructions if any, plus an independent recomputation receipt and exact SHA-256 of `SHA256SUMS.txt`.
