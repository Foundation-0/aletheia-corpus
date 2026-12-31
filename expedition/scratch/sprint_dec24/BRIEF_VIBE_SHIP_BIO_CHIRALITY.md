# VIBE-SHIP-BIO-CHIRALITY · Fix P2-1/P2-2 & Ship Molecular Chirality Invariants PR to Foundation-0/physics0

## Scope & Rules
- Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` BEFORE editing any prose or drafting the PR title/body. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on EVERY prose file, PR title, and PR body (both staged and fetched back live via `gh pr view`), requiring `0/0`.
- Zero internal IDs (`Track S*`, `EXP-Q*`, `LPI-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `ASTRA-*`, `OPUS-*`, `K-12`, `O-1`), zero `/home/` or `/Users/` paths, zero em/en dashes (`—`/`–`) in prose, zero `@`-mentions in prose, zero `__pycache__`/`.pyc` (`PYTHONDONTWRITEBYTECODE=1`).
- Git author/committer: `shahid arifuddin <shahid@askaconsult.com>`, zero `Co-Authored-By` trailers.

## Step 1 · Fix the 2 P2 Audit Findings in Source Bundle
Source directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/bio_chirality_avgflow_u3p`
Audit verdict to satisfy: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/AUDIT_BIO_CHIRALITY_VERDICT.md`

1. **P2-1 (`verify_bio_chirality.py` ~L310-311):** Replace hardcoded `rat(0)` constants for `rotation_error` and `mirror_leak` in the summary/certificate dictionary with actual maximums accumulated across the 280 rotation trials and 6 achiral control / 14 mirror-pair checks (which must still evaluate to exact `0/1`). Ensure `mutate_bio_chirality.py` and `independent_checks.py` stay 100% consistent (update any line-anchored mutations if needed so 100% of mutations are killed with 0 survivors).
2. **P2-2 (`MANUSCRIPT.md` ~L7 and ~L65):**
   - At ~L65: Remove/soften any unverified claim asserting that Equation 16 of Harris, Kamien, and Lubensky (`cond-mat/9901174`) prints a typo (`U - 4P`). State cleanly what is proved directly here: the exact quartic pseudoscalar invariant $S_{13} = a b c\, V\, (U - 3P)$ verified algebraically across all 7 orbits, citing Harris-Kamien-Lubensky cleanly without alleging an uninspected print error.
   - At ~L7: Clarify the provenance of the molecular coordinate fixtures cleanly (exact rationalized benchmark geometries embedded in the self-contained study bundle for deterministic exact-rational verification).
3. Regenerate certificates, `R4_RECEIPT.json`, and `SHA256SUMS.txt` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/bio_chirality_avgflow_u3p`, then verify:
   - `python3 -I -B run_r4.py --check`
   - `python3 -I -O -B run_r4.py --check`
   - `python3 -I -B -W error run_r4.py --check`
   - `mutate_bio_chirality.py` achieves 100% killed, 0 survivors
   - `sha256sum -c SHA256SUMS.txt` 100% OK
   - `PYCACHE=0`.

## Step 2 · Ship Clean Folder-First PR to `Foundation-0/physics0`
1. Shallow-clone `Foundation-0/physics0` into `/dev/shm/ship_bio_chirality`.
2. Inspect `main` directory structure and existing open PRs (`gh pr list -R Foundation-0/physics0`) so there is zero folder collision. Place the verified study bundle cleanly under the repo's convention (e.g. `studies/molecular-chirality-pseudoscalar-invariants/` or matching existing folder layout) with a concise `README.md` if none exists in the bundle.
3. Re-run `sha256sum -c SHA256SUMS.txt`, `run_r4.py --check` (all 3 `-I` modes, byte-identical stdout, empty stderr), `mutate_bio_chirality.py` (100% killed), `verify_apros_gate.py --dupes --strict` (`0/0` on all markdown files + PR title/body), and verify `PYCACHE=0` and zero hygiene leaks inside the clone.
4. Commit on branch `feat/molecular-chirality-pseudoscalar-invariants`, push to `Foundation-0/physics0`, open PR via `gh pr create`.
5. Fetch back the live PR title & body via `gh pr view` and re-run `verify_apros_gate.py --dupes --strict` (`0/0`). Also verify a fresh shallow clone of the PR branch passes `sha256sum -c` + `run_r4.py --check` + `PYCACHE=0`.
6. Clean up `/dev/shm/ship_bio_chirality` (and any fresh verification clone in `/dev/shm`).

## Deliverable
Write a concise `<=25`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/SHIP_BIO_CHIRALITY_RECEIPT.md` listing:
- Live PR URL, branch, commit SHA, target path
- Confirmation of P2-1 and P2-2 fixes
- Verification counts (`run_r4.py` 3-mode parity, mutation kill count, `SHA256SUMS.txt` digest, `apros` staged+live `0/0`, `PYCACHE=0`, fresh-clone PASS).
