# Package Certified 3-AP World Record Bundle (`C < 2.50326998790`, `H = 17/60`, `rho >= 0.5810382`) for `Foundation-0/math0`

Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first.
Work in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/three_ap_folded_seam_h17_60_rate_5810382_bound_250327`.

## Source Files (DO NOT cite internal filenames, IDs, or model names in the public bundle!)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_cloud_blitz_dec31/local_15c_folded_seam_25033/LOCAL15C_FOLDED_SEAM_RESULT.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_cloud_blitz_dec31/local_15c_folded_seam_25033/verify_local15c_folded_seam.py`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_cloud_blitz_dec31/AUDIT_OPUS_15C_VERDICT.md` (already passed `P0: 0 | P1: 0 | P2: 5`; close ALL 5 P2 polish items cleanly!)

## Mandatory P2 Polish Closures
1. Disambiguate the exact ordinary vs enlarged slack pairs in prose and tables so neither pair can be misread.
2. Remove all undefined internal tags (`N0`/`N1`/`N2`, `SOL-*`, `LPI-*`, `CLOUD*`, `LOCAL*`, `SOP-*`) — use clear mathematical prose distinguishing proven theorems, verified refutations, and open problems.
3. Give complete benchmark provenance: cite standard published Behrend / Elkin / Green–Wolf / folded-seam transfer context, explain `3629/6250 = 0.58064` (`C ~ 2.50485`) and our prior `C <= 2.504481` (`Foundation-0/math0#566`), and report `C(0.5810363) in (2.50327752623, 2.50327752624)` alongside the new `H = 17/60` bound `rho in [0.5810382, 0.5810384]` (`C < 2.50326998790`).
4. Expand multi-step folded-seam path verification beyond the initial 8 paths to exercise deeper fold transitions across both sheets.
5. Add a non-degenerate distinct-endpoint counterexample (alongside `(0.1, 0.6, 0.1)`) illustrating the `-1` carry obstruction.

## Exact 9-File Deliverable Layout
Create exactly 9 files in CWD:
1. `README.md` (`apros --dupes --strict 0/0`, British spelling, zero em/en dashes)
2. `MANUSCRIPT.md` (`apros --dupes --strict 0/0`, complete self-contained rigorous proofs and tables)
3. `CERTIFICATES.json` (exact rational/integer certificates)
4. `verify_folded_seam_250327.py` (100% exact stdlib `int`/`Fraction`, zero floats, zero bare `assert`s)
5. `independent_oracle.py` (0-shared-code independent verifier recomputing all core inequalities, slack bounds, carry checks, and `C < 2.50326998790` from raw rational formulas)
6. `mutate_folded_seam_250327.py` (paired semantic mutants with `crash_as_kill=0`, `wrong_scorer=0`, passing under BOTH `-I -B` and `-I -O -B`)
7. `verify_bundle.py` (supports `--root . --check`, verifies `SHA256SUMS.txt` + verifier + independent oracle + mutation suite)
8. `BUNDLE_RECEIPT.json`
9. `SHA256SUMS.txt` (`8/8 OK` covering the other 8 files)

## Final Mandatory Gates (ALL must pass!)
- `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md MANUSCRIPT.md` -> `0 failure(s), 0 warning(s)`
- `sha256sum -c SHA256SUMS.txt` -> `8/8 OK`
- 4-mode byte-identical parity of `verify_bundle.py --root . --check` under `-I -B`, `-I -O -B`, `-I -B -W error`, `-I -O -B -W error`, `0 B` stderr, `PYCACHE=0`, `FILES=9`
- Zero internal/host/model leaks (`LEAKS=0`).
Return a <=12-line receipt with exact 4-mode stdout SHA-256, `8/8 OK`, mutation kill count, `apros 0/0`, and `LEAKS=0`.
