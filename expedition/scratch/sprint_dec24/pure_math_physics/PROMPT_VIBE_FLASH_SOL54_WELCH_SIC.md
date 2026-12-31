# Package Audited Pure-Math Study Bundle (`welch_sic_d6_schmidt_and_tao_mod11_butson_obstructions`) for `Foundation-0/math0`

Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first.
Work in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/welch_sic_d6_schmidt_and_tao_mod11_butson_obstructions`.

## Source Files (DO NOT cite internal filenames, IDs, or model names in the public bundle!)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_cloud_blitz_dec31/local_11d_welch_sic_butson/LOCAL11D_WELCH_SIC_BUTSON_RESULT.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_cloud_blitz_dec31/local_11d_welch_sic_butson/verify_local11d_welch_sic_butson.py`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_cloud_blitz_dec31/AUDIT_QWEN136_L11D_VERDICT.md` (`PASS | P0: 0 | P1: 0 | P2: 2` — close both minor P2 documentation polish items cleanly!)

## Exact 9-File Deliverable Layout
Create exactly 9 files in CWD:
1. `README.md` (`apros --dupes --strict 0/0`, British spelling, zero em/en dashes, zero internal IDs/host paths/model names)
2. `MANUSCRIPT.md` (`apros --dupes --strict 0/0`, complete self-contained proofs covering d=6 SIC 35/35 overlaps, degree-24 minimal polynomial, rank-201 / restricted rank-134 Schmidt elimination without Zauner, 90 Tao mod-11 candidates with zero orthogonal pairs, 1,440 Butson dephased matrices / 1 equivalence class, and Zauner d=2..15, closing both P2 items)
3. `CERTIFICATES.json`
4. `verify_welch_sic_butson.py` (100% exact stdlib `int`/`Fraction`, zero floats, zero bare `assert`s)
5. `independent_oracle.py` (0-shared-code independent verifier recomputing the d=6 SIC minimal polynomial & overlaps, Tao mod-11 zero-orthogonal-pair check, and Butson / Zauner exact invariants)
6. `mutate_welch_sic_butson.py` (paired semantic mutants with `crash_as_kill=0`, `wrong_scorer=0`, passing under BOTH `-I -B` and `-I -O -B`)
7. `verify_bundle.py` (supports `--root . --check`, verifies `SHA256SUMS.txt` + verifier + independent oracle + mutation suite)
8. `BUNDLE_RECEIPT.json`
9. `SHA256SUMS.txt` (`8/8 OK` covering the other 8 files)

## Final Mandatory Gates (ALL must pass!)
- `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md MANUSCRIPT.md` -> `0 failure(s), 0 warning(s)`
- `sha256sum -c SHA256SUMS.txt` -> `8/8 OK`
- 4-mode byte-identical parity of `verify_bundle.py --root . --check` under `-I -B`, `-I -O -B`, `-I -B -W error`, `-I -O -B -W error`, `0 B` stderr, `PYCACHE=0`, `FILES=9`, `LEAKS=0`.
Return a <=12-line receipt with exact 4-mode stdout SHA-256, `8/8 OK`, mutation kill count, `apros 0/0`, and `LEAKS=0`.
