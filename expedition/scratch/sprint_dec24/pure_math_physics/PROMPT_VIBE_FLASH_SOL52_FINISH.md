# Complete Remaining 4 Files & Final Gate Verification for Study Bundle (`sharp_cmi_constants_golden_ratio_and_dales_zelazko`)

Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first.
Work in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/sharp_cmi_constants_golden_ratio_and_dales_zelazko`.
Reference audited source & verdict (DO NOT cite internal filenames, IDs, or model names in the public bundle!):
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_cloud_blitz_dec31/CLOUD9_CMI_DALES_ZELAZKO_RESULT.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_cloud_blitz_dec31/AUDIT_QWEN132_CMI_DZ_VERDICT.md`

Five files ALREADY exist in CWD: `CERTIFICATES.json`, `independent_oracle.py`, `mutate_cmi_dales_zelazko.py`, `verify_bundle.py`, `verify_cmi_dales_zelazko.py`.
1. First verify those 5 files work cleanly (`python3 -I -B verify_cmi_dales_zelazko.py`, `independent_oracle.py`, `mutate_cmi_dales_zelazko.py`) and ensure ALL `P1` and `P2` items from `AUDIT_QWEN132_CMI_DZ_VERDICT.md` are resolved (exact `crash_as_kill=0`, `wrong_scorer=0`, zero floats, zero bare `assert`s, zero `PYCACHE`).
2. Write the remaining 4 files so the bundle has the exact canonical 9-file layout:
   - `README.md` (concise `apros` prose, British spelling, zero em/en dashes, zero internal IDs/host paths/model names)
   - `MANUSCRIPT.md` (complete self-contained proofs, exact rational/algebraic bounds, counterexamples, honest finite-scope N0/N1/N2 boundaries, `apros` prose)
   - `BUNDLE_RECEIPT.json` (exact hashes, check counts, mutation counts, 4-mode verification metadata)
   - `SHA256SUMS.txt` (exact 8 entries covering the other 8 files; `sha256sum -c SHA256SUMS.txt` -> `8/8 OK`)
3. Run ALL gates and verify:
   - `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md MANUSCRIPT.md` -> `0 failure(s), 0 warning(s)`
   - `sha256sum -c SHA256SUMS.txt` -> `8/8 OK`
   - 4-mode byte-identical parity of `verify_bundle.py --root . --check` under `-I -B`, `-I -O -B`, `-I -B -W error`, `-I -O -B -W error`, `0 B` stderr, `PYCACHE=0`, `FILES=9`, `LEAKS=0`.
4. Return a <=12-line receipt with exact 4-mode stdout SHA-256, `8/8 OK`, mutation kill rate, `apros 0/0`, and `LEAKS=0`.
