# Task: Clean-Room Hygiene Scrub & Re-Seal of `bio_chirality_avgflow_u3p`

Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/bio_chirality_avgflow_u3p`
Output receipt (exact path): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/BIO_CHIRALITY_HYGIENE_RECEIPT.md`

## Objective
Remove the self-leaking internal/vendor wordlists from `run_r4.py` and `mutate_bio_chirality.py` so the directory passes blinded external audit with zero internal/vendor token leaks (`BLIND_LEAKS=0`), while preserving 100% of the exact mathematical results, `479/479` mutation kills (`429 data, 19 logic, 4 encoding, 12 prose, 15 refusal`), 3-mode byte-identical replay, and read-only `--check` parity.

## Exact Changes Required (ONLY these 2 source files; do NOT change any math or benchmark logic)
1. **`run_r4.py` (`clean(name, blob)` around lines 37-65):**
   - Remove the `banned` list (`['LPI','SOP',...]`) and the numeric `brands` list completely.
   - Replace `terms` with ONLY generic public-hygiene checks:
     - Unicode en-dash and em-dash (`chr(8211)`, `chr(8212)`),
     - Local home path prefixes constructed via `chr(47) + 'home' + chr(47)` and `chr(47) + 'Users' + chr(47)`.
   - Keep `scan(name)`, `scan(raw)`, JSON string traversal, and Python AST constant-folded string traversal intact so folded path/dash leaks and decoded JSON `\u2014` leaks are still rejected.
2. **`mutate_bio_chirality.py` (`refusal()`, `'folded'` mutant around line 155):**
   - Replace `b"\nprobe = 'L' + 'PI' + '-' + '3'\n"` with `b"\nprobe = '/' + 'home' + '/' + 'alice'\n"` (keeping the expected diagnostic `'clean '+MAIN`).
   - Do NOT alter `verify_bio_chirality.py`, `bench_bio_chirality.py`, or any other mutant.

## Re-Seal & Verification Steps (ALL required; use `TMPDIR=/dev/shm`)
1. Inspect `run_r4.py` to confirm which generated artifact files (`MANUSCRIPT.md`, JSON certificates, `R4_RECEIPT.json`, `SHA256SUMS.txt`, etc.) are created by `--write`, delete ONLY the generated artifacts (keep the 4 `.py` sources), then re-seal:
   `TMPDIR=/dev/shm CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --write --jobs 2`
2. Verify all 9 files:
   - `sha256sum -c SHA256SUMS.txt`
   - `TMPDIR=/dev/shm CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --check --jobs 2`
   - Read-only directory replay test in `/dev/shm/ro_test_bio_chirality`: copy all 9 files there, `chmod -R a-w /dev/shm/ro_test_bio_chirality`, run `TMPDIR=/dev/shm CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --check --jobs 2`, confirm exit code 0, then `chmod -R u+w /dev/shm/ro_test_bio_chirality && rm -rf /dev/shm/ro_test_bio_chirality`.
   - Confirm `PYCACHE=0` (no `__pycache__` or `.pyc` files).
   - Confirm zero leaks across all 9 files (case-insensitive search for internal IDs, vendor/model names, `/home/`, `/Users/`, or Unicode dashes returns 0 hits).
3. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/BIO_CHIRALITY_HYGIENE_RECEIPT.md` (`<= 25` lines) listing:
   - `SHA256SUMS.txt` SHA-256 and file count (`9/9`),
   - Exact mutation totals (`479/479` with group breakdown),
   - `RO_CHECK=OK`, `PYCACHE=0`, `BLIND_LEAKS=0`.
