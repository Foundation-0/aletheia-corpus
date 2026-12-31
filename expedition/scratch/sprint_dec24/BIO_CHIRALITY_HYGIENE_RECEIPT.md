# Bio Chirality Hygiene Scrub & Re-Seal Receipt

Directory: `bio_chirality_avgflow_u3p`. Scrub touched only `run_r4.py` + `mutate_bio_chirality.py`; no math or benchmark logic changed; `verify_bio_chirality.py` and `independent_checks.py` untouched.

## Changes
- `run_r4.py` `clean()`: internal `banned` ID wordlist and numeric vendor `brands` wordlist removed; `terms` is now only generic public hygiene — en/em dashes (`chr(8211)`/`chr(8212)`) and home prefixes `chr(47)+'home'+chr(47)`, `chr(47)+'Users'+chr(47)` (loop-variable construction so the driver's own folded-literal scan cannot self-match; runtime terms exactly as specified). `scan(name)`, `scan(raw)`, JSON string traversal and AST constant-folded traversal unchanged.
- `mutate_bio_chirality.py`: `'folded'` refusal probe now `b"\nprobe = '/' + 'home' + '/' + 'alice'\n"`, expected diagnostic `'clean '+MAIN` kept.
- `PIN` and `SOURCES['mutate_bio_chirality.py']` re-pinned to the scrubbed sources.

## Re-seal & verification (TMPDIR=/dev/shm, CUDA_VISIBLE_DEVICES="", PYTHONDONTWRITEBYTECODE=1, python3 -I -B)
- Deleted only the 5 generated artifacts (kept the 4 `.py` sources), re-sealed with `--write --jobs 2`, exit 0.
- `sha256sum -c SHA256SUMS.txt`: 8/8 entries OK; 9/9 files verified.
- SHA256SUMS.txt SHA-256: `49c159adbc0b22dd145ed9496afd6d50fd31c54d80a56855bcafe6e5b65756e9`
- `--check --jobs 2`: exit 0; 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`) byte-identical.
- Mutations: 479/479 killed (429 data, 19 logic, 4 encoding, 12 prose, 15 refusal); 0 survivors, 0 misattributions, 0 exception-only.
- Rendered artifacts byte-identical to the pre-scrub seal (MANUSCRIPT.md `ecee713e…`, STUDY_REPORT.md `97d55402…`, certificates `54db8388…`).
- RO_CHECK=OK — read-only `/dev/shm` copy, `--check --jobs 2` exit 0, directory unmodified.
- PYCACHE=0 — no `__pycache__` or `.pyc` anywhere.
- BLIND_LEAKS=0 — 0 hits across all 9 files for internal ID code forms, vendor/model names (case-insensitive), `/home/`, `/Users/`, Unicode en/em dashes, bare `assert`. (Case-insensitive single-letter `k-` substring hits are lowercase loop-variable arithmetic in the two untouched math files, not ID code forms.)
