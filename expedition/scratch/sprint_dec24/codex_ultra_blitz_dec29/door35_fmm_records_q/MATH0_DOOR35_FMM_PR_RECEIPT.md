# MATH0 Door 35 FMM PR Receipt

**Date:** 29 December 2026
**Mission:** Ship 43 exact fast matrix multiplication world-record certificates over Q (32 formats, including <9,13,16> in 1,143 products) to `Foundation-0/math0`.

## PR

- **URL:** https://github.com/Foundation-0/math0/pull/457 (state: OPEN)
- **Title:** Add studies/exact-fmm-records-q: 43 exact matrix multiplication certificates over Q and Z
- **Branch:** `feat/exact-fmm-records-q` (created from `origin/main`)
- **Commit SHA:** `02cb7ac1c05a2155a3b74ffbfda53dfc63aa7923`
- **Path in repo:** `studies/exact-fmm-records-q/`
- **File count:** 58 files
- **Total size:** 2,072,206 bytes (2.1 MB)

## Contents staged

- `README.md` — clean, apros-gated; highlights <9,13,16> in 1,143 rational products ({0, ±1, ±1/2}, 8,059 shared additions, −24 vs the published 1,167) and 1,164 integer products ({0, ±1}, 6,305 shared additions, −3); full 43-row certificate table across 32 formats; verification totals 228,417,504 exhaustive tensor entries and 660/660 corruption rejections; prior-art audit against fmm.univ-lille.fr plus recomputed recursive composition bounds.
- `verify_fmm.py` — renamed from `verify_door35_fmm.py`, content byte-identical; zero bare `assert`s; zero internal IDs or host paths.
- `construct.py` — construction script (documented in README as requiring the non-staged seed archive).
- `results/bounds.csv` — per-format ledger (32 rows).
- `schemes/` — 44 `.json.gz` certificates + `SHA256SUMS`: the 43 improving certificates plus one control (`13x16x16_r1999.json.gz`, valid but beaten by a later public 1,984-product formula; excluded from every improvement count). All 44 are shipped so the mission-mandated verification totals (228,417,504 entries, 660/660 corruptions) match the shipped verifier run exactly.
- `circuits/` — shared-addition DAGs for the two <9,13,16> certificates + `SHA256SUMS`.
- `literature/` — pinned prior-art receipts: `pins.json`, `observations.csv`, `ranks.csv`, `search_receipt.json` + regenerated `SHA256SUMS`. Excluded: `literature/README.md` (fails the 0-warning bar with 5 A8 paragraph-length warnings and links a non-staged `../audit/` path) and `pin_supplement.py` (network re-fetch script, not a receipt).
- `SHA256SUMS` — top-level manifest, 57 entries, `sha256sum -c` all OK; nested manifests (schemes 44, circuits 2, literature 4) all OK.

Not committed (per mission): `door35_fmm_records_q.tar.gz`, `astra_ultra_door35.log`, `__pycache__/`, `audit/`, `seeds/`, search/replay scripts.

## Verified certificate count

**43 verified improving certificates across 32 matrix formats** (17 rational-field + 27 integer-field improvements; the ternary `7x11x16_r816` certificate improves both fields, giving 44 field improvements from 43 distinct files). Plus 1 control file = 44 scheme files verified.

## R4 3/3 verification (run inside the staging study directory, `CUDA_VISIBLE_DEVICES=""`, CPU only, no Lean)

| Invocation | Exit | Result |
|---|---|---|
| `python3 -I -B verify_fmm.py` | 0 | PASS |
| `python3 -I -O -B verify_fmm.py` | 0 | PASS |
| `python3 -I -B -W error verify_fmm.py` | 0 | PASS |

- All three outputs **byte-identical** (`cmp` clean); SHA-256 of each stdout: `6347430133be2c752766937ab46297bb4eede52285795d146e29e4d3bea8f378` (matches the hash recorded in `DOOR35_FMM_RECORDS_Q_REPORT.md`).
- 45 PASS lines (44 per-file + 1 summary), 0 FAIL lines.
- Final line, identical in all three modes:

```text
PASS sha256=44 schemes=44 exhaustive_entries=228417504 packed_checks=44 corruptions_rejected_by_both=660
```

## Hygiene grep

Pattern `Door 35|door35|LPI-|SOP-|CS-|KG-|/home/` (plus `Track S`, `CLOUD-`):

- Staged text files: **0 hits**
- All `.json.gz` via `zgrep`: **0 hits**
- Committed tree via `git grep` on HEAD: **0 hits**
- Live PR title + body (re-fetched after posting): **0 hits**, also 0 hits for model/vendor/CLI/agent names (Mistral, Vibe, Claude, Codex, OpenAI, GPT)
- Em dash (U+2014) scan on staged text: **0 hits**

## apros gate (`verify_apros_gate.py --dupes --strict`)

| File | Failures | Warnings |
|---|---|---|
| `README.md` (staged) | 0 | 0 |
| PR title (local + live re-fetch) | 0 | 0 |
| PR body (local + live re-fetch) | 0 | 0 |

Live PR body is byte-identical to the gated local file. Gate command used: `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict <file>`.

## Constraints honoured

- No GPU usage (`CUDA_VISIBLE_DEVICES=""` exported for all verification runs); no Lean builds.
- No `/tmp` used for git staging; staging lived in `$HOME/.cache/pr_stage/math0-fmm-q/`.
- Commit message and PR text carry no model/vendor/CLI/agent names (user hard rule overrides the default commit trailer).

## Cleanup confirmation

- `$HOME/.cache/pr_stage/math0-fmm-q/` (clone + staging) **deleted** after push; auxiliary staging files (`r4_out/`, `pr_text/`, `fmm_table.md`, `pr_live.json`) also removed. Confirmed absent post-deletion.
- The pre-existing `$HOME/.cache/pr_stage/math0-door29-lean/` directory belongs to a different session and was left untouched.
- Working notes and R4 output summary preserved in the session scratchpad (`door35-fmm-math0-pr-notes.md`, `door35-r4-output-summary.txt`).
