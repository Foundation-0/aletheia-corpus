# Ship receipt: Hypergraph Turán & K4 Ramsey flag algebra suite to Foundation-0/math0

Date: 30 December 2026. Environment: `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C`.

## Live PR

- PR: https://github.com/Foundation-0/math0/pull/510 (state: OPEN)
- Repo: Foundation-0/math0, base `main`
- Branch: `feat/hypergraph-turan-ramsey-flags`
- HEAD SHA: `4da3ec5cf87277baa7c3b25276c38328fd66c370`
- Path in repo: `studies/hypergraph-turan-ramsey-flags/`
- Commit: `4da3ec5` "Add hypergraph Turan and K4 Ramsey flag algebra certificate suite", 32 files changed, 7032 insertions

## Payload

- 32 committed files (31 entries in `SHA256SUMS` plus `SHA256SUMS` itself)
- Total size: 1,626,128 bytes (1.55 MiB), under the 2 MiB cap
- 16 certificate JSONs, 7 Python scripts, `run_r4.sh`, 4 report JSONs, 4 markdown files, `SHA256SUMS`
- `WEIGHTS=0` (no WEIGHTS token anywhere), 0 `__pycache__`, 0 `.pyc`, 0 bare `assert` statements in committed Python

## Audit-fix checklist (candidate_hardening.patch)

Patch applied with `patch -p1` inside the study directory. One hunk (PRIOR_ART header) rejected because the source file carried an internal codename in its intro line; that hunk was applied manually with the codename scrubbed. The SHA256SUMS hunk was skipped intentionally (regenerated). All other hunks applied cleanly, 0 `.rej` files remain.

- B1 (full-match rational/ID parsing): CONFIRMED. `RAT_RE.fullmatch` in `rat()` plus integer digit-limit guard; `re.fullmatch(r"[A-Za-z0-9_]+", ...)` for certificate IDs. Rejects trailing newlines and `"-0\n"` forms.
- B2 (statement/inventory binding): CONFIRMED. `PUBLISHED` pins sha256 of the 11 statement fields for all 16 reserved IDs; suite mode requires the certificate directory to match the published inventory exactly (also enforces non-empty); ID must equal filename stem; flag lists must be complete (`size == all_flags`).
- B3 (clean file handling / run_r4 coverage): CONFIRMED. `independent_recheck.py` opens certificate files with `with` blocks; 0 `ResourceWarning`s under `-W error` (ran clean). `run_r4.sh` rewritten to `set -eu`, runs verify/mutate/recheck under 3 modes concurrently, fails closed on nonzero exit, any stderr, empty stdout, or cross-mode divergence, then reseals reports and SHA256SUMS.
- N1-N4 (prose/surrogate/decimal guards, coverage labels, bound descriptions): CONFIRMED. Unpaired-surrogate rejection on title/notes/description; `decimal_round` with explicit 9-digit limit and directed rounding; certificate notes and PRIOR_ART corrected to distinguish exact certificates from numerical/interval reports; novelty tags honest at 16 N0 / 0 N1 / 0 N2; H08 title no longer claims the literature equality.

Additional ship scrubbing beyond the patch:

- `PRIOR_ART_HYPERGRAPH_FLAGS.md` renamed to `PRIOR_ART.md`; `run_r4.sh` SHA256SUMS line updated to the new name and extended to cover ALL committed files (README, REPORT, REPRODUCE, both audit scripts).
- `independent_audit_hypergraph_flags.py` and `adversarial_probe_hypergraph_flags.py`: hardcoded snapshot paths (`~/.cache/aletheia-snaps/...`) replaced with defaults relative to the script's own directory; probe temp dir moved to a self-cleaning `TemporaryDirectory`; docstring scrubbed.
- `generate_hypergraph_flags.py` docstring: host venv path removed.
- PRIOR_ART.md: 14 lone en-dash table cells replaced with ASCII hyphens (gate rule A2) and the recent-comparisons list split into separate paragraphs (gate rule A8).

## Staged verification receipts (pre-commit, in staging tree)

Solo timings (one pass, `-I -B -W error`): verify 34s, independent_recheck 27s, mutate 102s, adversarial_probe 13s, independent_audit 11s. All exit 0, 0 stderr bytes.

- `verify_hypergraph_flags.py`: 16/16 PASS, `all_pass: true`, `python_floats_used: false`, 6,584 models, 122 blocks, 6 sharp, novelty 16xN0.
- `independent_recheck.py` under `-W error`: exit 0, 0 stderr, 16/16 PASS (model counts + slack + PSD recheck).
- `mutate_hypergraph_flags.py`: kill_rate 259/259, survivors 0, crashes 0.
- `adversarial_probe_hypergraph_flags.py`: total 90, caught 90, escape 0, crash 0.
- `independent_audit_hypergraph_flags.py`: 16/16 PASS, 6,584 models, 4,615,193 labelled, 122 blocks, 3,191 positive / 42 zero / 0 negative pivots, 6 sharp.
- `bash run_r4.sh`: `R4_pass True`, `SHA256SUMS OK`, exit 0. R4.json records 3 scripts x 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`), all byte-identical stdout, exit 0, 0 stderr:
  - verify_hypergraph_flags.py stdout sha256 `b12626c3eeac0938e31914f207492663706984fc1e28cd727c6d38afbe88d77c` (all 3 modes)
  - independent_recheck.py stdout sha256 `6c8cb40d8ae6cfd8c5390478c7ca4d2c45d25111ed04c3c4e8f57a68cc0f2d17` (all 3 modes)
  - mutate_hypergraph_flags.py stdout sha256 `f286c9219b3709f709d3322e067cbca22efb70e3a36b3e58f323c97afd4b6395` (all 3 modes)
- Manual 3-mode R4 (mutate exceeded the 45s solo threshold at 102s, so it was covered by run_r4.sh's 3-mode run; the two fast audit scripts got explicit 3-mode runs):
  - independent_audit_hypergraph_flags.py: all 3 modes rc=0, 0 stderr, identical stdout sha256 `7ce7397aaedac8a00d361b8224e1919e8ebf66a1c3207f1f0c049b0f97b829a0` (11-12s per pass)
  - adversarial_probe_hypergraph_flags.py: all 3 modes rc=0, 0 stderr, identical stdout sha256 `a6e970df64dd3fe9f476cef82564e84f4fbec6c8eb116451aed5a234b8695428` (13-30s per pass)
- `sha256sum -c SHA256SUMS`: exit 0, all 31 entries OK (run twice: after run_r4.sh and after the manual R4 runs).

## Fresh-clone receipts (shallow clone at pushed HEAD 4da3ec5cf87277baa7c3b25276c38328fd66c370)

- `git rev-parse HEAD` in fresh clone equals the pushed SHA exactly.
- `sha256sum -c SHA256SUMS`: exit 0, 0 non-OK lines.
- verify_hypergraph_flags.py x3 (`-I -B`): all rc=0, 0 stderr, byte-identical stdout sha256 `b12626c3eeac0938e31914f207492663706984fc1e28cd727c6d38afbe88d77c`, and byte-identical (`cmp`) to the committed `verification_report.json`.
- independent_recheck.py x3 (`-I -B -W error`): all rc=0, 0 stderr, byte-identical stdout sha256 `6c8cb40d8ae6cfd8c5390478c7ca4d2c45d25111ed04c3c4e8f57a68cc0f2d17`, byte-identical to committed `independent_recheck_report.json`.
- mutate_hypergraph_flags.py: rc=0, 0 stderr, kill_rate 259/259, survivors 0, byte-identical to committed `mutation_report.json` (sha256 `f286c9219b3709f709d3322e067cbca22efb70e3a36b3e58f323c97afd4b6395`).
- adversarial_probe_hypergraph_flags.py: rc=0, 0 stderr, total 90, caught 90, escape 0, crash 0 (stdout sha256 `a6e970df64dd3fe9f476cef82564e84f4fbec6c8eb116451aed5a234b8695428`, matching staging).
- independent_audit_hypergraph_flags.py: rc=0, 0 stderr, 16 certs all PASS, 6,584 models, 122 blocks, 3,191 positive / 42 zero pivots (stdout sha256 `7ce7397aaedac8a00d361b8224e1919e8ebf66a1c3207f1f0c049b0f97b829a0`, matching staging).

## apros gate receipts (verify_apros_gate.py --dupes --strict)

- Staged, all four committed markdown files: README.md PASS, REPORT.md PASS, REPRODUCE.md PASS, PRIOR_ART.md PASS. Summary: 0 failures, 0 warnings, exit 0.
- PR body, staged file: PASS, 0 failures, 0 warnings.
- PR body, live re-fetched via `gh pr view 510 --json body`: PASS, 0 failures, 0 warnings. Live body matches the staged file except one trailing newline added by GitHub. Final content line is exactly `Posted via an automated research workflow on behalf of ahrazzle.`

## Leak scan (0 leaks across ALL committed files, including certificate JSONs)

Pattern groups scanned over every file in the study directory (grep -r, all file types):

| Pattern group | Hits |
|---|---|
| Host paths (`/home/<user>/`, `/Users/<user>/`, `~/`, `.venvs`) | 0 |
| Internal IDs (ASTRA-*, OPUS-*, LPI-*, SOP-*, CS-<digit>, EXP-Q*, Track S*, W18-*, W19-*, AUDIT-*) | 0 |
| Internal infra names (aletheia, snaps, blinded, BRIEF) | 0 |
| Model/vendor/CLI names (claude, chatgpt, gpt, opus, sonnet, haiku, gemini, mistral, copilot, cursor, codex, llama, grok, deepseek, qwen, openai, anthropic; word-boundary, case-insensitive) | 0 |
| Em dashes (U+2014) anywhere | 0 |
| Spaced en dashes (U+2013 with spaces) anywhere | 0 |
| @-mentions in committed md and live PR body | 0 |
| Bare `assert` in committed Python | 0 |
| WEIGHTS token | 0 |
| `__pycache__` / `.pyc` | 0 |

Note on en dashes: unspaced en dashes inside author-name compounds and numeric ranges (for example Dvořák–Lidický, 381–389) are retained in PRIOR_ART.md. Gate rule A2 explicitly permits these; all spaced en dashes (the em-dash workaround form) were removed (14 table cells fixed).

## Cleanup confirmation

- `[REDACTED_SECRET:unix_home_path]/.cache/pr_stage/math0-hypergraph-flags-ship`: deleted, verified absent.
- `[REDACTED_SECRET:unix_home_path]/.cache/pr_stage/math0-hypergraph-flags-ship-fresh`: deleted, verified absent.
- Staged and live PR body scratch files under `[REDACTED_SECRET:unix_home_path]/.cache/pr_stage/`: deleted, verified absent.
- No staging directory was ever placed in `/tmp`.
