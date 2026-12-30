# PR Receipt: quotient-lp-bounds Door 44 study

Date: 2026-12-29

## PR

- URL: https://github.com/Foundation-0/quotient-lp-bounds/pull/35
- Title: Exact rational binary, quaternary and quinary linear-code upper bounds from residue LP duals
- Branch: `feat/gf2-gf4-gf5-residue-lp-bounds` (base `main`)
- Commit SHA: `56845f9de946eb467baf80ce86d5bb6542a142f1`
- Staged directory: `studies/gf2-gf4-gf5-residue-lp-bounds/`
- State at receipt time: OPEN, verified live via `gh pr view 35`

## Staged tree

- Files committed: 118 (117 payload files + `SHA256SUMS`; `SHA256SUMS` lists 117 entries)
- Total size: 11 MB (within the 10-12 MB target)
- Files over 15 MB: 0
- Excluded per manifest: `door44-gfq-residue-lp-duals.tar.gz` (8.6 MB duplicate tarball), `astra_ultra_door44.log`, `vibe_quotient_lp_door44_pr.log`, `__pycache__` (none present), `STAGING.md` (replaced by a fresh `README.md` in the PR #32/#33/#34 studies convention)
- `prior_art/` inspected: compact CSV/JSON/py metadata and comparison scripts only; zero PDFs, zero HTML, zero copyrighted binaries
- Renames: `verify_door44_gfq_duals.py` -> `verify_gfq_duals.py`; `DOOR44_GFQ_RESIDUE_LP_DUALS_REPORT.md` -> `REPORT.md`; all internal cross-references and `SHA256SUMS` updated

## R4 verification on the final staged tree (in the git clone)

- `python3 -I -B verify_gfq_duals.py`: exit 0
- `python3 -I -O -B verify_gfq_duals.py`: exit 0
- `python3 -I -B -W error verify_gfq_duals.py`: exit 0
- All three stdout byte-identical (`cmp` clean) and byte-identical to `verification/r4.txt`
- Output confirms: 3,103 strict reductions (GF(2): 6 N0 + 84 N1; GF(4): 502 N0 + 49 N1; GF(5): 2,438 N0 + 24 N1), 14 equalities, all 14 witnesses enumerated, 20/20 adversarial mutations rejected for their expected reasons
- `sh verification/check.sh`: exit 0 (replays independent audits, reconstructs generators, checks prior tables)
- `sha256sum -c SHA256SUMS`: exit 0, 117/117 files OK

## apros gate (`verify_apros_gate.py --dupes --strict`)

- PR title: 0 failures, 0 warnings
- PR body (staged file): 0 failures, 0 warnings
- PR body (re-fetched live from GitHub): 0 failures, 0 warnings; live body byte-matches the staged file (modulo trailing newline added by GitHub)
- `README.md`: 0 failures, 0 warnings
- `REPORT.md`: 0 failures, 0 warnings

## Hygiene

- Tree-wide grep (filenames + all text file contents + decompressed `.jsonl.gz` contents) for internal IDs (`Door 44/39`, `LPI-`, `SOP-`, `CS-`, `KG-`, `Track S`, `EXP-Q`, `sprint_dec`, `codex_ultra_blitz`), model/CLI names (`astra`, `ultra`, `codex`, `vibe`, `blitz`, `gemini`, `claude`, `opus`), host paths (`/home/`, `/Users/`), `.tar.gz`, `__pycache__`: 0 hits
- Note: raw bytes of `certificates/gf4.jsonl.gz` and `gf5.jsonl.gz` incidentally contain the ASCII sequences `kg-`/`Kg-`/`vIbE` inside deflate-compressed data; the decompressed content is clean (verified via `zgrep`), and the files are byte-identical to the source study
- Em dashes scrubbed from all prose files (`REPORT.md`, `audit/SMALL.md`, `prior_art/FINDINGS.md`); the only remaining em dashes in the tree are inside verbatim third-party paper titles in raw DataCite query-response JSON captures under `prior_art/queries/` (unaltered source data, not prose)
- `REPORT.md` long paragraphs were split at sentence boundaries to clear A8 warnings; a whitespace-normalized character-stream invariant check confirmed zero content change
- Commit message contains no internal IDs and no agent attribution, per the zero-exceptions hygiene mandate

## Cleanup

- `rm -rf "$HOME/.cache/pr_stage/quotient-lp-door44"` executed after the PR was verified live; directory confirmed gone
