# NANO SHIP RECEIPT — PLAY2 EIM-1 certificates to Foundation-0/math0

- **PR**: #442 https://github.com/Foundation-0/math0/pull/442 (base `main`, OPEN)
- **Branch**: `feat/eim1-exact-lean-certificates`
- **Commit**: `81d87427ad5e90657ff5e62c84e867b4bb136433` "Add EIM-1 Init-only Lean 4.37.1 certificates and upgrade post 05", author `shahid arifuddin <shahid@askaconsult.com>`, zero Co-Authored-By trailers

## Paths
- Added `studies/eim1-exact-certificates/` (38 files): `README.md`, `SHA256SUMS`, `axiom_audit.txt`, `lean/` (33 files: 30 `.lean`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`), `verify/` (`AxiomAudit.lean`, `verify_eim1.py`). Excluded from copy: `PR_BODY.md`, `math0_post05_upgrade.md`.
- Modified `content/blog/05-eim1-braille-rasters-pisano-clocks-and-waiting-duality.md` (replaced by `math0_post05_upgrade.md` + Gate 6 bullet).
- `SHA256SUMS`: 37 entries (all files in the study dir except itself, `LC_ALL=C` sorted); `sha256sum -c` 37/37 OK; `git archive HEAD:studies/eim1-exact-certificates` extracted to scratch: 37/37 OK (scratch removed).

## Tests & CI
- Local suite (pages.yml steps): `test_build_site_reviews.py` 52 OK, `test_build_site_records.py` 37 OK, `test_build_blog.py` 36 OK, `build_site.py` OK, `build_blog.py` OK (6 posts, 49 figures), `node --check` all JS OK, `test_heroes.js` 49 figures / 14,151 checks OK.
- CI on PR #442: CodeQL Analyze (actions) pass, Analyze (python) pass, CodeQL pass; Pages `build` pass (8m24s), `deploy` skipping (expected on PR). `gh pr checks 442` exit 0, all green. (`lean.yml` has not run on any PR repo-wide since 2026-12-19; nothing expected from it.)

## Gates
- Hygiene scan on all shipped files: 0 `.lake`/`__pycache__`/`.pyc`, 0 `/home/` leaks, 0 secrets, 0 internal IDs (`LPI-`, `SOP-`, `E24`, `E35`, `E69`, `OPUS`, `CLAUDE`, etc.).
- `verify_apros_gate.py --dupes --strict`: staged study `README.md`, post 05, and PR body each 0 failures / 0 warnings; live PR body (read back via `gh pr view`) 0/0, byte-identical to staged except one trailing newline; automated-posting trailer exactly once, last line.
- No CI-enforced study index exists (`build_studies` auto-discovers folders; `content/blog/INDEX.md` is editorial only), so no index entry was needed.

## Gate 6 disclosure & source integrity
- Variance bounds (spread/variance inequality) added to the not-covered / still-on-paper lists in all three docs, plain English, zero em dashes, zero internal IDs.
- Source `deliverable/` untouched: `sha256sum -c SHA256SUMS` 39/39 OK after all work.
- Cleanup done: `ship_work/`, staged and live PR body files, and the temporary test venv removed.
