# PR receipt: spherical codes study in quotient-lp-bounds

Date: 2026-12-29 (UTC). Target: Foundation-0/quotient-lp-bounds.

## Live PR

* URL: https://github.com/Foundation-0/quotient-lp-bounds/pull/39
* Branch: feat/spherical-codes-d5-12-d33-48-exact-duals (off origin/main 0b490a4)
* Commit: ad5f169d6a3488cfcd5c9221a9bbdea4b3cb2e16
* Destination: studies/spherical-codes-d5-12-d33-48/ (2,418 files, no existing study touched)
* State: OPEN

## Verification results (all exit 0)

* `python3 -I -B verify_spherical.py --tests-only`: 31/31 mutations rejected.
* `./run_r4.sh`: all three modes (-I -B, -I -O -B, -I -B -W error) exit 0 with byte-identical stdout; `--expect` matches R4.txt; screen and supplement receipts match the saved digests (b72dd0cc..., 9460ff1b...).
* `sha256sum -c SHA256SUMS`: 2,417 files, 100% OK, regenerated over the final staged tree.
* Fresh-clone replay: cloned the committed branch to a clean directory; SHA256SUMS, tests-only and run_r4.sh all pass there too.
* `./replay.sh` (optional offline rebuild): PASS, all regenerated files match byte for byte.
* `find . -size +15M`: empty.
* Mission scrub grep (`git grep -iE 'door.?55|door.?33|door.?42|LPI-|SOP-|CS-[0-9]|Track S|KG-|[REDACTED_SECRET:unix_home_path]|codex|astra|claude|opus|gemini|mistral|vibe'`): exit 1, zero matches across the staged study.
* apros gate `verify_apros_gate.py --dupes --strict`: 0 failures, 0 warnings on PR title, PR body, README.md, REPORT.md, STAGING.md, and again on the live re-fetched PR title and body (live text identical to local, modulo one trailing newline).

## Renames

* DOOR55_SPHERICAL_D5_12_33_48_REPORT.md -> REPORT.md
* verify_door55_spherical.py -> verify_spherical.py (references updated in run_r4.sh, STAGING.md, README.md, REPORT.md, search/README.md, receipts/parity.txt, SHA256SUMS; verifier PASS line and R4.txt last line changed to "PASS spherical codes")
* README.md created at the study root (none existed in the payload).

## Scrub decisions (deviations from the raw payload, all disclosed)

1. review_integer_directions.zip EXCLUDED. Justification: (a) redundant, since codes/ holds all 358 explicit arrays and export_review.py rebuilds the archive from the certificates; (b) its deflate bytes randomly match the forbidden scrub pattern (kg-, LpI-), which would make the required zero-match git grep impossible. References removed from STAGING.md, REPORT.md, SHA256SUMS; export_review.py kept and still functional.
2. Third-party evidence files edited to remove vendor names required by the zero-match grep, with manifest pins updated: prior_art/literature/nyam-483..486.json and olivier.json (AI-use disclosure sentences now say "an AI assistant"; all data the verifiers parse, including the olivier.json description regex matches and the nyam-483 title, preserved byte-identical in effect), lifts/sources/Andw.html (one credit line). Digests updated in prior_art/literature/sources.csv and lifts/sources/pins.csv. screen.py and supplement.py outputs are unchanged (receipt digests identical to the original run).
3. prior_art/literature/meadows.csv.gz recompressed (gzip -n -9): the original deflate bytes randomly matched "kg-". Decoded content unchanged; the manifest pins the decoded body (sha256 33825a2a... verified after recompression).
4. CRLF normalization: lifts/sources/steiner-old.html and prior_art/literature/kissing.html had CRLF line endings. The repo root .gitattributes (`* text=auto eol=lf`) forces LF in every clone, so the original CRLF pins could never verify after a git round-trip. Both files normalized to LF; pins updated in literature/sources.csv, lifts/sources/pins.csv and the quoted digest in prior_art/literature/README.md. Content identical modulo line endings.
5. Prose rewritten per apros: em dashes none, paragraphs split under 420 chars, duplicate URLs removed (largest-gains table source links reduced to plain text; one duplicate scorecard link), internal stage names removed.

## Cleanup

* Staging directory $HOME/.cache/pr_stage/quotient-lp-door55/ deleted after live PR verification.
* Transient run outputs under /tmp (r4out*, freshclone, replay log) removed.
