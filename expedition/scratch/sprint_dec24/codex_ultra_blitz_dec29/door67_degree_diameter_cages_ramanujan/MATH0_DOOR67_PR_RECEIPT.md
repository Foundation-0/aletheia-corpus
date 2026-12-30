# PR Receipt: degree-diameter-cages-ramanujan -> Foundation-0/math0

Date: 2026-12-29. Shipper: Mistral Vibe (agentic release engineering under human oversight).

## Live PR

- URL: https://github.com/Foundation-0/math0/pull/471
- State: OPEN (verified live via `gh pr view 471 --repo Foundation-0/math0 --json url,headRefOid,state,title`)
- Branch: `feat/degree-diameter-cages-ramanujan-moore` (base `main`)
- Commit SHA: `8500eeda689b454cac3c4c38ca422f2c8a21aeaf` (live headRefOid matches local HEAD)
- Package path: `studies/degree-diameter-cages-ramanujan/` (306 files, layout matched to PRs #467/#468/#469: study dir with README.md, REPORT.md, R4.txt, SHA256SUMS, lakefile.toml, lean-toolchain, MooreBounds.lean at study root)
- Live PR title and body fetched back and byte-compared against the gated local files: identical (modulo trailing newline)

## Lean verification (run under host_resource_guard --pool lean, heavy=0/1 confirmed pre-build)

- `lake build`: RC=0 on Lean 4.37.1 (toolchain `leanprover/lean4:v4.37.1`). The source compiled with zero fixes; no theorem statement was touched.
- `leanchecker --fresh MooreBounds` with `LEAN_PATH=$PWD/.lake/build/lib/lean`: RC=0 (sanity-checked: bogus module returns RC=1, so RC=0 is meaningful). Re-run after the final header-comment edit: RC=0 on the exact committed bytes.
- Theorem count: 44 declarations (21 public, 23 private), counted from the committed file.
- Token audit on committed MooreBounds.lean: 0 `sorry`, 0 `admit`, 0 `axiom`, 0 `native_decide`, 0 `unsafe`; single `import Init`.
- `.lake/` and `lake-manifest.json` deleted before commit; committed tree contains 0 executables, 0 `.o`, 0 `__pycache__`, 0 `.pyc`, 0 `.zip`, 0 `.log`.

## R4 replay (run inside the staged repo, CPU only)

- `CUDA_VISIBLE_DEVICES="" python3 -I -B -W error run_r4.py`: RC=0. All three modes (`-I -B`, `-I -O -B`, `-I -B -W error`) exit 0 with byte-identical stdout (SHA256 77c6e2c346d16c52994067257e1082e6b510f447e42d78db44f7d787ff1c90ff) and empty stderr.
- Verdict line: `PASS 74 graphs 51 spectra 38 Ramanujan 15 minimum bisections 15 exact expansion constants`.
- Source audit in transcript: 14 Python files, 0 bare asserts, 0 float literals.
- Transcript body diffed against the original package R4.txt: identical except the single intended "source audit" status line (Lean status update) and the regenerated header (verifier rename).
- `verify_door67_exact.py` renamed to `verify_interconnects_cages_exact.py`; `run_r4.py`, REPORT.md and all references updated; zero `door67`/`Door 67` references remain in any committed file (full-tree sweep: 0 hits).

## SHA256SUMS

- Regenerated over every tracked file in the study directory except itself: 305 entries.
- `sha256sum -c SHA256SUMS`: RC=0, 305/305 OK.

## Scrub and apros gate

- Full-tree sweep of every committed file: 0 em dashes (U+2014), 0 spaced en dashes, 0 `/home/<user>` or `/Users/<user>` paths, 0 internal IDs (LPI-, SOP-, CS-<digit>, KG-, Track S, EXP-Q, W18-, W19-, AUDIT-), 0 model/CLI/vendor names, 0 secrets, 0 @-mentions in gate-scanned files, 0 door references.
- `verify_apros_gate.py --dupes --strict`: 0 failures on README.md, REPORT.md, CAGES.md, DEGREE.md, R4.txt, PR title, PR body (A8 paragraph-length warnings only, which never fail). One pre-existing duplicate URL in DEGREE.md fixed. Live fetched PR title/body re-gated: 0 failures.
- Fixed a duplicate Comellas table URL in DEGREE.md (A7 --dupes failure).

## Seed-string scrub note (mathematical integrity preserved)

`expanders.py` derived the walsh_128 benchmark voltage matrix from `shake_256("door67-<seed>")`. Because the verifier recomputes the graph from that string and python-flint (needed to regenerate spectral certificates) is not installed on this host, the derivation string could not be changed without altering the researched graph. Resolution: the exact 10x10 voltage matrix is now embedded explicitly as `WALSH_7_VOLTAGE` in `expanders.py` (graph byte-identical), the meaningless `seed` field was dropped from the construction, and the three digest-dependent JSONs (graph doc, spectral certificate, metric) were regenerated through the package's own pure-Python code paths (`certify`, `audit`) with diff-verification that only `witness_sha256` changed. `find_lift` remains as the seed-search tool over a neutral namespace. All stored mathematical claims (spectrum, cuts, distances, summary.csv row) are unchanged; the R4 transcript body is byte-identical to the original except the intended status line.

## Cleanup

- `$HOME/.cache/pr_stage/math0-door67` deleted completely after live PR verification (confirmed absent).
- No compiled C temp binaries remain: the verifier builds them in a `tempfile.TemporaryDirectory` inside the study dir, auto-removed; committed tree verified free of executables.
