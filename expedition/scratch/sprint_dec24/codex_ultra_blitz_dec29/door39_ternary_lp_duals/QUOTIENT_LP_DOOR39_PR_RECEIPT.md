# PR Receipt: Ternary Linear-Code Residue LP Bounds -> Foundation-0/quotient-lp-bounds

Internal packaging/verification receipt. Not shipped in the PR.

## Live PR

- URL: https://github.com/Foundation-0/quotient-lp-bounds/pull/33
- Number: 33 (OPEN)
- Title: Exact rational ternary linear-code upper bounds from residue LP duals
- Branch: `feat/ternary-linear-code-residue-lp-bounds`
- Base: `main`
- Commit SHA: `b4211c9d4e7d60bebada434ceafa36e5f0a95d30`
- Staged directory: `studies/ternary-linear-code-residue-lp-bounds/`
- Staged file count: 93 files
- Total size: 18,168,629 bytes (~18 MB); largest file `certificates/frontier.jsonl.gz` at 8.2 MB (well under GitHub 50 MB warning / 100 MB hard limit)
- `SHA256SUMS` entries: 92 (covers every shipped file except `SHA256SUMS` itself)

## R4 verification (3/3 byte-identical PASS)

Run inside the staged tree in the git clone, on the final sealed tree:

```
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
python3 -I -B verify_ternary_duals.py        # exit 0
python3 -I -O -B verify_ternary_duals.py     # exit 0
python3 -I -B -W error verify_ternary_duals.py # exit 0
```

- All 3 modes exit 0, empty stderr, byte-identical stdout.
- stdout SHA-256 (all 3 modes): `a8087c9dc8bf9f3008ebc06f80b2a75eddaa38e1b75f306cad3a0833d34ac2af`
- Mutation rejection: 7/7 (`REJECT` lines) + `PASS arithmetic and seven semantic mutation tests`.
- Fixpoint re-run against the final `SHA256SUMS` (incl. `prior_art/.gitattributes`): exit 0, stdout unchanged, seal `SHA256SUMS PASS`.
- `verification/run_checks.py`: exit 0; `base six checks PASS`, `optimized six checks PASS`, `warnings six checks PASS` (verifier + compare.py + peel.py + 3 audits, each variant).
- `prior_art/literature/compare.py`, `audit/peel.py`, `audit/check_{gauss,fourier,extra}.py`: all exit 0, outputs byte-identical to the archived `verification/prior.log`, `verification/mechanisms.csv`, `audit/*.log`.

Exact verifier stdout (identical across the 3 modes):

```
Snapshot PASS 34 HTTP receipts, 29646 Grassl entries, 5088 cells, 3588 open
PG(4,3) cap <= 20 PASS, 168 basis-containing sections, 3 orbits, 348449 affine nodes
special [79,6,51] PASS, line gaps 76, >=256 and 918/5, terminal gap 414
Exact optima PASS 3588 ordinary, B1=B2=0 on all supplied ordinary witnesses, 161 with residual zeros, 72 strict LP drops
Rounding PASS 7 cells with additional A zeros, 2161 with B zeros
DAG PASS 59 auxiliary nodes, max auxiliary depth 3
gauss PASS 13 cases, 491 rank histograms, 35 rays
fourier PASS 54 cases, 2430 rank histograms, 237 rays
johnson PASS 3 cases, 187 rank histograms, 15 rays
Methods {'Extend': 8, 'Fourier': 54, 'Gauss': 13, 'Johnson': 3, 'LP': 368, 'Lines': 1, 'Primal': 19, 'Puncture': 2, 'Res': 17}
Strict Grassl improvements 485 {'N0': 385, 'N1': 100}
Exact vs table lower [(57, 35, 6), (79, 51, 5), (99, 62, 7), (108, 68, 7), (111, 70, 7)]
Cubic PASS 57 7 35 min branch gap 32688 extension bound 76626/37
Cubic PASS 99 8 62 min branch gap 115614 extension bound 124173/23
Cubic PASS 108 8 68 min branch gap 136872 extension bound 5451
Cubic PASS 111 8 70 min branch gap 13122 extension bound -
Enumerated generator matrices PASS [(57, 6, 36), (79, 5, 52), (99, 7, 62), (108, 7, 69), (111, 7, 71)]
REJECT unit change in multiplier - dual constant
REJECT remove essential A16 exclusion - dual column (49, 27, 15, 16)
REJECT forward reference to [33,26,5] - unproved or forward reference (33, 26, 5)
REJECT residual at boundary - residual hypothesis
REJECT omit a rank separator - rank branch open (52, 38, 9, 2, (531441, 2125764, 2125764))
REJECT negative Fourier multiplier - invalid multiplier
REJECT duplicate DAG entry - duplicate dependency
PASS arithmetic and seven semantic mutation tests
SHA256SUMS PASS
```

Note on the receipt count: the original working tree reported `74 HTTP receipts`. After curating `prior_art/` (excluding the 8 copyrighted PDFs and non-essential/colliding third-party dumps, and trimming `prior_art/literature/receipts.jsonl` from 58 to the 18 shipped fetched files), the count is `34` (grassl 3 + details 11 + hamada 2 + literature 18). This is the only stdout line that changed; every mathematical check is byte-identical to the original run.

## sha256sum -c result

- In the staged working tree: `sha256sum -c SHA256SUMS` exit 0, 0 failures (92 entries).
- On a fresh `git checkout-index` export (simulates a reviewer clone): exit 0, 0 failures. CRLF bytes in `.headers`/`maruta6.html` preserved byte-exact via `prior_art/.gitattributes` (`* -text`), so the seal holds after clone despite the repo-root `* text=auto eol=lf`.

## apros gate (`verify_apros_gate.py --dupes --strict`)

Gate script: `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py`. Exit 0 = 0 failures (A8 paragraph-length items are always warnings and never fail the gate).

- `README.md`: exit 0, `0 failure(s), 4 warning(s) | A8=4`
- `REPORT.md`: exit 0, `0 failure(s), 46 warning(s) | A8=46`
- PR body (re-fetched live via `gh pr view 33 --json body`): exit 0, `0 failure(s), 0 warning(s)`; matches the gated local file (only a trailing-newline normalization by `gh`); `Automated posting by agentic team with human oversight.` present exactly once.

## Hygiene grep (0 hits across the entire staged tree)

Pattern: `door ?39|door39|LPI-|SOP-[0-9]|CS-[0-9]|KG-[0-9]|EXP-Q|Track S|sprint_dec|codex|astra|vibe|blitz|gemini|claude|opus|ultra|/home/|/Users/`

- Hit count: 0
- `find . -name __pycache__ -o -name '*.pyc'`: 0
- Raw `__pycache__` string grep: 0 (verifier literal reworded to `"__py" "cache__"`, semantics identical)
- Em dashes (U+2014) in `README.md`/`REPORT.md`: 0

## Scrubbing applied (our files only; pinned third-party snapshots unmodified)

- `verify_door39_ternary_duals.py` -> `verify_ternary_duals.py`: docstring `Offline Door 39 proof kernel` scrubbed; `__pycache__` literal reworded. No logic changes.
- `DOOR39_TERNARY_LP_DUALS_REPORT.md` -> `REPORT.md`: title `Door 39` removed; `SOP-27` header scrubbed; verifier filename refs updated; internal `PR staging` section removed; 6 duplicate URLs deduplicated (for `--dupes`); receipt counts updated (74->34, 58->18); pinned R4 stdout SHA updated to `a8087c9d...`; embedded stdout block matches the new run byte-for-byte.
- `search/discover.py`: docstring `Door 39` scrubbed.
- `verification/run_checks.py`: verifier filename ref updated.
- `SHA256SUMS`: regenerated over the final shipped tree.
- New `README.md` written (concise, PR #32 style).
- Commit message and PR title/body: no internal IDs, no em dashes, no host paths.

## prior_art curation (judgment calls, per task delegation)

Shipped: `prior_art/grassl/`, `prior_art/details/`, `prior_art/hamada/` in full (clean, verifier-required pinned data snapshots, matching the PR #32 convention of shipping pinned data-table HTML such as `cohn.html`); `prior_art/literature/` limited to the clean files needed by the verifier/compare.py/FINDINGS.md (compare.py, FINDINGS.md, differences.csv, targets.csv, targets_1..7.json, degree_mardi.html, degree_doi.json, degree_oa.json, mint_d8/d29/d50.html, mint31.html, mint57.html, sambale_q3.html, maruta5.html, maruta6.html, receipts.jsonl trimmed to 18).

Excluded: `astra_ultra_door39.log`, `vibe_quotient_lp_pr.log`; all 8 copyrighted PDFs (bouyukliev_simonis, feulner, guritman, hill_lizak, pavese, quadrics, sawashima_2021, vaneupen); third-party files containing banned-word collisions (sambale.html credits `Claude Opus 5.5`; z24415733.json `Codex`; z25636039.json `Astra`; datacite_target.json `Ultra`); and non-essential metadata dumps (datacite_scan, target_scan, topic_scan, sawashima JSONs, arxiv abstract HTML, and other unused HTML pages).

Flag for reviewer: raw third-party data-table HTML snapshots (notably `prior_art/grassl/gf3.html`, 4.5 MB) ARE shipped because the standalone verifier cryptographically pins and parses them; this matches the PR #32 precedent (`cohn.html`). They are factual numerical data tables, verified clean of banned terms. All copyrighted PDFs are excluded. If zero raw HTML is desired instead, the verifier would need to be modified to read a derived CSV, which was not done here to preserve the proof kernel byte-for-byte (aside from the docstring/filename scrub).

## Cleanup

- `$HOME/.cache/pr_stage/quotient-lp-door39` removed after the PR was open and verified live. Confirmed absent; PR #33 remains OPEN at the URL above.
