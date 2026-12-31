# FH3644 Ship Receipt

Ship date: 2026-12-30. Study: Fang-Huang Question 7.1 disproof and extensions (blinded audit verdict PASS_WITH_FIXES, 0 blocking issues).

## Live surfaces

| Surface | URL |
|---|---|
| Foundation-0/math0 PR | https://github.com/Foundation-0/math0/pull/517 |
| PR branch | `feat/fang-huang-3644-vt-graph-intersecting` |
| PR head commit SHA | `0e58178b57b67c2af227f897bd38c241d199846c` |
| math0#54 tracker comment | https://github.com/Foundation-0/math0/issues/54#issuecomment-8238200170 |
| solved-conjectures#3644 comment | https://github.com/1337isnot1337/solved-conjectures/issues/3644#issuecomment-8238200635 |

Commit message: `Add studies/fang-huang-3644: Fang-Huang Question 7.1 disproof and extensions with exact-arithmetic verification` (no CLI/vendor co-author trailer). Package location follows repo convention: `studies/fang-huang-3644/` (same layout as PRs #514-#516).

## Shipped files and SHA-256

| File | SHA-256 |
|---|---|
| README.md | `bb44de4c8ad7b801f8588a3568774bf88e751ec83a92c103acfa7774ad2a4213` |
| REPORT.md | `5ad448d69d7260d54a755acaf9232564cc459c589a65ee0926c6399d308cfd05` |
| CLAIMS_SPEC.md | `9f1fc5c82e0431220f84c6a0498b7689ca4cd6637d4d8b34baecdc3974f54f45` |
| PRIOR_ART.md | `d920de8ece5704d0d4a8f0f6cbc3915eba9261c04d34dfd43df44d862f3e1da7` |
| verify_fh3644.py | `3ed4acb82535bf0fc9af6e013d43a38a37d05b846942cb4fceb844d423a43ff3` |
| independent_recheck.py | `cb8913b5475c2285b98320c9aed1887554fe478013ff970e17c0b17c71021ea1` |
| mutate_fh3644.py | `084a6a93a58123e8c3bbda87433479233651bb40e818f42ee22767d26ebb6bb2` |
| explore_fh3644.py | `13ab9a78d1c43c790852a6cd677b793a53f9b581638abb1a9a15c847757e724b` |
| run_r4.py | `5f5fa920565216257a0de20b6ff9b2b2b6831c132d5c35a4bcee0ffc6d13ebc5` |
| survey.json | `94c52375b9ef7c1b83b6a392ef062ebea6cd1ade17970ce23f42505b1456d0ec` |
| witnesses.json | `d50f462bd20c4edeae7b8d7ac2c9b1b1492f4a15dc236e851805ec06ddeb1295` |
| R4.json | `9fea64f7c5811bcd6e16f0c3b310ef5f52f78d3442ecaced7cf11ba8b3ce19f2` |
| SHA256SUMS.txt | `1961ce64af9300b3d4fe0288ad4ad1ff1bc10a945b73c7dada247b95c2bad0ba` |

Not shipped (per M1): `BRIEF_*.md`, `*.log`, `prior_art_sources/`, `R4_logs/`, `scratch/`. All broken relative links to `prior_art_sources/...` and `R4_logs/` were replaced with public arXiv/DOI/GitHub URLs; `run_r4.py` was refactored to keep parity results in memory (no `R4_logs/` writes, no internal IDs) and regenerates `R4.json` byte-identically.

## Audit fixes applied

- M1 (self-contained package and manifest): done, see above. Reproduction commands reference `SHA256SUMS.txt`; discovery regeneration uses `explore_fh3644.py | cmp survey.json -` (no `scratch/`).
- M2 (clean priority record): `PRIOR_ART.md` now credits the public issue `1337isnot1337/solved-conjectures#3644` (opened 27 Dec 2026) with N0 priority for the prism-complement disproof (H_m = complement of C_m square K_2, m >= 7, I_14 = 2,390,480 > 2^21); the internal claimant label and the planned-directory sentence were removed; extensions remain N1_provisional with the non-exhaustive disclaimer.
- M3 (terminology): "the four-extra-edge obstruction" replaced with "the four-extra-coordinate upper bound for regular targets and the spectral obstruction".
- N1: complement of C_s^2 noted connected for every s >= 9.
- N2: unused primitivity remark dropped.
- N3: bounded-degree construction stated for a >= 3 (triangle base already gives a connected 38-regular vertex-transitive target).
- N4: explicit sentence added that exposed lows are singleton low components, hence pairwise non-adjacent, and every two are touched by distinct members.
- N5: explicit sentence added that a borrowed slot's original vertex has deg_M = 0 in that completion.
- Additional gate-driven polish: all en/em dashes replaced with ASCII hyphens; two "Here is ..." action-frame openers reworded; paragraphs over 420 characters split at sentence boundaries (content unchanged).

## Verification results

Staging (`~/.cache/pr_stage/math0_fh3644`) and fresh clone (`~/.cache/pr_stage/math0_fh3644_verify`, branch checkout of the pushed PR head) both passed, identically:

- `sha256sum -c SHA256SUMS.txt`: 12/12 OK, RC=0 (also re-verified after a full re-run in the fresh clone; `R4.json` regenerates byte-identical, git status clean).
- 3x R4 parity on `verify_fh3644.py`, `independent_recheck.py`, `mutate_fh3644.py` under `-I -B`, `-I -O -B`, `-I -B -W error`: all exit 0, 0 bytes stderr, byte-identical stdout across modes (stdout SHA-256 prefixes `a03266f4b210458c`, `d986c532dea9a88a`, `b69060592f9c79ae`); `run_r4.py` reports 9/9 passed.
- Mutation testing: 185/185 mutants killed in each of the 2 checkers, 100% killed, 0 survivors, 0 crashes.
- Discovery regeneration: `explore_fh3644.py` output byte-identical to `survey.json`.
- Bare asserts via `ast.walk`: 0 across all 5 `.py` files. Floats in verification code: 0 (int/Fraction only; JSON data parses with float rejection).
- Leak scan (staged directory, PR body, both comment bodies, live fetched copies): 0 hits for `/home/`, `shahid`, `ASTRA-`, `OPUS-`, `LPI-`, `SOP-`, `EXP-`, `K-0`, `CS-`, `AUDIT-`, `codex`, `claude`, `vibe`, `mistral`, `gemini`, `anthropic`, `openai`, em-dash, en-dash, and prose `@`-mentions. (The only `@` characters in shipped files are Python decorators such as `@lru_cache` in `.py` source, which are code syntax, not mentions.)
- `verify_apros_gate.py --dupes --strict`: 0 failures, 0 warnings on all four shipped markdown files (staged and fresh clone), on the staged and live PR body, and on the staged and live math0#54 and solved-conjectures#3644 comments. Live bodies match the staged files except GitHub's trailing-newline normalization.
- Every PR body and issue comment ends with the exact line `Posted via an automated research workflow on behalf of ahrazzle.`

## Staging cleanup

Both staging directories (`~/.cache/pr_stage/math0_fh3644` and `~/.cache/pr_stage/math0_fh3644_verify`) and all helper files created for this ship were deleted after full verification and before writing this receipt.
