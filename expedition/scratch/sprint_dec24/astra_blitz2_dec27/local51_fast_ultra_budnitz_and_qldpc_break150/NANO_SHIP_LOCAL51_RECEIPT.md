# NANO_SHIP_LOCAL51_RECEIPT

## Shipment
- PR: https://github.com/Foundation-0/math0/pull/421
- Repo: Foundation-0/math0
- Branch: feat/qldpc-rectangular-products-and-budnitz-audit (fresh off origin/main)
- Commit: 1fb92c72d1d1dcf6abb2b89b5458d06feb2bdbcc
- Author: shahid arifuddin <shahid@askaconsult.com> (no Co-Authored-By trailer)
- Path in repo: studies/qldpc-rectangular-products-and-budnitz-audit/
  (canonical studies/ layout, matching merged PRs #109/#110 and open qLDPC PRs)

## Integrity
- Source baseline before copy: sha256sum -c SHA256SUMS = 99/99 OK
- Copied exactly 100 files (99 hashed + SHA256SUMS); no .log, AUDIT_FLASH_*,
  PROMPT_*, NANO_SHIP_*, __pycache__, .o, .lake/ or ELF binaries
- reproduce.sh exec bit preserved (mode 100755)
- Destination checksum: 99/99 OK
- git archive HEAD:<path> round-trip into /tmp/pr91_check: 99/99 OK

## Gates
- Hygiene: zero internal IDs (LOCAL51, local51, sprint_dec, LPI-, EXP-Q, SOP-,
  Track S, [REDACTED_SECRET:unix_home_path], Co-Authored-By) in all added files
- apros gate on 3 md files (README, QLDPC_RECTANGULAR_BREAKTHROUGH,
  BUDNITZ_PORTAL_AUDIT): 0 failures, 0 warnings each
- PR body draft: apros 0/0; live PR body re-fetched: apros 0/0
- Note: data/code.schema.json contains vendor names only as illustrative
  examples inside schema field descriptions (hash-locked file, unmodified);
  data/portal/*.jsonl matches are external URLs, excluded per protocol

## CI
- gh pr checks 421 --watch: all pass
  (CodeQL Analyze python 1m29s pass, Analyze actions 41s pass,
  CodeQL pass; no path-specific workflow triggered, none required)

## Cleanup
- Clone, /tmp/pr91_body.md, /tmp/pr91_live.md, /tmp/pr91_check removed
- Source tree re-verified untouched: 99/99 OK
